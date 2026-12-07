"""Audit the arithmetic cut on normalized 2- and 3-core spectra.

Requires Python 3, NumPy and SciPy. From the script's directory run
    python factor_cut_audit.py --output factor_cut_audit.json
By default every even s in [32,192] is included. No earlier files are required.
"""

import argparse
import json
from collections import defaultdict, deque
from math import isqrt
from pathlib import Path
from statistics import median

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def arithmetic_tables(limit):
    largest = [1] * (limit + 1)
    is_prime = bytearray(limit + 1)
    for p in range(2, limit + 1):
        if largest[p] == 1:
            is_prime[p] = 1
            for n in range(p, limit + 1, p):
                largest[n] = p
    squares = {q*q for q in range(1, isqrt(limit) + 1)}
    return largest, is_prime, squares


def factor_graph(s, largest, is_prime, squares):
    n = s*s
    neighbors = defaultdict(set)
    # ab<N, a<b implies a<s. Enumerating in this direction counts each edge once.
    for a in range(1, s, 2):
        for b in range(a+2, (n-3)//a + 1, 2):
            if largest[b] <= s:
                product = a*b
                if product not in squares and is_prime[n-product]:
                    neighbors[a].add(b)
                    neighbors[b].add(a)
    return neighbors


def peel(neighbors, k):
    degrees = {v: len(ns) for v, ns in neighbors.items()}
    queue = deque(v for v in degrees if degrees[v] < k)
    while queue:
        v = queue.popleft()
        del degrees[v]
        for u in neighbors[v]:
            if u in degrees:
                degrees[u] -= 1
                if degrees[u] == k-1:
                    queue.append(u)
    return sorted(degrees)


def bottom_basis(matrix):
    # Index selection counts multiplicities. Keep enlarging the ordered spectrum
    # until the cluster is completely bracketed or all n eigenvalues are known.
    n = len(matrix)
    how_many = min(4, n)
    while True:
        values, basis = eigh(matrix, subset_by_index=[0, how_many-1], driver="evr",
                             check_finite=False)
        select = np.abs(values-values[0]) <= 1e-9
        if not select.all() or how_many == n:
            second = None if select.all() else float(values[~select][0])
            vectors = basis[:, select]
            residual = float(np.max(np.linalg.norm(matrix @ vectors -
                                                   vectors * values[select], axis=0)))
            assert residual < 1e-9
            assert np.linalg.norm(vectors.T @ vectors - np.eye(sum(select))) < 1e-8
            return float(values[0]), second, vectors, residual
        how_many = min(n, 2*how_many)


def measure(s, neighbors, k):
    vertices = peel(neighbors, k)
    if not vertices:
        return None
    index = {v: i for i, v in enumerate(vertices)}
    row, col = [], []
    for i, v in enumerate(vertices):
        for u in neighbors[v]:
            if u in index:
                row.append(i)
                col.append(index[u])
    adj = csr_matrix((np.ones(len(row)), (row, col)), shape=(len(index), len(index)))
    degree = np.asarray(adj.sum(axis=1)).ravel()
    assert np.all(degree >= k)
    small = np.array(vertices) <= s
    rr, cc = adj.nonzero()
    undirected = rr < cc
    edges = int(undirected.sum())
    same = int((undirected & (small[rr] == small[cc])).sum())
    assert not np.any(~small[rr] & ~small[cc])
    fraction = same / edges
    stationary = np.sqrt(degree / (2*edges))
    z = np.where(small, 1., -1.) * stationary
    cut_side = float(z[small] @ z[small])
    assert abs((2*cut_side-1)-fraction) < 1e-12
    normalizer = degree ** -0.5
    matrix = adj.toarray() * normalizer[:, None] * normalizer[None, :]
    rayleigh = float(z @ (matrix @ z))
    assert abs(rayleigh - (2*fraction-1)) < 1e-12
    lower, second, basis, residual = bottom_basis(matrix)
    assert rayleigh >= lower-1e-10
    coefficients = basis.T @ z
    projection2 = float(coefficients @ coefficients)
    assert -1e-10 <= projection2 <= 1+1e-10
    projection = basis @ coefficients
    if projection2 > 1e-20:
        projected_small = float(projection[small] @ projection[small] / projection2)
    else:
        projected_small = None
    r = basis.shape[1]
    eigmass = float(np.sum(basis[small, :]**2) / r)
    centered_energy = None if fraction == 1 else projection2/(1-fraction*fraction)
    n_components = connected_components(adj, directed=False, return_labels=False)
    return dict(vertices=len(vertices), edges=edges, components=int(n_components),
                same_side_edges=same, same_side_fraction=fraction, cross_edges=edges-same,
                lambda_min=lower, next_distinct_lambda=second, bottom_multiplicity=r,
                max_residual=residual, cut_rayleigh=rayleigh, cut_rayleigh_excess=rayleigh-lower,
                cut_projection_norm=float(np.sqrt(projection2)), cut_projection_squared=projection2,
                centered_cut_projection_squared=centered_energy,
                cut_mass_small=cut_side, cut_mass_large=1-cut_side,
                bottom_projector_mean_mass_small=eigmass, bottom_projector_mean_mass_large=1-eigmass,
                normalized_projected_cut_mass_small=projected_small)


def summarize(samples):
    metrics = ("same_side_fraction", "cut_rayleigh", "lambda_min", "cut_rayleigh_excess",
               "cut_projection_norm", "cut_projection_squared", "bottom_projector_mean_mass_large",
               "cut_mass_large", "centered_cut_projection_squared")
    out = {"number_of_roots": len(samples)}
    for k in ("2", "3"):
        group = [(x["s"], x["cores"][k]) for x in samples if x["cores"][k] is not None]
        results = {}
        for metric in metrics:
            pairs = [(r[metric], s) for s, r in group if r[metric] is not None]
            if pairs:
                lo, hi = min(pairs)[0], max(pairs)[0]
                results[metric] = dict(min=lo, median=median(x for x, _ in pairs), max=hi,
                                       argmin_s=[s for x,s in pairs if abs(x-lo) < 1e-12],
                                       argmax_s=[s for x,s in pairs if abs(x-hi) < 1e-12])
        results["nonempty"] = len(group)
        results["connected_count"] = sum(r["components"] == 1 for _, r in group)
        results["simple_bottom_count"] = sum(r["bottom_multiplicity"] == 1 for _, r in group)
        out[k] = results
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=32)
    parser.add_argument("--last", type=int, default=192)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".json"))
    args = parser.parse_args()
    if args.first < 4 or args.last < args.first:
        parser.error("require last >= first >= 4")
    tables = arithmetic_tables(args.last**2)
    samples = []
    for s in range(args.first + args.first%2, args.last+1, 2):
        adj = factor_graph(s, *tables)
        samples.append(dict(s=s, naturally_no_square=not tables[1][2*s-1],
                            cores={str(k): measure(s, adj, k) for k in [2, 3]}))
    hard = [r for r in samples if r["naturally_no_square"]]
    midpoint = (args.first+args.last)//2
    groups = {"all": samples, "natural_hard": hard}
    for name, rows in list(groups.items()):
        groups[name+"_first_half"] = [x for x in rows if x["s"] <= midpoint]
        groups[name+"_second_half"] = [x for x in rows if x["s"] > midpoint]
    data = dict(definition="colour zero; N=s^2, y=s; every positive odd factor pair "
                           "a<b with ab=N-p smooth and nonsquare; all square labels removed",
                cut="z(v)=sign(s-v)*sqrt(d_core(v)/(2E)), positive on v<=s; "
                    "same_side_fraction counts undirected edges; cut_rayleigh=2*f-1",
                projection="norm and squared norm of P_min z; bottom projector side masses "
                           "are normalized traces, not vertex fractions; tolerance 1e-9",
                centered="optional centered ratio after orthogonally removing the global "
                         "stationary vector from z and renormalizing",
                sample_size=len(samples), natural_hard_count=len(hard), split_at=midpoint,
                summary={name: summarize(rows) for name, rows in groups.items()}, samples=samples)
    args.output.write_text(json.dumps(data, indent=2, allow_nan=False)+"\n", encoding="utf-8")
    for name in ["all", "natural_hard", "natural_hard_first_half", "natural_hard_second_half"]:
        g = data["summary"][name]
        for k in ("2", "3"):
            print(name, g["number_of_roots"], k,
                  [round(g[k][metric]["median"], 6) if metric in g[k] else None
                   for metric in ["same_side_fraction", "cut_projection_norm",
                                  "cut_projection_squared", "bottom_projector_mean_mass_large"]])


if __name__ == "__main__":
    main()
