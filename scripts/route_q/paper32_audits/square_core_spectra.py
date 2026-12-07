"""Recompute third-round normalized spectra. Requires Python 3, NumPy, SciPy.

python square_core_spectra.py --output square_core_spectra.json
Simple colour-zero graph; every factorization into distinct positive odd
integers is included, once per unordered pair. Remove isolated vertices.
"""

import argparse
import json
from collections import defaultdict, deque
from math import isqrt
from pathlib import Path

import numpy as np
from scipy.sparse import csr_matrix, diags
from scipy.sparse.linalg import eigsh


def graphs(s):
    n = s * s
    largest = [1] * (n + 1)
    primes = []
    for q in range(2, n):
        if largest[q] == 1:
            primes.append(q)
            for m in range(q, n, q):
                largest[m] = q
    adj = defaultdict(set)
    square_edges = []
    square_labels = []
    for p in primes[1:]:
        m = n - p
        if largest[m] > s:
            continue
        root = isqrt(m)
        square = root * root == m
        if square:
            square_labels.append(p)
        for a in range(1, root + 1, 2):
            if m % a:
                continue
            b = m // a
            if a != b:
                adj[a].add(b)
                adj[b].add(a)
                if square:
                    square_edges.append((a, b))
    hard = {v: set(ns) for v, ns in adj.items()}
    for a, b in square_edges:
        hard[a].remove(b)
        hard[b].remove(a)
    assert square_labels == ([2*s-1] if 2*s-1 in primes else [])
    return {v: ns for v, ns in hard.items() if ns}, dict(adj), square_labels, square_edges


def induced(adj, subset):
    return {v: adj[v] & subset for v in subset}


def core(adj, k):
    degree = {v: len(ns) for v, ns in adj.items()}
    queue = deque(v for v in adj if degree[v] < k)
    while queue:
        v = queue.popleft()
        del degree[v]
        for u in adj[v]:
            if u in degree:
                degree[u] -= 1
                if degree[u] == k-1:
                    queue.append(u)
    return induced(adj, set(degree))


def components(adj):
    todo = set(adj)
    parts = []
    while todo:
        v = min(todo)
        todo.remove(v)
        stack = [v]
        signs = {v: 1}
        bipartite = True
        while stack:
            v = stack.pop()
            for u in adj[v]:
                if u in todo:
                    todo.remove(u)
                    signs[u] = -signs[v]
                    stack.append(u)
                elif signs[v] == signs[u]:
                    bipartite = False
        parts.append((signs, bipartite))
    return sorted(parts, key=lambda p: (-len(p[0]), min(p[0])))


def tree_distances(adj, core2):
    distances = {v: 0 for v in core2}
    q = deque(core2)
    while q:
        v = q.popleft()
        for u in adj[v]:
            if u not in distances:
                distances[u] = distances[v] + 1
                q.append(u)
    return distances


def path_sizes(core2):
    deg2 = {v for v in core2 if len(core2[v]) == 2}
    low = induced(core2, deg2)
    return {v: len(comp) for comp, _ in components(low) for v in comp}


def bottom(normalized, degree, signs, bipartite):
    n = len(degree)
    if bipartite:
        vals = np.array([-1.0])
        vecs = (np.sqrt(degree) * signs / np.sqrt(degree.sum()))[:, None]
    elif n < 72:
        vals, vecs = np.linalg.eigh(normalized.toarray())
    else:
        count = min(4, n-1)
        while True:
            vals, vecs = eigsh(normalized, k=count, which="SA", tol=1e-12,
                               v0=np.random.default_rng(124).standard_normal(n))
            order = np.argsort(vals)
            vals, vecs = vals[order], vecs[:, order]
            if vals[-1] - vals[0] > 1e-9:
                break
            if 2*count >= n:
                vals, vecs = np.linalg.eigh(normalized.toarray())
                break
            count *= 2
    use = np.abs(vals-vals[0]) < 1e-9
    vecs = vecs[:, use]
    residual = max(np.linalg.norm(normalized @ col - val * col)
                   for col, val in zip(vecs.T, vals[use]))
    assert residual < 1e-8
    weight = np.mean(vecs**2, axis=1)
    assert abs(weight.sum()-1) < 1e-9
    next_value = float(vals[~use][0]) if np.any(~use) else None
    return float(vals[0]), int(use.sum()), float(residual), next_value, weight


def partition(values, weights):
    out = {}
    for value, mass in zip(values, weights):
        key = str(value)
        data = out.setdefault(key, {"count": 0, "mass": 0.0})
        data["count"] += 1
        data["mass"] += float(mass)
    return out


def component_data(adj, signs, bipartite, s, distances, paths, core2, core3):
    vertices = sorted(signs)
    indices = {v: i for i, v in enumerate(vertices)}
    degree = np.array([len(adj[v]) for v in vertices])
    rows, cols = zip(*[(i, indices[u]) for i, v in enumerate(vertices) for u in adj[v]])
    w = csr_matrix((np.ones(len(rows)), (rows, cols)), shape=(len(vertices), len(vertices)))
    scale = diags(degree ** -0.5)
    lam, mult, residual, next_val, weight = bottom(
        scale @ w @ scale, degree, np.array([signs[v] for v in vertices]), bipartite)
    tri = set()
    tri_incidences = 0
    for v in vertices:
        for u in adj[v]:
            if v < u:
                shared = adj[v] & adj[u]
                if shared:
                    tri.update((v, u))
                    tri.update(shared)
                    tri_incidences += len(shared)
    assert tri_incidences % 3 == 0
    e = len(rows) // 2
    small_edges = sum(v <= s and u <= s and v < u for v in vertices for u in adj[v])
    assert all(v <= s or u <= s for v in vertices for u in adj[v])
    rq_gap = 2 * small_edges / e
    assert 1+lam <= rq_gap+1e-9
    masks = {
        "triangle_vertices": [v in tri for v in vertices],
        "outside_triangles": [v not in tri for v in vertices],
        "outside_original_2core": [v not in core2 for v in vertices],
        "original_core2_minus_core3": [v in core2 and v not in core3 for v in vertices],
        "original_core3": [v in core3 for v in vertices],
        "stage_degree_le_2": degree <= 2,
        "original_core2_degree2": [v in paths for v in vertices],
        "original_core2_degree2_run_ge_3": [paths.get(v, 0) >= 3 for v in vertices],
        "factor_above_s": [v > s for v in vertices],
        "factor_one": [v == 1 for v in vertices],
        "leaf_attached_to_one": [len(adj[v]) == 1 and 1 in adj[v] for v in vertices],
    }
    support = {name: {"count": int(np.sum(mask)), "mass": float(weight[mask].sum())}
               for name, mask in masks.items()}
    topology = partition(["core2" if v in core2 else distances.get(v, "isolated_tree")
                          for v in vertices], weight)
    run_distribution = partition([paths.get(v, 0) for v in vertices], weight)
    top = sorted(range(len(vertices)), key=lambda i: -weight[i])[:8]
    star = None
    if 1 in signs:
        leaves = support["leaf_attached_to_one"]["count"]
        star = dict(hub_degree=len(adj[1]), leaves=leaves,
                    rayleigh_quotient=-float(np.sqrt(leaves/len(adj[1]))) if leaves else None)
        if leaves:
            assert lam <= star["rayleigh_quotient"] + 1e-9
    return dict(first_vertex=vertices[0], contains_one=1 in signs, vertices=len(vertices),
                edges=e, bipartite=bipartite, lambda_min=lam, multiplicity=mult,
                residual=residual, next_distinct_eigenvalue_if_computed=next_val,
                triangles=tri_incidences//3, small_small_edges=small_edges,
                threshold_cut_gap=rq_gap, hub_one_star=star, support=support,
                distance_to_original_2core=topology, original_degree2_run_size=run_distribution,
                largest_coordinates=[dict(vertex=vertices[i], mass=float(weight[i]),
                                          degree=int(degree[i])) for i in top])


def analyze(s, adj):
    c2, c3 = core(adj, 2), core(adj, 3)
    distances = tree_distances(adj, c2)
    paths = path_sizes(c2)
    result = {}
    for label, sub in (("full", adj), ("core2", c2), ("core3", c3)):
        parts = [component_data(sub, sig, bip, s, distances, paths, c2, c3)
                 for sig, bip in components(sub)]
        if not parts:
            result[label] = {"components": [], "lambda_min": None}
            continue
        lowest = min(p["lambda_min"] for p in parts)
        ids = [i for i,p in enumerate(parts) if p["lambda_min"] < lowest+1e-9]
        dimension = sum(parts[i]["multiplicity"] for i in ids)
        projector = {key: sum(parts[i]["multiplicity"]*parts[i]["support"][key]["mass"]
                              for i in ids)/dimension for key in parts[0]["support"]}
        edges = sum(p["edges"] for p in parts)
        bad = sum(p["small_small_edges"] for p in parts)
        result[label] = dict(lambda_min=lowest, multiplicity=dimension,
                             bottom_component_indices=ids, vertices=len(sub), edges=edges,
                             triangles=sum(p["triangles"] for p in parts),
                             threshold_cut_gap=2*bad/edges, projector_mass=projector,
                             components=parts)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roots", type=int, nargs="+", default=[32,40,50,64,100,128,160,192])
    parser.add_argument("--output", type=Path, default=Path("square_core_spectra.json"))
    args = parser.parse_args()
    cases = []
    for s in args.roots:
        if s <= 2 or s % 2:
            raise ValueError("roots must be even and larger than 2")
        hard, all_edges, labels, removed = graphs(s)
        main_data = analyze(s, hard)
        sensitivity = {}
        if removed:
            for name, stage in analyze(s, all_edges).items():
                sensitivity[name] = {key: stage[key] for key in
                                     ("lambda_min", "vertices", "edges", "triangles")}
        cases.append(dict(s=s, N=s*s, y=s, naturally_no_square=not labels,
                          square_prime_labels=labels, extra_nondiagonal_edges_removed=removed,
                          nonsquare_graph=main_data, previous_loopless_sensitivity=sensitivity))
        print(s, labels, [(name, round(stage["lambda_min"],8),len(stage["components"]))
                          for name,stage in main_data.items()])
    output = dict(definition="p odd prime, m=s*s-p odd and s-smooth, all distinct odd factor pairs; "
                             "drop all square m in main graphs, then recompute degrees on each k-core",
                  masses="coordinate-squared in normalized adjacency basis, averaged over a numerical "
                         "bottom eigenspace with gap tolerance 1e-9; all cases report every component",
                  run_size="number of consecutive degree-two vertices in a connected component of the subgraph "
                           "induced by degree-two vertices in the original 2-core; threshold >=3",
                  tree_layer="graph distance from the original 2-core, or isolated_tree if unreachable",
                  samples=cases)
    args.output.write_text(json.dumps(output, indent=2, allow_nan=False)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
