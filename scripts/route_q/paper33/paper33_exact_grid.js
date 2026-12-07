"use strict";

// Rational upper sums for four-prime incidences. All arithmetic uses BigInt.
// Usage: node paper33_exact_grid.js

const coordinateScale = 10000n;
const massScale = 100000000000000n;

function floorDiv(numerator, denominator) {
    return numerator >= 0n
        ? numerator / denominator
        : -((-numerator + denominator - 1n) / denominator);
}

function ceilDiv(numerator, denominator) {
    return -floorDiv(-numerator, denominator);
}

function min(a, b) {
    return a < b ? a : b;
}

function max(a, b) {
    return a > b ? a : b;
}

function exactGrid() {
    const Q = 4000n;
    const y = 13775n;
    const v = 55000n;
    const sCap = 23847n;
    const floorFirst = (12700n * Q) / v;
    const last = ceilDiv(y * Q, 3n * coordinateScale) + 2n;
    const cap = a => max(Q, 2n * Q - 3n * a);
    const upper = a => min(y * Q, min(v * a, 7502n * Q + sCap * a));
    const usableCutoff = (a, b) => floorDiv(max(
        max(4n * (Q - a - b), 2n * Q - a - b), 4n * (2n * Q - 4n * a - b)
    ), 4n) - 1n;

    // The lower bound for a fourth exponent depends only on the sum of the
    // three lower grid endpoints. Cache it exactly across all triples.
    const missingLower = [];
    for (let S = 0n; S <= 2n * Q + 1n; S++) {
        missingLower[S] = max(
            max((127n * Q) / 100n - S - 3n, (coordinateScale * S) / (v - coordinateScale)),
            floorDiv(coordinateScale * S - 7502n * Q, sCap - coordinateScale)
        ) - 1n;
    }
    let pairUnits = 0n, tripleUnits = 0n, pairBoxes = 0n, tripleBoxes = 0n;

    for (let a = floorFirst; a <= last; a++) {
        const upperY = upper(a + 1n) + coordinateScale;
        const sumCap = (upperY / coordinateScale) - floorFirst + 1n;
        const lastTriple = min(cap(a) + 1n, sumCap);
        const capNextA = cap(a + 1n);
        const missingUpperOffset = ceilDiv(upperY, coordinateScale) + 1n;
        const aCutoffs = [];
        for (let c = a; c <= (lastTriple - a) / 2n; c++) {
            aCutoffs[c] = usableCutoff(a + 1n, c + 1n);
        }
        for (let b = a; a + 2n * b <= sumCap; b++) {
            const leastThird = max(b, capNextA - a - b - 3n);
            if (coordinateScale * (a + b + 2n * leastThird) <= upperY) {
                const leaves = (2n * Q - a - b) / leastThird;
                const symmetry = a === b ? 2n : 1n;
                pairUnits += ceilDiv(massScale * leaves * (leaves - 1n), 2n * symmetry * a * b);
                pairBoxes++;
            }
            const firstCutoff = aCutoffs[b];
            for (let c = b; a + b + c <= lastTriple; c++) {
                const S = a + b + c;
                const remaining = 2n * Q - S;
                const minMissing = missingLower[S];
                const maxMissing = missingUpperOffset - S;
                if (minMissing > maxMissing) continue;
                // aCutoffs is cached through the largest possible b. For larger c,
                // the cutoff formula is evaluated directly so every box is covered.
                const cost12 = max(minMissing, firstCutoff);
                const cost6 = max(minMissing, aCutoffs[c] ?? usableCutoff(a + 1n, c + 1n));
                const cost4 = max(minMissing, usableCutoff(b + 1n, c + 1n));
                const copies = (space, cost) => cost <= maxMissing ? space / cost : 0n;
                let best = 0n;
                for (let j12 = 0n; j12 <= copies(remaining, cost12); j12++) {
                    const left12 = remaining - j12 * cost12;
                    for (let j6 = 0n; j6 <= copies(left12, cost6); j6++) {
                        const left6 = left12 - j6 * cost6;
                        for (let j4 = 0n; j4 <= copies(left6, cost4); j4++) {
                            const j3 = copies(left6 - j4 * cost4, minMissing);
                            best = max(best, 12n * j12 + 6n * j6 + 4n * j4 + 3n * j3);
                        }
                    }
                }
                const symmetry = a === c ? 6n : (a === b || b === c) ? 2n : 1n;
                tripleUnits += ceilDiv(massScale * best, 12n * symmetry * a * b * c);
                tripleBoxes++;
            }
        }
    }
    return {Q, y, v, sCap, scale: massScale, pairUnits, tripleUnits, pairBoxes, tripleBoxes};
}

if (require.main === module) {
    const result = exactGrid();
    console.log(JSON.stringify(result, (_key, value) =>
        typeof value === "bigint" ? value.toString() : value));
}

module.exports = {exactGrid};
