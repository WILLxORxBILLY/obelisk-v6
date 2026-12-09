"""Sparse replay of the archived sealed-exterior refinement. Needs NumPy and SciPy."""
import argparse
import ast
from functools import lru_cache
import json
from pathlib import Path
import re
import sys

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import expm_multiply

if not __package__:  # Direct script invocation from any directory.
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from arena import evaluate, hosts


@lru_cache(maxsize=2)
def grid(n, ring):
    """Physical (radius, depth) coordinates on the exterior triangular lattice."""
    if n < 4 or n % 4:
        raise ValueError("n must be a positive multiple of four")
    i, j = np.tril_indices(n)
    size = len(i)
    index = np.arange(size)
    half = np.where(i == j, 0.5, 1.0)
    radial = 2 * i + 1 if ring else np.ones(size)
    volume = half * radial
    scale = (n / 4) ** 2
    rows, cols, rates = [], [], []
    for di, dj in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
        ni, nj = i + di, j + dj
        inside = (ni < n) & (nj >= 0) & (nj <= ni)
        target = ni[inside] * (ni[inside] + 1) // 2 + nj[inside]
        face = 2 * (i + (di == 1)) if ring and di else radial
        rows.append(target)
        cols.append(index[inside])
        rates.append(scale * face[inside] / volume[inside])
    row, col, data = map(np.concatenate, (rows, cols, rates))
    jumps = coo_matrix((data, (row, col)), shape=(size, size)).tocsr()
    jumps.setdiag(-np.bincount(col, weights=data, minlength=size))

    width = n // 4
    initial = np.zeros((size, 2))
    for p, cells in enumerate((evaluate.PREP_I, evaluate.PREP_II)):
        for depth, radius in cells:
            block = (i // width == radius) & (j // width == depth)
            initial[block, p] = 0.5 * volume[block] / volume[block].sum()
    np.testing.assert_allclose(jumps @ volume, 0, rtol=0, atol=max(volume)*scale*2e-15)
    np.testing.assert_allclose(initial.sum(axis=0), 1, rtol=0, atol=2e-13)

    # Verify the fast layout and seeds against the exact repository host in its own ordering.
    if n in (4, 8):
        host = hosts.Cone3D(n) if ring else hosts.FlatMeridian(n)
        exterior = [host.sites.index(("E", int(r), int(z))) for r, z in zip(i, j)]
        exact = np.asarray(evaluate.generator(host), dtype=float)[np.ix_(exterior, exterior)]
        np.testing.assert_allclose(jumps.toarray(), scale * exact, rtol=2e-15, atol=0)
        for p, cells in enumerate((evaluate.PREP_I, evaluate.PREP_II)):
            np.testing.assert_allclose(initial[:, p], np.array(evaluate.prepare(host, cells),
                                                               dtype=float)[exterior], rtol=2e-15)
    return jumps, initial, i, j


def sample(n, time=1.0, ring=True, delta_only=False):
    """Return each evolved reading (or the signed difference), II−I and diagonal correction."""
    if not np.isfinite(time) or time < 0:
        raise ValueError("time must be finite and nonnegative")
    generator, initial, i, j = grid(n, ring)
    if delta_only:
        initial = (initial[:, 1] - initial[:, 0])[:, None]
    final = expm_multiply(time * generator, initial)
    qs, ts = [], []
    for amount in final.T:
        q = (np.bincount(i, weights=amount) + np.bincount(j, weights=amount)) / 2
        diagonal = amount[i == j] / (2 * (2 * np.arange(n) + 1))
        flux = np.diff(diagonal) if ring else np.zeros(n-1)
        correction = np.zeros(n)
        correction[:-1] += flux
        correction[1:] -= flux
        qs.append(q.reshape(4, -1).sum(axis=1))
        ts.append(correction.reshape(4, -1).sum(axis=1) * (n / 4) ** 2)
    gap = qs[0] if delta_only else qs[1] - qs[0]
    correction = ts[0] if delta_only else ts[1] - ts[0]
    return dict(n=n, time=time, host="ring" if ring else "flat", delta_only=delta_only,
                qs=np.asarray(qs).tolist(), diff=gap.tolist(), TV=float(np.abs(gap).sum()/2),
                Tdiff=correction.tolist())


def check_archive():
    """Compare all individual readings, signed gaps, TV and correction values from the archive."""
    pattern = re.compile(r"(\d+) (\S+) (True|False) qs (.+) diff (.+) TV (\S+) Tdiff (.+)")
    lines = Path(__file__).with_name("refinement.txt").read_text().splitlines()
    cases = {(n, 1., True, n == 256) for n in (4, 8, 16, 32, 64, 128, 256)}
    cases.update((n, 1., False, False) for n in (4, 8, 16, 32))
    cases.update((32, t, True, True) for t in (0.1, 0.5, 1., 2., 4., 8., 16.))
    for line in lines:
        n, t, ring, qs, diff, tv, correction = pattern.fullmatch(line).groups()
        expected = {key: ast.literal_eval(val) for key, val in
                    zip(("qs", "diff", "TV", "Tdiff"), (qs, diff, tv, correction))}
        case = int(n), float(t), ring == "True", len(expected["qs"]) == 1
        if case not in cases:
            raise ValueError(f"duplicate or unexpected archived sample {case}")
        cases.remove(case)
        result = sample(*case)
        for key in expected:
            np.testing.assert_allclose(result[key], expected[key], rtol=0, atol=5e-12,
                                       err_msg=f"n={n}, time={t}, ring={ring}, {key}")
        print(json.dumps(result), flush=True)
    if cases:
        raise ValueError(f"missing archived samples {cases}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sizes", nargs="*", type=int, default=[4, 8, 16, 32])
    parser.add_argument("--time", type=float, default=1)
    parser.add_argument("--flat", action="store_true")
    parser.add_argument("--delta-only", action="store_true")
    parser.add_argument("--archive", action="store_true", help="reproduce all historical samples")
    args = parser.parse_args()
    if args.archive:
        check_archive()
    else:
        for size in args.sizes:
            print(json.dumps(sample(size, args.time, not args.flat, args.delta_only)), flush=True)
