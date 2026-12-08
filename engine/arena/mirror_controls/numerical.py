"""Float64 controls. Imported only by the deep replay."""
import math
from pathlib import Path
import json

import numpy as np
from scipy.linalg import eigh
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import expm_multiply

import evaluate as A
import hosts as H


class Network:
    """Column amounts on an arena host, with optional surface modifications."""

    def __init__(self, h, *, partner=0, contact=0, store=0, inner=1, weld=False):
        self.h = h

        def key(s):
            if weld and s[-2] == s[-1]:
                return ("E", s[-2], s[-1])
            return s

        # The archived RNG assigned draws to off-diagonal E, then I, then the two diagonals.
        base = sorted(h.sites, key=lambda s: (s[-2] == s[-1], s))
        sites = list(dict.fromkeys(map(key, base)))
        if store:
            sites.extend(("S", i, i) for i in range(h.n))
        self.sites = sites
        indices = {s: k for k, s in enumerate(sites)}
        self.index = {s: indices[key(s)] for s in h.sites}
        self.vol = np.zeros(len(sites))
        for s, i in self.index.items():
            self.vol[i] += float(h.vol[s])

        edge_i, edge_j, values = [], [], []

        def edge(i, j, cond):
            if i != j and cond:
                edge_i.extend((i, j, i, j))
                edge_j.extend((j, i, i, j))
                c = float(cond)
                values.extend((c, c, -c, -c))

        for (a, b), c in h.links.items():
            edge(self.index[a], self.index[b], c * (inner if a[0] == "I" else 1))
        if partner or store or contact:
            for s in h.sites:
                if s[0] != "E":
                    continue
                p = h.partner[s]
                a, b = self.index[s], self.index[p]
                edge(a, b, partner * (h.vol[s] + h.vol[p]) / 2)
                if s[1] == s[2]:
                    edge(a, b, contact)
                    if store:
                        k = indices[("S", s[1], s[2])]
                        self.vol[k] = float(h.vol[s])
                        for i in (a, b):
                            edge(i, k, store * 2 * h.vol[s])
        self.K = coo_matrix((values, (edge_i, edge_j)), shape=(len(sites),)*2).tocsr()
        self.L = self.K @ diags(1 / self.vol)

    def start(self, pairs, bins=4):
        amounts = np.zeros(len(self.vol))
        for depth, radius in pairs:
            block = self.h.block(depth, radius, bins)
            weight = sum(self.h.seed[s] for s in block)
            for s in block:
                amounts[self.index[s]] += 0.5 * float(self.h.seed[s] / weight)
        return amounts

    def swap(self):
        return self.start(A.PREP_II) - self.start(A.PREP_I)

    def readouts(self, bins):
        arms = [np.eye(bins)[[s[k] * bins // self.h.n for s in self.sites]].T for k in (-2, -1)]
        return (arms[0] + arms[1])/2, arms[0]

    def propagator(self):
        root = np.sqrt(self.vol)
        eigen, modes = eigh(self.K.toarray() / np.outer(root, root), driver="evd")

        def at(t, wave=False, scale=1):
            lam = np.minimum(eigen*scale, 0.)
            f = np.cos(t*np.sqrt(-lam)) if wave else np.exp(t*lam)
            return (root[:, None]*modes*f) @ (modes.T / root[None, :])
        return at

    def pooled_gap(self, t=1, wave=False, stiff=False):
        Q, _ = self.readouts(4)
        scale = (self.h.n / 4)**2
        if wave or stiff:
            out = self.propagator()(t, wave, scale) @ self.swap()
        else:
            out = expm_multiply((scale*t)*self.L, self.swap())
        return float(np.linalg.norm(Q @ out, 1)/2)


def flat_comparisons(reference):
    rng = np.random.default_rng(11)
    records = {}
    contacts = [(.25, 0), (1, 0), (1e4, 0), (0, .25), (0, 1), (0, 1e4), (.3, .7)]
    for n in (4, 8):
        h = H.FlatMeridian(n)
        base = Network(h)
        Q, arm = base.readouts(n)
        sealed = base.propagator()
        changed = [Network(h, contact=c, partner=g).propagator() for c, g in contacts]
        for law, times in (("heat", (.3, 1, 3)), ("wave", (2, 8, 16))):
            starts = np.stack([rng.random(len(h.sites)) for _ in range(6)] +
                              [base.start(A.PREP_I), base.start(A.PREP_II)], axis=1)
            worst = np.zeros(2)
            comparisons = 0
            for variant in changed:
                for t in times:
                    shift = (variant(t, law == "wave") - sealed(t, law == "wave")) @ starts
                    comparisons += starts.shape[1]
                    worst = np.maximum(worst, [abs(Q @ shift).max(), abs(arm @ shift).max()])
            name = f"{n}_{law}"
            np.testing.assert_equal(comparisons, 168)
            np.testing.assert_allclose(worst[0], 0, atol=2e-8)
            np.testing.assert_allclose(worst[1], reference["flat_arm"][name], atol=2e-8, rtol=0)
            records[name] = {"pooled_max": float(worst[0]), "one_arm_max": float(worst[1]),
                             "trajectories_compared": comparisons}
    return records


def flat_controls(reference):
    h = H.FlatMeridian(4)
    cases = {"store_0.25": dict(store=.25), "store_1": dict(store=1), "store_4": dict(store=4),
             "unequal_contact": dict(contact=.25, inner=2), "unequal_weld": dict(inner=2, weld=True)}
    out = {}
    for name, settings in cases.items():
        net = Network(h, **settings)
        Q, _ = net.readouts(4)
        if "store" in settings:
            # Each store contributes its entire amount to Q; only mobile mass takes spatial steps.
            S = Q.copy()
            S[:, [s[0] != "S" for s in net.sites]] = 0
            H1 = np.diag(np.ones(3), 1) + np.diag(np.ones(3), -1)
            H1 -= np.diag(H1.sum(axis=0))
            np.testing.assert_allclose(Q @ net.L, H1 @ (Q-S), atol=1e-13, rtol=0)
        vec = Q @ expm_multiply(net.L, net.swap())
        gap = float(np.linalg.norm(vec, 1)/2)
        expected = reference["flat_controls"][name]
        sign = -1 if "store" in settings else 1
        np.testing.assert_allclose(vec, sign*expected*np.array([1, -1, -1, 1])/2,
                                   rtol=0, atol=5e-14)
        out[name] = {"gap": gap, "delta": vec.tolist()}
    return out


def partner_comparisons(reference):
    flat, ring = H.FlatMeridian(4), H.Cone3D(4)
    finite = {}
    for g in (.25, 1., 4., 1e7, math.inf):
        if math.isinf(g):
            networks = [Network(H.OrderedTableHalfDiagonal(4)), Network(H.WeightedTable(4))]
        else:
            networks = [Network(h, partner=g) for h in (flat, ring)]
        gaps = [net.pooled_gap(stiff=(g == 1e7)) for net in networks]
        label = str(g)
        np.testing.assert_allclose(gaps, [0, reference["native_heat_ring"][label]], rtol=0,
                                   atol=2e-8 if g == 1e7 else 6e-11)
        finite[label] = gaps
    grid, wave = {}, {}
    for n in (4, 8, 16, 32):
        cone = Network(H.Cone3D(n), partner=1e7)
        table = Network(H.WeightedTable(n))
        native, locked = cone.pooled_gap(stiff=True), table.pooled_gap()
        # The near-singular eigensolve is less accurate than the quotient evolution.
        ref_native, ref_locked = reference["strong_heat"][str(n)]
        np.testing.assert_allclose(native, ref_native, rtol=0, atol=5e-8)
        np.testing.assert_allclose(locked, ref_locked, rtol=0, atol=1e-13)
        grid[str(n)] = [native, locked]
        if n == 4:
            for t in (2, 8, 16):
                both = [net.pooled_gap(t=t, wave=True) for net in (cone, table)]
                ref = reference["strong_wave"][str(t)]
                np.testing.assert_allclose(both[0], ref[0], rtol=0, atol=3e-8)
                np.testing.assert_allclose(both[1], ref[1], rtol=0, atol=1e-13)
                wave[str(t)] = both
    return {"native_heat_flat_ring": finite, "heat_strong_locked": grid, "wave_strong_locked": wave}


def shell_comparisons(reference):
    out = {}
    for n in (32, 64, 128):
        cone = H.Cone3D(n)
        settings = {"sealed": {}, "shared": dict(weld=True), "partner": dict(partner=800/n**2),
                    "store": dict(store=4/n), "unequal": dict(weld=True, inner=2), "locked": {}}
        hist = {}
        for name, options in settings.items():
            net = Network(H.WeightedTable(n) if name == "locked" else cone, **options)
            initial = net.start(A.PREP_I, bins=8)
            u = expm_multiply((n*n/200)*net.L, initial)
            centers = (np.asarray([s[-2:] for s in net.sites]) + 0.5) / n
            bins = np.minimum(10, (10*np.hypot(*centers.T)).astype(int))
            hist[name] = np.bincount(bins, weights=u, minlength=11)
            np.testing.assert_allclose(hist[name].sum(), 1, atol=1e-10, rtol=0)
        sealed = hist.pop("sealed")
        saved = reference["shell"][str(n)]
        np.testing.assert_allclose(sealed[-1], saved["overflow"], atol=2e-13, rtol=0)
        results = {"sealed_overflow": float(sealed[-1])}
        for name, distribution in hist.items():
            delta = abs(distribution-sealed)
            largest, index = float(delta.max()), int(delta.argmax())
            np.testing.assert_equal(index, saved[name][1])
            np.testing.assert_allclose(largest, saved[name][0], atol=2e-13, rtol=0)
            results[name] = [largest, index]
        out[str(n)] = results
    return out


def deep():
    # SciPy's sparse one-norm estimator draws from NumPy's legacy RNG. The
    # separate PCG64 stream for preparations must match the archived seed.
    np.random.seed(11)
    ref = json.loads(Path(__file__).with_name("saved_values.json").read_text())
    return {"flat_readouts": flat_comparisons(ref), "flat_controls": flat_controls(ref),
            "partner": partner_comparisons(ref), "shell": shell_comparisons(ref)}
