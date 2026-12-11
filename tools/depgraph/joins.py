#!/usr/bin/env python3
"""Join checker for the Obelisk unification program.

Input: decls.jsonl from DepGraph.lean (one declaration per line: n, m, k, ty, pf, ...).
Output: the formal-join count, the joined and missing pairs of the ten work areas, and, with
--json, a machine-readable record.

Definitions (deterministic):
  u uses v      v occurs in u's statement (ty) or proof/body (pf), after DepGraph's inlining.
  Areas joined  some declaration, anywhere in the library, depends transitively (through ty and
                pf) on a declaration of each area. The declaration that does it may lie in
                either area or in neither.
  Formal join   a theorem whose statement, with every definition unfolded (follow ty of the
                theorem; from a reached def/structure/instance follow ty and pf; from a reached
                theorem follow ty only), reaches both the invariants side (modules Obelisk.*
                outside Obelisk.Readings) and the sandwich side (ObeliskV6.Sums, .Cocycles,
                .Forms, .Fusion, .Tables).
Usage: python3 joins.py decls.jsonl [--json out.json]
"""
import json, sys

AREAS = [
 ('Sandwich boundary (Q8 x Z/2, 2-category, swap)', ['ObeliskV6.Bridges.Quaternion', 'ObeliskV6.Bridges.BoundaryTwoCategory', 'ObeliskV6.Bridges.Swap', 'ObeliskV6.Bridges.OmegaExtension', 'ObeliskV6.Bridges.KummerAnomaly']),
 ('Memory minimal models (Hadamard, boundary characters)', ['ObeliskV6.Analysis.Memory.Hadamard', 'ObeliskV6.Analysis.Memory.BoundaryShadow', 'ObeliskV6.Bridges.BoundaryCharacters']),
 ('Goedel and square class', ['ObeliskV6.Forms.SquareClass', 'ObeliskV6.Forms.SquareOrder', 'ObeliskV6.Forms.JointPorts', 'ObeliskV6.Forms.QuaternionSplit', 'ObeliskV6.Forms.Incompleteness', 'ObeliskV6.Forms.GodelBridge', 'ObeliskV6.Forms.Diagonal', 'ObeliskV6.Forms.PortDecide', 'ObeliskV6.Bridges.OneForm', 'ObeliskV6.Bridges.SymmetryDictionary', 'ObeliskV6.Bridges.DictionaryAnyField']),
 ('Emergence (ports, traceless form)', ['Obelisk.ExteriorField', 'Obelisk.SharedPorts', 'Obelisk.Distinctions', 'ObeliskV6.Forms.Traceless', 'ObeliskV6.Forms.BinaryForm', 'ObeliskV6.Forms.HarmonicQuadruple', 'ObeliskV6.Forms.SharedPort']),
 ('Games (CHSH, magic square, Lagrangian)', ['ObeliskV6.Bridges.Games', 'Obelisk.Readings.Games', 'ObeliskV6.Analysis.Games']),
 ('Memory law (CommonMemory, polygon, port cost)', ['ObeliskV6.Analysis.Memory.CommonMemory', 'ObeliskV6.Analysis.Information.MemoryPolygon', 'ObeliskV6.Analysis.Information.MemoryIndex', 'ObeliskV6.Bridges.Information.MemoryInvariant', 'ObeliskV6.Bridges.Information.MemoryLadder', 'ObeliskV6.Bridges.Information.PortCost', 'ObeliskV6.Analysis.Memory.PortCostWindow', 'ObeliskV6.Analysis.Information.MemoryContact']),
 ('Knots and braids (crossing, pairing Gram)', ['ObeliskV6.Fusion.Crossing', 'ObeliskV6.Fusion.Ising', 'ObeliskV6.Bridges.PairingGram', 'ObeliskV6.Analysis.Substrate.PairingGram']),
 ('Information (one bit, area law, temperature)', ['ObeliskV6.Bridges.Information.OneBit', 'ObeliskV6.Bridges.Information.AreaLaw', 'ObeliskV6.Analysis.Information.Shannon', 'ObeliskV6.Analysis.Information.BoostTemperature', 'ObeliskV6.Analysis.Information.FormTemperature', 'ObeliskV6.Analysis.Information.FirstLaw', 'ObeliskV6.Analysis.Information.AreaLawN']),
 ('GR and tunnelling (holonomy)', ['ObeliskV6.Bridges.ConeField', 'ObeliskV6.Bridges.NullVacuum', 'ObeliskV6.Bridges.SelfDualHolonomy', 'ObeliskV6.Bridges.PortTransport', 'ObeliskV6.Bridges.SignedCycleHolonomy', 'ObeliskV6.Analysis.HolonomyTemperature', 'ObeliskV6.Analysis.Tunnelling', 'ObeliskV6.Analysis.TunnellingHolonomy', 'ObeliskV6.Bridges.LosslessHolonomy', 'ObeliskV6.Bridges.AbelianStokes', 'ObeliskV6.Bridges.PortStabiliser']),
 ('Toric code (sandwich side)', ['ObeliskV6.Bridges.ToricDatum', 'ObeliskV6.Bridges.ToricAction', 'ObeliskV6.Bridges.PlanarCode', 'ObeliskV6.Analysis.Memory.HadamardToric']),
]
SANDWICH = ('Sums', 'Cocycles', 'Forms', 'Fusion', 'Tables')

def side(m):
    p = m.split('.')
    if p[0] == 'Obelisk':
        return 'readings' if len(p) > 1 and p[1] == 'Readings' else 'invariants'
    return 'sandwich' if len(p) > 1 and p[1] in SANDWICH else 'other'

def area_of(m):
    # a module belongs to an area when its name starts with one of the area's prefixes
    return [j for j, (_, ps) in enumerate(AREAS) if any(m.startswith(p) for p in ps)]

def main():
    src = sys.argv[1]
    D = [json.loads(l) for l in open(src)]
    idx = {d['n']: i for i, d in enumerate(D)}
    n = len(D)
    ty = [[idx[x] for x in d['ty'] if x in idx] for d in D]
    pf = [[idx[x] for x in d['pf'] if x in idx] for d in D]
    kind = [d['k'] for d in D]
    order, st = [], [0] * n                      # dependencies first (the graph is acyclic)
    for s in range(n):
        if st[s]: continue
        stack = [(s, iter(ty[s] + pf[s]))]; st[s] = 1
        while stack:
            u, it = stack[-1]; x = next(it, None)
            if x is None: stack.pop(); st[u] = 2; order.append(u)
            elif st[x] == 0: st[x] = 1; stack.append((x, iter(ty[x] + pf[x])))
            elif st[x] == 1: sys.exit('cycle at ' + D[x]['n'])
    k = len(AREAS)
    own = [area_of(d['m']) for d in D]
    reach = [0] * n                              # bitmask of areas each declaration depends on
    SIDE = {'invariants': 1, 'sandwich': 2}
    mean = [0] * n                               # sides reached by a declaration's meaning
    for u in order:
        r = 0
        for j in own[u]: r |= 1 << j
        for v in ty[u] + pf[u]: r |= reach[v]
        reach[u] = r
        m = SIDE.get(side(D[u]['m']), 0)
        for v in ty[u] + (pf[u] if kind[u] != 'theorem' else []): m |= mean[v]
        mean[u] = m
    joins = 0
    for u in range(n):
        if kind[u] != 'theorem': continue
        s = 0
        for v in ty[u]: s |= mean[v]
        if s == 3: joins += 1
    wit = {}
    for u in range(n):
        r = reach[u]; js = [j for j in range(k) if r >> j & 1]
        for a in js:
            for b in js:
                if a < b and ((a, b) not in wit or bin(r).count('1') < bin(reach[wit[(a, b)]]).count('1')):
                    wit[(a, b)] = u
    total = k * (k - 1) // 2
    print(f'declarations {n}, theorems {sum(x == "theorem" for x in kind)}, formal joins {joins}')
    print(f'area pairs joined {len(wit)} of {total}; missing {total - len(wit)}')
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) in wit: print(f'  joined  {a+1}-{b+1}  by {D[wit[(a, b)]]["n"]}')
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) not in wit: print(f'  MISSING {a+1}-{b+1}  {AREAS[a][0]}  |  {AREAS[b][0]}')
    if '--json' in sys.argv:
        out = sys.argv[sys.argv.index('--json') + 1]
        json.dump({'declarations': n, 'formal_joins': joins, 'joined': {f'{a+1}-{b+1}': D[u]['n'] for (a, b), u in wit.items()},
                   'missing': [f'{a+1}-{b+1}' for a in range(k) for b in range(a + 1, k) if (a, b) not in wit]}, open(out, 'w'), indent=1)

main()
