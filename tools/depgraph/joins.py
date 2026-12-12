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
Usage:
  python3 joins.py [decls.jsonl] [--json out.json]
  python3 joins.py [decls.jsonl] --full-coverage [--json out.json]
  python3 joins.py --check-coverage [repo_root] [--json out.json]
"""
import collections, json, pathlib, re, sys

DEFAULT_DECLS = pathlib.Path(__file__).resolve().parent.parent.parent / '.lake' / 'depgraph' / 'decls.jsonl'
IMPORT_RE = re.compile(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»]+)', re.M)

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

FULL_AREAS = [
    ('Invariants (Obelisk core)', ['Obelisk.']),
    ('Readings: Cone & PBH', ['Obelisk.Readings.Cone']),
    ('Readings: Dynamics', ['Obelisk.Readings.Dynamics.']),
    ('Readings: Pairing', ['Obelisk.Readings.Pairing.']),
    ('Readings: Games', ['Obelisk.Readings.Games.']),
    ('Readings: Other', ['Obelisk.Readings.']),
    ('Sandwich: Sums', ['ObeliskV6.Sums']),
    ('Sandwich: Cocycles', ['ObeliskV6.Cocycles']),
    ('Sandwich: Forms', ['ObeliskV6.Forms']),
    ('Sandwich: Fusion', ['ObeliskV6.Fusion']),
    ('Sandwich: Tables', ['ObeliskV6.Tables']),
    ('Sandwich: Cited', ['ObeliskV6.Cited']),
    ('Bridges: Information', ['ObeliskV6.Bridges.Information.']),
    ('Bridges: Core Joins', ['ObeliskV6.Bridges.']),
    ('Analysis: Substrate & Operational', ['ObeliskV6.Analysis.Substrate.']),
    ('Analysis: Memory & Exterior', ['ObeliskV6.Analysis.Memory.']),
    ('Analysis: Information', ['ObeliskV6.Analysis.Information.']),
    ('Analysis: Bethe', ['ObeliskV6.Analysis.Bethe']),
    ('Analysis: Junction', ['ObeliskV6.Analysis.Junction.']),
    ('Analysis: Projective', ['ObeliskV6.Analysis.Projective.']),
    ('Analysis: Games', ['ObeliskV6.Analysis.Games.']),
    ('Analysis: Other (Holonomy, Krylov, Barrier)', ['ObeliskV6.Analysis.']),
]

def side(m):
    p = m.split('.')
    if p[0] == 'Obelisk':
        return 'readings' if len(p) > 1 and p[1] == 'Readings' else 'invariants'
    return 'sandwich' if len(p) > 1 and p[1] in SANDWICH else 'other'

def area_of(m):
    # a module belongs to an area when its name starts with one of the area's prefixes
    return [j for j, (_, ps) in enumerate(AREAS) if any(m.startswith(p) for p in ps)]

def full_area_of(m):
    # longest-prefix partition over FULL_AREAS
    best_len, best = 0, []
    for j, (_, ps) in enumerate(FULL_AREAS):
        for p in ps:
            if m.startswith(p):
                if len(p) > best_len:
                    best_len, best = len(p), [j]
                elif len(p) == best_len and j not in best:
                    best.append(j)
    return best

def _live_module_map(repo_root=None):
    root = pathlib.Path(__file__).resolve().parent.parent.parent
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    from tools.obelisk import config
    from tools.obelisk.source import strip
    repo = pathlib.Path(repo_root).resolve() if repo_root else config.REPO
    core = repo / config.CORE_DIR
    rel = lambda f: f.relative_to(repo).as_posix()
    mod_files = {}
    base_dir = core / config.BASE_LIB
    if base_dir.is_dir():
        for f in sorted(base_dir.rglob('*.lean')):
            if f.is_file():
                m = config.module_of(rel(f))
                if m != config.BASE_LIB and config.source_of(m) == rel(f):
                    mod_files[m] = f
    for folder in (core / config.LAYERED_LIB, repo / config.LAYERED_LIB):
        if not folder.is_dir():
            continue
        for f in sorted(folder.rglob('*.lean')):
            if f.is_file():
                m = config.module_of(rel(f))
                if config.area_of(m) is not None and config.source_of(m) == rel(f):
                    mod_files[m] = f
    all_mods = set(mod_files)
    imports = {}
    for m, f in sorted(mod_files.items()):
        cleaned = strip(f.read_text(encoding='utf-8'))
        imports[m] = sorted({imp for imp in IMPORT_RE.findall(cleaned) if imp in all_mods and imp != m})
    return imports

def _live_modules(repo_root=None):
    return sorted(_live_module_map(repo_root))

def check_coverage(repo_root=None, json_out=None):
    mods = _live_modules(repo_root)
    counts = [0] * len(FULL_AREAS)
    uncategorized = []
    for m in mods:
        js = full_area_of(m)
        if not js:
            uncategorized.append(m)
        else:
            for j in js:
                counts[j] += 1
    print(f'live modules {len(mods)}, areas {len(FULL_AREAS)}, uncategorized {len(uncategorized)}')
    for j, (name, _) in enumerate(FULL_AREAS):
        print(f'  [{j+1:2d}] {name}: {counts[j]}')
    for m in uncategorized:
        print(f'  UNCATEGORIZED {m}')
    if json_out:
        json.dump({
            'live_modules': len(mods),
            'areas': {name: counts[j] for j, (name, _) in enumerate(FULL_AREAS)},
            'uncategorized': uncategorized,
        }, open(json_out, 'w'), indent=1)
    return 0 if not uncategorized else 1

def main():
    args = sys.argv[1:]
    json_out = None
    if '--json' in args:
        i = args.index('--json')
        json_out = args[i + 1]
        args = args[:i] + args[i + 2:]
    if '--check-coverage' in args:
        i = args.index('--check-coverage')
        rest = args[:i] + args[i + 1:]
        repo_root = rest[0] if rest else None
        sys.exit(check_coverage(repo_root, json_out))
    full_cov = '--full-coverage' in args
    if full_cov:
        args = [a for a in args if a != '--full-coverage']
    src = pathlib.Path(args[0]) if args else DEFAULT_DECLS
    areas = FULL_AREAS if full_cov else AREAS
    mapper = full_area_of if full_cov else area_of
    k = len(areas)
    total = k * (k - 1) // 2

    live_imp_info = None
    if full_cov:
        mod_imports = _live_module_map()
        live_area_mods = [set() for _ in range(k)]
        live_uncat = []
        mod_own = {}
        for m in sorted(mod_imports):
            js = mapper(m)
            mod_own[m] = js
            if not js:
                live_uncat.append(m)
            for j in js:
                live_area_mods[j].add(m)
        memo = {}
        def anc(m):
            if m in memo:
                return memo[m]
            vis = {m}
            memo[m] = vis
            for imp in mod_imports[m]:
                vis |= anc(imp)
            return vis
        direct_cross_imports = 0
        imp_reach = {}
        for m, imps in sorted(mod_imports.items()):
            am = set(mod_own[m])
            for imp in imps:
                if set(mod_own[imp]) - am:
                    direct_cross_imports += 1
            mask = 0
            for x in anc(m):
                for j in mod_own[x]:
                    mask |= 1 << j
            imp_reach[m] = mask
        imp_wit = {}
        for m, r in sorted(imp_reach.items()):
            js = [j for j in range(k) if r >> j & 1]
            for a in js:
                for b in js:
                    if a < b and ((a, b) not in imp_wit or bin(r).count('1') < bin(imp_reach[imp_wit[(a, b)]]).count('1')):
                        imp_wit[(a, b)] = m
        pct = (100.0 * (len(mod_imports) - len(live_uncat)) / len(mod_imports)) if mod_imports else 100.0
        print(f'live modules {len(mod_imports)}, categorized {len(mod_imports) - len(live_uncat)} ({pct:.1f}%), uncategorized {len(live_uncat)}')
        for j, (name, _) in enumerate(areas):
            print(f'  [{j+1:2d}] {name}: {len(live_area_mods[j])} modules')
        for m in live_uncat:
            print(f'  UNCATEGORIZED {m}')
        print(f'cross-area direct module imports {direct_cross_imports}; import-closure area pairs joined {len(imp_wit)} of {total}; missing {total - len(imp_wit)}')
        live_imp_info = (mod_imports, live_area_mods, live_uncat, direct_cross_imports, imp_wit)
        if not src.is_file():
            if json_out:
                json.dump({
                    'live_modules': len(mod_imports),
                    'uncategorized': live_uncat,
                    'area_modules': {areas[j][0]: len(live_area_mods[j]) for j in range(k)},
                    'cross_area_direct_imports': direct_cross_imports,
                    'import_joined': {f'{a+1}-{b+1}': imp_wit[(a, b)] for (a, b) in sorted(imp_wit)},
                }, open(json_out, 'w'), indent=1)
            sys.exit(2 if live_uncat else 0)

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
    own = [mapper(d['m']) for d in D]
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
    print(f'declarations {n}, theorems {sum(x == "theorem" for x in kind)}, formal joins {joins}')
    print(f'area pairs joined {len(wit)} of {total}; missing {total - len(wit)}')
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) in wit: print(f'  joined  {a+1}-{b+1}  by {D[wit[(a, b)]]["n"]}')
    for a in range(k):
        for b in range(a + 1, k):
            if (a, b) not in wit: print(f'  MISSING {a+1}-{b+1}  {areas[a][0]}  |  {areas[b][0]}')
    if json_out:
        payload = {'declarations': n, 'formal_joins': joins, 'joined': {f'{a+1}-{b+1}': D[u]['n'] for (a, b), u in wit.items()},
                   'missing': [f'{a+1}-{b+1}' for a in range(k) for b in range(a + 1, k) if (a, b) not in wit]}
        if full_cov and live_imp_info is not None:
            mod_imports, live_area_mods, live_uncat, direct_cross_imports, imp_wit = live_imp_info
            payload['live_modules'] = len(mod_imports)
            payload['uncategorized'] = live_uncat
            payload['area_modules'] = {areas[j][0]: len(live_area_mods[j]) for j in range(k)}
            payload['cross_area_direct_imports'] = direct_cross_imports
            payload['import_joined'] = {f'{a+1}-{b+1}': imp_wit[(a, b)] for (a, b) in sorted(imp_wit)}
        json.dump(payload, open(json_out, 'w'), indent=1)
    if full_cov and live_imp_info is not None and live_imp_info[2]:
        sys.exit(2)

main()
