#!/usr/bin/env python3
"""Analyse the declaration dependency graph extracted by tools/depgraph/DepGraph.lean.

  python3 tools/depgraph/analyze.py <decls.jsonl> <graph.json> [<meta json>]


Definitions (all deterministic functions of the compiled environment):
  V        user-facing declarations of the two Obelisk packages
  u -s-> v v occurs in the statement (type) of u          ("statement edge")
  u -p-> v v occurs only in the proof / body of u          ("proof edge")
  Sem(u)   semantic closure: what u's statement means once every definition is unfolded:
           start from the statement edges of u; from a reached def/structure/instance follow
           both its statement and body edges; from a reached theorem follow statement edges only.
  Full(u)  logical closure: everything reachable by any edge (what the kernel needs to check u).
Sides (from the repository architecture):
  invariants  modules Obelisk.* outside Obelisk.Readings (Primitives and what is built on them alone)
  readings    Obelisk.Readings.*  (invariants + one declared structure)
  sandwich    ObeliskV6.{Sums,Cocycles,Forms,Fusion,Tables}
  cited       ObeliskV6.Cited.*   (literature hypotheses as Prop definitions)
  bridges     ObeliskV6.Bridges.* ;  analysis  ObeliskV6.Analysis.* (Mathlib)
  A declaration is a formal join when Sem(u) meets both the invariants side and the sandwich side.
"""
import json, sys, collections, os

src, out = sys.argv[1], sys.argv[2]
meta = json.loads(sys.argv[3]) if len(sys.argv) > 3 else {}
D = [json.loads(l) for l in open(src)]
D.sort(key=lambda d: (d['m'], d['line'] or 0, d['n']))
idx = {d['n']: i for i, d in enumerate(D)}
N = len(D)

SANDWICH = ('Sums', 'Cocycles', 'Forms', 'Fusion', 'Tables')
LAYERS = ['Primitives', 'Invariants', 'Readings', 'Sums', 'Cocycles', 'Forms', 'Fusion', 'Tables', 'Cited', 'Bridges', 'Analysis']

def layer(m):
    p = m.split('.')
    if p[0] == 'Obelisk':
        if m == 'Obelisk.Primitives': return 'Primitives'
        if len(p) > 1 and p[1] == 'Readings': return 'Readings'
        return 'Invariants'
    return p[1] if len(p) > 1 else 'Analysis'

def area(m):
    p = m.split('.')
    L = layer(m)
    if L in ('Primitives', 'Invariants'): return L
    if L == 'Readings': return 'Readings/' + p[2] if len(p) > 3 else 'Readings'
    return L + '/' + p[2] if len(p) > 3 else L

def side(L):
    if L in ('Primitives', 'Invariants'): return 'invariants'
    if L == 'Readings': return 'readings'
    if L in SANDWICH: return 'sandwich'
    return L.lower()

def path(m):
    rel = m.replace('.', '/') + '.lean'
    return rel if m.startswith('ObeliskV6.Analysis') else 'core/' + rel

lay = [layer(d['m']) for d in D]
sd = [side(L) for L in lay]
ty = [[idx[x] for x in d['ty'] if x in idx] for d in D]
pf = [[idx[x] for x in d['pf'] if x in idx] for d in D]
kind = [d['k'] for d in D]

# topological order (dependencies first); the graph of a Lean environment is acyclic
order, state = [], [0] * N
for s in range(N):
    if state[s]: continue
    stack = [(s, iter(ty[s] + pf[s]))]; state[s] = 1
    while stack:
        u, it = stack[-1]
        nxt = next(it, None)
        if nxt is None:
            stack.pop(); state[u] = 2; order.append(u)
        elif state[nxt] == 0:
            state[nxt] = 1; stack.append((nxt, iter(ty[nxt] + pf[nxt])))
        elif state[nxt] == 1:
            raise SystemExit('cycle at ' + D[nxt]['n'])

# closures as Python int bitsets
full = [0] * N
meaning = [0] * N   # what a reached node contributes to a statement's meaning (itself + its meaning)
for u in order:
    f = 0
    for v in ty[u] + pf[u]: f |= full[v] | (1 << v)
    full[u] = f
    m = 0
    nb = ty[u] + (pf[u] if kind[u] != 'theorem' else [])
    for v in nb: m |= meaning[v] | (1 << v)
    meaning[u] = m
sem = [0] * N
for u in range(N):
    s = 0
    for v in ty[u]: s |= meaning[v] | (1 << v)
    sem[u] = s

def mask(pred):
    m = 0
    for i in range(N):
        if pred(i): m |= 1 << i
    return m
INV = mask(lambda i: sd[i] == 'invariants')
PRIM = mask(lambda i: lay[i] == 'Primitives')
SAND = mask(lambda i: sd[i] == 'sandwich')
CITED = mask(lambda i: lay[i] == 'Cited')

rev_direct = [[] for _ in range(N)]
for u in range(N):
    for v in ty[u]: rev_direct[v].append((u, 's'))
    for v in pf[u]: rev_direct[v].append((u, 'p'))
# number of declarations whose kernel check needs v (transitive dependents)
dependents = [0] * N
for u in range(N):
    f = full[u]
    while f:
        b = f & -f; dependents[b.bit_length() - 1] += 1; f ^= b

nodes = []
for i, d in enumerate(D):
    s = sem[i]
    nodes.append({
        'n': d['n'], 'm': d['m'], 'k': d['k'], 'L': lay[i], 'a': area(d['m']), 'line': d['line'],
        'doc': d['doc'], 'ty': ty[i], 'pf': pf[i], 'xt': [x for x in d.get('xt', []) if not (x.startswith(('Lean.','Std.','inst','Eq','Iff','And','Or','Not','True','False','Exists','OfNat','HAdd','HMul','HSub','HDiv','HPow','Neg','LE.','LT.','Membership')) or x.split('.')[-1].startswith(('to','inst')) or x in ('Nat','Int','Bool','Prop','Type'))][:24], 'nx': d.get('nx', 0),
        'gP': bool(s & PRIM), 'gI': bool(s & INV), 'gS': bool(s & SAND), 'cit': bool(s & CITED),
        'join': bool(s & INV) and bool(s & SAND),
        'nf': bin(full[i]).count('1'), 'ns': bin(s).count('1'), 'dep': dependents[i],
    })

# module graph
mods = sorted(set(d['m'] for d in D), key=lambda m: (LAYERS.index(layer(m)), area(m), m))
mi = {m: j for j, m in enumerate(mods)}
medge = collections.Counter()
for u in range(N):
    for v in set(ty[u] + pf[u]):
        a, b = mi[D[u]['m']], mi[D[v]['m']]
        if a != b: medge[(a, b, 's' if v in ty[u] else 'p')] += 1
mstat = collections.defaultdict(lambda: collections.Counter())
for i, d in enumerate(nodes):
    c = mstat[d['m']]; c['n'] += 1; c[d['k']] += 1
    if d['join']: c['join'] += 1
    if d['gP']: c['gP'] += 1
modules = [{'m': m, 'L': layer(m), 'a': area(m), 'path': path(m), **mstat[m]} for m in mods]

# area x area statement-edge matrix (who states theorems about whose objects)
areas = sorted(set(n['a'] for n in nodes), key=lambda a: (LAYERS.index(a.split('/')[0]), a))
ai = {a: j for j, a in enumerate(areas)}
amat = [[0] * len(areas) for _ in areas]
for u in range(N):
    for v in ty[u]:
        amat[ai[nodes[u]['a']]][ai[nodes[v]['a']]] += 1

# shared objects: definitions whose statement-users span the most areas
shared = []
for v in range(N):
    if kind[v] == 'theorem': continue
    users = [u for u, t in rev_direct[v] if t == 's']
    ar = collections.Counter(nodes[u]['a'] for u in users)
    if len(ar) >= 2:
        shared.append({'i': v, 'areas': len(ar), 'users': len(users), 'by': ar.most_common(8)})
shared.sort(key=lambda x: (-x['areas'], -x['users'], nodes[x['i']]['n']))

# per-layer summary
summ = []
for L in LAYERS:
    th = [n for n in nodes if n['L'] == L and n['k'] == 'theorem']
    al = [n for n in nodes if n['L'] == L]
    if not al: continue
    summ.append({'L': L, 'decls': len(al), 'theorems': len(th), 'modules': sum(1 for m in modules if m['L'] == L),
                 'gP': sum(n['gP'] for n in th), 'gI': sum(n['gI'] for n in th), 'gS': sum(n['gS'] for n in th), 'join': sum(n['join'] for n in th), 'cit': sum(n['cit'] for n in th)})

E_s = sum(len(x) for x in ty); E_p = sum(len(x) for x in pf)
G = {'meta': {**meta, 'decls': N, 'theorems': sum(k == 'theorem' for k in kind), 'edges_stmt': E_s, 'edges_proof': E_p,
              'modules': len(mods), 'joins': sum(n['join'] for n in nodes if n['k'] == 'theorem'),
              'depth': 0},
     'layers': LAYERS, 'summary': summ, 'nodes': nodes, 'modules': modules,
     'medges': [[a, b, t, w] for (a, b, t), w in sorted(medge.items())],
     'areas': areas, 'amat': amat, 'shared': shared[:120]}
# longest dependency chain (depth) in the DAG
depth = [0] * N
for u in order:
    depth[u] = 1 + max((depth[v] for v in ty[u] + pf[u]), default=0)
for i in range(N): nodes[i]['h'] = depth[i]
G['meta']['depth'] = max(depth)

# ---- layered layout of the module graph (Sugiyama-style barycenter ordering, deterministic) ----
col_of = {m['m']: areas.index(m['a']) for m in modules}
cols = [[m['m'] for m in modules if m['a'] == a] for a in areas]
pos = {m: (i + .5) / len(c) for c in cols for i, m in enumerate(sorted(c))}
nbr = collections.defaultdict(list)
for (a, b, t), w in medge.items():
    nbr[mods[a]].append((mods[b], w)); nbr[mods[b]].append((mods[a], w))
for sweep in range(12):
    seq = range(len(cols)) if sweep % 2 == 0 else range(len(cols) - 1, -1, -1)
    for ci in seq:
        c = cols[ci]
        def key(m):
            ws = [(pos[o], w) for o, w in nbr[m] if col_of[o] != ci]
            if not ws: return (pos[m], m)
            return (sum(p * w for p, w in ws) / sum(w for _, w in ws), m)
        c.sort(key=key)
        for i, m in enumerate(c): pos[m] = (i + .5) / len(c)
rank = {m: i for c in cols for i, m in enumerate(c)}
for m in modules: m['x'] = col_of[m['m']]; m['y'] = rank[m['m']]
G['colsize'] = [len(c) for c in cols]

# ---- formal test of the conceptual meeting points: module-prefix groups, pairwise ----
GROUPS = [
 ('Sandwich boundary (Q8 x Z/2, 2-category, swap)', ['ObeliskV6.Bridges.Quaternion', 'ObeliskV6.Bridges.BoundaryTwoCategory', 'ObeliskV6.Bridges.Swap', 'ObeliskV6.Bridges.OmegaExtension', 'ObeliskV6.Bridges.KummerAnomaly']),
 ('Memory minimal models (Hadamard, toric)', ['ObeliskV6.Analysis.Memory.Hadamard']),
 ('Goedel and square class', ['ObeliskV6.Forms.SquareClass', 'ObeliskV6.Forms.SquareOrder', 'ObeliskV6.Forms.JointPorts', 'ObeliskV6.Forms.QuaternionSplit', 'ObeliskV6.Forms.Incompleteness', 'ObeliskV6.Forms.GodelBridge', 'ObeliskV6.Forms.Diagonal', 'ObeliskV6.Forms.PortDecide', 'ObeliskV6.Bridges.OneForm']),
 ('Emergence (ports, traceless form)', ['Obelisk.ExteriorField', 'Obelisk.SharedPorts', 'Obelisk.Distinctions', 'ObeliskV6.Forms.Traceless', 'ObeliskV6.Forms.BinaryForm', 'ObeliskV6.Forms.HarmonicQuadruple', 'ObeliskV6.Forms.SharedPort']),
 ('Games (CHSH, magic square, Lagrangian)', ['ObeliskV6.Bridges.Games', 'Obelisk.Readings.Games', 'ObeliskV6.Analysis.Games']),
 ('Memory law (CommonMemory, polygon, port cost)', ['ObeliskV6.Analysis.Memory.CommonMemory', 'ObeliskV6.Analysis.Information.MemoryPolygon', 'ObeliskV6.Analysis.Information.MemoryIndex', 'ObeliskV6.Bridges.Information.MemoryInvariant', 'ObeliskV6.Bridges.Information.MemoryLadder', 'ObeliskV6.Bridges.Information.PortCost', 'ObeliskV6.Analysis.Memory.PortCostWindow']),
 ('Knots and braids (crossing)', ['ObeliskV6.Fusion.Crossing', 'ObeliskV6.Fusion.Ising']),
 ('Information (one bit, area law, temperature)', ['ObeliskV6.Bridges.Information.OneBit', 'ObeliskV6.Bridges.Information.AreaLaw', 'ObeliskV6.Analysis.Information.Shannon', 'ObeliskV6.Analysis.Information.BoostTemperature', 'ObeliskV6.Analysis.Information.FormTemperature', 'ObeliskV6.Analysis.Information.FirstLaw', 'ObeliskV6.Analysis.Information.AreaLawN']),
 ('GR and tunnelling (holonomy)', ['ObeliskV6.Bridges.ConeField', 'ObeliskV6.Bridges.NullVacuum', 'ObeliskV6.Bridges.SelfDualHolonomy', 'ObeliskV6.Bridges.PortTransport', 'ObeliskV6.Bridges.SignedCycleHolonomy', 'ObeliskV6.Analysis.HolonomyTemperature', 'ObeliskV6.Analysis.Tunnelling', 'ObeliskV6.Analysis.TunnellingHolonomy']),
 ('Toric code (sandwich side)', ['ObeliskV6.Bridges.ToricDatum', 'ObeliskV6.Bridges.ToricAction', 'ObeliskV6.Bridges.PlanarCode', 'ObeliskV6.Analysis.Memory.HadamardToric']),
]
def inprefix(m, ps): return any(m == p or m.startswith(p + '.') or m.startswith(p) and m[len(p):len(p)+1] in ('', '.') or m.startswith(p) for p in ps)
gmask, gmods = [], []
for name, ps in GROUPS:
    ms = sorted(m for m in mods if any(m == p or m.startswith(p) for p in ps))
    gmods.append(ms)
    gmask.append(mask(lambda i, ms=set(ms): D[i]['m'] in ms))
uni = [0]*len(GROUPS)   # union of Full closures of a group's members
sem_uni = [0]*len(GROUPS)
for g in range(len(GROUPS)):
    f = 0; s = 0; m = gmask[g]
    while m:
        b = m & -m; i = b.bit_length() - 1; f |= full[i]; s |= sem[i] | b; m ^= b
    uni[g] = f; sem_uni[g] = s
BASIC = mask(lambda i: dependents[i] > 0 and lay[i] in ('Primitives',))
pairs = []
for a in range(len(GROUPS)):
    row = []
    for b in range(len(GROUPS)):
        if a == b: row.append(None); continue
        ab = bool(uni[a] & gmask[b]); ba = bool(uni[b] & gmask[a])
        common = (sem_uni[a] & sem_uni[b]) & ~gmask[a] & ~gmask[b]
        # most specific shared definitions: fewest dependents
        cl = []
        c = common
        while c:
            bb = c & -c; i = bb.bit_length() - 1; c ^= bb
            if kind[i] != 'theorem': cl.append(i)
        cl.sort(key=lambda i: (dependents[i], nodes[i]['n']))
        row.append({'ab': ab, 'ba': ba, 'nc': len(cl), 'c': cl[:6]})
    pairs.append(row)
G['groups'] = [{'name': n, 'prefixes': ps, 'mods': gm, 'size': bin(gmask[j]).count('1')} for j, ((n, ps), gm) in enumerate(zip(GROUPS, gmods))]
G['gpairs'] = pairs

json.dump(G, open(out, 'w'), separators=(',', ':'), ensure_ascii=False)

# GraphML (standard interchange format) for Gephi / yEd / networkx
with open(os.path.splitext(out)[0] + '.graphml', 'w') as g:
    esc = lambda s: str(s).replace('&', '&amp;').replace('<', '&lt;').replace('>', '&gt;').replace('"', '&quot;')
    g.write('<?xml version="1.0" encoding="UTF-8"?>\n<graphml xmlns="http://graphml.graphdrawing.org/xmlns">\n')
    for k, t in [('name', 'string'), ('module', 'string'), ('kind', 'string'), ('layer', 'string'), ('area', 'string'), ('join', 'boolean'), ('grounded', 'boolean')]:
        g.write(f'<key id="{k}" for="node" attr.name="{k}" attr.type="{t}"/>\n')
    g.write('<key id="use" for="edge" attr.name="use" attr.type="string"/>\n<graph edgedefault="directed">\n')
    for i, n in enumerate(nodes):
        g.write(f'<node id="n{i}"><data key="name">{esc(n["n"])}</data><data key="module">{esc(n["m"])}</data><data key="kind">{n["k"]}</data><data key="layer">{n["L"]}</data><data key="area">{esc(n["a"])}</data><data key="join">{str(n["join"]).lower()}</data><data key="grounded">{str(n["gP"]).lower()}</data></node>\n')
    for u in range(N):
        for v in ty[u]: g.write(f'<edge source="n{u}" target="n{v}"><data key="use">statement</data></edge>\n')
        for v in pf[u]: g.write(f'<edge source="n{u}" target="n{v}"><data key="use">proof</data></edge>\n')
    g.write('</graph>\n</graphml>\n')

print(json.dumps(G['meta']))
for s in summ: print(s)
if os.environ.get('DEPGRAPH_QUIET'): sys.exit(0)
print('top shared:')
for x in shared[:25]: print(x['areas'], x['users'], nodes[x['i']]['n'], x['by'][:5])
print('groups:')
for j,g in enumerate(G['groups']): print(j, g['size'], g['name'], len(g['mods']))
for a,row in enumerate(pairs):
    print(a, ' '.join(('.' if c is None else ('B' if c['ab'] and c['ba'] else '>' if c['ab'] else '<' if c['ba'] else ('s' if c['nc'] else '0'))) for c in row), [nodes[c['c'][0]]['n'] if c and c['c'] else '' for c in row][:10])
print('most depended-on:')
for i in sorted(range(N), key=lambda i: -dependents[i])[:20]: print(dependents[i], nodes[i]['n'])
