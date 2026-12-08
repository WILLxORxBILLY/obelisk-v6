from fractions import Fraction as F
from itertools import combinations
from math import lcm,isqrt
from functools import reduce
from pathlib import Path
import json,sys,shutil,time
PAIRS=list(combinations(range(4),2))
WRITES=[(0,2),(1,3),(0,3),(1,2)]
HERE=Path(__file__).resolve().parent
CERT=json.loads((HERE/'refinement.json').read_text())

def contact(k):
    # B B^T = 2I + J. Solve analytically for midpoint pad coordinates.
    # With interior pad sums s and exterior vector e, the midpoint obeys
    # ((1+2 h^2)I + h^2 J)m = s/k + h B e.
    h=F(1,2*k)
    m0=1+2*h*h
    def col(idx):
        e=[F(idx==i) for i in range(6)]
        sums=[F(idx==6+j) for j in range(4)]
        rhs=[sums[j]/k+h*sum(e[i] for i,p in enumerate(PAIRS) if j in p) for j in range(4)]
        m=[(r-h*h*sum(rhs)/(1+6*h*h))/m0 for r in rhs]
        return [v-2*h*(m[i]+m[j]) for v,(i,j) in zip(e,PAIRS)]+[2*(m[j]-sums[j]/k) for j in range(4)]
    rows=list(zip(*(col(i) for i in range(10))))
    den=lcm(*(x.denominator for row in rows for x in row))
    return [[int(x*den) for x in row] for row in rows],den

def geometry(host,n):
    cyl=host=='MatchedCylinder'
    cone=host.startswith('Cone3D')
    flat=host in ['FlatMeridian','OrderedTable','OrderedTableHalfDiagonal']
    null=host=='MonotoneNull'
    table=host=='WeightedTable'
    def ring(i):return F(2*i+1,2*n)
    def face(i):return F(i+1,n)
    sites=[(i,j) for i in range(n) for j in range(n) if cyl or i<=j]
    def vol(i,j):
        if cyl:return ring(i)
        if table:return ring(i) if i==j else ring(i)+ring(j)
        if flat:return F(1) if i!=j or host=='OrderedTable' else F(1,2)
        if i!=j:return ring(i)
        return F(3*i+1,6*n) if host=='Cone3DExactArea' else ring(i)/2
    node={(a,i,j):idx for idx,(a,i,j) in enumerate((a,i,j) for a in range(4) for i,j in sites)}
    # Each local channel stores incoming amplitude. The explicit reversal permutation
    # carries newly scattered amplitude to the matching port at the destination.
    channels={}; cursor=0
    for u in node:
        a,i,j=u; v=vol(i,j)
        ports=[(u,F(1))]
        if not null:
            for di,dj in [(1,0),(-1,0),(0,1),(0,-1)]:
                t=(a,i+di,j+dj)
                if t not in node:continue
                if flat:w=1
                elif table:w=face(min(i,i+di))+ring(j) if di else face(min(j,j+dj))+ring(i)
                else:w=face(min(i,i+di)) if di else ring(i)
                ports.append((t,w/v))
            angular=F(1,2*n*n)/(ring(i)**2 if cone or cyl else 1)
            for b in ((a-1)%4,(a+1)%4):ports.append(((b,i,j),angular))
        channels[u]={t:(cursor+h,w) for h,(t,w) in enumerate(ports)}
        cursor+=len(ports)
    coins=[]
    for u,ports in channels.items():
        den=lcm(*(w.denominator for idx,w in ports.values()))
        weights=[int(w*den) for idx,w in ports.values()]
        sq=sum(w*w for w in weights)
        coins.append(([idx for idx,w in ports.values()],[channels[t][u][0] for t in ports],weights,sq))
    k=n//4
    pads=[[[channels[a,n-1 if cyl else j,j][(a,n-1 if cyl else j,j)][0]
             for j in range(g*k,(g+1)*k)] for g in range(4)] for a in range(4)]
    return coins,pads,cursor

def observations(host,n):
    exact=n<=8
    bits=192
    scale=1 if exact else 1<<bits
    coins,pads,size=geometry(host,n)
    contact_rows,dc=contact(n//4)
    ds=lcm(*(sq for _,_,_,sq in coins)) if exact else 1
    k=n//4
    results=[[] for _ in range(7)]
    def nearby(num,den):return (2*num+den)//(2*den)
    for write in WRITES:
        mass=scale; internal=[0]*size; ext=[[0]*6 for _ in range(4)]
        ext[0][PAIRS.index(write)]=mass
        for tick in range(1,2*n+1):
            modified=internal.copy() if not exact else [v*dc for v in internal]
            for a,groups in enumerate(pads):
                vals=ext[a]+[sum(internal[t] for t in g) for g in groups]
                v=[sum(c*x for c,x in zip(row,vals)) for row in contact_rows]
                if not exact:v=[nearby(x,dc) for x in v]
                ext[a]=v[:6]
                for g,delta in zip(groups,v[6:]):
                    for t in g:modified[t]+=delta
            internal=[0]*size
            for incoming,outgoing,w,sq in coins:
                vals=[modified[o] for o in incoming]
                dot=2*sum(x*y for x,y in zip(w,vals))
                if exact:
                    mul=ds//sq
                    for o,x,y in zip(outgoing,w,vals): internal[o]=(dot*x-sq*y)*mul
                else:
                    for o,x,y in zip(outgoing,w,vals): internal[o]=nearby(dot*x,sq)-y
            if exact:
                mass*=dc*ds
                ext=[[v*ds for v in line] for line in ext]
            if tick==n:ext=[[0]*6 for _ in range(4)]
            if tick<=n or tick%k:continue
            idx=(tick-n)//k-1
            indices=[(idx,0,0)]
            if idx==0:indices.extend([(4,0,5),(5,1,0),(6,1,5)])
            # Each contact/scatter errs by at most one half ULP per affected
            # coordinate in the stored basis. Weighted energy norm <= Euclidean.
            err=0 if exact else tick*(isqrt(size+24)+1)
            for idx,a,p in indices:
                amp=abs(ext[a][p])
                results[idx].append((F(max(0,amp-err),mass)**2,F(amp+err,mass)**2))
    return [[tuple((a+b)/2 for a,b in zip(xs[i],xs[i+1])) for i in (0,2)] for xs in results]

def prod(a,b):
    c=[x*y for x in a for y in b];return min(c),max(c)
def sub(a,b):return a[0]-b[1],a[1]-b[0]
def add(a,b):return a[0]+b[0],a[1]+b[1]
def div(a,b):assert b[0]*b[1]>0;return prod(a,(1/b[1],1/b[0]))
def ab(a):return max(0,a[0],-a[1]),max(abs(a[0]),abs(a[1]))
def ck(interval,box):
    l,h,s=box
    assert l*F(10)**s<=interval[0]<=interval[1]<=h*F(10)**s,(tuple(float(x) for x in interval),box)
def test(host,n):
    if n==32:print('free MiB prior to N32',shutil.disk_usage(HERE).free//2**20,flush=True)
    start=time.monotonic()
    rr=observations(host,n)
    for kind,ii in [('spatial',[0,4,5,6]),('temporal',[0,1,2,3])]:
        cert=CERT[str(n)][host][kind]; r=[rr[i] for i in ii]
        # Establish exact repeated and silent rows by permutation. In a disconnected
        # host, all endpoint-label permutations commute with the walk. Reversing
        # depth on the homogeneous controls preserves each mixture and swaps receivers.
        null=host=='MonotoneNull'
        reflect=host in ('MatchedCylinder','FlatMeridian','OrderedTable','OrderedTableHalfDiagonal')
        pat=('AA00' if kind=='spatial' else 'AAAA') if null else 'AABB' if kind=='spatial' and reflect else 'ABCD'
        assert pat==cert['pattern']
        det={}; gap=[]
        for i,j in PAIRS:
            v=sub(prod(r[i][0],r[j][1]),prod(r[i][1],r[j][0]))
            if pat[i]==pat[j] or '0' in (pat[i],pat[j]):
                assert v[0]<=0<=v[1];v=(F(0),F(0))
            else:assert v[0]*v[1]>0
            det[i,j]=v;ck(v,cert['brackets'][f'{i+1}{j+1}'])
            if '0' not in (pat[i],pat[j]):
                t=prod(add(*r[i]),add(*r[j])); assert t[0]>0
                gap.append(div(ab(v),t))
        ck(tuple(map(min,zip(*gap))),cert['min_ray_gap'])
        if pat=='ABCD':
            ck(div(prod(det[0,2],det[1,3]),prod(det[0,3],det[1,2])),cert['cross'])
        else:assert cert['cross'] is None
    print(host,n,'exact' if n<=8 else '192-bit contained',round(time.monotonic()-start,2),'s',flush=True)

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        for host in CERT[str(n)]:test(host,n)
