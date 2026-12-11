exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'partition.py')).read().split("for nm,w in")[0].replace('print(','(lambda *a,**k:None)('))
inv=lambda g: next(h for h in range(16) if mul(g,h)==0)
def key(f): return (f[1],f[2])
orbits={}
for f in homs:
    k=min((mul(mul(c,f[1]),inv(c)),mul(mul(c,f[2]),inv(c))) for c in range(16))
    orbits.setdefault(k,[]).append(f)
def contrib(w,f):
    img=set(f.values()); tot=F(0); n=0
    for g in range(16):
        if all(mul(g,h)==mul(h,g) for h in img):
            c=Counter()
            for co,a,b,cc in cyc: c[(f[a],f[b],f[cc])]+=co
            v=sum(F(co*w(*t),2) for t,co in cross_left(g,c).items())%1
            tot+= 1 if v==0 else -1; n+=1
    return tot/n, n
def desc(f):
    img=sorted(set(f.values())); 
    return f"|img|={len(img)}"
rows=[]
for k,fs in orbits.items():
    f=fs[0]
    d0,n=contrib(lambda *z:0,f); dw,_=contrib(om,f)
    rows.append((len(set(f.values())),k,len(fs),n,d0,dw))
rows.sort()
from collections import defaultdict
agg=defaultdict(lambda:[0,0,0])
for im,k,size,n,d0,dw in rows:
    a=agg[(im,n)]; a[0]+=1; a[1]+=d0; a[2]+=dw
print("orbits:",len(rows))
for (im,n),(cnt,s0,sw) in sorted(agg.items()): print(f"image order {im}, centralizer {n}: {cnt} orbits, untwisted states {s0}, twisted states {sw}")
print("totals", sum(r[4] for r in rows), sum(r[5] for r in rows))
