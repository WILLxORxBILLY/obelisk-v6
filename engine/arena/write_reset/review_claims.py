from review_cross import *
import re
sys.path.insert(0,str(HERE))
import refinement, blind
for n in (4,8):
    for make in refinement.HOSTS:
        host=make(n)
        ours=observations(host.name,n)
        observed=refinement.Mesh(host).sample(128)
        original=blind.observations(host) if n==4 else {}
        for slot,ob in enumerate(blind.TEMPORAL+blind.SPATIAL[1:]):
            for col,((l,h),(x,y)) in enumerate(zip(ours[slot],observed[ob])):
                assert l==h and x<=l<=y
                if original: assert l==original[ob][col]
    print(f'all 112 power entries on {n} matched')
def endpoint(z):return tuple(x*F(10)**z[2] for x in z[:2])
def get(n,host,kind,key='cross'):return endpoint(CERT[str(n)][host][kind][key])
def dd(a,b):return ab(sub(a,b))
def within(val,l,h):assert F(l)<=val[0]<=val[1]<=F(h),(val,l,h)
doc=(HERE/'refinement.md').read_text().replace('−','-')
cones=('Cone3D','Cone3DExactArea')
for ln in doc.splitlines():
    if not re.match(r'^\| [0-9]+ \|',ln):continue
    n=int(ln.split('|')[1])
    boxes=re.findall(r'\[(-?[0-9.]+), (-?[0-9.]+)\]',ln)
    assert len(boxes)==4
    for (lo,hi),(kind,host) in zip(boxes,[(k,h) for k in ('temporal','spatial') for h in cones]):within(get(n,host,kind),lo,hi)
for kind,gap_bounds in [('temporal',[('.0911','.0912'),('.0172','.0173'),('.1998','.1999')]),('spatial',[('.4572','.4573'),('9.4323','9.4325'),('.00113','.00115')])]:
    gaps={n:dd(*(get(n,h,kind) for h in cones)) for n in (8,16,32)}
    for n,box in zip((8,16,32),gap_bounds):within(gaps[n],*box)
    for cone in cones:
        drift=lambda x,n:dd(get(n,x,kind),get(n//2,x,kind))
        assert drift(cone,32)[0]>drift(cone,16)[1]
        for host in CERT['32']:
            if host in cones or CERT['32'][host][kind]['cross'] is None:continue
            dist=dd(get(32,cone,kind),get(32,host,kind))
            margin=prod((2,2),add(add(drift(host,32),drift(cone,32)),gaps[32]))
            assert dist[1]<margin[0],(kind,cone,host)
            assert dist[0]>0
            print(kind,cone,host, 'distance %.8g margin %.8g'%(dist[0],margin[0]))
for n in (4,8,16,32):
    for h in cones:
        for kind in ('temporal','spatial'):assert CERT[str(n)][h][kind]['pattern']=='ABCD'
        assert get(n,h,'temporal')[0]>0 if n>4 or h==cones[1] else get(n,h,'temporal')[1]<0
    for h in ['FlatMeridian','MatchedCylinder']:assert CERT[str(n)][h]['spatial']['pattern']=='AABB'
for b in ['14','23','24']:
    assert endpoint(CERT['4'][cones[0]]['temporal']['brackets'][b])[1]<0<endpoint(CERT['8'][cones[0]]['temporal']['brackets'][b])[0]
within(endpoint(CERT['8'][cones[0]]['temporal']['brackets']['34']),'0','0.000000000535')
within(get(8,cones[0],'temporal','min_ray_gap'),'0','.000030')
within(endpoint(CERT['16'][cones[0]]['spatial']['brackets']['14']),'1.029e-13','1.030e-13')
for b in ('13','14'): assert endpoint(CERT['32'][cones[0]]['spatial']['brackets'][b])[1]<0<endpoint(CERT['16'][cones[0]]['spatial']['brackets'][b])[0]
within(get(32,'WeightedTable','spatial'),'.11369','.11370')
for h in cones:within(get(32,h,'spatial','min_ray_gap'),'.0168','.0170')
assert all(data['bits']==128 for hosts in CERT.values() for data in hosts.values())
print('All prose numerical claims pass.')
