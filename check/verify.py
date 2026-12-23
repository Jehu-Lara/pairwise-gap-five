"""Exact independent verifier for the five-element upper bound. Standard library.
No SciPy, no floating point, no reliance on the search's ranks or choice of edge."""
from pathlib import Path
from itertools import permutations,combinations,combinations_with_replacement,product
from math import gcd
from collections import Counter
from functools import lru_cache
import gzip,json,hashlib,sys
if not __debug__:raise RuntimeError('enable assertions')
D=Path(__file__).resolve().parent
bits=[1,2,4,8,16]
perms=[tuple(sum(p[i] for i in range(5) if a>>i&1) for a in range(32)) for p in permutations(bits)]
def antichains():
    # No symmetry or independence pruning. Include empty and all 10-element families.
    def rec(a,choices):
        yield a
        for i,v in enumerate(choices):
            yield from rec(a+(v,),[j for j in choices[i+1:] if v&j!=v])
    yield from rec((),list(range(32)))
def independent(a):
    if len(a)>6:return False
    rows=[[1]+[int(bool(s&k))for k in bits]for s in a]
    for j in range(6):
        t=next((i for i,r in enumerate(rows) if r[j]),None)
        if t is None:continue
        r=rows.pop(t)
        rows=[[r[j]*x-b[j]*y for x,y in zip(b,r)]for b in rows]
    return not rows
def canonical(a):
    return min(tuple(sorted(perm[i]for i in a))for perm in perms)
def covers(bases):
    allsets=list(antichains())
    assert len(allsets)==7581
    good={t for t in allsets if t and independent(t)}
    orbits=set(map(canonical,good))
    expanded=set()
    for t in bases:
        assert t in good
        for perm in perms:
            u=sorted(perm[i]for i in t)
            for j in range(1,len(u)+1):expanded.update(combinations(u,j))
    assert expanded==good and len(orbits)==137
    maximal={canonical(t)for t in good if not any(tuple(sorted((*t,b)))in good for b in range(32) if b not in t)}
    assert maximal==set(bases)and len(maximal)==len(bases)==31
    return dict(all_including_empty=len(allsets),independent=len(good),orbits=dict(sorted(Counter(map(len,orbits)).items())),maximal=len(maximal))
def init(S):
    n=len(S)
    units=[tuple(int(i==j)for i in range(n))for j in range(n)]
    if S!=(1,6,10,12,18):return [tuple(units)]
    left,b,c,h,i=units
    mid=(0,0,0,1,1)
    return [(o,p,q,b,c)for v,o in [(h,(9,0,0,10,7)),(i,(9,0,0,7,10))]
            for p,q in [(left,mid),(mid,v),(v,left)]]
def midpoint(a,b):
    x=[s*sum(b)+t*sum(a)for s,t in zip(a,b)]
    return tuple(i//gcd(*x)for i in x)
def key(x,y):return tuple(sorted([x,y]))
def leaves(simplex,t,path=()):
    if not t:
        assert t==[]
        yield simplex,path
        return
    i,j,l,r=t
    assert type(i)==type(j)==int and 0<=i<j<len(simplex)
    m=midpoint(simplex[i],simplex[j])
    for k,child in [(i,l),(j,r)]:
        yield from leaves(simplex[:k]+(m,)+simplex[k+1:],child,path+(k,))

def check(S,u,v,k,coeff):
    assert len(u)==len(v)==len(S)
    assert all(type(q)==int and q>=0 for q in (*u,*v,k))
    d,e=sum(u),sum(v)
    assert min(d,e,k)>0
    den=832*d*e*k
    vec=[0]*117
    for j,m in coeff:
        assert type(j)==type(m)==int and 0<=j<117 and m>0 and not vec[j]
        vec[j]=m
    w=vec[:32]
    assert sum(w)==den
    a=[sum(m for mask,m in zip(S,u)if mask&i)for i in bits]
    b=[sum(m for mask,m in zip(S,v)if mask&i)for i in bits]
    for j in range(5):
        assert sum(m for s,m in enumerate(w) if s&bits[j])==416*k*(e*a[j]+d*b[j])
        for i in range(j):
            assert sum(m for s,m in enumerate(w) if s&bits[j]and s&bits[i])==416*k*(a[i]*b[j]+a[j]*b[i])
    # g = f - f(empty). Check the actual residual on all 32 coordinates,
    # inserting (1-311/416) units of the nonnegative constant at the empty set.
    v0=w.copy()
    v0[0]-=210*d*e*k
    for s,l,r in zip(S,u,v):v0[s]-=311*k*(e*l+d*r)
    for i,c in zip(bits,vec[32:37]):
        v0[31]-=c;v0[31^i]+=c
    j=37
    for i,h in combinations(bits,2):
        for m in range(32):
            if m&i or m&h:continue
            r=vec[j];j+=1
            v0[m]+=r;v0[m|i|h]+=r;v0[m|i]-=r;v0[m|h]-=r
    assert j==117 and not any(v0)
    return den

def lower():
    # bits 1,2,4,8,16. p=(9,7,7,10,10)/26.
    p=[9,7,7,10,10]
    def val(s):return sum(bool(s&(1|i|j))for i,j in product((2,4),(8,16)))
    def q(s):
        b=s&1;a=(s&6).bit_count();c=(s&24).bit_count()
        return 1+7*b+3*(a+c)-2*b*a-3*b*c+a*(a-1)//2+c*(c-1)//2-a*c
    law={1:9,6:7,24:10}
    assert sum(law.values())==26 and sum(v*val(s) for s,v in law.items())==104
    assert [sum(v for s,v in law.items()if s&b)for b in bits]==p
    for i in range(32):
        assert 0<=val(i)<=4 and 2*val(i)<=q(i)
        for j in range(32):
            assert val(i)+val(j)>=val(i|j)+val(i&j) and val(i)<=val(i|j)
    assert 104*(26**2+7*9*26+3*34*26-2*9*14-3*9*20+7**2+10**2-14*20)==2*311*26**2

def verify():
    lower()
    files=sorted((D/'data').glob('*.json.gz'))
    assert len(files)==31
    cases=[];bases=[];total=Counter()
    for p in files:
        raw=p.read_bytes()
        obj=json.loads(gzip.decompress(raw))
        S=tuple(obj['support']);bases.append(S)
        roots=init(S)
        required=set()
        n=depth=incidences=0
        for R,T in zip(roots,obj['trees'],strict=True):
            for V,path in leaves(R,T):
                n+=1;depth=max(depth,len(path))
                for x,y in combinations_with_replacement(V,2):
                    required.add(key(x,y));incidences+=1
        seen=set()
        den=0
        for x,y,k,v in obj['certs']:
            code=key(tuple(x),tuple(y))
            assert code not in seen
            seen.add(code)
            den=max(den,check(S,x,y,k,v))
        assert required.issubset(seen)
        stat=dict(roots=len(roots),leaves=n,records=len(seen),needed=len(required),uses=incidences,
                  diagonal=sum(a==b for a,b in required))
        total.update(stat)
        cases.append(dict(support=S,depth=depth,maxDen=den,**stat,sha256=hashlib.sha256(raw).hexdigest()))
    return dict(coverage=covers(bases),totals=dict(total),depth=max(s['depth'] for s in cases),cases=cases)
if __name__=='__main__':
    result=verify()
    print({k:v for k,v in result.items()if k!='cases'})
    if '--save'in sys.argv:(D/'verified.json').write_text(json.dumps(result,indent=2),'utf8')
