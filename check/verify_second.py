"""Second verifier, written from the text of the paper without using the first one.
It reads only data/NN.json.gz. Every decision uses exact arithmetic.
Usage: python verify_second.py FOLDER_WITH_DATA"""
import gzip,json,sys,itertools as it,random
from fractions import Fraction as F
from math import gcd
from pathlib import Path
D=Path(sys.argv[1]); N=range(5); ALL=31
assert __debug__
# ---------- rows of the cone
rows=[]
for i in N: rows.append({ALL:1,ALL^(1<<i):-1})
for i,j in it.combinations(N,2):
    for A in range(32):
        if A>>i&1 or A>>j&1: continue
        r={}
        for m,c in((A|1<<i,1),(A|1<<j,1),(A,-1),(A|1<<i|1<<j,-1)): r[m]=r.get(m,0)+c
        rows.append(r)
assert len(rows)==85
# ---------- reduction: all affinely independent antichains, by another method (Bron-Kerbosch and rank over fractions)
def rank(vs):
    M=[[F(1)]+[F(m>>i&1) for i in N] for m in vs]; r=0
    for c in range(6):
        p=next((k for k in range(r,len(M)) if M[k][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for k in range(r+1,len(M)):
            q=M[k][c]/M[r][c]
            if q: M[k]=[a-q*b for a,b in zip(M[k],M[r])]
        r+=1
    return r
inc=lambda a,b:(a&b)!=a and (a&b)!=b
fam=[];anti=1
def rec(cur,cand):
    global anti
    for k,m in enumerate(cand):
        c=cur+(m,); anti+=1
        if len(c)<=6 and rank(c)==len(c): fam.append(c)
        rec(c,[x for x in cand[k+1:] if inc(m,x)])
rec((),list(range(32)))
perm=[]
for p in it.permutations(N):
    perm.append([sum(1<<p[i] for i in N if m>>i&1) for m in range(32)])
canon=lambda s:min(tuple(sorted(t[m] for m in s)) for t in perm)
orb={canon(s) for s in fam}
files=sorted(D.glob('*.json.gz')); data=[json.loads(gzip.open(f,'rt',encoding='utf-8').read()) for f in files]
sup=[tuple(d['support'] if 'support' in d else d['T']) for d in data]
cov=set()
for s in sup:
    assert canon(s) in orb
    for k in range(1,len(s)+1):
        for q in it.combinations(s,k): cov.add(canon(q))
assert cov==orb,(len(cov),len(orb))
mx=[o for o in orb if not any(set(t[m] for m in o)<set(p) for t in perm for p in orb if len(p)>len(o))]
print('anticadenas',anti,'afin indep',len(fam),'orbitas',len(orb),'maximales',len(mx),'por tamano',[sum(len(o)==k for o in orb) for k in range(1,7)])
assert {canon(s) for s in sup}==set(mx)
# ---------- records
def red(v):
    g=0
    for x in v: g=gcd(g,x)
    return tuple(x//g for x in v)
def mid(a,b):
    da,db=sum(a),sum(b); return red(tuple(db*x+da*y for x,y in zip(a,b)))
tot=dict(reg=0,rec=0,diag=0,uso=0,prof=0,maxD=0)
def volumen(vs,n):   # determinant of the vertices as laws on T (barycentric coordinates)
    M=[[F(x,sum(v)) for x in v] for v in vs]; det=F(1)
    for c in range(n):
        p=next((k for k in range(c,n) if M[k][c]),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; det=-det
        det*=M[c][c]
        for k in range(c+1,n):
            q=M[k][c]/M[c][c]
            if q: M[k]=[a-q*b for a,b in zip(M[k],M[c])]
    return abs(det)
W={}
for T,d in zip(sup,data):
    n=len(T); recs={}
    for u,v,k,terms in d['certs']:
        u,v=tuple(u),tuple(v); assert len(u)==len(v)==n and min(u)>=0 and min(v)>=0 and k>0
        dd,e=sum(u),sum(v); assert dd>0 and e>0
        w=[0]*32; m=[0]*85; seen=set()
        for i,x in terms:
            assert isinstance(x,int) and x>=0 and i not in seen; seen.add(i)
            if i<32: w[i]=x
            else: m[i-32]=x
        DD=832*dd*e*k; assert sum(w)==DD; tot['maxD']=max(tot['maxD'],DD)
        a=[sum(x for x,t in zip(u,T) if t>>i&1) for i in N]; b=[sum(x for x,t in zip(v,T) if t>>i&1) for i in N]
        for i in N: assert sum(w[s] for s in range(32) if s>>i&1)==416*k*(e*a[i]+dd*b[i])
        for i,j in it.combinations(N,2): assert sum(w[s] for s in range(32) if s>>i&1 and s>>j&1)==416*k*(a[i]*b[j]+a[j]*b[i])
        L=list(w)
        for x,y,t in zip(u,v,T): L[t]-=311*k*(e*x+dd*y)
        L[0]-=210*dd*e*k
        for q,r in zip(m,rows):
            if q:
                for s,c in r.items(): L[s]-=q*c
        assert not any(L)
        key=frozenset((red(u),red(v))); assert key not in recs
        recs[key]=(w,DD); tot['rec']+=1; tot['diag']+=u==v
    # roots
    E=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    if T!=(1,6,10,12,18): roots=[E]
    else:
        ix={m:k for k,m in enumerate(T)}; roots=[]
        for i,j in((12,18),(18,12)):
            c1,ci,cj=E[ix[1]],E[ix[i]],E[ix[j]]; me=mid(ci,cj)
            o=tuple(9*x+10*y+7*z for x,y,z in zip(c1,ci,cj))
            tri=[c1,me,ci]
            for q in range(3): roots.append([o,tri[q],tri[(q+1)%3],E[ix[6]],E[ix[10]]])
    trees=d['trees']; assert len(trees)==len(roots)
    # the order of the vertices of the exceptional roots may vary: every permutation is tried
    leaves=[];usado=set()
    def walk(vs,t,dep,vol):
        if not t:
            for i in range(n):
                for j in range(i,n):
                    k=frozenset((vs[i],vs[j])); 
                    if k not in recs: raise KeyError
                    us.add(k); cu[0]+=1
            lv.append(vs); cu[1]=max(cu[1],dep); 
            cu[2]+=vol
            return
        i,j,l,r=t; assert 0<=i<j<n
        mm=mid(vs[i],vs[j]); A=list(vs);A[i]=mm;B=list(vs);B[j]=mm
        # relative volume of each child in normalized coordinates: 1/2 and 1/2
        walk(A,l,dep+1,vol/2); walk(B,r,dep+1,vol/2)
    vtot=F(0)
    libres=list(range(len(roots)))
    for t in trees:
        ok=False
        for ri in libres:
            for pm in ([tuple(range(n))] if len(roots)==1 else it.permutations(range(n))):
                vs=[roots[ri][p] for p in pm]; us=set();lv=[];cu=[0,0,F(0)]
                try: walk([red(x) for x in vs],t,0,volumen(vs,n))
                except KeyError: continue
                ok=True;break
            if ok: break
        assert ok,(T,'tree without root'); libres.remove(ri)
        # actual volume of the leaves against that of the root
        s=sum(volumen(x,n) for x in lv); assert s==cu[2]; vtot+=s
        usado|=us; tot['reg']+=len(lv); tot['uso']+=cu[0]; tot['prof']=max(tot['prof'],cu[1]); leaves+=lv
    assert vtot==1,(T,vtot); assert usado==set(recs),(T,len(usado),len(recs))
    W[T]=(leaves,recs)
print(tot)
# ---------- end-to-end test: random law -> output -> random functions
rnd=random.Random(20261221)
def funcion():
    k=rnd.random()
    if k<.5:   # weighted coverage
        ws=[(rnd.randrange(1,32),rnd.randrange(1,9)) for _ in range(rnd.randrange(1,7))]
        return [sum(c for a,c in ws if a&s) for s in range(32)]
    if k<.75:  # increasing concave function of a sum
        q=[rnd.randrange(0,6) for _ in N]; cap=rnd.randrange(1,15)
        return [min(cap,sum(q[i] for i in N if s>>i&1)) for s in range(32)]
    r=rnd.randrange(1,5); par=[rnd.randrange(3) for _ in N]
    return [min(r,len({par[i] for i in N if s>>i&1})) for s in range(32)]
fs=[funcion() for _ in range(60)]
mn=(F(10),None);cnt=0
for T,(leaves,recs) in W.items():
    n=len(T)
    for _ in range(12):
        vs=rnd.choice(leaves); t=[rnd.randrange(0,9) for _ in vs]
        if not sum(t): t[0]=1
        t=[F(x,sum(t)) for x in t]; P={}
        for a,v in zip(t,vs):
            for x,m in zip(v,T): P[m]=P.get(m,F(0))+a*F(x,sum(v))
        Q=[F(0)]*32
        for a,va in zip(t,vs):
            for b,vb in zip(t,vs):
                if a*b:
                    w,DD=recs[frozenset((va,vb))]
                    for s,x in enumerate(w):
                        if x: Q[s]+=a*b*F(x,DD)
        p=[sum(P[m] for m in P if m>>i&1) for i in N]
        assert sum(Q)==1 and min(Q)>=0
        for i in N: assert sum(Q[s] for s in range(32) if s>>i&1)==p[i]
        for i,j in it.combinations(N,2): assert sum(Q[s] for s in range(32) if s>>i&1 and s>>j&1)==p[i]*p[j]
        for f in fs:
            a=sum(Q[s]*f[s] for s in range(32)); b=sum(P[m]*f[m] for m in P); cnt+=1
            assert 416*a>=311*b
            if b: mn=min(mn,(a/b,T),key=lambda z:z[0])
print('end to end',cnt,'comparisons; smallest ratio output/input',float(mn[0]),'bound',311/416)
print('PASS')
