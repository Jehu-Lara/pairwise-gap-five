import sys,itertools,numpy as np,time
sys.argv=[sys.argv[0],'1']+sys.argv[1:]
from supports_search import val,minimize
from concurrent.futures import ProcessPoolExecutor
def pm(s,p): return sum(1<<p[i] for i in range(5) if s>>i&1)
PER=list(itertools.permutations(range(5)))
def orbs(k):
    seen=set(); out=[]
    for T in itertools.combinations(range(1,31),k):
        if T in seen: continue
        O={tuple(sorted(pm(s,p) for s in T)) for p in PER}; seen|=O
        if any(a&b==a or a&b==b for a,b in itertools.combinations(T,2)): continue
        M=np.array([[1]+[s>>i&1 for i in range(5)] for s in T],float)
        if np.linalg.matrix_rank(M)<k: continue
        out.append(T)
    return out
def pts(k,rng):
    if k==2: return [np.array([a,40-a])/40 for a in range(1,40)]
    if k==3: return [np.array([a,b,26-a-b])/26 for a in range(1,25) for b in range(1,26-a)]
    return list(rng.dirichlet(np.ones(k),N[k]))
N={4:350,5:350,6:500}
def job(T):
    rng=np.random.default_rng(sum(T)+7*len(T)); k=len(T); b=(9,None); c=0; n=0
    for w in pts(k,rng):
        P=np.zeros(32); P[list(T)]=w; v=val(P); n+=1; c+=v<.75-1e-7
        if v<b[0]: b=(v,w)
    if b[0]<.75-1e-7:
        def F(y):
            w=y*y; P=np.zeros(32); P[list(T)]=w/w.sum(); return val(P)
        r=minimize(F,np.sqrt(b[1]),method='Nelder-Mead',options=dict(maxfev=700,xatol=1e-9,fatol=1e-13)); b=(r.fun,r.x**2/sum(r.x**2))
    return T,n,c,b
if __name__=='__main__':
    ks=[int(x) for x in sys.argv[2].split(',')]; t=time.time()
    O=[T for k in ks for T in orbs(k)]; tot=0
    with ProcessPoolExecutor(2) as e:
        for T,n,c,b in e.map(job,O):
            tot+=n
            if c: print(T,n,'above 4/3:',c,'worst %.7f'%(1/b[0]),np.round(b[1],5),flush=True)
    print(ks,'orbits',len(O),'laws',tot,'s',round(time.time()-t))
