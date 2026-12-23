# For each of the 31 supports: smallest common retained fraction found by local search (floating point).
import numpy as np,sys,time,json
from scipy.optimize import linprog,minimize
from concurrent.futures import ProcessPoolExecutor
SUP=[[0],[1,2,4,8,16],[1,2,4,24],[1,2,12,20,24],[1,2,28],[1,6,10,12,18],[1,6,10,18,28],[1,6,26,28],[1,14,22,26,28],[1,30],[3,5,6,9,17,26],[3,5,6,9,18,28],[3,5,6,9,24],[3,5,9,14,18,28],[3,5,9,17,30],[3,5,10,20,24],[3,5,10,22,25],[3,5,14,22,25,26],[3,5,25,30],[3,12,21,22,25],[3,13,14,21,25,28],[3,13,14,21,26,28],[3,13,21,25,30],[3,29,30],[7,11,13,19,28],[7,11,13,19,30],[7,11,19,29,30],[7,11,21,26,28],[7,27,29,30],[15,23,27,29,30],[31]]
X=np.array([[s>>i&1 for s in range(32)] for i in range(5)],float)
R=[]
for i in range(5):
    r=np.zeros(32); r[31]+=1; r[31^(1<<i)]-=1; R.append(r)
for i in range(5):
    for j in range(i+1,5):
        for A in range(32):
            if A>>i&1 or A>>j&1: continue
            r=np.zeros(32); r[A|1<<i]+=1; r[A|1<<j]+=1; r[A]-=1; r[A|1<<i|1<<j]-=1; R.append(r)
z=np.zeros(32); z[0]=1; R.append(z); R=np.array(R)
pr=[(i,j) for i in range(5) for j in range(i+1,5)]
XX=np.array([X[i]*X[j] for i,j in pr])
def val(P):
    # max lam: q - lam P = R^T m ; q PI with means of P
    p=X@P; nR=len(R)
    A=np.zeros((32+16,32+nR+1)); b=np.zeros(48)
    A[:32,:32]=np.eye(32); A[:32,32:32+nR]=-R.T; A[:32,-1]=-P
    A[32,:32]=1; b[32]=1; A[33:38,:32]=X; b[33:38]=p; A[38:48,:32]=XX; b[38:48]=[p[i]*p[j] for i,j in pr]
    c=np.zeros(32+nR+1); c[-1]=-1
    r=linprog(c,A_eq=A,b_eq=b,method='highs')
    return -r.fun if r.status==0 else 1.0
def run(k):
    T=SUP[k]; rng=np.random.default_rng(100+k); best=(9,None); t=time.time(); n=0
    def F(y):
        w=y*y; s=w.sum()
        if s<1e-12: return 1.
        P=np.zeros(32); P[T]=w/s; return val(P)
    if len(T)==1: return k,1.0,[1.0],1
    while time.time()-t<LIM or n<2:
        y=np.sqrt(rng.dirichlet(np.ones(len(T))*rng.choice([.4,1,3])))
        r=minimize(F,y,method='Nelder-Mead',options=dict(maxfev=220,xatol=1e-7,fatol=1e-10)); n+=1
        if r.fun<best[0]-1e-12: w=r.x**2/sum(r.x**2); best=(r.fun,w)
    return k,best[0],[round(float(v),5) for v in best[1]],n
if __name__=='__main__':
    LIM=float(sys.argv[1])
    P=np.zeros(32); P[1],P[6],P[24]=9/26,7/26,10/26; print('extremal',val(P),311/416)
LIM=float(sys.argv[1])
if __name__=='__main__':
    with ProcessPoolExecutor(3) as e:
        for k,v,w,n in e.map(run,range(31)): print(k,SUP[k],'%.6f ratio %.6f'%(v,1/v),w,n,flush=True)
