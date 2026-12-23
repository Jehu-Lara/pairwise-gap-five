import itertools,numpy as np
def cnt(n):
    c=np.array(list(itertools.combinations(range(2**n),n+1)))
    V=np.array([[1]+[s>>i&1 for i in range(n)] for s in range(2**n)],float)
    ok=np.zeros(len(c),bool)
    for a in range(0,len(c),50000): ok[a:a+50000]=np.abs(np.linalg.det(V[c[a:a+50000]]))>.5
    G=c[ok]; tot=len(G); fix=0
    B=2**n
    for p in itertools.permutations(range(n)):
        m=np.array([sum(1<<p[i] for i in range(n) if s>>i&1) for s in range(B)])
        fix+=int((np.sort(m[G],1)==G).all(1).sum())
    f=1
    for i in range(2,n+1): f*=i
    return tot,fix/f
for n in (3,4,5): print(n,cnt(n))
