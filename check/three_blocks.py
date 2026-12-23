"""Exact check of the one-line quadratic bound for coverage by blocks of sizes (k,l,1). Standard library only."""
from fractions import Fraction as F
def coef(k,l,i,j):
    # H = c + A2/2 + B2/2 - AB + pA*A + pB*B + b*(d + eA*A + eB*B)
    h=F(1,2)
    return dict(c=F(j*(j+1),2),pA=2*l-j-h,pB=2*k-j-h,d=2*k*l+F(i*(i+1)-j*(j+1),2),eA=F(j-i-2*l),eB=F(j+i+1-2*k))
def H(k,l,i,j,b,A,B):
    c=coef(k,l,i,j); return c['c']+F(A*A+B*B,2)-A*B+c['pA']*A+c['pB']*B+b*(c['d']+c['eA']*A+c['eB']*B)
def check(k,l,i,j):
    for A in range(k+1):
        for B in range(l+1):
            for b in (0,1):
                f=k*l-(1-b)*(k-A)*(l-B); r=H(k,l,i,j,b,A,B)-2*f
                s=A+B-j if b==0 else A-B-i
                assert r==F(s*(s-1),2)>=0
def V(k,l,i,j,al,be):
    # half the expectation of H under pairwise independence
    c=coef(k,l,i,j); g=1-al-be; h=F(1,2)
    return (c['c']+h*(k*al+k*(k-1)*al*al)+h*(l*be+l*(l-1)*be*be)-k*l*al*be+c['pA']*k*al+c['pB']*l*be+g*(c['d']+c['eA']*k*al+c['eB']*l*be))/2
def stat(k,l,i,j):
    v0=V(k,l,i,j,F(0),F(0)); f=lambda a,b:V(k,l,i,j,F(a),F(b))
    a1=(f(1,0)-f(-1,0))/2; a2=(f(1,0)+f(-1,0))/2-v0
    b1=(f(0,1)-f(0,-1))/2; b2=(f(0,1)+f(0,-1))/2-v0
    m=f(1,1)-f(1,0)-f(0,1)+v0
    det=4*a2*b2-m*m
    if not(a2>0 and det>0): return None
    al=(-a1*2*b2+m*b1)/det; be=(-b1*2*a2+m*a1)/det
    if al<0 or be<0 or al+be>1: return None
    return V(k,l,i,j,al,be),al,be
def best(k,l):
    r=None
    for j in range(0,k+l+1):
        for i in range(-l-1,k+1):
            t=stat(k,l,i,j)
            if t and (r is None or t[0]<r[0]): r=t+(i,j)
    return r
if __name__=='__main__':
    T={5:'416/311',6:'311/230',7:'4536/3343',8:'2446/1789',9:'18688/13609',10:'39960/29033',11:'8000/5793',12:'34784/25113',13:'2896/2089'}
    for n in range(5,15):
        o=[]
        for l in range(1,(n-1)//2+1):
            k=n-1-l; r=best(k,l)
            if r: o.append((k*l/r[0],k,l)+r[1:])
        if not o: print(n,'-'); continue
        o.sort(reverse=True); g,k,l,al,be,i,j=o[0]; check(k,l,i,j)
        print(n,(k,l,1),'i,j',i,j,g,'%.6f'%g,'marginals',al,be,1-al-be,'| as in Table 1' if n in T and F(T[n])==g else ('| DIFFERS FROM TABLE 1' if n in T else ''))
    for k in range(1,7):
        for l in range(1,7):
            for i in range(-l-1,k+1):
                for j in range(k+l+1): check(k,l,i,j)
    for m in range(1,200):
        t3=F(1,3); check(3*m,3*m,-1,2*m) if m<9 else None
        assert 9*m*m/V(3*m,3*m,-1,2*m,t3,t3)==F(27*m,19*m+1)
    print('Corollary 4: exact for m < 200')
