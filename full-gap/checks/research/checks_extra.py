"""Small-field algebra tests. Standard library only. Run python3 -B checks_extra.py."""
from verify_inverse import (one,q,mon,V,inv,div,mul,sub,add,sc,idx,coeff,deg,
    rough,mu,factors,divis,ord3)
from collections import Counter,defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod
def cop(x,y):return y==one or inv(x,y) is not None
def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return sc(a,pow(a[-1],-1,q)) if a else a
def ram(a,x):return prod(q**deg(p)-1 if not div(x,p)[1] else -1 for p in factors(a))
def exact(t):return ord3(t)
def mark(a,z):
    return (-1)**sum(deg(p)<z for p in factors(a))
def compare(r,s,u,z,eps):
    n=s+u;m=r-u
    lhs=defaultdict(Counter);rhs=defaultdict(Counter)
    high=0
    for Q,P in product(mon(r),mon(s)):
        if not mu(Q)*mu(P) or not cop(Q,P):continue
        a=mu(Q)*mu(P)*mark(Q,z)*mark(P,z)
        for W in V(m):
            if not W:continue
            J,L=gcd(W,Q),gcd(W,P)
            w=div(W,mul(J,L))[0]
            high+=not cop(w,mul(J,L))
            v=(eps*idx(W,inv(P,Q),Q)-coeff(W,m-1))%q
            lhs[deg(J),deg(L)][v]+=a
    for l in range(m):
        for v in range(m-l):
            g,t=r-l,s-v
            for G,H in product(mon(g),mon(t)):
                if not mu(G)*mu(H) or not cop(G,H):continue
                inner=0
                for J,L in product(mon(l),mon(v)):
                    A,B=mul(G,J),mul(H,L)
                    if cop(A,B):inner+=mu(A)*mu(B)*mark(A,z)*mark(B,z)
                for w in V(g+t-n):
                    if not cop(w,mul(G,H)):continue
                    val=(eps*idx(w,inv(H,G),G)-coeff(w,g+t-n-1))%q
                    rhs[l,v][val]+=inner
            assert exact(lhs[l,v])==exact(rhs[l,v])
    print('two gcd split',r,s,u,eps,'raw primitive',exact(lhs[0,0]),'repeated mode factors allowed',high)
    return high
def joint(z,N):
    series={(0,0):1}
    for d in range(z,N+1):
        for P in mon(d):
            if factors(P)!=(P,):continue
            out=defaultdict(int,series)
            for (i,j),a in series.items():
                if i+d<=N:out[i+d,j]-=a
                if j+d<=N:out[i,j+d]-=a
            series=out
    count=0
    for j,k in product(range(N+1),repeat=2):
        c=sum(mu(C)*mu(Z) for C in mon(j) for Z in mon(k) if rough(C,z) and rough(Z,z) and cop(C,Z))
        assert c==series.get((j,k),0)
        count+=1
    print('joint zero mode Euler coefficients z,tests',z,count)
def overlap(eps):
    J=(1,1);n=6;j=k=4
    hit=0
    for X in mon(n):
        a=sum(mu(C) for C,_ in divis(X,j) if rough(C,2))
        b=sum(mu(Z) for Z,B in divis(add(X,(eps%q,)),k) if not div(B,J)[1] and not div(Z,J)[1])
        hit+=a*b
    assert hit==4*eps
    print('E=J=T+1',eps,'sign sum',hit)
def common():
    # The separate rough denominator projections need not vanish when (C,Z)>1.
    C=Z=(1,0,1);B=(0,1)
    Y=sub(mul(B,Z),one)
    assert mu(C)==-1 and not cop(C,Z) and cop(B,C)
    v=[ram(G,Y) for G in (one,C)]
    assert v==[1,-1]
    print('common C=Z example (Y=BZ-1), separate Ramanujan terms',v)
if __name__=='__main__':
    common()
    for eps in (-1,1):overlap(eps)
    for z in (1,2,3):joint(z,4)
    assert sum([compare(r,s,u,2,eps) for eps in (-1,1) for r,s,u in [(2,3,1),(3,3,1),(3,4,2),(4,4,1)]])>0
    print('PASS. Algebra tests only.')
