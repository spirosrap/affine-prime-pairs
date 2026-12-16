"""Reproducible finite checks, standard library. Use python3 -B verify_inverse.py.
Small fields test algebra only. The asymptotic estimates are not inferred from these tests.
"""
from itertools import product
from functools import lru_cache
from collections import Counter,defaultdict
from math import prod
from fractions import Fraction as F
import cmath

# Polynomials low coefficient first, empty tuple for zero.
q=3
one=(1,)
def trim(a):
    k=len(a)
    while k and not a[k-1]:k-=1
    return tuple(a[:k])
def add(a,b):
    u=list(a)+(max(0,len(b)-len(a)))*[0]
    for i,x in enumerate(b):u[i]=(u[i]+x)%q
    return trim(u)
def sc(a,t):return trim([(x*t)%q for x in a])
def sub(a,b):return add(a,sc(b,-1))
def mul(a,b):
    u=[0]*(len(a)+len(b))
    for i,x in enumerate(a):
        for j,y in enumerate(b):u[i+j]=(u[i+j]+x*y)%q
    return trim(u)
def div(a,b):
    assert b
    v=[0]*max(0,len(a)-len(b)+1)
    while len(a)>=len(b):
        i=len(a)-len(b)
        v[i]=a[-1]*pow(b[-1],-1,q)%q
        a=sub(a,(0,)*i+sc(b,v[i]))
    return tuple(v),a
@lru_cache(None)
def inv(a,m):
    r,s=(),one
    u,v=m,a
    while v:
        w,t=div(u,v); u,v=v,t;r,s=s,sub(r,mul(w,s))
    return div(sc(r,pow(u[0],-1,q)),m)[1] if len(u)==1 else None
def mon(n):return [a+one for a in product(range(q),repeat=n)]
def V(n):return [trim(a) for a in product(range(q),repeat=n)]
def deg(a):return len(a)-1
def coeff(a,i):return a[i] if 0<=i<len(a) else 0
@lru_cache(None)
def factors(a):
    if a==one:return ()
    for i in range(1,deg(a)//2+1):
        for b in mon(i):
            c,r=div(a,b)
            if not r:return (b,)+factors(c)
    return (a,)
def mu(a):
    u=factors(a);return (-1)**len(u) if len(set(u))==len(u) else 0
def rough(a,z):return all(deg(p)>=z for p in factors(a))
def divis(a,r):
    return [(u,v) for u in mon(r) for v,t in [div(a,u)] if not t]
def idx(w,Y,M):
    return coeff(div(mul(w,Y),M)[1],deg(M)-1)
def ord3(vec):return (vec[0]-vec[2],vec[1]-vec[2])
def check(j,k,a,b,D,E,z,eps):
    n=j+a
    assert n==k+b and inv(D,E) is not None
    d,e=deg(D),deg(E)
    m=j+d-b+e
    phases=Counter()
    per={w:Counter() for w in V(m)}
    zero=Counter();projected=0;total=0
    for C in mon(j):
        if not mu(C) or not rough(C,z):continue
        M=mul(C,D)
        for Z in mon(k):
            t=mu(C)*mu(Z)*rough(Z,z)
            if not t:continue
            Q=mul(E,Z)
            Y=inv(Q,M)
            if Y is None:continue
            Y=sc(Y,eps)
            RR=sc(inv(M,Q),eps)
            total+=t
            hit=deg(Y)==b-e and Y[-1]==1
            projected+=t*hit
            counts=Counter()
            for w in per:
                u=idx(w,Y,M)
                assert (u+idx(w,RR,Q))%q==0
                s=(u-coeff(w,m-1))%q
                phases[s]+=t;per[w][u]+=t;counts[s]+=1
            assert ord3(counts)==(int(hit)*q**m,0)
    direct=0
    for X in mon(n):
        for A,C in divis(X,a):
            if div(A,D)[1] or not rough(C,z):continue
            for B,Z in divis(add(X,(eps%q,)),b):
                if div(B,E)[1] or not rough(Z,z):continue
                direct+=mu(C)*mu(Z)
    assert projected==direct and ord3(phases)==(q**m*direct,0)
    assert F(direct,q**n)==F(ord3(phases)[0],q**(j+k+d+e))
    print('identity PASS (j,k,a,b,d,e,z,sign)',(j,k,a,b,d,e,z,eps),
          'direct',direct,'unscaled zero',total,'other modes',len(per)-1)
    # Shell sums are exact in Z[zeta_3].
    shells=defaultdict(Counter)
    for w,S in per.items():
        for i,v in S.items():shells[deg(w)][(i-coeff(w,m-1))%q]+=v
    print('  shell coefficients of 1 and zeta_3 (degree -1 is zero)',
          {r:ord3(S) for r,S in sorted(shells.items())})

def shift_test(C1,C2,D,E,k,w):
    M1,M2=mul(C1,D),mul(C2,D)
    assert not set(factors(C1)).intersection(factors(C2))
    j=deg(C1)
    zeta=cmath.exp(2j*cmath.pi/q)
    def local(z,P,M):
        other=div(M,P)[0]
        y=inv(mul(mul(z,E),other),P)
        return zeta**idx(w,y,P) if y is not None else 0
    def kernel(z,M):
        y=inv(mul(E,z),M)
        return zeta**idx(w,y,M) if y is not None else 0
    H=V(k-j);zs=mon(k)
    values={}
    for z in zs:
        fixed=local(z,C1,M1)
        moving=local(z,D,M1)*kernel(z,M2).conjugate()
        assert abs(fixed*moving-kernel(z,M1)*kernel(z,M2).conjugate())<1e-10
        values[z]=(fixed,moving)
    f=sum(a*b for a,b in values.values())/len(zs)
    g=0j;v=0.
    for z,(a,b) in values.items():
        sh=[values[add(z,mul(C1,t))] for t in H]
        assert all(abs(u-a)<1e-10 for u,y in sh)
        avg=sum(y for u,y in sh)/len(H)
        g+=avg*b.conjugate()/len(zs);v+=abs(avg)**2/len(zs)
    assert abs(g-v)<1e-9 and abs(f)**2<=v+1e-9
    print('shift Cauchy PASS abs(F)^2, (G)',round(abs(f)**2,8),round(v,8))

def sieve_test():
    from math import comb
    for a,b in product(range(8),repeat=2):
        us=[sum((-1)**i*comb(s,i) for i in range(m+1)) for m,s in [(2,a),(4,b)]]
        assert 0<=prod(us)-int(a+b==0)<=comb(a,3)*us[1]+comb(b,5)*us[0]
    print('band inequalities PASS')
if __name__=='__main__':
    sieve_test()
    for eps in (1,-1):
        check(3,4,2,1,one,one,1,eps)
        check(3,4,2,1,(0,1),(1,1),2,eps)
        check(4,4,2,2,one,one,2,eps)
    shift_test((1,0,1),(2,1,1),(0,1),(1,1),3,(1,1,2))
    shift_test((1,0,1),(2,1,1),(0,1),(1,1),4,(1,0,1))
