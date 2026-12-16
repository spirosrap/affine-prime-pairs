"""Python 3.9 or later, small-field algebra and exact parameter checks."""
from check_center import (mon, q, mu, factors, split, deg, add, div, mul, rough, R)
from functools import lru_cache
from math import log
@lru_cache(None)
def terms(C):
    return [(deg(Y),deg(Z),deg(W),mu(Y)*mu(Z)) for Y,L in split(C) for Z,W in split(L)]
def cap(C,t):
    return -sum(m for i,j,h,m in terms(C) if max(i,j,h)<t)
def low(C,t):
    return -sum(m for i,j,h,m in terms(C) if h>=t)
def grid():
    cases=bad=eq=fail=0;first=None
    for r in range(1,7):
        for C in mon(r):
            for t in range(1,r+1):
                v=cap(C,t)
                b=low(C,t)
                if 2*t>r:
                    cases+=1
                    assert b+v==mu(C)
                    if max(map(deg,factors(C)))>=t:
                        assert not v
                    if cap(C,t+1)!=v:
                        bad+=1
                elif 2*t==r:
                    eq+=1
                    if b+v!=mu(C):
                        fail+=1
                        if not first:first=(C,r,t,mu(C),b,v)
    print('valid, failures allowing cap equality in triple',cases,bad)
    print('boundary 2t=r tested, failures, first C,r,t,mu,low,cap',eq,fail,first)
    assert fail and bad
def joint():
    h=1
    for r,s,i,j,k in [(730,610,115,116,231),(731,610,116,116,232),(731,610,118,118,269)]:
        n=1000;a=n-r;u=n-s;m=a+i+j
        f=R((r-730)*(s-730),10**6)
        checks=[m-u,u-k,s-m,n+u-3*m+R(k,2)]
        assert min(checks)>0 and k>r-500 and min(i,j)>(r-501)//2
        x=s/n;y=r/n
        H=lambda p,b:p*log(p)-b*log(b)-(p-b)*log(p-b)
        assert x>.82505*y and x+y<1.575 and H(x,1-y)+H(1+x,1-x)-(1-x)*log(27)>0
        print('r,s,i,j,k',r,s,i,j,k,'weight',str(f),'margins',*checks)
def paired():
    for eps in [-1,1]:
        for n,a,b,t,w,z in [(6,2,2,3,3,1),(7,2,2,3,3,1),(8,2,2,4,4,2)]:
            ans=[0]*5
            for A in mon(a):
                if not rough(A,z):continue
                for C in mon(n-a):
                    if not rough(C,z):continue
                    X=add(mul(A,C),(eps%3,))
                    for B in mon(b):
                        Z,rem=div(X,B)
                        if rem or not rough(B,z) or not rough(Z,z):continue
                        ans=[j+h for j,h in zip(ans,[mu(C)*mu(Z),low(C,t)*mu(Z),mu(C)*low(Z,w),low(C,t)*low(Z,w),cap(C,t)*cap(Z,w)])]
            assert ans[0]-ans[1]-ans[2]+ans[3]==ans[4]
            print('paired',n,a,b,t,w,z,eps,'raw,low.left,low.right,cross,capped',*ans)
grid()
joint()
paired()
print('PASS finite algebra only')
