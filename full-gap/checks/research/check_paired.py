"""Exact finite tests, Python 3.9+, F_3. No numerical extrapolation."""
from check_center import (q, mon, V, idx, one, add, sc, mul, div, deg, mu,
                          rough, factors, inv, norm, phi, split, ord3, cop, R, Counter)
from functools import lru_cache
from math import log
@lru_cache(None)
def marks(C,U):
    a=b=0
    for X,H in split(C):
        for Y,Q in split(H):
            c=mu(X)*mu(Y)
            a-=c*(max(deg(X),deg(Y))<=U)
            b+=c*(min(deg(X),deg(Y))>U)
    if deg(C)>U:
        assert mu(C)==a+b
    return (a,b)
def pair(n,a,b,U,VV,z,eps):
    ans=[0]*5;raw=0;both=0
    for A in mon(a):
        if not rough(A,z):continue
        for C in mon(n-a):
            if not rough(C,z):continue
            Y=add(mul(A,C),(eps%3,))
            m,l=marks(C,U)
            for B in mon(b):
                Z,rem=div(Y,B)
                if rem:continue
                if deg(B)!=b or not (rough(B,z) and rough(Z,z)):continue
                t,j=marks(Z,VV)
                raw+=1;both+=int(bool(l*j))
                ans=[h+i for h,i in zip(ans,[mu(C)*mu(Z),m*mu(Z),mu(C)*t,m*t,l*j])]
    assert ans[0]-ans[1]-ans[2]+ans[3]==ans[4]
    print('pair',(n,a,b,U,VV,z,eps),'count,active',raw,both,'mu.mu,M.mu,mu.M,M.M,L.L',*ans)
def quotient():
    checks=bad=nozero=powhits=0
    ex=None
    for t in (1,2,3):
        for Q in mon(t):
            for x in range(1,t+1):
                for y in range(1,t+1):
                    cnt=Counter()
                    for A in mon(x):
                        for C in mon(y):
                            cnt[div(mul(A,C),Q)[1]]+=1
                    px=R(sum(cop(A,Q) for A in mon(x)),3**x)
                    for L in V(t):
                        if not cop(L,Q):continue
                        val=R(3**t*cnt[L],3**(x+y))
                        if y>=t:
                            assert val==px
                            nozero+=int(px!=phi(Q)/norm(Q))
                        else:
                            e1,e2=Counter(),Counter()
                            for N in V(t-y):
                                for A in mon(x):
                                    if not cop(A,Q):continue
                                    k=-idx(mul(N,L),inv(A,Q),Q)
                                    e1[(idx(N,(0,)*y+one,Q)+k)%3]+=1
                                    e2[k%3]+=1
                            assert ord3(e1)==(val*3**x,0)
                            if ord3(e2)!=ord3(e1):
                                bad+=1
                                if not ex:ex=Q,x,y,L,val,ord3(e2)
                        checks+=1
                        powhits+=int(not mu(Q))
    print('inverse count total, repeated, failures without monic phase, finite densities differing at y>=t',checks,powhits,bad,nozero)
    print('first missing-phase failure Q,x,y,lambda,normalized,wrong pair times 3^x',ex)
    assert bad and nozero and powhits
def prefix():
    for z in (1,2,3,4):
        for u in range(7):
            p=sum(R(mu(C)*int(rough(C,z)),3**i) for i in range(u+1) for C in mon(i))
            t=R(sum(all(deg(P)<z for P in factors(C)) for C in mon(u)),3**u)
            assert p==t
    print('28 prefix identities passed')
def losses():
    sig=R(1,10**6)
    a=.6+float(sig)
    assert float(sig)+(a*log(2)+(1+a)*log(4/3)-(1-a)*log(9))/log(729)<-.0004096
    for l,m in [(527,527),(600,479),(600,600)]:
        a=320;b=280
        diffs=[1000000-5-1000*(l+m),1000000-10-1000*(l-a)-1500*m,
               1000000-10-1000*(m-b)-1500*l]
        print('l,m per thousand',l,m,'margins per million',diffs)
        assert (max(diffs)>=0)==(l+m<1200)
if __name__=='__main__':
    losses()
    quotient()
    prefix()
    for eps in (-1,1):
        for args in [(5,1,2,1,1,1),(6,2,2,1,1,1),(7,2,2,1,1,2),(8,2,2,1,1,2)]:
            pair(*args,eps)
    print('PASS. Finite identities only.')
