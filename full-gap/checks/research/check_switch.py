"""Exact finite checks of the complementary switch and positive majorants."""
from check_center import (q, mon, V, mul, deg, sub, div, one, inv, cop, norm, phi, split,
                          mu, factors, rough, R, prod, gcd, tau)
from itertools import combinations,combinations_with_replacement
from math import floor
def switch(r,s,u,z,eps):
    n=s+u;a=n-r;cnt=overlap=0
    sm=[p for d in range(1,z) for p in mon(d) if len(factors(p))==1]
    Js=[one]
    for p in sm:Js+=[mul(p,J) for J in Js]
    for P in mon(s):
        for B in mon(u):
            X=sub(mul(B,P),(eps%q,))
            direct=sum(rough(Q,z) for Q,A in split(X) if deg(Q)==r)
            raw=0
            for A in mon(a):
                for J in Js:
                    if not div(X,mul(A,J))[1]:
                        raw+=mu(J)
                        overlap+=int(not cop(A,J))
            assert raw==direct
            cnt+=1
        main=sum(R(mu(J),q**a*norm(J)) for J in Js for A in mon(a) if cop(mul(A,J),P))
        law=R(sum(cop(A,P) for A in mon(a)),q**a)*prod(1-R(1,norm(p)) for p in sm if cop(p,P))
        assert main==law
        M=prod(1-R(1,norm(p)) for p in sm)
        H=prod(1-R(1,norm(p)) for p in set(factors(P)) if deg(p)>=z)
        assert R(phi(P),norm(P))*prod(1-R(1,norm(p)) for p in sm if cop(p,P))==M*H
    print('switch',r,s,u,z,eps,'pairs',cnt,'overlapping A,J hits',overlap)
    return overlap
def pointwise():
    ct=0
    # Combinatorial inputs include patterns with unavailable numbers of small primes.
    for n in range(8,65,4):
        for k in range(1,7):
            for ds in combinations_with_replacement(range(1,n//8+1),k):
                if sum(ds)>n:continue
                l=0
                while l<k and sum(ds[:l+1])<=n/4:l+=1
                if l==k:continue
                assert sum(ds[:l])>n/8
                y=ds[l];Y=R(n,8)
                while y<=Y/2:Y/=2
                assert Y/2<y<=Y
                num=sum(sum(ss)>=R(n,16) for i in range(l+1) for ss in combinations(ds[:l],i))
                assert 2*num>=2**l and 2*n/Y>=k-l
                ct+=1
    print('prefix overflow patterns',ct)
if __name__=='__main__':
    assert sum(switch(3,4,1,2,e) for e in (-1,1))>0
    pointwise()
    for power in (3,5):
        from math import comb
        for e in range(1000):assert (e+1)**power<=comb(e+2**power-1,2**power-1)
    print('local divisor inequalities through exponent 999 PASS')
