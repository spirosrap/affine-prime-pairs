"""Small exact F3 diagnostics. Uses frozen local finite-field arithmetic only."""
import runpy
from pathlib import Path
from fractions import Fraction as F
from math import comb
from collections import Counter
from functools import lru_cache
a=runpy.run_path(str(Path(__file__).resolve().parents[1]/'reduced-denominator-lemma'/'checks.py'))
mon,divs,mu,plus,mul,rem,deg,inv=[a[k] for k in ('monics','divisors','mobius','plus','times','rem','deg','inverse')]
def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return mul(x,x//3**deg(x))
@lru_cache(None)
def phi(g):return sum(inv(x,g)!=None for x in range(3**deg(g)))
def ram(g,x):
    return sum(mu(a['divmodf'](g,d)[0])*3**deg(d) for d in divs(g) if not rem(x,d))
def test(r,s,u,g):
    n=u+s
    GS=[G for G in mon(g) if mu(G)]
    Ds=[D for c in range(g+1) for D in mon(c)]
    by=Counter();over=Counter();mom=0
    for P in mon(s):
        terms={G:F(0) for G in GS}
        X={B:plus(mul(B,P),1,-1) for B in mon(u)}
        mom+=sum(len(divs(Y))**4 for Y in X.values())
        for G in GS:
            for J in mon(r-g):
                Q=mul(G,J)
                if not mu(Q):continue
                main=F(sum(ram(G,Y) for B,Y in X.items() if inv(B,Q)!=None),3**u)
                sub=F(phi(Q)*mu(G)*ram(G,P),3**r*phi(G))
                terms[G]+=F(mu(Q),3**r)*(main-sub)
        for G,x in terms.items():
            for H,y in terms.items():
                by[deg(gcd(G,H))]+=abs(x*y)
        for D in Ds:
            c=deg(D)
            row=sum(abs(x) for G,x in terms.items() if not rem(G,D))
            over[c]+=row**2
            w=[3**deg(gcd(Y,D)) for Y in X.values()]
            assert sum(w)<=len(divs(D))*3**max(u,c)
            assert row<=F(1+F(sum(len(divs(Y))*t for Y,t in zip(X.values(),w)),3**u),3**c)
    assert mom==sum(len(divs(X))**4*sum(deg(d)==u for d in divs(plus(X,1))) for X in mon(n))
    for c in range(g+1):
        assert by[c]<=over[c]<=3**s*(F(2,3**c)+F(2*(c+1)*mom,3**(min(c,u)+n)))
    assert F(mom,3**n)<=comb(n+31,31)
    print('r,s,u,g',r,s,u,g,'absolute costs by c',*[F(by[c],3**s) for c in range(g+1)])
for params in [(3,3,1,3),(3,4,2,2),(3,4,2,3)]:test(*params)
print('PASS. Small-field absolute costs and divisor identities only.')
