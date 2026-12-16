"""Exact F3 check of the projected full-kernel and zero-mode recombinations."""
from pathlib import Path
import runpy
from fractions import Fraction as R
from itertools import product
from functools import lru_cache
ctx=runpy.run_path(str(Path(__file__).resolve().parents[1]/'reduced-denominator-lemma'/'checks.py'))
mon,divs,mu,plus,mul,rem,deg,inv,prime=[ctx[k] for k in
    ('monics','divisors','mobius','plus','times','rem','deg','inverse','prime')]
def ok(x,y):return inv(x,y) is not None
@lru_cache(None)
def phi(g):return sum(ok(x,g) for x in range(3**deg(g)))
def ram(g,x):
    # Independent local formula, squarefree g.
    v=1
    for p in divs(g):
        if prime(p):v*=3**deg(p)-1 if not rem(x,p) else -1
    return v
def norm(x):return 3**deg(x)
def sumcheck(C,D,E,k,b,eps):
    Q=mul(C,D); u=b-deg(E)
    assert ok(Q,E) and mu(Q) and 0<=u<deg(Q)
    edge=(k+deg(E)<deg(Q))
    test=excluded=0
    for z in mon(k):
        p=mul(E,z); full=zero=0
        for g in divs(C):
            v=w=direct=0
            for d0 in divs(D):
                G=mul(d0,g)
                for b0 in mon(u):
                    if ok(b0,Q):
                        x=plus(p,mul(eps,inv(b0,Q)),-1)
                        v+=ram(G,x)
                w+=R(phi(Q)*mu(G)*ram(G,p),norm(Q)*phi(G))
            for b0 in mon(u):
                B=mul(E,b0)
                Y=plus(mul(B,z),eps,-1)
                if ok(B,C) and not rem(Y,D):
                    direct+=norm(D)*sum(mu(ctx['divmodf'](g,h)[0])*norm(h) for h in divs(g) if not rem(Y,h))
            assert direct==v
            assert w==int(ok(p,D))*R(phi(C)*mu(g)*ram(g,p),norm(C)*phi(g))
            full+=v; zero+=w; test+=1
            if v and not ok(C,z):excluded+=1
        target=0
        if ok(p,Q):
            y=rem(mul(eps,inv(p,Q)),Q)
            target=norm(Q)*int(y in mon(u))
        assert full==target and zero==int(ok(p,Q))
    return test,excluded,edge

pr=[p for p in mon(2) if prime(p)]
C=mul(pr[0],pr[1])
res=[sumcheck(C,D,E,4,2,eps) for D,E,eps in product((1,3),(1,4),(1,2))]
print('C base-3 polynomial code',C,'tests',sum(x[0] for x in res),
      'projected nonzero with (C,Z) != 1',sum(x[1] for x in res),
      'degree inversions among configurations',sum(x[2] for x in res))
assert any(x[1] and x[2] for x in res)
print('PASS. Tests all P=EZ at these degrees, including nonunits. Small field only.')
