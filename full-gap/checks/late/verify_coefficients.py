"""Separate exact sanity check of the two-trivial specialization of S1."""
from itertools import product
from math import comb
from collections import Counter
import runpy
globals().update({k:v for k,v in runpy.run_path('arithmetic.py').items() if not k.startswith("_")})
assert __debug__
def choose(a,b):return comb(a,b) if 0<=b<=a else 0
def pcoeff(t,x,y):
    b=x+y-t
    return choose(t,b)*choose(t-b,t-y)*2**max(0,b)
def raw(t,x,y):
    # In V^d, distribute d between two colors. On the remaining exterior powers,
    # mixed derivative at 1 counts pairs of subsets with a choice for each coordinate.
    a=b=0
    for r,s in product(range(x+1),range(y+1)):
        d=r+s
        u,v=x-r,y-s
        m=sum(comb(t,i)*choose(t-i,u-i)*choose(i,v-t+i) for i in range(t+1))
        a+=(-1)**d*m
        if d>=t:a-=(-1)**(d-t)*comb(d,t)*choose(t,u)*choose(t,v)
    k=t-1
    b=sum(comb(k,i)*choose(k-i,x-i)*choose(i,y-k+i) for i in range(k+1))
    return a,b
def compact(t,x,y):
    a=sum((comb(t,i)-1)*choose(t-i-1,x-i)*choose(i-1,y-t+i) for i in range(1,t))
    return a,pcoeff(t-1,x,y)
trials=0
for t in range(2,11):
    for x,y in product(range(t+3),repeat=2):
        if x+y<t:continue
        a,b=raw(t,x,y)
        assert (a,b)==compact(t,x,y)
        assert 0<=a<=pcoeff(t,x,y)
        assert 0<=b<=pcoeff(t-1,x,y)
        trials+=1
print("direct S1 coefficient pairs matched",trials)
trials=exact=0
for t in (2,3,4):
    for Q in monics(t):
        if not mobius(Q):continue
        unit=[w for w in range(3**t) if inverse(w,Q)!=None]
        for x,y in product(range(t+1),repeat=2):
            if x+y<t:continue
            hits=Counter(rem(times(A,C),Q) for A in monics(x) for C in monics(y))
            a,b=compact(t,x,y)
            ave=R(sum(hits[w] for w in unit),len(unit))
            p=lambda k:R(sum(inverse(A,Q)!=None for A in monics(k)),3**k)
            assert ave==3**(x+y-t)*p(x)*p(y)/R(len(unit),3**t)
            for w in unit:
                # Check |E| <= 2(a + sqrt(3)b) * 3^((x+y-t)/2) exactly.
                residue=R((hits[w]-ave)**2,4*3**(x+y-t))-a*a-3*b*b
                assert residue<=0 or residue**2 <= 12*a*a*b*b
                trials+=1
                exact+=int(hits[w]==ave)
print("squarefree F3 unit classes t=2..4, checks, equal to unit mean",trials,exact)
print("PASS. Formal and small-field diagnostics only.")
