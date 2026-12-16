"""Independent finite diagnostics for the frozen transfer. No imports from the worker."""
from pathlib import Path
import runpy
from fractions import Fraction as R
from itertools import product
from math import factorial
audit=runpy.run_path(str(Path(__file__).resolve().parents[1]/"reduced-denominator-lemma"/"checks.py"))
mon,divs,mob,plus,mul,rem,deg,inv,prime,linear=[audit[k] for k in
    ('monics','divisors','mobius','plus','times','rem','deg','inverse','prime','linear')]
rho=R(16501,20000); l=R(23,40); sig=R(1,1000000); eta=R(1,200000)
y=(1-rho)/(2*rho); xi=l/(6-l)
# Rational lower bound for exp(50) gives a separate integer certificate for (P).
assert (12*27**3)*729**5*6**300 < 7**300
assert 62**62*4**124 < factorial(124)
assert 2*(R(1,4)+R(6,1000))<1 and (l-2*sig)/6>eta
for name,terms,shift in [('P',[(sig,12*27**3),(eta,729)],-R(1,20000)),
                         ('U',[(sig+eta,729),(R(3,5)*(1+rho),1+y),(-R(3,5)*(1-rho),27*y)],0),
                         ('L',[(2,1+xi),((2*sig-l)/3,27*xi),(eta,729)],0)]:
    lo,hi=linear(terms)
    assert hi+shift<0
    print(name,'strict natural-log slack >',int(-(hi+shift)*10**12),'/10^12')
for j,k,n in [(16501,20000,25000),(31,32,40),(17,18,25),(7,7,10),(76,76,125)]:
    s=R(j,n); t=R(k,n)
    assert R(599,1000)<s<=t<R(864,1000)
    terms=[(s-1,27)]
    for a,b in [(s,1-t),(1+s,1-s)]:
        terms.extend([(a,a),(-b,b),(b-a,a-b)])
    lo,hi=linear(terms)
    assert lo>-R(1,20000) or hi<-R(1,20000)
    print((j,k,n),'P,U,L',(hi<=-R(1,20000),s<=rho*t,s+t>=1+l),'U/L equality',(s==rho*t,s+t==1+l))
# A concrete small analogue. Test a single term for prescribed D,E,J at a time.
def rough(x):
    return all(deg(p)>1 for p in divs(x) if prime(p))
def coprime(a,b):return inv(a,b) is not None
def sign_sum_PU(n,j,k,D,E,J,eps,unbalanced):
    a=n-j; b=n-k
    assert not unbalanced or E==1
    m=j+deg(D)
    direct=progression=0; cases=set(); marked_repeated=0
    for C in mon(j):
        if not rough(C) or not mob(C):continue
        Q=mul(C,D)
        for B in mon(b):
            if rem(B,E) or (unbalanced and not rough(B)):continue
            for Z in mon(k):
                if rem(Z,J):continue
                if rem(plus(mul(B,Z),eps,-1),Q):continue
                direct+=mob(C)*mob(Z)
                marked_repeated+=int(not mob(Z))
        for Rdeg in range(k-deg(J)+1):
            for W in mon(Rdeg):
                if any(prime(p) and rem(J,p) for p in divs(W)):continue
                i=k-deg(J)-Rdeg
                for B0 in (mon(b) if unbalanced else [E]):
                    if unbalanced and not rough(B0):continue
                    coeff=mul(mul(B0,J),W)
                    if not coprime(coeff,Q):continue
                    N=i if unbalanced else i+b-deg(E)
                    cases.add((N>m)-(N<m))
                    wanted=rem(mul(eps,inv(coeff,Q)),Q)
                    for Y in mon(N):
                        if rem(Y,Q)!=wanted:continue
                        wt=mob(Y) if unbalanced else sum(mob(X) for X in divs(Y) if deg(X)==i)
                        progression+=mob(C)*mob(J)*wt
    assert direct==progression
    return direct,cases,marked_repeated
def sign_sum_L(n,j,k,J,I,eps):
    a=n-j; b=n-k; total=expanded=0; calls=0
    for A in mon(a):
        if not rough(A):continue
        for B in mon(b):
            if not rough(B):continue
            if not coprime(A,B):continue
            for C in mon(j):
                if rem(C,J):continue
                Z,t=audit['divmodf'](plus(mul(A,C),eps),B)
                if not t and not rem(Z,I):total+=mob(C)*mob(Z)
            if not coprime(J,I):continue
            p=mul(A,J); q=mul(B,I)
            length=n-deg(p)-deg(q)
            assert length>=0
            c=plus(rem(mul(2*eps if eps==1 else 1,inv(p,q)),q),q*3**length)
            z,t=audit['divmodf'](plus(mul(p,c),eps),q)
            assert not t and deg(z)==k-deg(I)
            for w in range(3**length):
                x=plus(c,mul(q,w)); y=plus(z,mul(p,w))
                assert plus(mul(q,y),mul(p,x),-1)==eps
                calls+=1
                if coprime(x,J) and coprime(y,I):
                    expanded+=mob(x)*mob(y)*mob(J)*mob(I)
    assert total==expanded
    return total,calls
cases=set(); repeats=0; count=0; nonzero=0
for eps in [1,2]:
    for U in [False,True]:
        for D,E,J in product([1,3],([1] if U else [1,4]),[1,3,4]):
            v,c,rep=sign_sum_PU(6,4,4,D,E,J,eps,U)
            cases.update(c); repeats+=rep; count+=1; nonzero+=int(v!=0)
            if E==J==4 and D==1:print('allowed E=J, sign',eps,'sum',v)
    for J,I in [(3,4),(3,3),(1,4)]:
        v,c=sign_sum_L(6,4,4,J,I,eps)
        print('L, sign, J,I base3 codes, sum, parametrized count',eps,J,I,v,c)
assert cases=={-1,0,1} and repeats and nonzero
print('P/U terms',count,'nonzero',nonzero,'comparisons N vs m',sorted(cases),'repeated inputs encountered',repeats)
print('PASS. Small q and deliberately enlarged divisor degrees test algebra only.')
