"""Independent tests of the signed progression step. No imports from the centered snapshot."""
from pathlib import Path
import runpy
from fractions import Fraction as R
from math import comb
from functools import lru_cache
a=runpy.run_path(str(Path(__file__).with_name('arithmetic.py')))
mon,divs,mu,plus,mul,rem,deg,inv,prime=[a[k] for k in ('monics','divisors','mobius','plus','times','rem','deg','inverse','prime')]
def ok(A,B):return inv(A,B)!=None
def quotient(A,B):return a['divmodf'](A,B)[0]
def smooth(A,z):return all(deg(p)<z for p in divs(A) if prime(p))
@lru_cache(None)
def beta(P,z,d):
    if not mu(P):return 0
    small=max(v for v in divs(P) if smooth(v,z))
    # A small-part selector depending on the actual polynomial, not assumed multiplicative.
    return mu(P)*int(deg(small)==d)*(-1 if small%2==0 else 1)
@lru_cache(None)
def psi(V,z,d):return sum(beta(x,z,d) for x in divs(V))
def testconv(s,z):
    ctr=0
    for d in range(3):
        for v in range(s+1):
            for V in mon(v):
                if not smooth(V,z):assert psi(V,z,d)==0
                assert abs(psi(V,z,d))<=len(divs(V))
                assert sum(psi(J,z,d)*mu(quotient(V,J)) for J in divs(V))==beta(V,z,d)
                ctr+=1
    print('selector, convolution and power tests',ctr)

@lru_cache(None)
def mobclass(N,H,tgt):
    return sum(mu(x) for x in mon(N) if rem(x,H)==tgt)
@lru_cache(None)
def unit(N,H):return sum(mu(x) for x in mon(N) if ok(x,H))
def check_progression(s,u,z,d,H,E,eps):
    # Weighted by q^t inside both methods; average over F exactly.
    t=deg(H);e=deg(E)
    assert ok(E,H) and mu(H)
    B=3**t
    Fs=list(mon(u-e)) if e<=u else [None]
    total=ap=bad=0
    for F in Fs:
        M=mul(F,E) if F!=None else 0
        for P in mon(s):
            hit=int(F!=None and rem(plus(mul(M,P),eps,-1),H)==0)
            total+=beta(P,z,d)*(B*hit-int(ok(P,H)))
        for l in range(s+1):
            for V in mon(l):
                w=psi(V,z,d)
                if not w or not ok(V,H):continue
                hit=0
                if F!=None and ok(M,H):
                    wanted=rem(mul(eps,inv(mul(M,V),H)),H)
                    hit=mobclass(s-l,H,wanted)
                ap+=w*(B*hit-unit(s-l,H))
                if F!=None and not ok(F,H):
                    bad+=w*unit(s-l,H)
    assert R(total,B*len(Fs)*3**s)==R(ap,B*len(Fs)*3**s)
    return total,bad

def quantitative():
    rho=R(16501,20000); y=(1-rho)/(2*rho)
    sig=R(1,10**6); c=R(599,1000)
    assert c*(1-rho)-sig>R(104,1000)
    assert rho*R(608,1000)==R(5016304,10**7)
    assert 27*y*(1+y)>1
    lo,hi=a['linear']([(c*(1+rho),1+y),(-c*(1-rho),27*y),(sig,27),(R(767,10**8),729)])
    assert hi<0
    for s in (20000,40000,2000000):
        t=int(rho*s)
        assert 20000*t==16501*s
        for l in (0,s//1000000):
            assert s-l>t
    for j in range(1,90):
        for t in range(int(rho*j)+1):
            for l in range(min(4,j-t)+1):
                N=j-l
                assert R(comb(N+t,N-t),27**(N-t)) <= (1+y)**(j+t)/(27*y)**(j-t)*(27*y/(1+y))**l
    for e in range(200):
        for power in (4,6):assert (e+1)**power<=comb(e+2**power-1,2**power-1)
    print('exact cutoffs, AP binomial shift, 4th/6th moments and saving greater than 7.67e-6 PASS')
if __name__=='__main__':
    quantitative();testconv(4,2)
    cases=nonzero=wrong=above=0
    for d in (0,1,2):
        for H in [1,3,4,10,12,28,34]:
            if not mu(H):continue
            for E in [1,3,4,10,12,28,34]:
                if not mu(E) or not ok(E,H):continue
                for eps in [1,2]:
                    val,loss=check_progression(4,2,2,d,H,E,eps)
                    cases+=1;nonzero+=int(val!=0);wrong+=int(loss!=0)
                    above+=int(deg(E)>2 and val!=0)
    print('AP cases',cases,'nonzero',nonzero,'center errors if F nonunit omitted',wrong,'nonzero e>u',above)
    assert wrong and above
    print('PASS. Small q and enlarged auxiliary ranges check algebra only.')
