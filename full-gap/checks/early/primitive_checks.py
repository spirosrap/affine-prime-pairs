"""Small exact tests for the simultaneous gcd reduction. F_3 only."""
from pathlib import Path
import runpy
from fractions import Fraction as R
from functools import lru_cache
C=runpy.run_path(str(Path(__file__).resolve().parent/'reduced-denominator-lemma'/'checks.py'))
mon,divs,mu,plus,mul,rem,deg,inv,phase=[C[k] for k in
    ('monics','divisors','mobius','plus','times','rem','deg','inverse','phase')]
def quotient(a,b):
    x,y=C['divmodf'](a,b)
    assert not y
    return x
def gcd(a,b):
    while b:
        a,b=b,rem(a,b)
    return mul(a,a//(3**deg(a))) if a else 0
def coord(v):return v[0]-v[2],v[1]-v[2]
def single(w,G,H,p,eps):
    return (eps*phase(mul(w,inv(H,G)),G)-w//(3**(p-1)))%3
@lru_cache(None)
def reduced(G,H,n,eps):
    p=deg(G)+deg(H)-n
    val=[0]*3; mob=0
    for w in range(1,3**p):
        if gcd(w,mul(G,H))==1:val[single(w,G,H,p,eps)]+=1
    for A in divs(G):
        for B in divs(H):
            l=p-deg(A)-deg(B)
            if l<=0:continue
            S=quotient(G,A); T=quotient(H,B)
            Y=rem(mul(eps,inv(T,S)),S)
            mob+=mu(A)*mu(B)*(3**l*int(Y in mon(n-deg(T)))-1)
    assert coord(val)==(mob,0)
    return mob
def test(r,s,n,eps):
    m=r+s-n
    direct=[0]*3; recon=0; shared=0; tested=0
    for Q in mon(r):
        if not mu(Q):continue
        for P in mon(s):
            if not mu(P) or gcd(P,Q)!=1:continue
            weight=mu(P)*mu(Q)
            for W in range(1,3**m):
                J=gcd(W,Q); L=gcd(W,P)
                G=quotient(Q,J); H=quotient(P,L); w=quotient(W,mul(J,L))
                a=single(W,Q,P,m,eps)
                assert single(w,G,H,m-deg(J)-deg(L),eps)==a
                assert gcd(w,mul(G,H))==1
                if gcd(w,mul(J,L))!=1:shared+=1
                direct[a]+=weight; tested+=1
            for J in divs(Q):
                for L in divs(P):
                    if deg(J)+deg(L)<m:
                        recon+=weight*reduced(quotient(Q,J),quotient(P,L),n,eps)
    assert coord(direct)==(recon,0)
    print('r,s,n,eps',r,s,n,eps,'modes',tested,'w sharing JL',shared,'unscaled aggregate',recon)
    return shared
if __name__=='__main__':
    assert sum(test(r,s,n,e) for r,s,n in [(3,4,5),(4,4,5)] for e in (1,2))
    print('PASS. Finite phase and kernel identities, no analytic estimate tested.')
