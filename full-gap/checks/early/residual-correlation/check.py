"""Exact F3 diagnostics for the prime sector. Standard library and included arithmetic only."""
from pathlib import Path
import runpy
from fractions import Fraction as R
C=runpy.run_path(str(Path(__file__).with_name('arithmetic.py')))
mon,plus,mul,rem,inv,prime=[C[k] for k in ('monics','plus','times','rem','inverse','prime')]
def test(r,s,u,eps):
    qs=[q for q in mon(r) if prime(q)]
    lam=R(len(qs),3**r)
    major=variance=norm=mean=0
    for p in mon(s):
        big=sum(any(not rem(plus(mul(b,p),eps,-1),q) for q in qs) for b in mon(u))
        W=R(big,3**u)
        terms=[]
        for q in qs:
            ip=inv(p,q)
            i=ip!=None and rem(mul(ip,eps),q) in mon(u)
            terms.append(-R(3**(r-u)*i-int(ip!=None),3**r))
        assert sum(terms)==lam-W-R(sum(not rem(p,q) for q in qs),3**r)
        major+=sum(abs(x*y) for j,x in enumerate(terms) for k,y in enumerate(terms) if j!=k)
        variance+=(W-lam)**2
        mean+=W
        norm+=sum(terms)**2
    assert mean/3**s==lam
    low=R(len(qs)*(len(qs)-1),3**(2*r))*(1-2*R(1,3**(r-u))-2*R(1,3**r))
    assert major/3**s>=low
    assert abs(norm-variance)/3**s<=R(3,3**r)
    print('r,s,u,sign',r,s,u,eps,'variance',variance/3**s,'prime norm squared',norm/3**s,'absolute pairs',major/3**s)
for args in [(2,2,1),(3,3,1),(3,4,1),(4,4,2)]:
    for eps in (1,2):test(*args,eps)
print('PASS. Small F3 sector identities and inequalities only.')
