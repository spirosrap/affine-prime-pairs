"""Independent projector tests. Run python3 -B check_projections.py."""
from verify_inverse import (q,mon,V,deg,inv,div,mu,mul,one,add,sub,sc,idx,
                            divis,factors,rough,coeff)
from cmath import exp,pi
from collections import defaultdict
from math import prod
w=exp(2j*pi/3)
def phi(G):
    return prod(q**deg(p)-1 for p in factors(G))
def ram(G,X):
    return prod(q**deg(p)-1 if not div(X,p)[1] else -1 for p in factors(G))
def cop(A,B):
    return B==one or inv(A,B) is not None
def psi(A,P,G):
    return w**idx(A,P,G) if G!=one else 1
def digits(A,G,s):
    return div((0,)*s+A,G)[0] if G!=one else ()
def close(x,y):
    assert abs(x-y)<1e-7,(x,y)
def check(r,s,u,eps,z):
    m=r-u
    cnt=0;nonzero=0;coll=[defaultdict(int) for _ in range(r+1)]
    ag=[0j]*(r+1);bg=[0j]*(r+1)
    Ps=mon(s)
    # Full monics average with unrelated complex coefficients. This tests translation at T^s.
    beta={P:w**(coeff(P,s-1)+coeff(P,1)+coeff(P,0)) for P in Ps}
    direct=0j; wrong=0j
    for Q in mon(r):
        if not mu(Q):continue
        el=[B for B in mon(u) if cop(B,Q)]
        units=[P for P in V(r) if cop(P,Q)]
        kernel={P:q**m*int(sc(inv(P,Q),eps) in el)-1 for P in units}
        alpha=mu(Q)*(-1)**sum(deg(p)<z for p in factors(Q))
        for P in Ps:
            direct+=alpha*beta[P]*kernel.get(div(P,Q)[1],0)
        for g in range(r+1):
            for G,H in divis(Q,g):
                coeffs=[]
                for A in V(g):
                    if not cop(A,G):continue
                    cnt+=1
                    val=sum(kernel[X]*psi(A,X,G).conjugate() for X in units)/q**r
                    base=phi(Q)*mu(G)/q**r/phi(G)
                    pred=sum(psi(A,sc(inv(B,G),-eps),G) if g else 1 for B in el)/q**u-base
                    close(val,pred)
                    if g==0:
                        c=-sum(mu(J)/q**l for l in range(u+1,r+1) for J,_ in divis(Q,l))
                        close(val,c)
                        if len(factors(Q))==1:close(val,q**-r)
                        nonzero+=abs(val)>1e-7
                    coeffs.append(val)
                    coll[g][digits(A,G,s)]+=1
                    f=sum(beta[P]*psi(A,P,G) for P in Ps)
                    ag[g]+=alpha*val*f
                    wrong+=alpha*val*f/psi(A,(0,)*s+one,G)
                energy=sum(abs(x)**2 for x in coeffs)
                ub=4*(2**len(factors(Q)))**2*q**(2*(g-u)) if g<=u else 4*q**(g-u)
                assert energy<=ub+1e-7
                if g==r and len(factors(Q))==1:
                    close(energy,q**m-1-q**-r-q**(-2*r))
                # Independent physical reconstruction by Ramanujan sums.
                for P in Ps:
                    v=sum(ram(G,sub(mul(B,P),(eps%q,))) for B in el)/q**u
                    v-=phi(Q)/q**r*mu(G)/phi(G)*ram(G,P)
                    bg[g]+=alpha*beta[P]*v
    for g in range(r+1):
        close(ag[g],bg[g])
        assert max(coll[g].values())<=q**(r-min(g,s-g))
    close(sum(ag),direct)
    assert nonzero
    print('r s u eps',r,s,u,eps,'checks',cnt,'nonzero constant',nonzero,
          'max bins',[max(c.values()) for c in coll],'error without monic phase',round(abs(wrong-direct)/q**(r+s),8))
    return abs(wrong-direct)>1e-6
def exclusion_test():
    for z in (1,2,3):
        for B in mon(1):
            for G in mon(2):
                for l in range(6):
                    u=sum(mu(X)*rough(X,z) for X in mon(l) if cop(X,mul(G,B)))
                    # product over the forbidden primes, evaluated via smooth counts
                    def v(a):
                        return sum(all(deg(p)<z or p in factors(mul(G,B)) for p in factors(X)) for X in mon(a)) if a>=0 else 0
                    assert u==v(l)-q*v(l-1)
    print('signed cofactor exclusions PASS')
if __name__=='__main__':
    cases=[check(r,s,u,e,2) for r,s,u in [(2,2,1),(2,3,1),(3,3,1),(3,4,2),(3,5,1)] for e in [-1,1]]
    assert any(cases)
    exclusion_test()
