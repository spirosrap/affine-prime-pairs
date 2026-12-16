"""Independent exact edge checks. Python 3.9+ standard library, no worker imports."""
from pathlib import Path
import runpy
from math import comb, factorial
from fractions import Fraction as F
from collections import Counter
ctx=runpy.run_path(str(Path(__file__).resolve().parents[1]/'reduced-denominator-lemma'/'checks.py'))
mon,divs,mu,plus,mul,rem,deg,inv,phase=[ctx[k] for k in
    ('monics','divisors','mobius','plus','times','rem','deg','inverse','phase')]
def ok(a,b):return inv(a,b)!=None
def rough(x,z):return all(not ctx['prime'](d) or deg(d)>=z for d in divs(x))

def conv(a,b,N):
    c=Counter()
    for (x,y),a1 in a.items():
        for (v,w),b1 in b.items():
            if x+v<=N and y+w<=N:
                c[x+v,y+w]+=a1*b1
    return c

def joint(q,N,z):
    # Integer counts before division by q^(j+k).
    pi={}
    for d in range(1,2*N+1):
        pi[d]=(q**d-sum(a*pi[a] for a in range(1,d) if d%a==0))//d
    raw=Counter({(0,0):1})
    repair=Counter({(0,0):1,(1,0):-q,(0,1):-q,(1,1):q*q})
    for d in range(1,N+1):
        cap=N//d
        if d>=z:
            pairs={(i*d,j*d):(-1)**(i+j)*comb(pi[d],i)*comb(pi[d]-i,j)
                   for i in range(cap+1) for j in range(cap+1) if i+j<=pi[d]}
            raw=conv(raw,pairs,N)
            # (1-xy/((1-x)(1-y)))^pi_d
            terms=Counter({(0,0):1})
            for i in range(1,cap+1):
                for j in range(1,cap+1):
                    terms[i*d,j*d]=sum((-1)**k*comb(pi[d],k)*comb(i-1,k-1)*comb(j-1,k-1)
                                       for k in range(1,min(i,j)+1))
        else:
            terms={(i*d,j*d):comb(pi[d]+i-1,i)*comb(pi[d]+j-1,j)
                   for i in range(cap+1) for j in range(cap+1)}
        repair=conv(repair,terms,N)
    for i in range(N+1):
        for j in range(N+1):
            assert raw[i,j]==repair[i,j]
            if q==3:
                val=sum(mu(x)*mu(y) for x in mon(i) if rough(x,z) for y in mon(j)
                        if rough(y,z) and ok(x,y))
                assert val==raw[i,j]
    if z<=N:
        assert raw[z,z]-raw[z,0]*raw[0,z]==-pi[z]
    print('joint',q,z,'coefficients',(N+1)**2,'repair exact, first coprimality correction',-pi[z] if z<=N else 'outside')

def nonunits():
    C=Z=10;B=3
    assert ctx['prime'](C) and not ok(C,Z) and ok(B,C)
    y=plus(mul(B,Z),1,-1)
    assert rem(y,C)
    assert [1,3**deg(C)*int(not rem(y,C))-1]==[1,-1]
    print('C=Z=T^2+1, B=T, projections 1,-1')
    # Exact monic-translate phase, with a deliberately omitted version.
    Q=10;s=3;u=1;results=[0,0]
    for P in mon(s):
        y=inv(P,Q)
        true=3*int(y in mon(u))-1 if y!=None else 0
        for i,base in enumerate((P,P-3**s)):
            tot=Counter()
            for A in range(Q-1):
                for X in range(3**deg(Q)):
                    t=inv(X,Q)
                    if t!=None:tot[phase(mul(A,plus(base,X,-1)),Q)]+=3*int(t in mon(u))-1
            assert tot[1]==tot[2]
            results[i]+=int(tot[0]-tot[2]!=true*3**deg(Q))
    print('translation mismatches full, missing',results)
    assert results[0]==0 and results[1]>0

for q,N in [(3,4),(729,12)]:
    for z in (1,2,3,4):
        joint(q,N,z)
nonunits()
# Arithmetic checks near the regime boundaries.
n=10**45
assert (10**9)**5==n
assert (10**36)**5==n**4
assert 10**9//(16*10**6)==62
assert 4*62+6<10**3
assert 1-30+2+7==-20 and 1-20+7==-12 and 5+8-25==-12
assert F(2)+F(11,10)-F(16,5)==-F(1,10)
print('numerical powers and strip cost PASS')
print('PASS. Finite coefficients, not asymptotic cancellation.')
