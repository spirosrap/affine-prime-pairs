"""Exact finite identities. Python 3.9+. No asymptotic inference."""
from verify_inverse import (q, mon, V, deg, inv, div, mu, mul, one, add, sub, sc,
                            idx, divis, factors, rough, coeff, ord3)
from collections import Counter,defaultdict
from fractions import Fraction as R
from functools import lru_cache
from math import prod,comb
assert q==3
mon=lru_cache(None)(mon)
V=lru_cache(None)(V)
div=lru_cache(None)(div)
mul=lru_cache(None)(mul)
idx=lru_cache(None)(idx)
def cop(X,Y):return Y==one or inv(X,Y) is not None
def norm(X):return q**deg(X)
def phi(X):return norm(X)*prod(R(norm(p)-1,norm(p)) for p in set(factors(X)))
def ram(G,X):return prod(norm(p)-1 if not div(X,p)[1] else -1 for p in factors(G))
def tau(X):return prod(i+1 for i in Counter(factors(X)).values())
def gcd(X,Y):
    while Y:X,Y=Y,div(X,Y)[1]
    return sc(X,pow(X[-1],-1,q))
@lru_cache(None)
def split(X):return [ab for t in range(deg(X)+1) for ab in divis(X,t)]
def ind(A,P,G):return idx(A,P,G) if G!=one else 0
def kernel(D,v,b):
    return {X:norm(D)*R(sum(not div(sub(mul(X,F),b),D)[1] for F in mon(v)),q**v)-int(cop(X,D)) for X in V(deg(D))}
def transform(k,G,A):
    cnt=Counter()
    for X,x in k.items():cnt[-ind(A,X,G)%3]+=x
    return tuple(R(x,len(k)) for x in ord3(cnt))
def rot(pair,i):
    a,b=pair
    return [(a,b),(-b,a-b),(b-a,-a)][i%3]
def energy(pair):
    a,b=pair
    return a*a+b*b-a*b
def hform(D,v,b,G,A):
    cnt=Counter()
    for F in mon(v):
        if cop(F,D):
            e=0 if G==one else -idx(A,mul(b,inv(F,G)),G)
            cnt[e%3]+=R(1,q**v)
    cnt[0]-=phi(D)*mu(G)/(norm(D)*phi(G))
    return ord3(cnt)
def checkgen(D,v,b,s):
    k=kernel(D,v,b)
    if deg(D)<=v:assert not any(k.values())
    full={}
    for G,_ in split(D):
        en=0
        for A in V(deg(G)):
            if not cop(A,G):continue
            c=transform(k,G,A)
            assert c==hform(D,v,b,G,A)
            full[G,A]=c;en+=energy(c)
        g=deg(G)
        assert en<=(4*tau(D)**2*R(q**g,q**v)**2 if g<=v else 4*R(q**g,q**v))
    errors=0
    for P,p in zip(mon(s),V(s)):
        value=k[div(P,D)[1]]
        for missing,Y in enumerate([P,p]):
            a,beta=map(sum,zip(*(rot(c,ind(A,Y,G)) for (G,A),c in full.items())))
            assert beta==0
            if missing:errors+=a!=value
            else:assert a==value
    return errors
def checkbin(r,s,u,eps,kind):
    # Equality of complete bin energies and the physical and centered forms for every g.
    Ps=mon(s); Bs=mon(u); b=(eps%q,)
    wrong=0; phase=0; cshared=0; ehigh=0
    signed=[];coprime=[]
    for g in range(r+1):
        bins=defaultdict(lambda:[R(0),R(0)])
        raw=defaultdict(lambda:[R(0),R(0)])
        physical={P:Counter() for P in Ps}
        terms=Counter()
        for Q in mon(r):
            if not mu(Q):continue
            alpha={'prime':-int(len(factors(Q))==1),'mu':mu(Q),
                   'band':mu(Q)*int(rough(Q,2))}[kind]
            if not alpha:continue
            k=kernel(Q,u,b)
            for G,L in divis(Q,g):
                for A in V(g):
                    if not cop(A,G):continue
                    c=transform(k,G,A)
                    assert c==hform(Q,u,b,G,A)
                    key=div((0,)*s+A,G)[0] if A else ()
                    d=rot(c,ind(A,(0,)*s+one,G))
                    for j in [0,1]:
                        bins[key][j]+=R(alpha,q**r)*d[j]
                        raw[key][j]+=R(alpha,q**r)*c[j]
                for P in Ps:
                    hit=sum(ram(G,sub(mul(B,P),b)) for B in Bs if cop(B,Q))
                    subtr=phi(Q)*mu(G)*ram(G,P)/(norm(Q)*phi(G))
                    v=R(alpha,norm(Q))*(R(hit,q**u)-subtr)
                    physical[P][G]+=v
                    cshared+=int(bool(v) and not cop(Q,P))
                for H,J in split(G):
                    for E,_ in split(mul(J,L)):
                        terms[H,E]+=R(alpha*mu(J)*mu(E)*norm(H),q**r*norm(E))
        total=0;cc=0;absolute=Counter()
        for P,p in zip(Ps,V(s)):
            y=sum(physical[P].values());total+=y*y
            for G,v in physical[P].items():
                for G2,v2 in physical[P].items():
                    c=deg(gcd(G,G2))
                    absolute[c]+=abs(v*v2)
                    if not c:cc+=v*v2
            yc=0
            for (H,E),w in terms.items():
                assert abs(w)*norm(E)<=R(tau(E),norm(E))
                e=deg(E)
                Z=-R(int(cop(P,H)),norm(H))
                if e<=u:
                    Z+=R(sum(not div(sub(mul(mul(E,F),P),b),H)[1] for F in mon(u-e)),q**(u-e))
                elif w*Z:ehigh+=1
                yc+=w*Z
            assert y==yc
            for bad,table in enumerate([bins,raw]):
                a1=a2=0
                for key,pair in table.items():
                    d1,d2=rot(pair,coeff(mul(key,p),s-1))
                    a1+=d1;a2+=d2
                assert not a2
                if bad:wrong+=a1!=y
                else:assert a1==y
                phase+=int(not bad)
        assert sum(map(energy,bins.values()))==R(total,len(Ps))
        for c,agg in absolute.items():
            assert agg/len(Ps)<=R(2,q**c)+R(2*(c+1)*comb(s+u+31,31),q**min(c,u))
        signed.append(str(R(total,len(Ps))))
        coprime.append(str(R(cc,len(Ps))))
    print((r,s,u,eps,kind),'phase passed',phase,'wrong without',wrong,'shared nonzero',cshared,'e>u',ehigh)
    print('  norm^2 by g',*signed,'coprime part',*coprime)
    return wrong,cshared,ehigh
def checkcrt():
    D1=(0,0,1);D2=(0,1,1);G=gcd(D1,D2);ct=0
    for v in (0,1,2):
        for s in (3,4):
            for P0 in V(deg(G)):
                rows=[P for P in mon(s) if div(P,G)[1]==P0]
                vals=[]
                for D,b in [(D1,one),(D2,(2,))]:
                    k=kernel(D,v,b)
                    vals.append([k[div(P,D)[1]] for P in rows])
                    expected=0
                    if cop(P0,G):
                        hit=sum(cop(F,D) and not div(sub(mul(F,P0),b),G)[1] for F in mon(v))
                        expected=R(norm(G)*hit,q**v)-prod(R(norm(p)-1,norm(p)) for p in set(factors(D))-set(factors(G)))
                    assert sum(vals[-1])==expected*len(rows)
                assert sum(x*y for x,y in zip(*vals))*len(rows)==prod(map(sum,vals))
                ct+=1
    print('conditional CRT including powers and lcm=s',ct)
if __name__=='__main__':
    ans=checkgen((1,0,1),1,one,3)
    assert ans==21
    print('T^2+1 over F3, s=3 u=1 phase failures 0, missing phase failures',ans,'of 27')
    power=0
    for t in (1,2,3):
        for D in mon(t):
            b=add(D,(2,)) if not cop((1,1),D) else (1,1)
            for v in range(t+1):
                checkgen(D,v,b,t)
                power+=int(not mu(D))
    print('general transformed kernels with repeated modulus',power)
    checkcrt()
    totals=[0,0,0]
    for args in [(2,3,1),(3,3,1),(3,4,2)]:
        for eps in (-1,1):
            for kind in ('prime','mu','band'):
                totals=[a+b for a,b in zip(totals,checkbin(*args,eps,kind))]
    assert all(totals)
    print('PASS. Finite algebra only.')
