"""Exact finite checks for the separate audit. Standard library only, Python >=3.9.
Run with python3 -I -B independent_checks.py. No imported checkpoint code.
"""
from collections import Counter
from fractions import Fraction as R
from functools import lru_cache
from math import comb
from itertools import product


def logbounds(x):
    # Reduce to [1,2], then bound the geometric tail of 2*atanh exactly.
    x=R(x)
    assert x > 0
    e=0
    while x>2: x/=2; e+=1
    while x<1: x*=2; e-=1
    def core(t):
        y=(t-1)/(t+1)
        a=sum(2*y**(2*k+1)/(2*k+1) for k in range(26))
        return (a,a+2*y**53/(53*(1-y*y)))
    a,b=core(x); c,d=core(R(2))
    return a+min(e*c,e*d),b+max(e*c,e*d)


def linear(terms):
    lo=hi=R(0)
    for w,t in terms:
        a,b=logbounds(t)
        lo+=min(w*a,w*b); hi+=max(w*a,w*b)
    return lo,hi


def powers():
    t,p,l,eta=R(3,5),R(16501,20000),R(23,40),R(1,200000)
    x,y,z=(1-t)/(2*t),(1-p)/(2*p),l/(6-l)
    assert 54*x*(1+x)>1 and 27*y*(1+y)>1 and 27*z>1
    tmax=(1+l)/(1+p)
    assert tmax==R(10500,12167)<R(863,1000)
    print('upper margin',R(863,1000)-tmax)
    for name,terms in [
        ('X',[(t,2),(1+t,1+x),(t-1,27*x)]),
        ('Y',[(t*(1+p),1+y),(t*(p-1),27*y)]),
        ('Z',[(2,1+z),(-l/3,27*z)])]:
        lo,hi=linear(terms); a,b=logbounds(729)
        assert hi+eta*b<0
        print(name,'saving in (-log_q base), verified lower bound',int(-hi/b*10**12),'/10^12')
    for v,cut,sg in [(608,-32,-1),(609,0,1),(700,2800,1)]:
        w=R(v,1000)
        seq=[(w-1,27)]
        for a,b in ((w,1-w),(1+w,1-w)):
            seq.extend([(a,a),(-b,b),(b-a,a-b)])
        lo,hi=linear(seq)
        assert min(sg*(lo-R(cut,10000)),sg*(hi-R(cut,10000)))>0
        print('g at',w, 'display',float(lo))
    assert 15**15>27*14**14


def bands():
    for ss in product(range(11),repeat=3):
        U=[]; exc=[]
        for v,m in zip(ss,[2,4,6]):
            u=sum((-1)**k*comb(v,k) for k in range(m+1))
            U.append(u); exc.append(comb(v,m+1))
        assert 0<=U[0]*U[1]*U[2]-int(not any(ss))<=sum(exc[i]*U[(i+1)%3]*U[(i+2)%3] for i in range(3))
    print('three-band inequalities verified for',11**3,'configurations')


# Encode F_3[T] as base-three integers. This is not arithmetic mod 3^d.
@lru_cache(None)
def deg(a):
    d=-1
    while a: d+=1; a//=3
    return d

def monics(d):return range(3**d,2*3**d)

def plus(a,b,c=1):
    v=0; t=1
    while a or b:
        v+=t*((a+c*b)%3)
        a//=3; b//=3; t*=3
    return v

@lru_cache(None)
def times(a,b):
    v=0
    while b:
        v=plus(v,a,b%3); b//=3; a*=3
    return v

@lru_cache(None)
def divmodf(a,b):
    assert b
    q=0; m=deg(b); inv=b//(3**m)
    while a and deg(a)>=m:
        t=3**(deg(a)-m)
        c=(a//(3**deg(a))*inv)%3
        a=plus(a,b*t,-c); q+=c*t
    return q,a

def rem(a,b):return divmodf(a,b)[1]

@lru_cache(None)
def inverse(a,b):
    x,y=1,0; r,s=a,b
    while s:
        q,t=divmodf(r,s)
        r,s=s,t; x,y=y,plus(x,times(q,y),-1)
    return rem(times(r,x),b) if deg(r)==0 else None

@lru_cache(None)
def divisors(a):
    return [d for i in range(deg(a)+1) for d in monics(i) if rem(a,d)==0]

def prime(a):return len(divisors(a))==2

@lru_cache(None)
def mobius(a):
    return int(a==1) if a==1 else -sum(mobius(d) for d in divisors(a) if d<a)


def trace_test():
    M=next(a for a in monics(6) if prime(a))
    def power3(x):return rem(times(times(x,x),x),M)
    tr=[]
    for x in range(729):
        t=0; y=x
        for _ in range(6):
            t=plus(t,y); y=power3(y)
        assert y==x and t<3
        tr.append(t)
    assert tr[1]==0 and Counter(tr)=={0:243,1:243,2:243}
    for x in range(1,729):
        y=inverse(x,M)
        assert y and rem(times(x,y),M)==1
        assert tr[rem(times(x,rem(times(y,tr.index(1)),M)),M)]==1
    # The unscaled top monomial fails on 1, scalar multiples detect every x.
    print('F729 modulus (base-3 code)',M,'trace(1)',tr[1],'trace counts',dict(Counter(tr)), 'all 728 nonzero coefficients detected')


def phase(t,M):return rem(t,M)//3**(deg(M)-1) if M>1 else 0

def digits(t,M,s):
    out=[]
    for _ in range(s):
        a,t=divmodf(3*t,M)
        out.append(a)
    return tuple(out)

def norm2(vec):
    x,y=vec[0]-vec[2],vec[1]-vec[2]
    return x*x-x*y+y*y

def denom_test(r,s,u):
    # Compute both transforms exactly as integer combinations of 1,zeta,zeta^2.
    assert 0<u<r<=s
    m=r-u
    coincidences=[Counter() for _ in range(r+1)]
    tested=0; examples=0; energy=0; full=0
    for Q in monics(r):
        if not mobius(Q):continue
        units={p:inverse(p,Q) for p in range(3**r) if inverse(p,Q)!=None}
        for eps in [1,2]:
            kernel={p:3**m*int(times(eps,y) in monics(u))-1 for p,y in units.items()}
            elig=[b for b in monics(u) if b in units]
            for G in divisors(Q):
                g=deg(G); phi=sum(inverse(a,G)!=None for a in range(3**g))
                total=0
                for A in range(3**g):
                    if inverse(A,G)==None:continue
                    if eps==1:coincidences[g][digits(A,G,s)]+=1
                    coeff=[0]*3
                    for p,t in kernel.items():coeff[-phase(times(A,p),G)%3]+=t
                    pred=[0]*3
                    for b in elig:pred[-eps*phase(times(A,units[b]),G)%3]+=3**m
                    assert len(units)%phi==0
                    pred[0]-=len(units)//phi*mobius(G)
                    assert len(set(a-b for a,b in zip(coeff,pred)))==1
                    if G==1 and prime(Q):
                        assert norm2(coeff)==1
                        examples+=1
                    total+=norm2(coeff)
                    tested+=1
                assert total<=4*3**(2*r+max(0,g-u))
                if g<=u:
                    assert total<=4*len(divisors(Q//1))**2*3**(2*(r+g-u))
                if g==r and prime(Q):
                    assert total==3**(2*r)*(3**m-1)-3**r-1
                    full+=total; energy+=1
    observed=[max(counts.values(),default=0) for counts in coincidences]
    bound=[3**(r-min(g,s-g)) for g in range(r+1)]
    assert all(a<=b for a,b in zip(observed,bound))
    print('r,s,u',r,s,u,'coefficients checked',tested,'max collisions by g',observed,'bounds',bound,'prime nonzero constants',examples,'prime energies checked',energy)
    assert full>0


def incidence():
    # Dual fourth moment input, here testing the exact rational identity over F_3(T).
    for u in (1,2,3):
        numer={}
        for a,b in product(monics(u),repeat=2):
            x,y=plus(a,b),times(a,b)
            assert x!=0
            common=max(d for d in divisors(y) if rem(x,d)==0)
            key=divmodf(x,common)[0],divmodf(y,common)[0]
            numer.setdefault(key,[]).append((a,b))
        for (x,y),pairs in numer.items():
            for a,b in pairs:
                assert times(plus(times(x,a),y,-1),plus(times(x,b),y,-1))==times(y,y)
        print('rational reciprocal-pair collisions at u',u, sum(len(t)**2 for t in numer.values()), 'max class',max(map(len,numer.values())))


if __name__=='__main__':
    assert __debug__
    powers(); bands(); trace_test()
    for parameters in [(3,3,1),(3,4,1),(3,4,2),(4,4,2),(4,5,2)]:
        denom_test(*parameters)
    incidence()
    print('PASS. Finite diagnostics only.')
