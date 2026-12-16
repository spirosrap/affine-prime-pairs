"""Exact F3 identities for the standalone Fourier-bin note. Run python3 -I -B check.py."""
from functools import lru_cache
from collections import Counter
from fractions import Fraction as R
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

def check(r,s,u):
    bins=Counter(); count=0; total=0; fourth=0
    for Q in monics(r):
        if not prime(Q):continue
        count+=1
        ys=[inverse(B,Q) for B in monics(u)]
        assert len(set(ys))==3**u and None not in ys
        pairs=Counter(plus(x,y) for x in ys for y in ys)
        collisions=sum(c*c for c in pairs.values())
        e2=0; e4=0
        for A in range(3**r):
            v=Counter(phase(times(A,y),Q) for y in ys)
            e4+=norm2(v)**2
            if A:
                bins[digits(A,Q,s)]+=1
                c=[3**(r-u)*v[t]+int(t==0) for t in range(3)]
                e2+=norm2(c)
        assert e2==3**(2*r)*(3**(r-u)-1)-3**r-1
        assert e4==3**r*collisions
        total+=R(e2,3**(2*r)); fourth+=R(e4,3**(4*u))
    assert max(bins.values())<=3**(2*r-s)
    print('r,s,u',r,s,u,'primes',count,'S2',total,'v fourth incl zero',fourth,
          'occupied bins',len(bins),'max multiplicity',max(bins.values()))
for params in [(2,2,1),(3,4,1),(4,5,2),(5,6,2)]:
    check(*params)
print('PASS. F3 prime kernel energy, complete fourth moment and bin multiplicity only.')
