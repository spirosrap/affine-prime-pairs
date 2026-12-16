"""Adaptive k>u obstruction over F_729. Python 3, only the standard library.
Represent field elements in radix 3 with the coefficient of Z^i in place i.
The modulus is Z^6+Z^5+Z^4+1. Check irreducibility before use.
"""
from array import array
from fractions import Fraction
from math import gcd
from itertools import product
from verify_inverse import factors
modulus=(1,0,0,0,1,1,1)
assert factors(modulus)==(modulus,)
Q=729
def digits(a):
    return [(a//(3**i))%3 for i in range(6)]
def encode(cs):
    return sum((x%3)*3**i for i,x in enumerate(cs))
def product_value(a,b):
    x=digits(a);y=digits(b);z=[0]*11
    for i,c in enumerate(x):
        if c:
            for j,d in enumerate(y): z[i+j]+=c*d
    for i in range(10,5,-1):
        for j in [0,4,5]:z[i-6+j]-=z[i]
    return encode(z[:6])
base=[digits(i) for i in range(Q)]
plus=[array('H',(encode([c+d for c,d in zip(x,y)]) for y in base)) for x in base]
neg=[encode([-c for c in x]) for x in base]
times=[array('H',[0])*Q for i in range(Q)]
for i in range(Q):
    for j in range(i+1):times[i][j]=times[j][i]=product_value(i,j)
inv=[None]+[row.index(1) for row in times[1:]]
assert all(len(set(row))==Q for row in times[1:])
def check(s):
    # P=T^s, B=T+b, D=T^2+i*T+j. Loop over every D coprime to P.
    # Epsilon=+1. Units are exactly j!=0.
    n=s+1;r=s;u=1;k=2;a=1
    assert .599*n<r<=s<.884*n and k>u
    hits=0;selected=0;first=None;first_hit=None
    for i in range(Q):
        for j in range(1,Q):
            # Backward recurrence for T^-s modulo D, constant and linear terms
            x,y=1,0
            for _ in range(s):
                yy=times[neg[x]][inv[j]]
                x,y=plus[y][times[i][yy]],yy
            yes=y==1
            # Direct alternative: T^s=p+v*T (mod D). A monic T+b must
            # satisfy p-i*v+b*v=0 and b*p-j*v=1. If v=0, p is nonzero.
            p,v=1,0
            for _ in range(s):
                p,v=neg[times[j][v]],plus[p][neg[times[i][v]]]
            if v:
                b=plus[i][neg[times[p][inv[v]]]]
                possible=plus[times[b][p]][neg[times[j][v]]]==1
            else:
                assert p
                possible=False
            assert possible==yes
            if yes:
                assert x==b
                hits+=1
                if first_hit is None:first_hit=(i,j,b)
            else:
                selected+=1
                if first is None:first=(i,j,x,y)
    assert selected+hits==Q*(Q-1)
    if s==4:assert hits==Q-2
    pred=Fraction((Q-1)*selected,Q**3)
    print('q,n,r,s,u,a,k,eps,P',Q,n,r,s,u,a,k,1,'T^'+str(s))
    print('unit D',Q*(Q-1),'eligible inverse classes',hits,'weight-one D',selected)
    print('first weight-one (i,j,x,y)',first,'first hit (i,j,b)',first_hit)
    print('naive center',pred,'observed weighted hits',0,'absolute gap',pred)
    print('slack r-n/2-k =',Fraction(2*r-n-2*k,2))
    assert pred>Fraction(99,100)
if __name__=='__main__':
    check(4);check(6)
    print('uniform lower bound for k>=u+1 through degree s:',1-Fraction(2,Q-1)-Fraction(1,Q))
    print('PASS. The adaptive extrapolation fails. No asymptotic inference from finite tests.')
