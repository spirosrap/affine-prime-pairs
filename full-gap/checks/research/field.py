"""Arithmetic for the regrouping examples over F_729, based on CD counterexample.py.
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
