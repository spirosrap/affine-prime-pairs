"""Arithmetic certificates for transfer.md. No dependencies outside the standard library."""
from fractions import Fraction as F
from math import comb, factorial, prod
from itertools import product
from functools import lru_cache

@lru_cache(None)
def ln2_bounds():
    return series(F(2))
def series(x):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    lo=sum(2*t**i/i for i in range(1,64,2))
    return lo,lo+2*t**65/(65*(1-t*t))
@lru_cache(None)
def logs(x):
    x=F(x)
    assert x>0
    m=0
    while x<1:x*=2;m-=1
    while x>2:x/=2;m+=1
    l,h=series(x)
    v=[m*y for y in ln2_bounds()]
    return l+min(v),h+max(v)
def form(terms):
    v=[sorted([x*a for x in logs(b)]) for a,b in terms]
    return tuple(sum(y[i] for y in v) for i in (0,1))
def cert(label,terms,add=F(0)):
    l,h=form(terms)
    assert h+add<0 and h-l<F(1,10**22)
    print(label,'strict log slack',format(float(-h-add),'.12g'))
def H(a,b):
    return [(a,a),(-b,b),(b-a,a-b)]
def gg(s,t):
    return H(s,1-t)+H(1+s,1-s)+[(s-1,27)]

sig=F(1,10**6); eta=F(1,200000)
rho=F(16501,20000);d0=F(23,40)
y=(1-rho)/(2*rho); xi=d0/(6-d0)
assert 27*y*(1+y)>1 and 27*xi>1 and (d0-2*sig)/6>eta
cert('P',[(sig,12*27**3),(eta,729)],-F(1,20000))
cert('U',[(2*sig,27),(F(3,5)*(1+rho),1+y),(-F(3,5)*(1-rho),27*y),(eta,729)])
cert('L',[(2,1+xi),((2*sig-d0)/3,27*xi),(eta,729)])
cert('s=.6 worst entropy',[(F(3,5),2)]+H(F(8,5),F(2,5))+[(-F(2,5),27)],F(2,1000))
assert (1+d0)/(1+rho)==F(10500,12167)<F(863,1000)
assert F(401,198)<3 and F(599,1000)/rho>F(3,5)
assert 1-F(599,1000)**2<4*F(599,1000)**2
for u,v in [(680,720),(700,700),(608,608)]:
    s=F(u,1000);t=F(v,1000)
    lo,hi=form(gg(s,t))
    assert (lo>0 and s>rho*t and s+t<1+d0) if u!=608 else hi<-F(32,10000)
    print('g',u,v,format(float(lo),'.12g'))
assert 2*(F(4,16)+F(6,1000))<1
assert 2*sig<F(198,1000) and F(1,20)+sig<F(136,1000)
assert F(136,1000)-3*sig>eta and F(1,10)-2*sig>eta
# exp(1)<3, so 4^(2K)/(2K)! <= (6/K)^(2K) <= K^(-K), K>=62.
assert 6**2<62 and F(4,125)<F(1,25)
count=0
for n in range(10,121):
    for j in range(1,n):
        if not 599*n<1000*j<864*n:continue
        for k in range(j,n):
            if 1000*k>=864*n:break
            b=n-k
            for d,e in product(range(4),repeat=2):
                if j+d>n or b<e:continue
                assert comb(j+d,b-e)<=3**e*4**d*comb(j,b)
                assert comb(n+j+d,n-j-d)<=comb(n+j,n-j)
                if j+d<=k:assert comb(k+j+d,k-j-d)<=comb(k+j,k-j)
                count+=1
print('finite binomial checks with enlarged degree losses',count)
def U(s,r):return sum((-1)**i*comb(s,i) for i in range(r+1))
def ut(a,b):
    x,y=U(a,2),U(b,4)
    return x*y,comb(a,3)*y+comb(b,5)*x
for a,b in product(range(15),repeat=2):
    u,t=ut(a,b)
    assert 0<=u-int(a+b==0)<=t
# Mixed disjoint flags: exact band expectation vs inclusion-exclusion computation.
for r in (F(1,3),F(1,729)):
    for m in range(1,11):
        x=sum(comb(m,i)*comb(m-i,j)*r**(i+j)*(1-2*r)**(m-i-j)*U(i,2)*U(j,2)
              for i in range(m+1) for j in range(m-i+1))
        y=sum(comb(m,i)*comb(m-i,j)*(-r)**(i+j) for i in range(3) for j in range(3) if i+j<=m)
        assert x==y and x>=(1-2*r)**m
# Formal prime exponent test of the convolution including powers in the removed support.
def mu(ex):return int(max(ex,default=0)<=1)*(-1)**sum(ex)
c=0
for ex in product(range(4),repeat=4):
    for mark in product((0,1),repeat=4):
        lhs=mu([x+y for x,y in zip(ex,mark)])
        rhs=mu(mark)*sum(mu([x-y for x,y in zip(ex,rem)]) for rem in product(*(range(x+1) if y else [0] for x,y in zip(ex,mark))))
        assert lhs==rhs
        c+=1
print('Bonferroni and disjoint flags PASS. Convolution tests',c)
print('All assertions passed.')
