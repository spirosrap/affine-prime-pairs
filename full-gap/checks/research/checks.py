"""Run python3 checks.py. Standard library only. No file or network I/O."""
from fractions import Fraction as F
from math import prod, comb, log, isqrt, lcm, factorial
from collections import Counter

def power_test(factors):
    d=lcm(*(F(e).denominator for x,e in factors))
    lhs=rhs=1
    for x,e in factors:
        a=F(x)**int(d*e)
        lhs*=a.numerator
        rhs*=a.denominator
    assert lhs<rhs

for q,t,p,d,h in [(729,F(3,5),F(16501,20000),F(23,40),F(1,200000)),
                  (3**14,F(1539,2000),F(1283,1539),F(411,1000),F(9,250))]:
    r=isqrt(q)
    x,y,z=(1-t)/(2*t),(1-p)/(2*p),d/(6-d)
    assert r*r==q and 2*(1+x)*x*r>1 and (1+y)*y*r>1 and 1<r*z<r and d/6>h
    assert (1+d)/(1+p)==(t if q>729 else F(10500,12167))
    tests=[[(2,t),(1+x,1+t),(r*x,t-1)],[(1+y,(1+p)*t),(r*y,(p-1)*t)],[(1+z,2),(r*z,-d/3)]]
    for a in tests:power_test(a+[(q,h)])
    print('Exact powers PASS',q,'X,Y,Z savings (display only)',[-sum(log(b)*e for b,e in a)/log(q) for a in tests])

def ent(a,b):return a*log(a)-b*log(b)-(a-b)*log(a-b)
def g(s,t):return ent(s,1-t)+ent(1+s,1-s)-(1-s)*log(27)
assert g(.608,.608)<-.0032 and g(.7,.7)>.28
assert 15**15>27*14**14 and 4*7**7>9*6**7
print('g diagonal',[(t,g(t,t)) for t in (.608,.609,.7)])

def bi(a,b):
    return comb(a,b) if 0<=b<=a else 0

# Coefficients of the rational difference before geometric summation versus after it.
nt=0
for n in range(2,32):
    for m in range(2,n+1):
        for j in range(n+1):
            k=n-j
            s1=sum((-1)**i*bi(m,k-i)*bi(n-i+m-2,n-i-m) for i in range(k+1))
            s2=sum((-1)**i*bi(1,k-i-m+1)*bi(n-i-1,n-i-m) for i in range(k+1))
            s3=sum(bi(m-1-i,k-i)*bi(n+m-2-i,n-m) for i in range(m-1))
            assert s1-s2==s3 and 0<=s3<=(m-1)*bi(m-1,k)*bi(n+m-2,n-m)
            nt+=1
print('C1 exact coefficient comparisons PASS',nt)

def partitions(n,k=1):
    if n==0:yield ()
    for t in range(k,n+1):
        for p in partitions(n-t,t):yield (t,)+p

def model(q,n,mark):
    # Exact finite model. Divide W by the infinite common constant S.
    # One object is an exponent multiset for each prime degree.
    pi={}
    for d in range(1,n+1):
        pi[d]=(q**d-sum(e*pi[e] for e in range(1,d) if d%e==0))//d
    weights={}
    for parts in partitions(n):
        types=[((),1)]
        for d,m in Counter(parts).items():
            new=[]
            for ex in partitions(m):
                k=len(ex)
                if k>pi[d]:continue
                ways=factorial(k)//prod(factorial(i) for i in Counter(ex).values())
                for t,w in types:new.append((t+((d,k),),w*ways))
            types=new
        for typ,w in types:weights[typ]=weights.get(typ,0)+w
    c=F(q**mark,pi[mark])
    items=[]
    for typ,w in weights.items():
        b=[1]+[0]*n
        for d,k in typ:
            for _ in range(k):
                for i in range(n,d-1,-1):b[i]-=b[i-d]
        # Omega needs multiplicities, so reconstruct the signed weight separately below.
        rate=prod(F(q**d-1,q**d-2)**k for d,k in typ)
        items.append((dict(typ),b,rate,w,typ))
    # Refine coefficients by (-1)^Omega for fixed distinct support counts.
    # For degree d with k labelled primes, multiplicities have GF (-t^d/(1+t^d))^k.
    signed={}
    for typ,_,_,w,key in items:
        poly=[1]+[0]*n
        unsigned=[1]+[0]*n
        for d,k in key:
            for _ in range(k):
                s=[0]*(n+1);u=[0]*(n+1)
                for i in range(d,n+1):
                    s[i]=-poly[i-d]-s[i-d];u[i]=unsigned[i-d]+u[i-d]
                poly,unsigned=s,u
        assert unsigned[n]==w
        signed[key]=poly[n]*(1-c*typ.get(mark,0))
    total=F(0);mass=F(0);shift=F(0)
    delta=[[F(0) for _ in range(n+1)] for _ in range(n+1)]
    for a,b,rate,w,key in items:
        total+=w*prod(comb(pi[d],k) for d,k in key)
        for A,B,R,W,K in items:
            ways=prod(comb(pi[d],k) for d,k in key)*prod(bi(pi[d]-a.get(d,0),k) for d,k in K)
            mult=ways*rate*R/q**(2*n)
            mass+=mult*w*W
            u=mult*signed[key]*signed[K]
            shift+=u
            for i,x in enumerate(b):
                if x:
                    for j,y in enumerate(B):
                        if y:delta[i][j]+=u*(x*y)
    assert total==q**n and delta[0][0]==shift
    assert all(sum(r)==0 for r in delta)
    assert all(delta[i][j]==delta[j][i] for i in range(n+1) for j in range(n+1))
    # Mobius degree moment counts prime powers, independently enumerate these.
    moment=sum(i*j*delta[i][j] for i in range(n+1) for j in range(n+1))
    direct=F(0)
    for d in pi:
        if n%d:continue
        for e in pi:
            if n%e:continue
            direct+=F(pi[d]*(pi[e]-(e==d))*d*e*(-1)**(n//d+n//e),q**(2*n))*F(q**d-1,q**d-2)*F(q**e-1,q**e-2)*(1-c*(d==mark))*(1-c*(e==mark))
    assert direct==moment
    eps=1/(2*(1+c*(n//mark))**2)
    assert mass>abs(eps*shift)
    prime=F(pi[n]*(pi[n]-1)*n*n,q**(2*n))*F(q**n-1,q**n-2)**2
    gain=(1+eps)*mass/(mass+eps*shift)-1
    assert gain>0
    h=n-mark
    print('Exact model PASS q,n,mark,types',q,n,mark,len(items))
    print('  mass/S, perturbation mass/S, Lambda moment/S, prime moment/S, relative gain',*[float(v) for v in (mass,shift,moment,prime,gain)])
    print('  raw perturbation / S at center, one below, two below',*[float(delta[h-i][h-i]) for i in range(3)])
    print('  max abs outside two adjacent indices',max(float(abs(delta[i][j])) for i in range(n+1) for j in range(n+1) if i not in (h,h-1) or j not in (h,h-1)))
    print('  high adjacent diagonal',float(delta[h+1][h+1]))
    if q==729:
        assert abs(shift)<F(1,10**6)
        assert abs(moment-1)<F(1,10**6)
        assert abs(delta[h][h])>F(9,10) and abs(delta[h-1][h-1])>F(9,10)
for q in [3,729]:model(q,10,3)
