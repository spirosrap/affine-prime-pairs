"""Independent enumeration in F_3[X] by the multiset of irreducible factors."""
from itertools import product
from collections import Counter
def remainder(f,p):
    a=list(f)
    while len(a)>=len(p):
        m=a[-1]
        for j,b in enumerate(p):
            a[j-len(p)] = (a[j-len(p)]-m*b)%3
        a.pop()
    return any(a)
primes=[]
for n in range(1,7):
    for a in product(range(3),repeat=n):
        f=a+(1,)
        if all(remainder(f,p) for p in primes if 2*(len(p)-1)<=n):primes.append(f)
print('Monic irreducibles by degree',sorted(Counter(len(p)-1 for p in primes).items()))
def cases(n,j=0):
    if not n:yield ();return
    for k in range(j,len(primes)):
        d=len(primes[k])-1
        if d>n:break
        for b in cases(n-d,k):yield (k,)+b
def coefficients(cs):
    out=Counter({(0,0,0):1})
    for k,m in Counter(cs).items():
        d=len(primes[k])-1
        nxt=Counter()
        for (a,b,c),val in out.items():
            for u,v in product(range(2),repeat=2):
                if u+v<=m:nxt[a+u*d,b+v*d,c+(m-u-v)*d]+=val*(-1)**(u+v)
        out=nxt
    return out
tally=Counter()
for n in range(1,7):
    num=0
    for cs in cases(n):
        num+=1
        mu=(-1)**len(cs) if len(set(cs))==len(cs) else 0
        coeff=coefficients(cs)
        for cap in range(1,n+1):
            if 2*cap<n:continue
            low=-sum(v for (a,b,c),v in coeff.items() if a+b<=n-cap)
            J=-sum(v for x,v in coeff.items() if max(x)<cap)
            relaxed=-sum(v for x,v in coeff.items() if max(x)<=cap)
            if 2*cap==n:
                tally['2c=r cases']+=1
                tally['2c=r failures']+=int(low+J!=mu)
                continue
            assert low+J==mu
            group='c=r' if cap==n else 'r/2<c<r'
            tally[group+' cases']+=1
            tally[group+' changed cap failures']+=int(low+relaxed!=mu)
    assert num==3**n
for key,value in sorted(tally.items()):print(key,value)
print('combined cases',tally['c=r cases']+tally['r/2<c<r cases'])
print('combined changed cap failures',tally['c=r changed cap failures']+tally['r/2<c<r changed cap failures'])
