"""Compare two exact integer calculations of 4n times the regrouped weight."""
from collections import Counter
from fractions import Fraction as F
from field import Q, plus, times, neg

def types(n,low=(1,1)):
    if not n:
        yield ()
    for d in range(low[0],n+1):
        for e in range(1,n//d+1):
            if (d,e)<low:continue
            for tail in types(n-d*e,(d,e)):
                yield ((d,e),)+tail

def distribution(spec):
    coeff=Counter({(0,0,0,0):1})
    for d,e in spec:
        out=Counter()
        for (a,i,j,l),w in coeff.items():
            if not w:continue
            for p in (0,1):
                for q in (0,1):
                    for c in range(e-p-q+1):
                        out[a+d*c,i+d*p,j+d*q,l+d*(e-p-q-c)]+=w*(-1)**(p+q)
        coeff=out
    return coeff

def divisors(spec):
    b=Counter({0:1})
    for d,e in spec:
        for i,w in list(b.items()):b[i+d]-=w
    return b

def four_n(spec,t,full=None):
    n=sum(d*e for d,e in spec)
    if full is None:full=distribution(spec)
    capped=sum((n-4*A[0])*w for A,w in full.items() if max(A)<t)
    b=divisors(spec)
    h=lambda r: -4*r if r<=n-t else 4*(n-r) if r>=t else 4*r-2*n
    direct=sum(w*h(r) for r,w in b.items())
    assert direct==capped,(spec,t,direct,capped)
    if all(e==1 for d,e in spec) and len(spec)%2==0:
        assert direct==0
    if max(d for d,e in spec)>=t:
        assert direct==0
    return direct

def finite():
    ntypes=cases=even=powers=bad=0
    for n in range(1,13):
        for spec in types(n):
            ntypes+=1
            full=distribution(spec)
            for t in range(n//2+1,n+1):
                h=four_n(spec,t,full)
                cases+=1
                if all(e==1 for d,e in spec):
                    even+=int(len(spec)%2==0)
                else:
                    powers+=1
                    if len(spec)%2==0 and h:
                        bad+=1
                        if bad==1:print('invalid extension to repeated, spec,t,W/n',spec,t,F(h,4*n))
    print('types,total,even squarefree,with repeats,even distinct count with repeats and nonzero',ntypes,cases,even,powers,bad)
    assert bad
    for spec in [((1,1),)*3,((1,1),)*5,((1,1),)*7,((1,1),(2,1),(2,1)),((1,1),(1,1),(4,1))]:
        n=sum(d for d,e in spec)
        vals=set(F(four_n(spec,t),4*n) for t in range(n//2+1,(59*n+99)//100+1))
        print('degrees',tuple(d for d,e in spec),'values',sorted(map(str,vals)))

def roots(poly):
    ans=[]
    for x in range(Q):
        y=0
        for c in reversed(poly):y=plus[times[x][y]][c]
        if y==0:ans.append(x)
    return ans
def example(n):
    # Search for a monic polynomial with both complete splittings, using X^n-X+c.
    for c in range(Q):
        poly=(c,2)+(0,)*(n-2)+(1,)
        r=roots(poly)
        if len(r)!=n:continue
        s=roots((plus[c][1],)+poly[1:])
        if len(s)==n:
            assert not set(r)&set(s)
            print('X,roots(X),roots(X+1)',poly,r,s)
            return True
    return False
if __name__=='__main__':
    finite()
    assert example(3)
    print('quintic two-split example in tested family',example(5))
    print('PASS finite algebra only')
