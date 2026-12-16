"""Run from the audit root with python3 -I -S -B verify_paired.py. Exact F3 and interval checks."""
import runpy
from pathlib import Path
globals().update({k:v for k,v in runpy.run_path("arithmetic.py").items() if not k.startswith("_")})
assert __debug__
expected=Path("reruns/checks.txt").read_text().splitlines()

def invcheck():
    original,extra=Counter(),Counter()
    def one(Q,t,x,y,c):
        u=[A for A in monics(x) if inverse(A,Q)!=None]
        px=R(len(u),3**x)
        # Use unit count and inclusion-exclusion, keeping all powers in Q.
        kap=R(sum(inverse(a,Q)!=None for a in range(3**t)),3**t)
        assert px==sum(R(mobius(d),3**deg(d)) for d in divisors(Q) if deg(d)<=x)
        assert abs(px-kap)<=R(len(divisors(Q)),3**(x+1))
        # Direct hits and hits with V_y in place of the monic coset.
        ct=Counter(rem(times(a,b),Q) for a in u for b in monics(y))
        wrong=Counter(rem(times(a,b),Q) for a in u for b in range(3**y))
        for lam in range(3**t):
            if inverse(lam,Q)==None:continue
            c['all']+=1
            c['repeated']+=int(not mobius(Q))
            hit=R(3**t*ct[lam],3**(x+y))
            miss=R(3**t*wrong[lam],3**(x+y))
            if y>=t:
                assert hit==px==miss
                c['density']+=int(px!=kap)
                if (Q,x,y,lam)==(12,1,2,1):
                    assert (px,kap)==(R(1,3),R(4,9))
                    print("Q=T(T+1),x=1,y=2,lambda=1: count, bracket, kappa",ct[1],px,kap)
            else:
                # Sum the additive characters in two integer coordinates.
                v=[0,0,0]; w=[0,0,0]
                for N in range(3**(t-y)):
                    tr=phase(times(N,3**y),Q)
                    for a in u:
                        k=phase(times(times(N,lam),inverse(a,Q)),Q)
                        v[(tr-k)%3]+=1; w[-k%3]+=1
                for coeff,z in [(v,hit),(w,miss)]:
                    assert coeff[1]==coeff[2] and coeff[0]-coeff[2]==z*3**x
                c['omitted']+=int(hit!=miss)
                if (Q,x,y,lam)==(9,1,1,2):
                    assert hit==2 and miss==0
                    print("Q=T^2,x=y=1,lambda=2: count, bracket, omitted, triples",ct[2],hit,miss,v,w)
            if x>=t:assert hit==R(sum(inverse(B,Q)!=None for B in monics(y)),3**y)
            if x<t and y<t:
                assert (hit-px)**2<=len(divisors(Q))**4 * R(3)**(3*t-2*x-2*y)
    for t in (1,2,3):
        for Q in monics(t):
            for x,y in product(range(t+1),repeat=2):
                one(Q,t,x,y,original if x*y else extra)
            one(Q,t,t+1,1,extra)
            one(Q,t,1,t+1,extra)
    for Q in (81,144): # T^4, T^2(T+1)^2
        assert not mobius(Q)
        for x,y in ((1,2),(3,3),(2,4),(4,1)):
            one(Q,4,x,y,extra)
    vals=[original[k] for k in ('all','repeated','omitted','density')]
    print("saved grid all/repeated/omissions/density",vals)
    assert vals==[4596,1206,1911,828] and expected[3].endswith(' '.join(map(str,vals)))
    print("extra inverse checks",dict(extra))

@lru_cache(None)
def primes_of(X):return [p for p in divisors(X) if prime(p)]
def rough(X,z):return all(deg(p)>=z for p in primes_of(X))

@lru_cache(None)
def splitmarks(X,U):
    # Compute L directly from every ordered pair. Check short sums independently.
    D=divisors(X)
    M=L=0
    for m in D:
        for h in D:
            if deg(m)+deg(h)>deg(X) or rem(X,times(m,h)):continue
            if max(deg(m),deg(h))<=U:M-=mobius(m)*mobius(h)
            if min(deg(m),deg(h))>U:L+=mobius(m)*mobius(h)
    if deg(X)>U:assert M+L==mobius(X)
    return M,L

def paired():
    for z in range(1,5):
        prefix=0
        for i in range(7):
            prefix+=R(sum(mobius(D) for D in monics(i) if rough(D,z)),3**i)
            assert prefix==R(sum(all(deg(p)<z for p in primes_of(D)) for D in monics(i)),3**i)
    print("28 exact prefix comparisons")
    for d in range(1,7):
        for X in monics(d):
            for U in range(d):splitmarks(X,U)
    print("M+L verified over all monics degrees 1..6 at every 0<=U<deg")
    assert splitmarks(9,1)==(0,0) and splitmarks(3,1)==(1,0) # equality U=deg is out of range
    print("T^2, U=1 gives M=L=0. T,U=1 gives M+L=1 vs mu=-1")
    lines=[]
    for eps in (-1,1):
        for n,a,b,U,V,z in [(5,1,2,1,1,1),(6,2,2,1,1,1),(7,2,2,1,1,2),(8,2,2,1,1,2)]:
            def table(i,H):
                out={}
                for P in monics(i):
                    if not rough(P,z):continue
                    for D in monics(n-i):
                        if not rough(D,z):continue
                        l=out.setdefault(times(P,D),[0]*5)
                        m,h=splitmarks(D,H)
                        for j,v in enumerate([1,int(bool(h)),mobius(D),m,h]):l[j]+=v
                return out
            left,right=table(a,U),table(b,V)
            sums=[0]*7
            # Join on the whole monic of degree n, using products of aggregate weights.
            for X in monics(n):
                if X not in left or plus(X,1,eps) not in right:continue
                c,d,u,m,l=left[X]; C,D,v,h,w=right[plus(X,1,eps)]
                sums=[i+j for i,j in zip(sums,[c*C,d*D,u*v,m*v,u*h,m*h,l*w])]
            assert sums[2]-sums[3]-sums[4]+sums[5]==sums[6]
            lines.append("pair "+str((n,a,b,U,V,z,eps))+" count,active "+' '.join(map(str,sums[:2]))+" mu.mu,M.mu,mu.M,M.M,L.L "+' '.join(map(str,sums[2:])))
            print(lines[-1])
    assert lines==[s for s in expected if s.startswith("pair ")]


def convolution():
    total=repeated=0
    for j in range(4):
        for I in monics(j):
            if not mobius(I):continue
            for h in range(5):
                for Y in monics(h):
                    removed=sum(mobius(divmodf(Y,W)[0]) for W in divisors(Y) if all(rem(I,P)==0 for P in primes_of(W)))
                    assert mobius(times(I,Y))==mobius(I)*removed
                    total+=1
                    repeated+=int(inverse(Y,I)==None)
    print("mu(IY) expansion, total / overlap",total,repeated)
    # F=I=T in the one-sided notation. Nonzero even with this overlap.
    for eps in (-1,1):
        witnesses=[]
        for Q in monics(2):
            if not mobius(Q) or not rem(Q,3):continue
            hits=[(B,Z) for B in monics(2) if not rem(B,3) for Z in monics(3)
                  if not rem(Z,3) and rem(plus(times(B,Z),1,-eps),Q)==0]
            score=sum(mobius(Z) for B,Z in hits)
            if score:witnesses.append((Q,len(hits),score))
        assert witnesses
        print("n=5, deg B=2, deg Z=3, F=I=T, eps",eps,"nonzero (Q code, hits, signed) first",witnesses[0])
    # Reproduce the exact switch for marked data including powers and incompatible cases.
    # n=6, deg B=2, deg W=1, J=1, H degree 2, x=y=2, deg Z_1=3.
    count=Counter()
    for B,W,H in product(monics(2),monics(1),monics(2)):
        Q=times(B,W)
        invH=inverse(H,Q)
        for eps in (-1,1):
            direct=switched=0
            for A,C in product(monics(2),repeat=2):
                Z,r=divmodf(plus(times(H,times(A,C)),1,eps),Q)
                direct+=int(r==0 and Z in monics(3))
                switched+=int(invH!=None and rem(plus(times(A,C),invH,eps),Q)==0)
            assert direct==switched
            assert R(direct,3**6)==R(3**3*switched,3**4)*R(1,3**(2+1+2))
            count['configurations']+=1
            count['nonunits']+=int(invH==None)
            count['hits at repeated Q']+=direct*int(not mobius(Q))
            count['hits at repeated H']+=direct*int(not mobius(H))
    print("cross switch at fixed B,W,H",dict(count))
    assert min(count.values())>0

def budgets():
    sig=R(1,10**6)
    def exponent(terms):
        lo,hi=linear(terms); a,b=logbounds(729)
        quotients=[c/d for c,d in product([lo,hi],[a,b])]
        return min(quotients),max(quotients)
    def display(name,bounds):
        lo,hi=bounds
        print(name,"interval /10^12",lo*10**12//1,-((-hi*10**12)//1))
    t=R(3,5)+sig
    bounds=exponent([(sig,729),(t,2),(1+t,R(4,3)),(t-1,9)])
    display("one-side progression max",bounds)
    assert bounds[1]<-R(4096,10**7)
    for k,(l,m) in enumerate([(527,527),(600,479),(600,600),(550,550)]):
        margins=[999995-1000*(l+m),999990-1000*(l-320)-1500*m,999990-1000*(m-280)-1500*l]
        if k<3:assert expected[k].endswith(str(margins))
        print("original margins per million",l,m,margins)
    # log g is natural, no division by log q.
    x,y=R(68,100),R(72,100)
    g=[(x-1,27)]
    for c,s in ((x,1-y),(1+x,1-x)):g.extend([(c,c),(-s,s),(s-c,c-s)])
    bounds=linear(g)
    display("g(.68,.72)",bounds)
    assert bounds[0]>R(224,1000) and x>R(16501,20000)*y and x+y<R(63,40)
    assert (R(1,4)+R(6,1000))*(1+R(1,10**36))<R(1,2)
    for radius in (sig,sig/2):
        t=R(55,100)+radius; a=R(32,100)-radius; b=R(45,100)-radius
        u,v=R(11,23),R(11,10)
        bounds=exponent([(t,u+v+2*u*v),(-a,u),(-b,v),(t-a-b,27)])
        display("new bivariate cost at .55, radius "+str(radius),bounds)
        if radius==sig:assert bounds[0]>0
        else:assert bounds[1]<-R(74,10**8)
    # Uniform univariate variant h/t >= .417 using 5/7.
    bounds=exponent([(1,R(24,7)),(-R(417,1000),R(135,7))])
    display("coarse bivariate bound per t",bounds)
    assert bounds[1]<-R(28,10**5)

if __name__=="__main__":
    budgets(); invcheck(); paired(); convolution(); trace_test()
    print("PASS. Counts and formal checks are finite. No decay inferred.")
