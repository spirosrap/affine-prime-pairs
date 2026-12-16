"""Finite checks for balanced.md, standard library only. Run python3 -B check_balanced.py."""
from check_center import (q,mon,V,mul,add,sub,sc,deg,div,split,one,inv,mu,phi,
                          factors,ord3,rough,prod,cop,norm,gcd,tau,R,lru_cache)
from math import comb
from collections import Counter
from itertools import product
@lru_cache(None)
def parts(H,U):
    lo=hi=0
    for D,W in split(H):
        for J,_ in split(W):
            a,b=deg(D),deg(J)
            if max(a,b)<=U:lo-=mu(D)*mu(J)
            if min(a,b)>U:hi+=mu(D)*mu(J)
    assert lo+hi==mu(H)
    return lo,hi
def balance():
    count=nsq=0
    for t in range(1,7):
        for H in mon(t):
            for U in range((t+1)//2):
                lo,hi=parts(H,U)
                if max(map(deg,factors(H)))>t-U:assert hi==0
                nsq+=int(bool(not mu(H) and hi))
                count+=1
    assert nsq
    print('ordered-factor identities',count,'nonzero tails at nonsquarefrees',nsq)
@lru_cache(None)
def unit(m,Y):
    return R(sum(cop(X,Y) for X in mon(m)),q**m)
def switches():
    # Small degree only. The proportions in the two main terms need not coincide.
    n,s,e,t=6,4,1,4
    v=n-s-e;a=n-t
    checks=nonzero=missE=0
    for E in mon(e):
        for P in mon(s):
            PE=mul(P,E)
            for D in mon(1):
                direct=short=main=center=0
                for F in mon(v):
                    X=sub(mul(PE,F),one)
                    direct+=sum(deg(H)==t and not div(H,D)[1] and cop(H,E) for H,_ in split(X))
                    short+=sum(not div(X,mul(A,D))[1] for A in mon(a))
                assert short==direct
                center=R(sum(not div(H,D)[1] and cop(H,PE) for H in mon(t)),q**t)
                main=R(sum(cop(mul(A,D),PE) for A in mon(a)),q**(a+deg(D)))
                diff=R(int(cop(D,PE)),norm(D))*(unit(a,PE)-unit(t-deg(D),PE))
                assert diff==main-center
                wrong=R(int(cop(D,PE)),norm(D))*unit(a,P)
                nonzero+=int(diff!=0);missE+=int(wrong!=main)
                checks+=1
    assert nonzero and missE
    print('complementary switches',checks,'finite density differences',nonzero,'wrong ignoring E',missE)
def selector(X):
    return (-1)**sum(1 for p in set(factors(X)) if deg(p)<2)
def psi(VV):
    return sum(mu(d)*selector(d) for d,_ in split(VV))
def signedAP():
    # A direct count against the two-factor progression, including E,V overlaps.
    s,v=3,1
    ncases=overlap=0
    for E in mon(1):
        for H in mon(2):
            if not mu(H) or not cop(E,H):continue
            direct=sum(mu(P)*selector(P) for P in mon(s) for F in mon(v)
                       if not div(sub(mul(mul(E,P),F),one),H)[1])
            total=0
            for ell in range(s+1):
                for W in mon(ell):
                    coef=psi(W)
                    assert not coef or all(deg(p)<2 for p in factors(W))
                    if not coef or not cop(W,H):continue
                    expected=inv(mul(E,W),H)
                    block=sum(sum(mu(D) for D,_ in split(Y) if deg(D)==s-ell)
                              for Y in mon(v+s-ell) if div(Y,H)[1]==expected)
                    total+=coef*block
                    overlap+=int(bool(block) and not cop(E,W))
            assert direct==total
            ncases+=1
    print('two-factor progression raw identities',ncases,'overlap nonzero',overlap)
    assert overlap
@lru_cache(None)
def weights(X,kind):
    out={}
    for H,_ in split(X):
        if deg(H) not in [4,5]:continue
        lo,hi=parts(H,1)
        w={'mu':mu(H),'tail':hi,'model':lo,'prime':int(len(factors(H))==1)}[kind]
        if w:out[H]=w*(1 if deg(H)==4 else -2)
    return out
def extracted():
    n,s,u=6,4,2
    count=0
    for kind in ('mu','tail'):
        lhs=Counter();rhs=Counter()
        for P in mon(s):
            for B in mon(u):
                X=sub(mul(B,P),one)
                for B2 in mon(u):
                    Y=sub(mul(B2,P),one)
                    for H,x in weights(X,kind).items():
                        for H2,y in weights(Y,kind).items():
                            D=gcd(H,H2)
                            if deg(D)<u:lhs[D,div(P,D)[1]]+=x*y
        for c in range(u):
            for D in mon(c):
                for p0 in V(c):
                    if not cop(p0,D):continue
                    b0=inv(p0,D) if c else ()
                    const,rem=div(sub(mul(p0,b0),one),D)
                    assert not rem
                    for U in mon(s-c):
                        data=[]
                        for F in mon(u-c):
                            Z=add(const,add(add(mul(U,b0),mul(F,p0)),mul(mul(D,F),U)))
                            X=mul(Z,D)
                            assert X==sub(mul(add(p0,mul(D,U)),add(b0,mul(D,F))),one)
                            data.append([(K,weights(X,kind)[mul(D,K)]) for K,_ in split(Z)
                                         if mul(D,K) in weights(X,kind)])
                        for i,L in enumerate(data):
                            for j,L2 in enumerate(data):
                                block=sum(x*y for K,x in L for K2,y in L2 if cop(K,K2))
                                if i==j:assert not block
                                rhs[D,p0]+=block
                    assert R(lhs[D,p0],q**(s+2*u))==R(rhs[D,p0],q**(3*c+s-c+2*(u-c)))
                    count+=1
        print('exact gcd extraction',kind,'raw D=1',lhs[one,()],'all c<u',sum(lhs.values()))
    print('D,p0 blocks',count)
def prime():
    n,s,u,r=6,4,2,4
    primes=[D for D in mon(r) if len(factors(D))==1]
    lam=R(len(primes),q**r)
    moments=Counter()
    for P in mon(s):
        a=Counter()
        for B in mon(u):
            X=sub(mul(B,P),one)
            for D,_ in split(X):
                if deg(D)==r:a[D]+=R(1,q**u)
        W=sum(a[D] for D in primes)
        moments[0]+=W;moments[1]+=(W-lam)**2
        moments[2]+=W**2-sum(a[D]**2 for D in primes)
        for H,x in a.items():
            if not x:continue
            y=sum(a[D] for D in primes if cop(H,D))
            lo,hi=parts(H,1)
            moments[3]+=x*y*lo
            moments[4]+=x*y*hi
            moments[5]+=x*y*mu(H)
    A=[moments[i]/q**s for i in range(6)]
    assert A[0]==lam and A[2]==lam**2+A[1]-lam/q**u and A[5]==A[3]+A[4]
    print('prime mean, variance, distinct-prime, model x prime, tail x prime, mu x prime',*A)
def inequalities():
    # Exact positive bases and rational powers, integer comparisons after clearing denominators.
    Q=729
    assert 2**300000*4**800000*Q**205 < 3**800000*9**200000
    # [ (1+y)^(1+rho) (27y)^-(1-rho)]^.599 * 27^(10^-6) < Q^(-1/200000)
    # Lower cost exact log bounds via 2*atanh, after range reduction by powers of 2.
    def series(x):
        y=(x-1)/(x+1);assert 0<=y<=R(1,3)
        lo=sum(2*y**(2*k+1)/(2*k+1) for k in range(24))
        return lo,lo+2*y**49/(49*(1-y*y))
    def logs(x):
        j=0
        while x>2:x/=2;j+=1
        assert x>=1
        return [a+j*b for a,b in zip(series(x),series(R(2)))]
    rho=R(16501,20000); y=(1-rho)/(2*rho)
    top=R(599,1000)*((1+rho)*logs(1+y)[1]-(1-rho)*logs(27*y)[0])+R(1,10**6)*logs(R(27))[1]
    assert top < -R(767,10**8)*logs(R(Q))[1]
    for a,b in [(1,96),(37,426)]:assert b**b>a**a*(b-a)**(b-a)*27**a
    assert 15+1-32==255+1-272==-16
    assert 8191-8300<-36 and 31-70<-36
    print('strict exponent and degree budgets PASS')
if __name__=='__main__':
    inequalities();balance();switches();signedAP();extracted();prime()
    print('PASS. Exact finite identities and negative controls only.')
