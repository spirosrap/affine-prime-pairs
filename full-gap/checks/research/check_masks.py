"""Tests the exact expansions in the masked high part. No asymptotic input."""
from check_balanced import *
def masked():
    def lcm(A,B):
        return mul(A,div(B,gcd(A,B))[0])
    Pi=prod_pol(mon(1))
    divisors=lambda H:[D for D,_ in split(H)]
    mobmask=lambda D:mu(D)
    ntests=non=0
    for J,L in [(one,(0,1)),((1,1),one),(one,one)]:
        JL=mul(J,L)
        theta={K:sum(mu(B)*selector(mul(A,JL)) for A,B in split(K)) for K in divisors(Pi)}
        for H in mon(3):
            lo,hi=parts(H,1)
            true=mu(mul(H,JL))*mu(J)*selector(mul(H,JL))
            sep=(lo+hi)*mu(L)*cop(H,JL)*selector(mul(H,JL))
            assert true==sep
            for D in [one,(0,1),(2,1)]:
                direct=lo*cop(H,JL)*selector(mul(H,JL))*(not div(H,D)[1])
                test=0
                for I in divisors(JL):
                    for K in theta:
                        for Y,Z in product([one]+mon(1),repeat=2):
                            M=lcm(lcm(D,I),lcm(K,mul(Y,Z)))
                            if not div(H,M)[1]:test-=mu(I)*theta[K]*mu(Y)*mu(Z)
                assert direct==test
                ntests+=1;non+=int(bool(test))
    assert non
    print('lcm, selector and separated weights',ntests,'nonzero',non)
    # Gcd mask and equivalent divisor expansion, including repeated prime factors.
    checks=0
    for H,K in product(mon(3),repeat=2):
        def gamma(W):return (-1)**deg(W)
        d=gcd(H,K)
        assert sum(mobmask(D) for D in divisors(H) if not div(K,D)[1])==int(d==one)
        assert sum(sum(mu(A)*gamma(B) for A,B in split(D)) for D in divisors(H) if not div(K,D)[1])==gamma(d)
        checks+=1
    print('two masks checked on ordered pairs',checks)
def prod_pol(ps):
    out=one
    for P in ps:out=mul(out,P)
    return out
def center():
    ct=0
    for r in (3,4):
        for P in mon(2):
            for U in (0,1):
                left=sum(R(mu(D),norm(D)) for d in range(U+1) for D in mon(d) if cop(D,P))
                right=R(sum(set(factors(D))<=set(factors(P)) for D in mon(U)),q**U)
                assert left==right
                for D in [one,(0,1),(0,0,1)]:
                    lhs=sum(parts(H,U)[0] for H in mon(r) if cop(P,H) and not div(H,D)[1])
                    rhs=0
                    for Y,Z in product(sum((mon(i) for i in range(U+1)),[]),repeat=2):
                        YZ=mul(Y,Z)
                        M=mul(D,div(YZ,gcd(D,YZ))[0])
                        if not cop(P,M) or deg(M)>r:continue
                        rhs-=mu(Y)*mu(Z)*unit(r-deg(M),P)*q**(r-deg(M))
                    assert lhs==rhs
                    ct+=1
    print('telescoping and exact conditional center comparisons',ct)
if __name__=='__main__':
    masked();center()
    print('PASS. Checks of finite identities only.')
