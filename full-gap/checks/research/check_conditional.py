"""Finite exact bilinear Fourier checks including short nonzero residue classes.
Python 3.9, F3 arithmetic in verify_inverse.py, exact cyclotomic pairs in check_center.py.
"""
from check_center import *
from itertools import product
def bilinear(A,S,v,d,b,c,h):
    # d U L+b U+c L+h =0
    assert deg(sub(mul(b,c),mul(d,h)))==0
    a=deg(A)
    def phi0(U,L):
        return add(mul(add(mul(d,U),c),L),add(mul(b,U),h))
    raw={}
    for U in V(a):
        z=int(cop(add(mul(d,U),c),A))
        num=sum(not div(phi0(U,L),A)[1] for L in mon(v))
        raw[U]=R(norm(A)*num,q**v)-z
    changed=0
    if a<=v:assert not any(raw.values())
    allpairs=[]
    for G,_ in split(A):
        j=deg(G);en=0
        for N in V(j):
            if not cop(N,G):continue
            cnt=Counter()
            for Ls,weight in [(mon(v),R(1,q**v)),(V(a),-R(1,norm(A)))]:
                for L in Ls:
                    den=add(mul(d,L),b)
                    if not cop(den,A):continue
                    val=0 if not j else ind(N,mul(add(mul(c,L),h),inv(den,G)),G)
                    cnt[val]+=weight
            coeffs=ord3(cnt)
            assert coeffs==transform(raw,G,N)
            allpairs.append((G,N,coeffs))
            en+=energy(coeffs)
        bound=4*R(q**j,q**v) if j>v else 4*tau(A)**2*R(q**(2*j),q**(2*v))
        assert en<=bound
    for P,p in zip(mon(S),V(S)):
        y=raw[div(P,A)[1]]
        for k,U in enumerate((P,p)):
            x1,x2=map(sum,zip(*(rot(z,ind(N,U,G)) for G,N,z in allpairs)))
            assert not x2
            if k==0:assert x1==y
            else:changed+=int(x1!=y)
    return len(mon(S)),changed
def short():
    # d=1, b=-1, c=0, h=1. J=T-1, v=0. The monic L=1 is excluded.
    J=(2,1)
    assert sum(not div(sub(L,one),J)[1] for L in mon(0))==1
    assert sum(not div(sub(L,one),J)[1] for L in V(1))==1
    print('J=T-1, v=0, j=0. Predicted monic mass 0 (false), observed 1, complete 1/3')
    # Arbitrary q. d=1, b=-T, c=0, h=1. J=T^2+1 over F3. L=T forbidden.
    J=(1,0,1);T=(0,1)
    assert factors(J)==(J,)
    assert [L for L in mon(1) if not div(sub(L,T),J)[1]]==[T]
    print('J=T^2+1 over F3, v=1. Predicted monic mass 0 (false), observed 1/3, complete 1/9')
    # The same issue in the switch of (27): p0=b0=1,D=T,J=T^2+1,L=T in F3.
    assert [L for L in mon(1) if not div(add(mul(T,L),one),J)[1]]==[T]
    print('D=T,p0=b0=1,J=T^2+1, L=T contributes for the switched kernel over F3')
def check_phi():
    cases=power=tot=wrong=0
    for a in [1,2,3]:
        for A in mon(a):
            for v in range(a+1):
                # Include singular leading coefficient modulo the modulus, and d=0.
                for d,b,c,h in [(one,(2,),(),one),(one,(0,2),(),one),
                                  ((0,1),one,one,()),((),(2,),one,(2,1))]:
                    hit,err=bilinear(A,a+1,v,d,b,c,h)
                    tot+=hit;wrong+=err;cases+=1;power+=int(not mu(A))
    print('bilinear cases, repeated, phased successes, missing-phase failures',cases,power,tot,wrong)
    assert wrong
def switch_test(s,u,r,k,eps):
    n=s+u;a=n-r
    S=s-k;v=u-k
    count=same=0
    for P in mon(s):
        for D in mon(k):
            direct=0
            for B in mon(u):
                X=sub(mul(B,P),(eps%q,))
                direct+=sum(deg(H)==r and not div(H,D)[1] for H,_ in split(X))
            if not cop(P,D):assert not direct;continue
            U,p0=div(P,D)
            b0=sc(inv(p0,D),eps) if k else ()
            h,rest=div(sub(mul(p0,b0),(eps%q,)),D)
            assert not rest
            total=0
            for L in mon(v):
                Z=add(mul(P,L),add(mul(b0,U),h))
                X=sub(mul(P,add(b0,mul(D,L))),(eps%q,))
                assert mul(Z,D)==X
                for A in mon(a):
                    if not div(Z,A)[1]:
                        total+=1;same+=int(not cop(A,D))
            assert R(direct,q**u)==R(total,q**(k+v))
            count+=1
    print('fixed divisor switch',s,u,r,k,eps,'unit cases, A-D overlap',count,same)
    return same
if __name__=='__main__':
    short();check_phi()
    assert sum(switch_test(3,2,3,k,eps) for k in [0,1,2] for eps in (1,-1))
    print('PASS. Algebra only.')
