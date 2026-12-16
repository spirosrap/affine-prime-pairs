"""Finite F3 verification of the simultaneous class, CRT dimensions and Kloosterman bounds.
Uses exact rational arithmetic and the cyclotomic basis 1,zeta_3. No float tolerances.
"""
from check_center import (q,V,mon,div,mul,add,sc,sub,inv,gcd,cop,one,deg,norm,phi,
                          R,idx,energy,ord3,Counter,lru_cache,factors,split,mu)
from itertools import product
def lcm(A,B):return mul(A,div(B,gcd(A,B))[0])
def Zcrt(B,Bp,M1,M2,M):
    G=gcd(M1,M2)
    Q1=div(M1,G)[0];Q2=div(M2,G)[0]
    w,rem=div(sub(Bp,B),G)
    assert not rem
    t=() if Q2==one else div(mul(w,inv(Q1,Q2)),Q2)[1]
    z=div(add(B,mul(M1,t)),M)[1]
    assert div(sub(z,B),M1)[1]==div(sub(z,Bp),M2)[1]==()
    return z
def hit(Z,M,s,eps):
    if not cop(Z,M):return R(0)
    if s>=deg(M):return R(1,norm(M))
    C=sc(inv(Z,M),eps)
    return R(int(deg(C)==s and C[-1]==1),q**s)
@lru_cache(None)
def affinecheck(M,Zs,s,eps):
    m=deg(M)
    unit=R(sum(cop(Z,M) for Z in Zs),len(Zs))
    exact=R(sum(hit(Z,M,s,eps) for Z in Zs)*norm(M),len(Zs))
    k=0;bad=False
    if m<=s:assert exact==unit
    else:
        for wrong in [False,True]:
            cnt=Counter()
            for Z in Zs:
                if not cop(Z,M):continue
                offset=sc(inv(Z,M),-eps)
                if not wrong:offset=add((0,)*s+one,offset)
                for W in V(m-s):cnt[idx(W,offset,M)]+=R(1,len(Zs))
            x,y=ord3(cnt)
            assert not y
            if wrong:bad=(x!=exact)
            else:assert x==exact
        k=1
    return k,int(bad)
def joint(s,u,k,a,eps):
    assert u<=a+k<=s and k<=u
    v=u-k
    diagnostics=Counter()
    for D in mon(k):
        w={A:(-1)**sum(A) for A in mon(a)}
        DA={A:mul(D,A) for A in mon(a)}
        direct=Counter();mixed=center=0
        for P in mon(s):
            row=Counter()
            for B in mon(u):
                X=sub(mul(B,P),sc(one,eps))
                for A in w:
                    if not div(X,DA[A])[1]:row[A]+=1
            scalar=sum(w[A]*row[A] for A in w)
            c=sum(w[A] for A in w if cop(P,DA[A]))
            mixed+=R(c*scalar*q**k,q**(s+u+a))
            center+=R(c*c,q**(s+2*a))
            for A,C in product(w,w):direct[A,C]+=R(row[A]*row[C]*q**(2*k),q**(2*u+s))
        expected=R(0);crt=R(0);target=R(0)
        for A,C in product(w,w):
            MA,MC=DA[A],DA[C]
            M=lcm(MA,MC);G=gcd(A,C);ell=deg(G)
            m=deg(M)
            assert m==k+2*a-ell and gcd(MA,MC)==mul(G,D)
            assert M==mul(D,lcm(A,C))
            if not cop(D,mul(A,C)):diagnostics['overlap']+=1
            if len(set(factors(M)))<len(factors(M)):diagnostics['repeated']+=1
            diagnostics['ell'+('<v' if ell<v else '=v' if ell==v else '>v')]+=1
            image=set()
            for B,W in product(mon(u),V(v)):
                Bp=add(B,mul(D,W))
                if div(W,G)[1]:
                    assert div(sub(Bp,B),gcd(MA,MC))[1]
                    continue
                Z=Zcrt(B,Bp,MA,MC,M)
                assert Z not in image
                image.add(Z)
            assert len(image)==q**(u+v-min(v,ell))
            phased,err=affinecheck(M,tuple(sorted(image)),s,eps)
            diagnostics['incomplete']+=phased;diagnostics['phase_omission']+=err
            e=R(q**k,q**min(v,ell))*R(sum(hit(Z,M,s,eps) for Z in image),len(image))
            assert e==direct[A,C]
            if ell<=v:
                assert R(q**k,q**(ell+m))==R(1,q**(2*a))
                assert 2*(3*R(m,2)-s-u-v+ell)==6*a+5*k-2*(s+2*u)-ell
            crt+=w[A]*w[C]*e
            expected+=w[A]*w[C]*direct[A,C]
            target+=w[A]*w[C]*phi(M)/norm(M)/q**(2*a)
        assert crt==expected and expected-2*mixed+center>=0
        if D==mon(k)[0]:
            print('test',s,u,k,a,eps,'first D: T2 TC C2 continuum variance',expected,mixed,center,target,expected-2*mixed+center)
    print('  diagnostics',sorted(diagnostics.items()))
def klotest():
    counts=Counter()
    for d in (1,2,3):
        for M in mon(d):
            cs=Counter(factors(M))
            typ=tuple(sorted(cs.values(),reverse=True))
            units=[z for z in V(d) if cop(z,M)]
            phase={x:{y:idx(x,y,M) for y in units} for x in V(d)}
            for a,b in product(V(d),repeat=2):
                cnt=Counter((phase[a][z]+phase[b][inv(z,M)])%q for z in units)
                a2=energy(ord3(cnt))
                assert a2<=4**len(cs)*norm(M)*norm(gcd(gcd(a,M),b))
                counts[typ]+=1
    print('complete Kloosterman by prime-power pattern',sorted(counts.items()))
def partition():
    counts=Counter()
    for W,Y,Z,R0 in product(mon(2),mon(2),mon(1),mon(1)):
        ok=not div(mul(mul(Y,Z),R0),W)[1]
        acc=wrong=0
        for I,H in split(W):
            Y0,t=div(Y,I)
            if t:continue
            for J,K in split(H):
                Z0,t=div(Z,J)
                if t or div(R0,K)[1]:continue
                acc+=cop(Y0,H) and cop(Z0,K)
                wrong+=cop(Y,H) and cop(Z,K)
        assert acc==int(ok)
        counts['cases']+=1
        counts['wrong using full Y,Z']+=int(wrong!=acc)
    assert counts['wrong using full Y,Z']
    print('gcd allocation',sorted(counts.items()))
def margins():
    for a,u,k,slack in [(270,390,231,R(5,2)),(231,390,270,22),(236,390,270,7),(320,280,200,-180)]:
        assert 1000+u-3*a-R(5,2)*k==slack
    assert max(1000+280-3*520+R(k,2) for k in range(281))==-140
    print('margins PASS')
if __name__=='__main__':
    margins();klotest();partition()
    for case in [(3,2,0,2),(3,2,1,1),(3,2,1,2),(4,2,2,2),(4,3,2,2)]:
        for sign in (1,-1):joint(*case,sign)
    print('PASS. Finite identities only.')
