"""Independent checks of local complete sums, masks, admissible factor selection, and ranges."""
import runpy
globals().update({k:v for k,v in runpy.run_path("check_moments.py").items() if not k.startswith('_')})
assert __debug__
def klo():
    counts=Counter();extras=Counter()
    nonprim=onezero=bothzero=0
    for M in [x for d in (1,2,3) for x in monics(d)]+[81,100, times(9,times(4,4))]:
        d=deg(M)
        if d==4:assert M in (81,100,times(9,times(4,4)))
        ps=[f for f in divisors(M) if prime(f)]
        pattern=[]
        for p in ps:
            m=M;l=0
            while not rem(m,p):l+=1;m=divide(m,p)
            pattern.append(l)
        shape=tuple(sorted(pattern,reverse=True))
        assert sum(deg(p)*l for p,l in zip(ps,pattern))==d
        rows=range(3**d)
        pairs=[(z,inverse(z,M)) for z in rows if unit(z,M)]
        # tables use the coefficient of T^(m-1) in remainder mod M
        freq={a:[phase(times(a,x),M) for x in rows] for a in rows}
        for a,b in product(rows,repeat=2):
            z=[0,0,0]
            for x,y in pairs:z[(freq[a][x]+freq[b][y])%3]+=1
            energy=norm2(z)
            g=gcd(M,gcd(a,b)) if a or b else M
            assert energy<=4**len(ps)*3**(d+deg(g))
            if not (a or b):assert energy==len(pairs)**2
            if d<=3:
                nonprim+=g>1;onezero+=(a==0)^(b==0);bothzero+=not (a or b)
                counts[shape]+=1
            else:extras[shape]+=1
    print('Klo sums through degree 3',sum(counts.values()),sorted(counts.items()),'common power',nonprim,'one zero',onezero,'two zero',bothzero)
    print('auxiliary degree 4',sum(extras.values()),sorted(extras.items()))
def allocate(W,Y,Z):
    I=gcd(W,Y);S=divide(W,I)
    J=gcd(S,Z);K=divide(S,J)
    assert unit(divide(Y,I),S) and unit(divide(Z,J),K)
    return I,J,K
def partition():
    bad=tot=0
    for W,Y,Z,U in product(monics(2),monics(2),monics(1),monics(1)):
        I,J,K=allocate(W,Y,Z)
        real=not rem(times(times(Y,Z),U),W)
        assert real==(not rem(U,K))
        bad+=real and not(unit(Y,times(J,K)) and unit(Z,K))
        tot+=1
    print('allocation',tot,'failures',bad)
    assert bad==48 and allocate(9,times(3,4),3)==(3,3,1)
    assert mobius(times(3,4))*mobius(3)==-1
def select(a,y,z,rule):
    if rule<8:
        v=1
        for ix,t in enumerate((a,y,z)):
            if (rule>>ix)&1:v=times(v,t)
        return v
    M=times(a,y)
    if rule==9:M=times(M,z)
    return next((d for d in divisors(M) if deg(d)==1),None)
def mask():
    # X=A Y Z H0, first lengths 1,2,1,2. H'=X' is a valid fixed partner.
    # Use arbitrary cuts for testing the grouping and both centers.
    s,u=4,2;tot=unequal=nonzero=0; Ichecks=Counter()
    for eps in (1,2):
        for P in [81,83,91,97]:
            Xs=[plus(times(P,B),eps,-1) for B in monics(u)]
            for hp in [Xs[0],Xs[-1]]:
                assert unit(P,hp)
                for rule in range(10):
                    for mask in [0,1]:
                        def gamma(t):return int(t==1) if not mask else (-1)**deg(t)
                        def coef(w):return sum(mobius(e)*gamma(divide(w,e)) for e in divisors(w))
                        raw=ctr=0;group=Counter()
                        for A,Y,Z in product(monics(1),monics(2),monics(1)):
                            D=select(A,Y,Z,rule)
                            if D is None:continue
                            M=times(A,times(Y,Z)); wt=mobius(Y)*mobius(Z)
                            for x in Xs:
                                if not rem(x,M):raw+=wt*gamma(gcd(divide(x,A),hp))
                            if unit(M,P):
                                ctr+=wt*sum(gamma(gcd(times(times(Y,Z),h0),hp)) for h0 in monics(2))
                            for W in divisors(hp):
                                I,J,K=allocate(W,Y,Z)
                                if deg(K)>2:continue
                                L=times(divide(M,D),K)
                                group[D,L]+=wt*coef(W)
                        via=full=0
                        for (D,L),wt in group.items():
                            dl=times(D,L)
                            via+=wt*sum(not rem(x,dl) for x in Xs)
                            full+=wt*int(unit(dl,P))*3**(6-deg(dl))
                        assert raw==via and ctr==full
                        tot+=1;unequal+=raw*3**4!=ctr;nonzero+=int(bool(ctr))
                        Ichecks[rule]+=1
    print('partner computations',tot,'raw grouped equality, uniform cofactor center equality, nonzero centers',nonzero,'finite raw differs from center',unequal,'by selection',dict(Ichecks))
def bounds():
    def e(x,y):
        seq=[(x-1,27)]
        for a,b in ((x,1-y),(1+x,1-x)):
            seq.extend([(a,a),(-b,b),(b-a,a-b)])
        return linear(seq)
    for r,s,i,j in [(730,610,115,116),(730,610,118,118),(731,610,116,135),(731,610,125,126),(680,720,100,100),(720,680,100,100)]:
        a,u=1000-r,1000-s
        m=a+i+j
        U=R(r-501,2)
        low=6*m-2*(1000+u)
        good=[]
        for k in sorted({0,a,i,j,a+i,a+j,i+j,m}):
            if u<=m<s and k<u and k>low:good.append((k,R(k-low,2)))
        print('n=1000 r,s,i,j',r,s,i,j,'m',m,'both high',min(i,j)>U,'unbuffered k strictly between',low,u,'passing subset k, margin',good)
        x,y=sorted([R(r,1000),R(s,1000)])
        lo,hi=e(x,y)
        assert lo>0 and x>R(16501,20000)*y and x+y<R(1575,1000) and x>R(3,5)
        assert y<R(10500,12167)
        print('transfer g times 1e9 between',int(lo*10**9),int(hi*10**9)+1,'marked f',R(r-730,1000))
    assert 1000+390-3*506+R(270,2)==7 and R(369-340,2)==R(29,2)
    assert 1200+1+R(255+127,2)-1700==-308 and 511-600==-89
if __name__=='__main__':
    klo(); partition(); mask(); bounds()
    print('PASS finite checks. Coefficient grouping only, no limiting assertion.')
