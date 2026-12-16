"""Independent simultaneous-inverse checks. Run python3 -I -B -S check_moments.py.
Use integer-encoded F3 arithmetic. Construct Z by enumerating all residues, with no CRT lifting code.
"""
import runpy
globals().update({k:v for k,v in runpy.run_path('arithmetic.py').items() if not k.startswith('_')})
assert __debug__
q=3
def enc(x):
    return ''.join(str(x//3**j%3) for j in range(deg(x)+1)) or '-'
def unit(a,m):return inverse(a,m) is not None
@lru_cache(None)
def gcd(x,y):
    while y:x,y=y,rem(x,y)
    return x if x//3**deg(x)==1 else times(2,x)
def divide(x,y):
    b,c=divmodf(x,y)
    assert not c
    return b
def lcm(x,y):return times(x,divide(y,gcd(x,y)))
def phi_ratio(m):
    return sum((R(mobius(d),3**deg(d)) for d in divisors(m)),R(0))
def sign(a):return (-1)**sum(map(int,enc(a)))
def weighted(v,w):return sum(t*w[i] for i,t in enumerate(v))
def signature(v,w):
    z=[0,0,0]
    for i,b in enumerate(v):z[w[i]]+=b
    return z
def first(d,u,z):
    r=rem(z,d)
    return plus(r,d) if deg(d)==u else r
def apply(D,s,u,k,a,eps,stats,witness):
    v=u-k; A=list(monics(a)); count=len(A)
    ds=[times(D,x) for x in A]; weights=list(map(sign,A)); qS=3**s; qu=3**u
    cols=[[] for x in A]; units=[[] for x in A]; diagonals=Counter()
    totals=[R(0) for _ in range(5)]; complexnorm=R(0)
    cw=[(i+i//3)%3 for i in range(count)]
    for p in monics(s):
        h=[0]*count
        c=[int(unit(p,d)) for d in ds]
        for b in monics(u):
            x=plus(times(b,p),eps,-1)
            ids=[i for i,d in enumerate(ds) if not rem(x,d)]
            for i in ids:
                h[i]+=1
                for j in ids:diagonals[i,j]+=1
        assert max(h)<=1
        for i in range(count):
            cols[i].append(h[i]);units[i].append(c[i])
        t0=R(weighted(h,weights),3**v)
        c0=R(weighted(c,weights),3**a)
        for jj,x in enumerate([t0*t0,t0*c0,c0*c0,0,(t0-c0)**2]):totals[jj]+=R(x,qS)
        e0=[R(t,3**v)-R(z,3**a) for t,z in zip(h,c)]
        complexnorm+=R(norm2(signature(e0,cw)),qS)
    cm=[R(0)]*3
    for i,j in product(range(count),repeat=2):
        g=gcd(A[i],A[j]);ell=deg(g)
        M=lcm(ds[i],ds[j]);m=deg(M)
        assert gcd(ds[i],ds[j])==times(D,g)
        assert M==times(D,lcm(A[i],A[j])) and m==k+2*a-ell
        stats['pairs']+=1;stats['diag' if i==j else 'off']+=1
        stats['eq' if ell==v else 'gt' if ell>v else 'lt']+=1
        stats['overlap']+=gcd(D,times(A[i],A[j]))!=1
        stats['power']+=mobius(M)==0
        stats['incomplete']+=m>s
        bdim=u+max(0,v-ell)
        image=[]; du=hits=wrong=on_diag=0
        for z in range(3**m):
            b=first(ds[i],u,z);bp=first(ds[j],u,z)
            if b not in monics(u) or bp not in monics(u):continue
            assert not rem(plus(bp,b,-1),times(D,g))
            image.append(z)
            y=inverse(z,M)
            if y is None:continue
            du+=1
            y=times(y,eps)
            yes=3**(s-m) if s>=m else int(y in monics(s))
            hits+=yes
            if b==bp:on_diag+=yes
            if s<m:wrong+=int(deg(y)<s)
        assert len(image)==3**bdim
        stats['omission']+=m>s and wrong!=hits
        actual=sum(t*z for t,z in zip(cols[i],cols[j]))
        assert actual==hits and diagonals[i,j]==on_diag
        assert ell<v or hits==on_diag
        if ell>=v and i!=j and on_diag:stats['offdiag_with_Beq']+=1
        if i!=j and ell<v:stats['Beq_with_ell_lt']+=on_diag
        mean=R(hits,qS*len(image))
        joint=R(actual,qS*3**(2*v))
        assert joint==3**k*mean/3**min(v,ell)
        assert m<=s or 3*m-2*s-2*bdim==6*a+5*k-2*(s+2*u)-ell-2*max(0,ell-v)
        if ell<=v:assert k-ell-m==-2*a
        if m<=s:assert mean*3**m==R(du,len(image))
        elif du:assert abs(mean*3**m-R(du,len(image)))**2<=4**sum(prime(e) for e in divisors(M))*len(divisors(M))**2*R(3**(3*m),3**(2*(s+bdim)))
        if ell>v and hits:
            wrongp=3**k*mean/3**ell
            assert joint!=wrongp
            if 'long gcd' not in witness:witness['long gcd']=(s,u,k,a,eps,enc(D),enc(A[i]),enc(A[j]),str(joint),str(wrongp))
        if m>s and hits!=wrong and 'phase' not in witness:
            witness['phase']=(s,u,k,a,eps,enc(D),enc(A[i]),enc(A[j]),hits,wrong)
        # Independent mixed formula. Expand the coprime part of the partner and count solutions
        # of (I B) P0 = eps mod DA, without using the hit probabilities above.
        mx=0
        for I in divisors(A[j]):
            if not mobius(I) or not unit(I,ds[i]) or deg(I)>s:continue
            length=s-deg(I)
            for b in monics(u):
                y=inverse(times(I,b),ds[i])
                if y is None:continue
                mx+=mobius(I)*(3**(length-a-k) if length>=a+k else int(times(y,eps) in monics(length)))
        assert mx==sum(t*z for t,z in zip(cols[i],units[j]))
        mx=R(mx,qS*3**(v+a))
        cc=sum((mobius(h)*3**(s-deg(h)) for h in divisors(M) if deg(h)<=s),0)
        assert cc==sum(t*z for t,z in zip(units[i],units[j]))
        cc=R(cc,qS*3**(2*a))
        cont=phi_ratio(M)/3**(2*a)
        totals[3]+=cont*weights[i]*weights[j]
        cm[(cw[i]-cw[j])%3]+=joint-2*mx+cc
    assert cm[0]-(cm[1]+cm[2])/2==complexnorm
    assert totals[0]-2*totals[1]+totals[2]==totals[4]
    return totals,complexnorm

def run():
    witness={}; counts=Counter()
    for s,u,k,a in [(3,2,0,2),(3,2,1,1),(3,2,1,2),(4,2,2,2),(4,3,2,2),
                    (2,1,1,0),(3,2,2,0),(2,1,0,3),(2,1,1,2),(3,2,1,3)]:
        for eps in (1,2):
            stats=Counter()
            for D in monics(k):
                tt,complexnorm=apply(D,s,u,k,a,eps,stats,witness)
                if D==3**k:print('case',s,u,k,a,1 if eps==1 else -1,'first D',*tt,'complex variance',complexnorm)
                if a+k>s:
                    for cached in (divmodf,inverse,times):
                        cached.cache_clear()
            print('diagnostics',dict(stats))
            counts+=stats
    print('all cases',dict(counts))
    print('witnesses (s,u,k,a,eps,D,A,A2,correct,wrong)',witness)
    print('PASS independent simultaneous and mixed counts, direct variance and complex weights')
if __name__=='__main__':run()
