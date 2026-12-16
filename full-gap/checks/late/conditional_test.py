"""Exact F3 test of a two-mark conditional comparison. No imports from the checked package."""
import runpy
globals().update({k:v for k,v in runpy.run_path('independent.py').items() if not k.startswith('_')})
@lru_cache(None)
def pgcd(a,b):
    while b:
        if deg(a)<deg(b):a,b=b,a
        if not b:break
        a,b=b,rem(a,b)
    return a if a//3**deg(a)==1 else times(2,a)
def rel(a,b):return pgcd(a,b)==1
def quotient(x,y):
    z,r=divmodf(x,y)
    assert not r
    return z
def factor(x):
    for i in range(1,deg(x)//2+1):
        for d in monics(i):
            while rem(x,d)==0:
                x=quotient(x,d)
                yield d
    if x!=1:yield x
def radical_subsets(h):
    data=[(1,1)]
    for g in set(factor(h)):data+=[(times(d,g),-m) for d,m in data]
    return data
def unit(m,p):
    return sum((R(w,3**deg(d)) for d,w in radical_subsets(p) if deg(d)<=m),R(0))
def pairmark(x,y,p,b,h):
    # arbitrary sign depending on first mark, P and partner. Second sign stays Mobius.
    return (-1)**((x+p+b+h)%2)*mobius(y)
def chosen(p,n,r,bs):
    # all B are averaged. Choose a partner independently of each B.
    for b in bs:
        for h in hits(p,b,n,r):
            if len(list(factor(h)))>=2:return b,h
def block(p,bp,hp,n,s,r,i,j):
    u=n-s
    a=n-r
    bs=monics(u)
    both=Counter()
    for x,y in product(monics(i),monics(j)):
        both[times(x,y)]+=pairmark(x,y,p,bp,hp)
    assert any(v>0 for v in both.values()) and any(v<0 for v in both.values())
    raw=0
    for b in bs:
        for h in hits(p,b,n,r):
            if rel(h,hp):
                raw+=sum(c for d,c in both.items() if rem(h,d)==0)
    raw=R(raw,3**u)
    repaired=wrong=hit=short=0
    for d,c in both.items():
        if not rel(d,hp):continue
        for w,m in radical_subsets(hp):
            l=times(w,d)
            if deg(l)>r:continue
            if rel(p,l):
                repaired+=c*m*R(1,3**deg(l))*unit(r-deg(l),p)
                wrong+=c*m*R(1,3**deg(l))*unit(a,p)
            count=0
            for b in bs:
                z=plus(times(p,b),1,-1)
                if rem(z,l)==0:
                    zz=quotient(z,l)
                    count+=sum(not rem(zz,aa) for aa in monics(a))
            hit+=c*m*R(count,3**u)
        if rel(p,d):short+=c*R(1,3**(i+j))*unit(r-i-j,times(p,hp))
    assert raw==hit and short==repaired
    # Count the monic center from scratch by writing H=d*C, with every marking.
    center=R(sum(c for d,c in both.items() if rel(d,times(p,hp))
                 for z in monics(r-i-j) if rel(z,times(p,hp))),3**r)
    assert center==short
    return raw,center,wrong
def main():
    assert __debug__
    for n,s,r,i,j in [(11,7,9,1,2),(10,7,8,1,2)]:
        support=(n,s,r,i,j)
        out=[]
        for p in list(monics(s))[:14]:
            chosen_block=chosen(p,n,r,monics(n-s))
            if not chosen_block:continue
            b,h=chosen_block
            row=block(p,b,h,n,s,r,i,j)
            out.append((p,b,h,row))
        assert len(out)>5
        print('n,s,r,i,j',support,'blocks',len(out),'different finite centers',sum(v[1]!=v[2] for *_,v in out))
        p,b,h,v=next(z for z in out if z[3][0] and z[3][1]!=z[3][2])
        print('P,Bprime,Hprime',enc(p),enc(b),enc(h),'raw conditional hit, uniform H center, switched p_a terms',*v)
    print('All exact identities matched. The marks test a prescribed pair of degrees, not a growing cutoff.')
if __name__=='__main__':main()
