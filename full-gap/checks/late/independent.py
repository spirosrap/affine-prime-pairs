"""Independent F3 arithmetic, exact rational checks. Run python3 -I -S -B independent.py from here."""
from pathlib import Path
import runpy
globals().update({k:v for k,v in runpy.run_path('arithmetic.py').items() if not k.startswith('_')})
assert __debug__
def enc(x):
    return ''.join(str((x//3**i)%3) for i in range(deg(x)+1))
def dec(s):
    return sum(int(c)*3**j for j,c in enumerate(s))
def cop(a,b):return inverse(a,b)!=None

@lru_cache(None)
def parts(h,U):
    # enumerate ordered factorizations via the product and one divisor
    lo=hi=0
    for yz in divisors(h):
        for y in divisors(yz):
            z=divmodf(yz,y)[0]
            w=mobius(y)*mobius(z)
            if max(deg(y),deg(z))<=U:lo-=w
            if min(deg(y),deg(z))>U:hi+=w
    assert lo+hi==mobius(h)
    return lo,hi

def negative():
    dkeys=set(product(monics(1),monics(4),monics(1)))
    hkeys={(t,k,h) for t in range(1,7) for k in range((t+1)//2) for h in monics(t)}
    bad1=bad2=diff=0
    for index,line in enumerate(Path('reruns/negative_tests.txt').read_text().splitlines(),1):
        x=line.split('\t')
        if x[0]=='test':continue
        if x[0]=='density':
            assert list(map(int,x[1:6]))==[6,4,1,4,1]
            e,p,d=map(dec,x[6:9])
            dkeys.remove((e,p,d))
            pe=times(p,e)
            def chosen(m,y):return [enc(a) for a in monics(m) if cop(a,y)]
            true=[enc(a) for a in monics(2) if cop(times(a,d),pe)]
            wrong=R(cop(d,pe)*len(chosen(2,p)),27)
            correct=R(cop(d,pe)*len(chosen(2,pe)),27)
            actual=R(len(true),27)
            center=R(cop(d,pe)*len(chosen(3,pe)),81)
            assert actual==correct
            assert x[9:]==list(map(str,[wrong,correct,actual,int(wrong!=actual)]))
            diff+=actual!=center
            bad1+=actual!=wrong
            if (e,p,d)==(3,82,4):
                print('TSV line',index,line)
                print('A avoiding P',chosen(2,p),'A surviving',true,'second density with 1/|D|',center)
        else:
            assert x[0]=='tail'
            t,k=int(x[1]),int(x[2])
            h=dec(x[3])
            hkeys.remove((t,k,h))
            m=mobius(h)
            lo,hi=parts(h,k)
            wrong=hi if m else 0
            bad2+=wrong!=hi
            assert x[4:]==list(map(str,[m,lo,wrong,m-lo,hi,int(wrong!=hi)]))
            if t==2 and k==0 and h==9:print('TSV line',index,line)
    assert not dkeys and not hkeys and (bad1,bad2,diff)==(216,501,186)
    print('independent matches 729 + 3144, shortcut failures',bad1,bad2,'two finite densities unequal',diff)

@lru_cache(None)
def hits(p,b,n,r):
    x=plus(times(p,b),1,-1)
    return [divmodf(x,a)[0] for a in monics(n-r) if rem(x,a)==0]

def compensation():
    bs=monics(2)
    labels=('mu','M','R','prime','Mcomp','Rsf','Rnonsf')
    def weights(h):
        m=mobius(h)
        l,t=parts(h,1)
        pr=int(prime(h))
        return m,l,t,pr,l+pr,t*bool(m),t*(not m)
    rows=Counter()
    cross=Counter()
    samples=[]
    avg=sq=0
    for p in monics(4):
        z=[(b,h,r,weights(h)) for r in [4,5] for b in bs for h in hits(p,b,6,r)]
        w=R(sum(v[3] for b,h,r,v in z if r==4),9)
        avg+=w
        sq+=w*w
        for bb,hh,rr,ww in z:
            for b,h,r,v in z:
                if not cop(h,hh):continue
                assert b!=bb
                cross[r,rr,'mu']+=v[0]*ww[0]
                cross[r,rr,'R']+=v[2]*ww[2]
                if r!=4 or rr!=4:continue
                for i,y in enumerate(v):
                    for j,y2 in enumerate(ww):rows[i,j]+=y*y2
            if rr==4 and ww[3]:
                selected=[h for b,h,r,v in z if r==4 and cop(h,hh)]
                sums=[sum(weights(h)[i] for h in selected) for i in range(len(labels))]
                samples.append((p,bb,hh,selected,sums))
    avg/=81
    var=sq/81-avg*avg
    scale=3**8
    print('n=6,s=r=4,U=1 prime mean variance',avg,var,'raw matrix scale',scale)
    print(*labels)
    for i,l in enumerate(labels):print(l,*[rows[i,j] for j in range(len(labels))])
    assert R(rows[3,3],scale)==avg*avg+var-avg/9
    for i in range(len(labels)):
        assert rows[i,0]==rows[i,1]+rows[i,2]
        assert rows[i,2]==rows[i,5]+rows[i,6]
        assert rows[i,4]==rows[i,1]+rows[i,3]
    for label in ('mu','R'):
        vals=[cross[r,rr,label] for r,rr in product([4,5],repeat=2)]
        print(label,'r,rprime=44,45,54,55 raw',vals,'weights 1,-2 combined',sum(x*y for x,y in zip(vals,[1,-2,-2,4])))
    print('prime partner blocks',len(samples),'nonzero M sums',sum(bool(v[1]) for *_,v in samples))
    p,b,h,S,z=next(i for i in samples if i[-1][1] and i[-1][6] and i[-1][3])
    print('fixed P,Bprime,Hprime',enc(p),enc(b),enc(h),'H list',list(map(enc,S)),'sums /9',z)

def constants():
    rho=R(16501,20000);y=(1-rho)/(2*rho)
    for name,ts in [
        ('long only',[(R(599,1000)*(1+rho),1+y),(-R(599,1000)*(1-rho),27*y),(R(1,10**6),27)]),
        ('product',[(R(3,5),2),(R(8,5),R(4,3)),(-R(2,5),9)]),
        ('product + ell',[(R(3,5),2),(R(8,5),R(4,3)),(-R(2,5),9),(R(1,10**6),R(27,4))])]:
        lo,hi=linear(ts)
        a,b=logbounds(729)
        print(name,'negative log base 729 between',int(-hi/b*10**12),int(-lo/a*10**12)+1,'times 1e-12')
        assert hi+b/200000<0
    for t,flag in [(R(60084,100000),0),(R(82507,100000),1)]:
        x=(1-t)/(2*t)
        assert 27*x*(1+x)>1 and 27*x/(1+x)>1
        terms=[(R(599,1000)*(1+t),1+x),(R(599,1000)*(t-1),27*x)] if flag else [(t,2),(1+t,1+x),(t-1,27*x)]
        lo,hi=linear(terms+[(R(1,10**6),27*x/(1+x))])
        a,b=logbounds(729)
        assert hi+b/200000<0
        print('extended test',t,'saving between',int(-hi/b*10**12),int(-lo/a*10**12)+1,'times 1e-12')
    for x in [R(1,96),R(37,426)]:
        lo,hi=linear([(-x,x),(x-1,1-x),(-x,27)])
        assert lo>0
        print('derivative entropy at',x,'between',int(lo*10**12),int(hi*10**12)+1,'times 1e-12')
    # A nonempty translated exclusion above the free monic length
    # d=1, b=1, c=0, h=-1, A=T+2, v=j=0, L=1
    assert rem(plus(1,1),5)!=0
    # take b=-1 instead, still determinant 1
    assert rem(plus(1,2),5)==0
    print('v=j=0, b=-1, J=T+2, L=1 is in the forbidden class. Monic mass 1, complete mass 1/3.')

if __name__=='__main__':
    negative()
    compensation()
    constants()
