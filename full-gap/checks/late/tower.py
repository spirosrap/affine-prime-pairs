"""Search auxiliary F_9 certificate. F_9=F_3[i], i^2=-1.
An entry a+3b encodes a+bi. Polynomials listed constant first.
All checks deterministic. Only the base is searched. See conditional.md for the lifting proof.
"""
from itertools import product
from functools import lru_cache
def add(a,b):return (a%3+b%3)%3+3*((a//3+b//3)%3)
def mul(a,b):
    x,y=a%3,a//3
    z,w=b%3,b//3
    return (x*z-y*w)%3+3*((x*w+y*z)%3)
F=range(9)
pl=[[add(a,b) for b in F] for a in F]
ti=[[mul(a,b) for b in F] for a in F]
neg=ti[2]
ns=set(F)-{mul(a,a) for a in F}
def mon(m):
    for h in product(F,repeat=m):yield h+(1,)
def times(x,y):
    a=[0]*(len(x)+len(y)-1)
    for i,v in enumerate(x):
        for j,w in enumerate(y):a[i+j]=pl[a[i+j]][ti[v][w]]
    return tuple(a)
def shift(x,c):return (pl[x[0]][c],)+x[1:]
def div(x,y):
    assert y[-1]==1
    a=list(x)
    q=[0]*(1+len(x)-len(y))
    for i in reversed(range(len(q))):
        b=a.pop()
        q[i]=b
        for j,v in enumerate(y[:-1]):a[i+j]=pl[a[i+j]][ti[neg[b]][v]]
    return tuple(q),tuple(a)
def quot(x,y):
    q,r=div(x,y)
    return None if any(r) else q
@lru_cache(None)
def prime(x):
    return len(x)>1 and all(quot(x,h) is None for j in range(1,(len(x)-1)//2+1) for h in mon(j))
small=[h for h in mon(2) if prime(h) and h[0] in ns]
def locate():
    for h in small:
        for a in mon(2):
            y=shift(times(a,times(h,h)),1)
            for b in mon(2):
                p=quot(y,b)
                if not p or p[0] not in ns or not prime(p):continue
                out={'square':(b,a,(h,h))}
                for j in mon(2):
                    if j==b:continue
                    x=shift(times(j,p),2)
                    good=[f for f in small if quot(x,f)]
                    if len(good)>=2 and 'otherpair' not in out:
                        out['otherpair' if 'pair' in out else 'pair']=(j,quot(x,times(*good[:2])),tuple(good[:2]))
                    if 'partner' not in out:
                        for c in mon(2):
                            f=quot(x,c)
                            if f and f[0] in ns and prime(f):
                                out['partner' if 'prime' in out else 'prime']=(j,c,(f,))
                                break
                    if len(out)==5:return p,out
    raise ValueError("certificate not found")
def main():
    p,out=locate()
    print('nonsquares',sorted(ns),'P',p)
    assert prime(p) and p[0] in ns
    assert len({j for j,a,f in out.values()})==5
    for label,(j,a,fs) in out.items():
        h=(1,)
        for f in fs:
            assert prime(f) and f[0] in ns
            h=times(h,f)
        assert len(h)==5 and times(a,h)==shift(times(j,p),2)
        for other,(_,_,gs) in out.items():
            if label!=other:assert set(fs).isdisjoint(gs)
        print(label,'B',j,'A',a,'marked',fs,'H',h)
    print('Exact base identities verified in F9. Lifting requires the proof.')
if __name__=='__main__':main()
