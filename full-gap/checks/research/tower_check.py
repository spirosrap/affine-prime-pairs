"""Independent verification of the reported F9 certificate directly in F729.
Uses the checked field tables from counterexample.py. No search for the certificate.
"""
from counterexample import Q,plus,neg,times
ii=next(x for x in range(Q) if times[x][x]==neg[1])
def lift(h):return tuple(plus[x%3][times[ii][x//3]] for x in h)
def trim(a):
    while a and not a[-1]:a=a[:-1]
    return tuple(a)
def dif(a,b):
    return trim([plus[(a[i] if i<len(a) else 0)][neg[b[i] if i<len(b) else 0]] for i in range(max(len(a),len(b)))])
def mul(a,b):
    cs=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):cs[i+j]=plus[cs[i+j]][times[x][y]]
    return trim(cs)
def rem(a,b):
    v=times[b[-1]].index(1)
    while len(a)>=len(b):
        a=dif(a,(0,)*(len(a)-len(b))+mul((times[a[-1]][v],),b))
    return a
def gcd(a,b):
    while b:a,b=b,rem(a,b)
    return a
def power(a,n,m):
    ans=(1,)
    while n:
        if n&1:ans=rem(mul(ans,a),m)
        a=rem(mul(a,a),m);n//=2
    return ans
def check(f):
    d=len(f)-1;assert d in (2,4,8,16)
    T=(0,1)
    assert power(T,Q**d,f)==T and len(gcd(dif(power(T,Q**(d//2),f),T),f))==1
    assert times[f[0]].count(0)==1
    assert not any(times[t][t]==f[0] for t in range(Q))
def subst(f,m):
    return tuple(x for a in f for x in ([a]+[0]*(m-1)))[:m*(len(f)-1)+1]
p=lift([4,6,7,6,1])
f1=[4,0,1]
data=[
 ('square',[0,4,1],[6,1,1],[f1,f1]),
 ('prime',[0,1,1],[8,8,1],[[5,6,4,2,1]]),
 ('partner',[0,7,1],[4,5,1],[[7,3,4,2,1]]),
 ('pair',[1,6,1],[2,7,1],[[5,1,1],[7,7,1]]),
 ('otherpair',[7,2,1],[3,3,1],[[5,2,1],[7,3,1]])]
print('image of i in F729',ii)
for m in (1,2,4):
    P=subst(p,m);check(P)
    hs=[];bs=[]
    for label,b,a,fs in data:
        B=subst(lift(b),m);A=subst(lift(a),m)
        H=(1,)
        for f in fs:
            z=subst(lift(f),m);check(z);H=mul(H,z)
        assert dif(mul(B,P),mul(A,H))==(1,)
        assert B not in bs and all(len(gcd(H,K))==1 for K in hs)
        bs.append(B);hs.append(H)
    print('verified m',m,'n',6*m,'P degree',4*m,'five determinant equations, disjoint H supports')
print('Finite Frobenius and gcd checks pass. Infinite lifting uses the norm argument in the note.')
