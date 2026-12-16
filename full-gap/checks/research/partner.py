"""Match fixed partner test definitions independently with coefficient tuples.
The table uses constant coefficient first. Python 3.9+.
"""
from check_center import q,mon,mul,sub,one,div,deg,mu,norm,R,cop,factors,prod
from collections import Counter
from functools import lru_cache
def num(A):return sum(c*q**i for i,c in enumerate(A))
def enc(A):return ''.join(map(str,A))
@lru_cache(None)
def ordered(j):return sorted(mon(j),key=num)
def units(m,T):
    if m<0:return R(0)
    z=[(0,1)]
    for p in set(factors(T)):z.extend([(j+deg(p),-v) for j,v in z])
    return sum(R(v,q**j) for j,v in z if j<=m)
def block(n,r,P):
    s=deg(P);u=n-s;a=n-r;i=1;j=2
    rows=[]
    for B in ordered(u):
        X=sub(mul(P,B),one)
        for A in ordered(a):
            H,rem=div(X,A)
            if not rem:rows.append((B,H))
    F,K=next((B,H) for B,H in rows if len(factors(H))>1)
    marks=Counter()
    for Y in ordered(i):
        for Z in ordered(j):
            marks[mul(Y,Z)]+=(-1)**(num(Y)+num(P)+num(F)+num(K))*mu(Z)
    raw=R(sum(w for _,H in rows if cop(H,K) for D,w in marks.items() if not div(H,D)[1]),q**u)
    tests=[(one,1)]
    for p in set(factors(K)):tests += [(mul(W,p),-v) for W,v in tests]
    T=mul(P,K)
    center=sum(R(w,norm(D))*units(r-i-j,T) for D,w in marks.items() if cop(D,T))
    switched=corrected=hit=R(0)
    for D,w in marks.items():
        if not w or not cop(D,K):continue
        for W,v in tests:
            J=mul(D,W)
            if deg(J)>r or not cop(P,J):continue
            c=R(w*v,norm(J))
            switched+=c*units(a,P)
            corrected+=c*units(r-deg(J),P)
            # count the switched complementary A directly
            bcount=0
            for B in ordered(u):
                Q,z=div(sub(mul(P,B),one),J)
                if not z:bcount+=sum(not div(Q,A)[1] for A in ordered(a))
            hit+=R(w*v*bcount,q**u)
    assert raw==hit and center==corrected
    if enc(P)=='01000001' and n==11:
        assert (enc(F),enc(K))==('01001','1112011221')
        assert (raw,center,switched)==(R(-1,81),R(-64,2187),R(-20,729))
    if enc(P)=='22000001' and n==10:
        assert (enc(F),enc(K))==('0001','220022011')
        assert (raw,center,switched)==(R(1,27),R(286,6561),R(32,729))
    print(n,s,r,i,j,enc(P),enc(F),enc(K),raw,hit,center,switched,switched-center,raw-center,sep='\t')
    return center!=switched
if __name__=='__main__':
    print('n\ts\tr\ti\tj\tP\tBprime\tHprime\traw\tswitched_hit\tuniform_center\tswitched_center\tcorrection\traw_minus_uniform')
    for n,r,cnt in [(11,9,6),(10,8,4)]:
        assert sum(block(n,r,P) for P in ordered(7)[:14])==cnt
