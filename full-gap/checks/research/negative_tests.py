"""Print every input and both values for the two counterexample searches.
All polynomials over F3 are encoded constant coefficient first.
Run python3 -B negative_tests.py > negatives.tsv (in a writable folder).
"""
from check_balanced import (q,mon,mul,deg,div,mu,parts,cop,norm,R,unit,split,one)
from collections import Counter
def enc(X):return ''.join(str(c) for c in X) or '-'
def row(*args):print(*args,sep='\t')
def density():
    # Keep cop(D,PE) fixed in both predictions. Remove only cop(A,E).
    n,s,e,t,d=6,4,1,4,1
    a=n-t
    row('test','n','s','degE','t','degreeD','E','P','D','wrong_ignore_E_in_A',
        'correct_p_a_PE','direct_coprime_density','wrong_differs')
    bad=0
    for E in mon(e):
        for P in mon(s):
            PE=mul(P,E)
            for D in mon(d):
                wrong=R(int(cop(D,PE)),norm(D))*unit(a,P)
                correct=R(int(cop(D,PE)),norm(D))*unit(a,PE)
                actual=R(sum(cop(mul(A,D),PE) for A in mon(a)),q**(a+d))
                assert actual==correct
                bad+=wrong!=actual
                row('density',n,s,e,t,d,enc(E),enc(P),enc(D),wrong,correct,actual,int(wrong!=actual))
    assert bad==216
def tail():
    row('test','t','U','H','mu_H','M_lo','wrong_tail_if_squarefree_only',
        'correct_mu_minus_M','direct_ordered_tail','wrong_differs')
    wrongs=Counter()
    for t in range(1,7):
        for H in mon(t):
            for U in range((t+1)//2):
                lo,hi=parts(H,U)
                wrong=hi if mu(H)!=0 else 0
                correct=mu(H)-lo
                actual=sum(mu(Y)*mu(Z) for Y,B in split(H) for Z,_ in split(B)
                           if min(deg(Y),deg(Z))>U)
                assert actual==correct==hi
                wrongs[wrong!=actual]+=1
                row('tail',t,U,enc(H),mu(H),lo,wrong,correct,actual,int(actual!=wrong))
    assert wrongs==Counter({True:501,False:2643})
if __name__=='__main__':
    assert q==3
    density()
    tail()
