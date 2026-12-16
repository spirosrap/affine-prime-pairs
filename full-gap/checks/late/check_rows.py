"""Re-derive the 28 rows and split the two displayed corrections degree by degree.
Run within late/ with python3 -I -S -B check_rows.py.
"""
import runpy
from pathlib import Path
from fractions import Fraction as Q
import hashlib
globals().update({k:v for k,v in runpy.run_path('conditional_test.py').items() if not k.startswith('_')})
def check():
    assert __debug__
    header='n s r i j P Bprime Hprime raw switched_hit uniform_center switched_center correction raw_minus_uniform'
    output=['\t'.join(header.split())]
    detail=['n\tP\tD\tI\tj\tb_D\tmu_I\tq^-j_times_weight\tp_a\tp_r-j\tcontribution']
    for n,s,r in [(11,7,9),(10,7,8)]:
        count=0
        for p in list(monics(s))[:14]:
            u=n-s
            bp,hp=chosen(p,n,r,monics(u))
            T,C,S=block(p,bp,hp,n,s,r,1,2)
            count+=(S!=C)
            # An additional calculation straight from (30) with the two full centers.
            marks=Counter()
            for y,z in product(monics(1),monics(2)):
                marks[times(y,z)]+=pairmark(y,z,p,bp,hp)
            delta=Q(0)
            for d,c in sorted(marks.items()):
                if not c or not rel(d,times(p,hp)):continue
                for w,m in sorted(radical_subsets(hp)):
                    j=deg(d)+deg(w)
                    if j>r:continue
                    assert rel(w,p) and rel(d,w)
                    l=Q(c*m,3**j)
                    left=unit(n-r,p)
                    right=unit(r-j,p)
                    x=l*(left-right)
                    delta+=x
                    if (n,enc(p)) in [(11,'01000001'),(10,'22000001')]:
                        detail.append('\t'.join(map(str,[n,enc(p),enc(d),enc(w),j,c,m,l,left,right,x])))
            assert S-C==delta and T-C==(T-S)+delta
            output.append('\t'.join(map(str,[n,s,r,1,2,enc(p),enc(bp),enc(hp),T,T,C,S,delta,T-C])))
            if (n,enc(p)) in [(11,'01000001'),(10,'22000001')]:
                print('n P Bprime Hprime T C S T-S S-C T-C',n,enc(p),enc(bp),enc(hp),T,C,S,T-S,S-C,T-C)
        print(n,'corrected 14, unequal',count)
    data=('\n'.join(output)+'\n').encode()
    assert data==Path('../research/partners.tsv').read_bytes()
    print('all 28 rows identical',hashlib.sha256(data).hexdigest())
    assert Path('correction-terms.tsv').read_text()=='\n'.join(detail)+'\n'
    # Independent nonconstant, short-class test. N=0,1,2 modulo G=T.
    # d=T, b=c=1, h=0, G=T, J=T^2+1.
    # At L=T the denominator T^2+1 is a unit modulo G and 0 modulo J.
    T=3
    J=10
    G=T
    A=times(G,J)
    v=1
    assert prime(J) and prime(G) and rel(G,J)
    chosenLs=[L for L in monics(v) if not rem(plus(times(T,L),1),J) and rel(plus(times(T,L),1),G)]
    full=[L for L in range(3**deg(A)) if not rem(plus(times(T,L),1),J) and rel(plus(times(T,L),1),G)]
    assert chosenLs==[T] and len(full)==3
    def energy(entries,n):
        val=0
        for v1 in range(3):
            z=[0,0,0]
            for L in entries:
                w=times(L,inverse(plus(times(T,L),1),G))
                z[phase(times(v1,w),G)]+=1
            val+=Q(norm2(z),n*n)
        return val
    assert energy(chosenLs,3)==Q(1,3) and energy(full,27)==Q(1,81)
    print('j=v=1,l=2, monic mass 1/3, full mass 1/9, selected vector energies',energy(chosenLs,3),energy(full,27))
    print('PASS exact arithmetic')
if __name__=='__main__':check()
