"""Exact numerical margins and local determinant flags."""
from itertools import product
from collections import Counter
from fractions import Fraction as F
for q in [3,5,7,11]:
    data=Counter(tuple(x==0 for x in row) for row in product(range(q),repeat=4)
                 if (row[2]*row[3]-row[0]*row[1])%q==1)
    assert sum(data.values())==q**3-q
    for mask in product(range(2),repeat=4):
        h=sum(mask)
        N=sum(v for row,v in data.items() if all(not i or j for i,j in zip(mask,row)))
        pred=1 if h==0 else (0 if any(mask[:2]) and any(mask[2:]) else F(1,(q+1)*q**(h-1)))
        assert F(N,q**3-q)==pred
    print('residue size',q,'total',sum(data.values()),'survival',data[(False,)*4])
for r,s in product([679000,681000],[719000,721000]):
    a=10**6-r
    t=10**6-F(2*(10**6+a-10),5)
    for l1,w1 in product([t-F(1,2),t-F(1,4)],repeat=2):
        assert a+l1-F(3,2)*(10**6-w1)>=F(35,4)
        for l2,w2 in product([99000,101000],[119000,121000]):
            l3=r-l1-l2;w3=s-w1-w2
            assert min(l3,w3)>95000 and max(l3,w3)<140000
    print('r,s per million',r,s,'cap before rounding',str(t))
print('PASS')
