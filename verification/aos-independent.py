from fractions import Fraction as F
from itertools import product, combinations
from math import comb

M,T=4,5
fixed=bernoulli=0
for bad in range(1,M):
    a=F(bad,M)
    for k in range(T+1):
        total=0
        for S in combinations(range(T), k):
            for word in product(range(M),repeat=T):
                total+=all(word[j]>=bad for j in S)
        assert F(total,comb(T,k)*M**T)==(1-a)**k
        fixed+=1
    for p in (F(1,4), F(1,2), F(3,4)):
        w=F()
        for mask in product((False,True),repeat=T):
            k=sum(mask)
            z=sum(all(not mark or slot>=bad for mark,slot in zip(mask,word))
                  for word in product(range(M),repeat=T))
            w+=p**k*(1-p)**(T-k)*F(z,M**T)
        assert w==(1-p*a)**T
        bernoulli+=1
# For one witnessed level-i edge, the two sample histograms differ even
# when observed lower-level events are compensated by the slot swap.
def e(u,v): return tuple(sorted((u,v)))
x,y,z,lower=0,1,2,3
sample=[e(x,z),e(x,lower),e(y,lower),e(x,z)]
new=list(sample)
new[0]=new[3]=e(y,z)
assert sorted(sample)!=sorted(new)
print(f'{fixed} fixed-size counts, {bernoulli} Bernoulli mixtures, and 1 multiset witness verified.')
