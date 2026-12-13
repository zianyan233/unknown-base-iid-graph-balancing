"""Exact offline optimum by augmenting paths; heavy traces by independent mixture counts."""
from collections import Counter
from itertools import combinations_with_replacement, product
from fractions import Fraction as F
from math import comb, factorial, prod
import json

if not __debug__:
    raise RuntimeError("Enable assertions; do not pass -O.")

def orientation(edges,n,b):
    # Left jobs, right b clones per vertex. A successful matching certifies OPT<=b.
    A=[[k+b*v for v in e for k in range(b)] for e in edges]
    match=[None]*(n*b)
    def aug(j):
        for i in A[j]:
            if i in seen: continue
            seen.add(i)
            if match[i] is None or aug(match[i]):
                match[i]=j; return True
        return False
    for j in range(len(edges)):
        seen=set()
        if not aug(j): return False
    assert sorted(j for j in match if j is not None)==list(range(len(edges)))
    return True

def cycles(edges, n):
    # Enumerate triangle and quadrilateral traces only: at most two possible
    # heavy lower endpoints, at most two circuit edges charged to each.
    tails=Counter(y for x,y in edges)
    HF={(x,y) for x,y in edges if tails[y]>=4}
    low={y for x,y in HF}
    assert len(low)<=2
    if len(low)<2: return []
    a,b=sorted(low)
    upper={x for x,y in HF if y==a} & {x for x,y in HF if y==b}
    triples=[(a,b,x) for x in upper if (b,a) in HF]
    quads=[(a,x,b,y) for x in upper for y in upper if x<y]
    return triples+quads

def offline():
    n=6; T=10
    slots=[(x,y) for y in range(2) for x in range(y+1,n)]
    S=len(slots)
    subsets=[[i for i,(x,y) in enumerate(slots) if mask&(1<<x) and mask&(1<<y)]
             for mask in range(1,1<<n)]
    total=0
    hist=Counter()
    sums=Counter()
    for z in combinations_with_replacement(range(S),T):
        counts=Counter(z)
        mult=factorial(T)//prod(factorial(d) for d in counts.values())
        edges=[slots[j] for j in z]
        # Evaluate the Hall lower bound for every vertex subset and verify attainability.
        lower=max((sum(counts[j] for j in idx)+m.bit_count()-1)//m.bit_count()
                  for m,idx in enumerate(subsets,1))
        assert orientation(edges,n,lower)
        support=set(edges)
        R=Counter(x for x,y in edges)
        R.subtract(x for x,y in support)
        repeat_pairs=sum(v*(v-1) for v in R.values())
        circuit_count=len(cycles(support,n))
        assert lower<=5+circuit_count+repeat_pairs
        hist[lower]+=mult
        sums['pair']+=mult*repeat_pairs
        sums['cycles']+=mult*circuit_count
        sums['total']+=mult
        total+=1
    assert total==comb(T+S-1,S-1)
    assert sums['total']==S**T
    fan=Counter(x for x,y in slots)
    cap=sum(F(T**3*x,S**3)+F(T**4*x*x,S**4) for x in fan.values())
    assert F(sums['pair'],S**T)<=cap
    return dict(multisets=total,streams=S**T,opt_histogram=dict(sorted(hist.items())),
                mean_opt=str(F(sum(i*m for i,m in hist.items()),S**T)),
                mean_cycles=str(F(sums['cycles'],S**T)),
                observed_ordered_repeat_pairs=str(F(sums['pair'],S**T)),repeat_cap=str(cap))

def mixture():
    n=8; T=9
    slots=[(x,i) for i in range(2) for x in range(2*i+2,n)]
    S=len(slots)
    # Every support of size a has the same number of sequences (onto functions).
    onto=[sum((-1)**(a-j)*comb(a,j)*j**T for j in range(a+1)) for a in range(S+1)]
    assert sum(comb(S,a)*cnt for a,cnt in enumerate(onto))==S**T
    masks=[(tuple(i for i in range(S) if mask>>i&1),onto[mask.bit_count()])
           for mask in range(1<<S) if 8<=mask.bit_count()<=T]
    found=Counter()
    for choices in product(range(2),repeat=S):
        E=[(x,2*i+v) for (x,i),v in zip(slots,choices)]
        assert len(set(E))==S
        for support,mult in masks:
            for cy in cycles([E[i] for i in support],n):
                found[cy]+=mult
    den=2**S*S**T
    assert {len(c) for c in found}=={3,4}
    largest=F(0)
    for c,num in found.items():
        prob=F(num,den)
        charge=F(1)
        for x,y in zip(c,c[1:]+c[:1]):
            i=min(x,y)//2
            charge*= (n-2*(i+1))*F(T,2*S)**2
        assert prob<=charge
        largest=max(largest,prob/charge)
    return dict(graphs=2**S,support_masks=1<<S,worlds=den,cycles_by_length=Counter(map(len,found)),
                largest_probability_charge_ratio=str(largest),
                mean_marked_closed_trails=str(F(sum(v*2*len(c) for c,v in found.items()),den)))
if __name__=='__main__':
    print(json.dumps([offline(),mixture()],indent=2))
