"""Check posterior symmetry directly on observable prefix atoms, without a swap proof."""
from collections import Counter
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, prod
import json

if not __debug__:
    raise RuntimeError("Enable assertions; do not pass -O.")

def audit(size, buckets, T):
    n = sum(size)
    level = tuple(i for i, s in enumerate(size) for _ in range(s))
    vtx = range(n)
    root = n-1
    D=len(size)-1
    slots = []
    for i,b in enumerate(buckets):
        row=[y for y in vtx if level[y]==i]
        assert len(row)%b==0
        for x in vtx:
            if level[x]>i:
                for j in range(b):
                    slots.append((x, tuple(row[j::b])))
    S=len(slots)
    M=prod(len(ys) for x,ys in slots)
    labels=list(permutations(vtx))
    graph_count=M*len(labels)
    assert graph_count==factorial(n)*M
    total_states=graph_count*S**T
    good=Counter()
    first=Counter()
    loss=Counter()
    exposure=Counter()
    mass=Counter()
    difference=Counter()
    for choices in product(*(ys for x,ys in slots)):
        oriented=tuple((x,y) for (x,_),y in zip(slots,choices))
        assert len(set(frozenset(e) for e in oriented))==S
        visible=[tuple(1<<pi[x] | 1<<pi[y] for x,y in oriented) for pi in labels]
        # Enumerate stopped prefixes only, weighting by the number of free futures.
        for t in range(T):
            w=S**(T-t-1)
            for z in product(range(S),repeat=t+1):
                x,y=oriented[z[-1]]
                if x!=root: continue
                i=level[y]
                old=[oriented[j] for j in z[:-1]]
                if any(a==root and level[b]>=i for a,b in old): continue
                first[i]+=w*len(labels)
                if any(b==y for a,b in old):
                    loss[i]+=w*len(labels)
                    continue
                good[i]+=w*len(labels)
                if any(a in (root,y) for a,b in old):
                    exposure[i]+=w*len(labels)
                for pi,stream in zip(labels,visible):
                    key=(i,tuple(stream[s] for s in z))
                    mass[key]+=w
                    difference[key]+=(w if pi[x]<pi[y] else -w)
    assert all(v==0 for v in difference.values())
    assert sum(mass.values())==sum(good.values())
    for i in range(D):
        high=sum(buckets[i:])
        p0=(1-(1-F(high,S))**T)*F(buckets[i],high)
        assert F(first[i],total_states)==p0
        assert first[i]-loss[i]==good[i]
        # Independent bound directly on collision loss, not assuming budget hypotheses.
        h=sum(size[i+1:])
        m=size[i]//buckets[i]
        assert F(loss[i],total_states)<=F(T*(T-1)//2*buckets[i]*(h-1),S*S*m)
    return dict(size=size,buckets=buckets,T=T,slots=S,raw_worlds=total_states,
                clean_prefix_atoms=len(mass),max_imbalance=max(abs(d) for d in difference.values()),
                clean_probs=[str(F(good[i],total_states)) for i in range(D)],
                collision_loss=[str(F(loss[i],total_states)) for i in range(D)],
                nonempty_history_mass=[str(F(exposure[i],total_states)) for i in range(D)])
if __name__=='__main__':
    print(json.dumps([audit([2,2,1],[1,1],5),audit([2,1,2],[2,1],4),
                      audit([2,1,1,1],[1,1,1],4)],indent=2))
