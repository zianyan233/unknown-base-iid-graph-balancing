"""Exact checks for three failed transfers, not a proof of an AOS bound.

The occupancy checks use small synthetic alphabets. The dense-edge check
uses the paper's actual parameters. The orbit calculation uses the third
construction. Run with Python 3.10+ without -O.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod
import json

if not __debug__:
    raise RuntimeError("Assertions are required; omit -O.")


def occupancy():
    # b/T = 2h/M. The positions remain independent uniform letters
    # even when the subset of marked positions has fixed cardinality.
    nb = nf = 0
    for M,T,h in ((4,5,1), (4,5,2), (6,4,2), (6,4,3)):
        A,B = set(range(h)),set(range(h,2*h))
        s,a = F(h,M),F(2*h-1,M)
        good = [{} for _ in range(2)]
        for k in range(T+1):
            ways = [0,0]
            for S in combinations(range(T),k):
                for seq in product(range(M),repeat=T):
                    seen = {seq[i] for i in S}
                    # Some target y could avoid the same-level witness
                    # iff the sample meets at most one slot of the group.
                    choices = [t for t in A|B if not (seen & ((A|B)-{t}))]
                    miss = not (seen & A and seen & B)
                    assert not choices or miss
                    ways[0] += miss
                    ways[1] += 0 in choices  # preselected target
            for j in (0,1):
                good[j][k] = F(ways[j],comb(T,k)*M**T)
            assert good[0][k] == 2*(1-s)**k - (1-2*s)**k
            assert good[1][k] == (1-a)**k
            nf+=1
        for p in (F(1,4),F(1,2),F(3,4)):
            fixed = lambda j: sum(comb(T,k)*p**k*(1-p)**(T-k)*good[j][k]
                                  for k in range(T+1))
            assert fixed(0)==2*(1-p*s)**T - (1-2*p*s)**T
            assert fixed(1)==(1-p*a)**T
            nb+=1
    return {"fixed_size_pairs":nf, "bernoulli_pairs":nb}


def changed_samples():
    # 0=x is the high endpoint; 1=y, 2=z and 3 are on the same level.
    # 4 is lower; 5 is a different higher parent. Lower observations
    # have already been compensated by the parent-slot swap.
    slots = [(0,1),(0,2),(0,3),(0,4),(1,4),(5,1),(5,2),(5,3)]
    swaps = [s if 4 in s else tuple(sorted((int(a==0) if a<2 else a
                                           for a in s))) for s in slots]
    tested=0
    for k in range(1,6):
        for word in product(range(len(slots)),repeat=k):
            if not ({1,2} & set(word)):
                continue
            assert sorted(swaps[i] for i in word) != sorted(slots[i] for i in word)
            tested+=1
    return tested


def dense():
    for D in range(1,65):
        P = prod(1+16*4**j for j in range(1,D+1))
        L = P**2
        H,T = L,0
        for j in range(1,D+1):
            b = 2**j
            T += H*b
            H *= 1+16*b*b
        n,M=H,L*T
        assert n==L*P and T>=2*L and M>=2*n*P
        for p in (F(1,7),F(1,2),F(5,6)):
            k=int(p*M)
            assert F(M-k,n)>=(1-p)*F(M,n)>=2*(1-p)*P
    return 64


def sigma(slot,i):
    j,h = slot
    # A flip at i transposes only earlier slots in its prefix block.
    return (j,h^(1<<i)) if j<i and h<2**(i+1) else slot


def edge(slot):
    j,h = slot
    return frozenset((h,h+(1<<j)))


def orbit():
    nsub=ninv=nmasks=0
    for D in range(1,10):
        E={(j,h) for j in range(D) for h in range(0,2**D,2**(j+1))}
        assert len(E)==2**D-1
        for i in range(D):
            for slot in E:
                q=sigma(slot,i)
                assert q in E and sigma(q,i)==slot
                if slot[0]<=i:
                    relabel=lambda a: a^(1<<i) if a<2**(i+1) else a
                    assert frozenset(map(relabel,edge(q)))==edge(slot)
                ninv+=1
        m=len(E)
        for r in range(1,D+1):
            for J in combinations(range(D),r):
                closure={(j,0) for j in J}
                stack=list(closure)
                while stack:
                    e=stack.pop()
                    for i in J:
                        f=sigma(e,i)
                        if f not in closure:
                            closure.add(f)
                            stack.append(f)
                closed={(j,sum(1<<i for i in U)) for j in J
                        for mask in product([0,1],repeat=sum(i>j for i in J))
                        for U in [[i for i,b in zip((i for i in J if i>j),mask) if b]]}
                assert closed==closure and len(closure)==2**r-1
                nsub+=1
                a=len(closure)
                for k in sorted({0,m//3,m//2,m}):
                    assert F(comb(m-a,k),comb(m,k)) <= F(m-k,m)**a
                if D<=4:
                    # Count masks (by size) with the whole forced orbit absent.
                    freq=[0]*(m+1)
                    bits=sum(1<<i for i,e in enumerate(sorted(E)) if e in closure)
                    for mask in range(2**m):
                        freq[mask.bit_count()] += not (mask & bits)
                    assert freq==[comb(m-a,k) for k in range(m+1)]
                    nmasks+=2**m
    return {"all_nonempty_subsets":nsub, "involution_slot_pairs":ninv,
            "mask_subset_pairs":nmasks}


if __name__=="__main__":
    print(json.dumps({"occupancy":occupancy(),"changed_samples":changed_samples(),
                      "dense_depths":dense(),"orbits":orbit()},indent=2,sort_keys=True))

