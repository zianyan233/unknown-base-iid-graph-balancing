"""Independent finite checks for the hidden-endpoint construction.

Only the parameter checks use the actual asymptotic family.  Exhaustive small
tests deliberately relax the tier sizes to make all histories enumerable.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError('assertions must be enabled')


def parameters(d):
    b = [2 ** (d-i) for i in range(d)]
    p = prod(1+16*x*x for x in b)
    L = p*p
    N, H = [0]*d + [L], [0]*d
    for i in reversed(range(d)):
        H[i] = sum(N[i+1:])
        N[i] = 16*b[i]**2*H[i]
    n, T = sum(N), sum(x*y for x,y in zip(H,b))
    M = L*T
    assert n == p**3 and n <= 2**(3*d*d+18*d)
    assert 1 <= T < n and M <= comb(n,2)
    B = 2*b[0]
    assert sum(b) < B
    repeat = Q(n*(B*B + B),L**2)
    assert repeat <= 1
    square = Q()
    for i in range(d):
        h = sum(b[i:])
        assert 2 <= h <= min(2*b[i],T)
        m, rem = divmod(N[i], L*b[i])
        assert not rem and m > 0
        # A first arrival exists with probability at least h/(1+h).
        # Union bound over *all* ordered pairs overcounts previous collisions.
        single = Q(L*b[i],M) * Q(H[i]-1,M*m)
        assert T*T*single <= Q(1,16)
        success = Q(h,h+1)*Q(b[i],h) - T*T*single
        assert success >= Q(1,4)
        w = Q(T,M*m)
        mu = H[i]*w
        K = w*mu
        assert w == Q(b[i],N[i])
        assert mu == Q(1,16*b[i]) and K == Q(1,16*N[i])
        square += 2*H[i]*N[i]*K*K
    assert square <= Q(1,4)
    assert Q(1)+repeat+3+1+Q(1) <= 7
    return n.bit_length(), T.bit_length()


@dataclass(frozen=True)
class Toy:
    N: tuple
    width: tuple
    L: int

    def __post_init__(self):
        y = []
        for i, n in enumerate(self.N):
            y.extend([i]*n)
        self.__dict__.update(tier=tuple(y), root=len(y)-1, vertices=tuple(range(len(y))))
        slots = []
        for i, b in enumerate(self.width):
            q = self.L * b
            choices = [v for v in self.vertices if self.tier[v]==i]
            assert len(choices)%q == 0
            for x in self.vertices:
                if self.tier[x]>i:
                    slots.extend((x,i,tuple(choices[k::q])) for k in range(q))
        assert len(set(slots)) == len(slots)
        self.__dict__.update(slots=tuple(slots), S=tuple(range(len(slots))),
                             M=len(slots), T=len(slots)//self.L)
        assert self.M == self.L*self.T

    def graphs(self):
        for ys in product(*(s[2] for s in self.slots)):
            yield self.graph(ys)

    def graph(self, ys):
        E = tuple((s[0],y) for s,y in zip(self.slots,ys))
        assert len(set(E))==self.M
        assert all(self.tier[x] > self.tier[y] and y in self.slots[k][2]
                   for k,(x,y) in enumerate(E))
        return E

    def good(self, E, z, t):
        x,y = E[z[t]]
        i = self.tier[y]
        return x==self.root and all(
            not (E[k][0]==x and self.tier[E[k][1]]>=i)
            and E[k][1]!=y for k in z[:t])

    @cache
    def flip(self,y):
        x,i = self.root,self.tier[y]
        pi = tuple({x:y,y:x}.get(v,v) for v in self.vertices)
        a = tuple(self.slots.index((pi[u],j,c)) if j<i else k
                  for k,(u,j,c) in enumerate(self.slots))
        assert all(a[a[k]]==k for k in self.S)
        return pi,a

    def mate(self,E,z,t):
        y = E[z[t]][1]
        pi,a = self.flip(y)
        E2 = self.graph(tuple(E[k][1] for k in a))
        z2 = tuple(a[k] for k in z[:t])+z[t:]
        return pi,E2,z2

    def check_online(self):
        count,clean = 0,0
        hit = Counter()
        first = Counter()
        interfere = Counter()
        for E in self.graphs():
            for z in product(self.S, repeat=self.T):
                count += 1
                seen = set()
                for t,k in enumerate(z):
                    x,y = E[k]
                    i = self.tier[y]
                    if x != self.root:
                        continue
                    for j in range(i+1):
                        if j not in seen:
                            hit[j] += 1
                            first[j] += i==j
                        seen.add(j)
                    interfere[i] += sum(E[l][0]!=x and E[l][1]==y for l in z[:t])
                    if self.good(E,z,t):
                        clean += 1
                        pi,E2,z2 = self.mate(E,z,t)
                        assert self.good(E2,z2,t)
                        assert self.mate(E2,z2,t)==(pi,E,z)
                        # Equality as abstract unordered sets proves this for
                        # every external labelling, not just the identity.
                        for k1,k2 in zip(z[:t+1],z2[:t+1]):
                            assert set(E[k1]) == {pi[u] for u in E2[k2]}
                        assert pi[x]==y and pi[y]==x
        assert clean >= sum(first.values())-sum(interfere.values())
        for i,b in enumerate(self.width):
            h = sum(self.width[i:])
            assert Q(hit[i],count)==1-(1-Q(h,self.T))**self.T
            assert first[i]*h == hit[i]*b
            H,m = sum(self.N[i+1:]),self.N[i]//(self.L*b)
            assert Q(interfere[i],count)==comb(self.T,2)*Q(b,self.T)*Q(H-1,self.M*m)
        print('prefix involutions:', self.N, 'worlds',count,'clean hits',clean)

    def check_offline(self):
        graphs = list(self.graphs())
        total = len(graphs)*self.M**self.T
        mass,heavy,states = Counter(),Counter(),0
        pairs, opt_sum, cycle_sum = 0,0,0
        for E in graphs:
            for z in combinations_with_replacement(self.S,self.T):
                states += 1
                logs = factorial(self.T)//prod(factorial(t) for t in Counter(z).values())
                arcs = tuple(E[k] for k in z)
                simple = frozenset(arcs)
                up = Counter(y for _,y in simple)
                rem = frozenset((x,y) for x,y in simple if up[y]>=4)
                repeats = Counter()
                for (x,y),t in Counter(arcs).items():
                    repeats[x] += t-1
                q = sum(r*(r-1) for r in repeats.values())
                assert max(repeats.values()) <= 1+q
                pairs += logs*q
                for k in range(len(simple)+1):
                    for F in combinations(simple,k):
                        F = frozenset(F)
                        mass[F] += logs
                        if F <= rem and all(v<=2 for v in Counter(y for _, y in F).values()):
                            heavy[F] += logs
                c = cycles(rem)
                cycle_sum += logs*c
                # Literal enumeration of all 2^T orientations, not a relaxation.
                val = min(max(Counter(o).values()) for o in product(*arcs))
                assert val <= 3+1+c+max(repeats.values())
                opt_sum += logs*val
        assert mass[frozenset()]==total
        for F,hits in mass.items():
            w = prod(Q(self.width[self.tier[y]], self.N[self.tier[y]]) for _,y in F)
            assert Q(hits,total) <= w
            mu = prod(sum(self.N[self.tier[y]+1:])*Q(self.width[self.tier[y]],
                           self.N[self.tier[y]]) for _,y in F)
            assert Q(heavy[F],total)<=w*mu
        r = sum(Q(self.T**4*d*d,self.M**4)+Q(self.T**3*d,self.M**3)
                for d in Counter(s[0] for s in self.slots).values())
        assert Q(pairs,total) <= r
        if self.N==(2,4):
            assert cycle_sum and len(heavy)>1
        print('offline:', self.N, 'multisets',states,
              'represented worlds',total,'E[OPT]',Q(opt_sum,total),
              'E[heavy cycles]',Q(cycle_sum,total))


@cache
def cycles(rem):
    U = sorted({u for e in rem for u in e})
    E = {frozenset(e) for e in rem}
    return sum(all(frozenset((u,v)) in E for u,v in zip(t,t[1:]+t[:1]))
               for k in range(3,len(U)+1) for t in permutations(U,k)
               if min(t)==t[0] and t[1]<t[-1])


if __name__=='__main__':
    for d in range(1,65):
        sizes = parameters(d)
    print('exact parameter inequalities: D=1..64, final bit lengths n,T:',sizes)
    for toy in (Toy((2,2,1),(1,1),1), Toy((2,2,1),(1,1),2),
                Toy((2,1,1),(2,1),1)):
        toy.check_online()
        toy.check_offline()
    Toy((2,4),(2,),1).check_offline()
