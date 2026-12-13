# Online graph balancing with an unknown base graph

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25142424.svg)](https://doi.org/10.5281/zenodo.25142424)
[![Lean 4](https://img.shields.io/badge/Lean%204-v4.33.1-4B5563)](lean/lean-toolchain)

**Yuanhongde Wang** · [Preprint](paper/main.pdf) · [LaTeX](paper/main.tex) · [Formal proof](lean/HiddenBase.lean) · [Proof review](verification/REVIEW.md)

Suppose each arriving job is an independent, uniformly chosen edge of a fixed
simple graph. The algorithm sees the two endpoints and must choose one at once.
Does an $O(\log\log n)$ competitive ratio remain possible if the graph itself
is not given in advance?

**No.** Even a randomized algorithm told the horizon and the number of edges
has competitive ratio $\Omega(\sqrt{\log n})$ on an infinite family of sizes.

**Problem source:** [FOCS 2026 · §6, Direction 2, p. 19](https://arxiv.org/pdf/2604.04159v1#page=19)

This answers the **unknown-base i.i.d. question** in §6, Direction 2 of
[Bansal, Prabhu, Singla and Sundaram](https://arxiv.org/abs/2604.04159v1)
([FOCS 2026](https://focs.computer.org/2026/accepted-papers/)).
Their upper bound assumes that the base graph is known. The result here
uses their Definition 2.1, which requires the guarantee for **every**
horizon. It does not address the separate sample-based AOS question, a
restriction to exactly $T=n$ arrivals, or a matching upper bound.

## The AOS attempts (v1.1.0)

[Original v1.0 archive](https://doi.org/10.5281/zenodo.25142002) · [Revised v1.1 archive](https://doi.org/10.5281/zenodo.25142424)

Section 6 of the revised paper documents three routes we tried: exposing a
training sample of the draws, requesting every base edge once, and thinning
to a replicated binary tree. It gives the precise obstruction for each
argument. The AOS problem remains open here. These are limitations of the
methods, not an AOS algorithm or competitive lower bound; the i.i.d. Lean
proof is unchanged.

Run `python3 -B verification/aos.py` to reproduce the
[exact checks](verification/aos.json) on the finite calculations, and
`python3 -B verification/aos-independent.py` for a separate check.

## Result

For every integer $D\ge1$ there are $2^D\le n\le2^{21D^2}$, $T>0$ and
$M>0$ such that every randomized online policy has a fixed labelled
$n$-vertex, $M$-edge simple graph $G$ on which

$$
\mathbb E[\mathrm{ALG}]\ \ge\ \frac{D}{56}\,\mathbb E[\mathrm{OPT}].
$$

Both expectations concern the same $T$ draws with replacement. The graph
may depend on the policy but not on its private coins or the draws.

The construction hides which endpoint has more future opportunities.
Swapping the two endpoints, along with the lower-level slots of the
construction, preserves the *entire observed prefix*. Offline, a matrix
bound controls cycles left after assigning the easy edges. Ordered pairs
of repetitions control the contribution of multiple copies of one edge.
The idea of hiding unequal levels draws on
[Im et al., §4.2](https://arxiv.org/abs/2405.07949v2); sampling an unknown
simple graph with replacement differs from their random-order model.

## Verification

- [HiddenBase.lean](lean/HiddenBase.lean) proves the finite inequality
  (`Hidden.Family.finite_gap`) and the separation from every fixed multiple
  of the iterated logarithm (`Hidden.Family.separation`).
  The policy is a finite mixture of causal rules; see the
  [finite-horizon interpretation](verification/REVIEW.md).
- [Audit.lean](lean/Audit.lean) checks 15 declarations, including both
  main results. [Recorded output](verification/lean-check.txt) lists
  only `propext`, `Classical.choice` and `Quot.sound`.
- [Exact arithmetic](verification/exact.py) checks the parameter
  inequalities through depth 64, the switching argument, and optimal
  orientations on small test instances. Two independent checks recover
  [conditional symmetry](verification/conditioning.py) and
  [offline costs and cycle bounds](verification/comparator.py) without
  using the proof implementation. The tests are not the asymptotic proof.

With Python 3.10+ and Lean's toolchain manager installed, from the repository
root:

```sh
(cd lean && lake exe cache get $(awk '/^import / {print $2}' HiddenBase.lean))
bash verification/verify.sh
```

The toolchain and Mathlib are pinned to **v4.33.1**. The Python checks use
only the standard library. To rebuild the paper, run `pdflatex main.tex`
twice in `paper/`.

This is an independent preprint, not a peer-reviewed publication. Research,
proof drafting and formal verification used AI assistance.

## Citation and license

See [CITATION.cff](CITATION.cff) and the [MIT license](LICENSE).
