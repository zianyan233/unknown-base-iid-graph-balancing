# Statement and proof checks

This is a scope and proof audit, not a claim of peer review.

## Source and quantifiers

The target is the unknown-base i.i.d. question in
[Bansal–Prabhu–Singla–Sundaram, §6, Direction 2](https://arxiv.org/pdf/2604.04159v1#page=19).
Definition 2.1 compares expected maxima on one fixed graph, uniformly
over all horizons. Neither the presence of an advance sample of an
adversarial sequence (AOS) nor the special constraint of exactly one
arrival per vertex on average is imposed here.

The following line numbers refer to [HiddenBase.lean](../lean/HiddenBase.lean).

1. **Simple graph and sampling law (2280–2309, 2326–2376).**
   An injective edge map whose values all have cardinality two rules out
   parallel edges and loops. Uniform functions from the time index to
   the edge index give independent uniform draws with replacement.
   The offline benchmark is the mean of a minimum over full assignments;
   it does not choose one assignment before seeing the stream.
2. **Information (2287–2292, 2360–2376).** A policy takes a stream of
   unordered name pairs, never an edge index, selector or naming key.
   Its current output must agree on any two streams agreeing up through
   the current time. Although names use the same finite type as hidden
   vertices, an independent uniform permutation separates names from
   hidden tiers. Any fixed bijection can rename that type to the usual
   integers from 1 to n.
3. **Randomization.** For fixed sizes a private coin tape fixes a rule
   on a finite tree of observations. Actions are finite, so the resulting
   distribution on rules has finite support, even for a continuous seed.
   At pair prefixes outside the support one can fix any legal endpoint;
   from a malformed prefix onward any fixed value suffices. Neither
   extension changes the earlier decisions. This interpretation of a
   general randomized algorithm is in prose. Lean directly quantifies
   over arbitrary finite mixtures with nonnegative real weights summing
   to one.
4. **Extraction (1633–1695, 2368–2376).** First average over graphs and
   inputs, then extract by the expected difference of costs. The graph
   witness comes *after* the mixed policy but *before* the outcomes of
   its coins or of the draws. The offline bound of seven is averaged
   over the graph distribution, not a pointwise assertion about every
   graph. No expectation of a ratio is used.

## Construction and proof cross-checks

| Issue | Check | Lean lines |
| --- | --- | --- |
| Integer parameters | Tier sizes are integral; total population is $P^3$ and there are $LT$ distinct slots. The top uses singleton buckets. The selector type carries an independent coordinate for each level; only the slot's own coordinate is read. | 1696–1859, 1903–2060 |
| First contact | Abort only on an earlier incoming contact to the selected child. Earlier outgoing contacts to lower tiers are permitted. A union bound includes the possibility that a different parent uses the same bucket. | 177–257, 501–627, 2061–2176 |
| Swap | The bijection changes the lower-tier selectors and only the draws strictly before the hit. The observed prefix, including the current unordered pair, stays identical; the hidden role of the chosen endpoint reverses. | 259–500, 1860–1902 |
| Multiple arrivals | Two distinct repetition times refer either to one slot with a third earlier occurrence, or to distinct slots with distinct earlier witnesses. The proof counts **ordered** pairs. | 1357–1521, 2264–2274 |
| Correlation | Two incompatible requests for the same slot cannot co-occur. Other prescribed arcs need distinct witnessing times, then one extra distinct observed incoming arc per heavy prescribed arc. At most two prescribed edges end at each child. No independent thinning of the heavy graph is assumed. | 628–879 |
| Circuits and orientation | Count marked closed trails with distinct edges and at most two prescribed arrivals at each lower endpoint. Bound the expected count by a matrix power sum. Removing a cycle edge destroys at least one certificate; leaf removal suffices for forests. | 880–1356, 2177–2263 |
| Costs | The legal offline rule handles every copy. The three contributions are repeats, at most three incoming first occurrences at light children, and forest load plus removed cycle edges. | 1522–1632 |
| No unproved hypotheses | The concrete budget discharges the abstract count, interference, trace and repetition assumptions. The two endpoint statements require neither an unproved graph property nor a postulated numeric estimate. | 2382–2477 |

The formal separation uses one plus the integer binary logarithm iterated
twice. For sufficiently large n this is within constant factors of
$\log\log n$. The square-root lower bound follows directly from the
finite theorem and $\log_2 n\le 21D^2$.

## Independent finite checks

Run [verify.sh](verify.sh) from a checkout. The tests use integer and
rational arithmetic and compare their outcomes against recorded results.

- [exact.py](exact.py) checks the true parameter family for $D=1,\ldots,64$.
  On separate small examples it checks 12,039 clean involutions and
  enumerates every orientation for 7,451 graph/multiset cases with
  multinomial weights. [Output](exact-check.txt).
- [conditioning.py](conditioning.py) enumerates labelled observable
  prefixes directly, grouping by time, level and observed pairs and
  counting all continuations by their integer multiplicities. All 33,700
  nonempty clean atoms have zero imbalance between the two possible
  assignments of the root's role. [Output](conditioning.json).
- [comparator.py](comparator.py) uses vertex-subset density lower bounds
  and an explicit matching of jobs to capacity slots, without enumerating
  orientations. All 43,758 count vectors of a six-vertex example reach
  their lower bounds. It separately checks marked triangles and quadrilaterals
  on 1,024 eight-vertex selector graphs, summing over supports by exact
  occupancy counts. [Output](comparator.json).

These toy examples vary the bucket sizes and horizons to make exhaustive
enumeration possible. They test the arguments, not the feasibility of the
asymptotic constants on toy sizes. The Lean proof does not import or trust
any computed table.
