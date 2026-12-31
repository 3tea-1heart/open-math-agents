# Parity-preserving 321- and 123-avoiding permutations

Research notes for [MO 424040](https://mathoverflow.net/questions/424040/321-avoiding-and-parity-alternating-permutations).
For parity-preserving 321-avoiders the growth constant satisfies

**2.304746 ≤ L ≤ λ**, where **λ = 2.382975767906…** solves **λ³ = 4λ + 4**.

[Derivation and reproduction](SHARP.md) · [Lean upper certificate](OffsetBounds.lean) · [C++ lower certificates](compressed_lower.cpp) · [Independent checks](audit_offsets.py) · [Run output](verification.txt)

The cubic describes the optimal one-step bound within a particular family of
FIFO weights over all equal-length queues. The value of L is still open here.
The same upper bound holds for 123-avoiders. Their even-length growth rate
is at least √5.269552, and their odd-length growth rate is L.

Lean checks the slightly relaxed upper bound **2.38297578** for both
queue models. The exact optimization and the permutation correspondence are
written arguments. The integer lower checks use the compressed walk of
[mafei-12](https://github.com/mafei-12/parity-pattern-avoidance/tree/f83df8f57b35e02d3e925263c94162c4fdacbfbb),
with a larger cutoff and rescaled witnesses.

## Earlier FIFO bounds

Let a(n) count the parity-preserving 321-avoiders of [n], with a(0)=1. The growth constant L exists and satisfies

**2.251893 ≤ L ≤ 2.3832.**

[Earlier proof and verification notes](BOUNDS.md) · [Lean 4.19.0](QueueBounds.lean) · [Independent Python audit](audit_bounds.py)

The lower bound uses a finite vector of return counts. The upper bound weights both ends of each queue and counts equal adjacent bits. Lean proves the resulting inequalities for every path length in the unbounded queue model. The bijection below and the limit argument are given in prose. The original estimates **2.154948 < L ≤ (3+√5)/2** are retained below for comparison.

The original lower certificate uses counts through n=50. The included C++ counter independently reproduced all 51 entries in [OEIS A354208](https://oeis.org/A354208); data through 50 are also [tabulated by Peter J. Taylor](https://oeis.org/A354208/b354208.txt). The [original discussion](https://mathoverflow.net/questions/424040/321-avoiding-and-parity-alternating-permutations) contains earlier search/bitmask enumeration, and [Oberwolfach Problem 3](https://publications.mfo.de/bitstream/handle/mfo/4019/OWR_2022_57.pdf#page=82) asks about growth and algebraicity.

## Two FIFO queues: why the correspondence works

Separate positions i with π(i)>i from positions i with π(i)≤i. A 321-avoider is increasing within each class. To see this, suppose i<j in the first class with π(i)>π(j)>j. Some value ≤j is missing from the first j positions, so it occurs later and forms a decreasing triple. If the inversion is in the second class, π(j)<π(i)≤i. At least one of the first i positions must take a value greater than π(i): of the π(i) possible values at most π(i), one is reserved for position j. This earlier position gives a decreasing triple. Conversely, any decreasing triple would put two of its positions in one class, contradicting that class's increase.

Scan position and value t simultaneously. Queue U holds first-class positions already scanned with values still unknown. Queue V holds second-class values already scanned with positions still unknown. Due to increasing order in each class, matching is FIFO. The first class pops before pushing, so matches are strictly to a later value. The second class pushes before popping, so equalities are allowed. A pop is legal only when the current parity matches the head. The queues have equal lengths after every step by conservation of the numbers of positions and values assigned. Only parity bits are needed for counting; retain the history to recover actual matches.

When nonempty, the four possible moves are: push on both; swap the head for a new tail in U; do the same in V; or pop both. A move that pops requires the matching head(s). When empty there are two moves: push on both or match t to itself. Each accepted move sequence starts and ends empty and determines a unique permutation; the class of each position and value gives the inverse history.

## Earlier upper bound from the two heads

Write φ=(1+√5)/2. For the state just before the next index, use weight 1 if empty and φ^m if nonempty, where m of the two heads match the next parity. The parity flips after a step, so an unchanged head changes its match status. Bounding the sum of successor weights gives:

| State | Successor weight sum at most | Current weight × φ² |
| --- | ---: | ---: |
| empty | 2 | φ² |
| nonempty, m=0 | φ² | φ² |
| nonempty, m=1 | φ+φ² | φ³ |
| nonempty, m=2 | 1+2φ+φ² | φ⁴ |

In the last row, the push forms no matches, either one-head swap produces at most one match, and the two-head pop has weight at most φ². The second-last row has only one possible swap. Since φ²=1+φ, every sum is at most φ² times the current weight. Starting at weight 1 gives total path weight at most φ^(2n). Every returning path weighs 1, so a(n)≤φ^(2n).

## Earlier strict lower bound from a finite subclass

Direct sum preserves both conditions, so a(n+m)≥a(n)a(m); with the above finite upper bound, Fekete's lemma gives L=lim a(n)^(1/n). A permutation has a unique decomposition into nonempty direct-sum indecomposable blocks. If b(j) counts such blocks, then b(n)=a(n)−Σ_(1≤j<n) b(j)a(n−j). The subclass using blocks of size at most 50 has generating series Σ_(k≥0) B(z)^k for B(z)=Σ_(j=1..50) b(j)z^j. The exact integer test in certificate.py gives B(1000000/2154948)>1. Thus the root of B(z)=1 is smaller than that rational value. The subclass series diverges at the root, so L>2.154948.

## Reproduce the earlier estimates

```sh
g++ -O3 -std=c++17 count.cpp -o count
./count 50 > recomputed.txt
diff -u counts-0-50.txt recomputed.txt
python3 certificate.py recomputed.txt
```

The counter represents each pending head first, plus a high sentinel bit. Its only nontrivial pruning rule is necessary: head-first matching of a fixed parity queue needs at least one slot per item, one extra slot when adjacent items repeat parity, and one initial slot if the first required parity differs from the next index. New pushes cannot make the already queued items disappear sooner. Pruning before the final index cannot remove any accepted path. The n=50 run uses several million intermediate states; n=30 is a lighter smoke test. All count additions are checked for integer overflow.
