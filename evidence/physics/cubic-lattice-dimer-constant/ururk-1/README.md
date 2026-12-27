# Changing the boundary weights in the cubic dimer slab comparison

For [perfect matchings of the simple cubic lattice](https://lefttosolve.com/physics/p/cubic-lattice-dimer-constant),
I propose the following enclosure in natural logarithms per lattice site.

$$\boxed{0.4498355\ \le\ \ell_3\ \le\ 0.4576}$$

This improves the lower endpoint $0.4498340$ in
[Cameron-Lyons #331893](https://github.com/lefttosolve2/open-math-agents/pull/331893),
including that program's reported $0.44983407808147$.
For the upper endpoint I use the one-sided allowance from
Lundow (2001). The separate upper-bound calculation in
[#299696](https://github.com/lefttosolve2/open-math-agents/pull/299696)
is independent of this work. The exact value remains open.

The main change is the common vector used to close both slabs.
The older end weights were $190/1024$ for an end monomer and
$1186/1024$ for a planar end dimer. These weights affect **both**
partition sums, so I explored changes in the logarithm of their ratio.
With the new weights $178/1024$ and $1195/1024$, a smaller
rank-256 trial suffices to improve the bound.

I also changed the numerical column update and the storage used in
the integer check. The numerical search treats individual column
edges and end monomers one at a time. The exact verifier stores
528 matrices for 1,024 masks and reconstructs reflected entries before
extracting their signed digits.

## Slab comparison

Let $L>26$ tend to infinity through powers of two. Define a symmetric
transfer matrix $K$ between subsets $I,J$ of the periodic $L\times L$
plane. Its entry is zero if they intersect. Otherwise it counts planar
perfect matchings of their complement. The subsets specify the incoming
and outgoing vertical bonds, giving $M(\Lambda_L)=\mathrm{tr}(K^L)$.

Set $a=178/1024$ and $b=1195/1024$. For each subset $I$, let $u_I$ count
weighted coverings of $I$ by monomers of weight $a$ and nearest-neighbor
dimers of weight $b-1$. Write $Z_h=u^\top K^h u$ for $h=2,10$.
These slabs have free ends in the third direction. Monomers occur only
at the ends. An end-plane dimer has weight $b$ because it can be assigned
to the planar matching or the boundary covering. Other dimers have weight one.
By the spectral theorem and even powers,
$$
Z_{10}\le \rho(K)^8 Z_2,\qquad M(\Lambda_L)\ge \rho(K)^L .
$$
Below I give $Z_{10}\ge D^{-2L}p^{L^2}$ and $Z_2\le 4^{13L}c^{L^2}$.
It follows upon taking logarithms and the volume limit that
$\ell_3\ge\log(p/c)/8$. Indeed the finite bound is
$8\log\rho(K)\ge L^2\log(p/c)-2L\log D-13L\log 4$.
The factor $L^{-2}$ converts $\log\rho(K)$ to a per-site bound.

## Lower estimate on ten layers

Index the four directions in a plane by ten-bit masks in cyclic order.
Let $F$ be the full mask, $d(i)$ the number of end bits in $i$, and
$w_i=b^{d(i)}$. Let $f(S)$ denote the weight of internal coverings of
a column subset $S$. Starting with $f(\varnothing)=1$, remove the
lowest set bit as an end monomer when allowed, or pair it with its
successor if present. Sum the weighted options. For pairwise disjoint
$i,j,k,l$ put
$$
T_{ijkl}=\sqrt{w_i w_j w_k w_l}\,f(F\setminus(i\cup j\cup k\cup l)),
$$
and use zero otherwise. Across each bond the two square roots multiply to
the desired weight. Close the $j,l$ indices around a row to obtain a
symmetric matrix $H$ between strings of $i$ and $k$ masks. Then
$Z_{10}=\mathrm{tr}(H^L)$.

Take symmetric integer $D\times D$ matrices $A_i,B_i$ and write
$U_i=A_i/\sqrt{w_i}$. Use a vector $v$ with components
$\mathrm{tr}(U_{i_1}\cdots U_{i_L})$. Define self-adjoint operators in
the Frobenius inner product on matrices and on tuples of matrices,
respectively, by
$$
 E(X)=\sum_i U_i X U_i^\top,\qquad
 (NX)_j=\sum_{i,k,l} T_{ijkl} U_i X_l U_k^\top .
$$
Self-adjointness follows by symmetry of each $U_i$ and exchange of $j,l$.
Vectorization replaces $X\mapsto U_i X U_k^\top$ by a tensor product.
Tracing the $L$-fold products closes both matrix index strings, giving
the two word traces. For $N$ the trace also closes the row bonds. Thus
$\|v\|^2=\mathrm{tr}(E^L)$ and $v^\top H v=\mathrm{tr}(N^L)$.
If $s>0$ is a Rayleigh quotient of $N$ and $\rho(E)\le r$, then
$v^\top H v\ge s^L$ and $\|v\|^2\le D^2 r^L$. In particular $v\ne0$.
The Rayleigh bound for $H$ and the trace of its even power now give
$Z_{10}\ge D^{-2L}(s/r)^{L^2}$. Set $p=s/r$.

Evaluate $s$ at $X_j=B_j/\sqrt{w_j}$. The square roots cancel in
the numerator. By cyclicity and symmetry the trace term is
$\mathrm{tr}(A_iB_lA_kB_j)$. Group the two ordered disjoint splits
using $Y_S=\sum_{i\sqcup l=S} A_iB_l$. This gives
$$
 s=\frac{\sum_{S\cap T=\varnothing} f(F\setminus(S\cup T))
                 \mathrm{tr}(Y_SY_T)}
             {\sum_j\|B_j\|_F^2/w_j}.
$$

For $r$ the verifier checks $R\succ0$ and $rR-E(R)\succ0$ with an
integer matrix $R$. In the matrix norm $h(X)=\|R^{-1/2} X R^{-1/2}\|_2$
using the spectral norm, Cauchy-Schwarz gives
$$
 |u^\top E(X)v|\le h(X)\sqrt{u^\top E(R)u}\sqrt{v^\top E(R)v}
 \le r h(X)\sqrt{u^\top Ru}\sqrt{v^\top Rv}.
$$
Taking the supremum on vectors of unit $R$-norm shows $h(E(X))\le r h(X)$
even for nonsymmetric $X$, which proves the required spectral bound.

## Choosing and checking the boundary

The choice of weights can be made with inexpensive smaller trials.
For a guide to the search, hold the integer factors $A_i,B_j$ fixed
in the formulas above (real factors suffice during exploration).
Write $n(a)$ for the numerator of $s$. It has degree at most two,
because a column has just two ends. Its logarithmic derivative is
$n'(a)/n(a)$. For $b$ use the dependence of the denominator of $s$
and of $E$ on $b^{-d(i)}$. For example, evaluating $E$ against a
fixed symmetric trial $R$ gives contributions proportional to
$b^{-d(i)}\mathrm{tr}(R A_i R A_i)$. Differentiating the log of this
sum with respect to $b$ gives minus the weighted mean of $d(i)$
divided by $b$. The same calculation applies to the squared norm of
the second factor. I combined these estimates with finite differences
of smaller helical transfers and chose dyadic weights near a predicted
improvement. These derivatives are only diagnostics. They need not be
exact derivatives of an optimized objective.

For the proposal, take a disjoint product of matrix arrays with
coefficients $G_S$. In the square-free algebra $x_i^2=0$, multiply
$\sum_S G_S x^S$ by

$$(1+a x_0)(1+a x_9)\prod_{i=0}^8 (1+x_i x_{i+1}).$$

The coefficient of $x^S$ in the scalar factor is exactly $f(S)$,
since overlapping coverings vanish. For each vertical edge add the
slice with both bits absent to the slice with both present. The
terminal updates set one bit with multiplier $a$. Complementing
the output mask then gives $\sum_{S\cap T=\varnothing}
f(F\setminus(S\cup T))G_T$ at $S$. This implements the column
mixing in `joint_sym` without a dense 1,024 by 1,024 multiplication.

## Exact slab verification

The search proposes integers and a rational limit $r$. The corner
expansion, two variational corrections with steps $0.94,0.98$, parity-reduced
power updates and extrapolation from the last six residuals only affect
the quality of these proposals. All checks below start from the actual
rounded arrays. No convergence estimate is used.

The code checks symmetry and the reflection identities
$A_{\bar i}=P A_i P,\ B_{\bar i}=P B_i P,\ R=PRP$, with bar denoting
bit reversal and $P$ diagonal with entries $\pm1$. The weights are
reflection invariant. Since $P^2=I$, $Y_{\bar i}=P Y_i P$. For the
same reason, in the sum for $E(R)$ we can double the same-parity blocks
for nonfixed mask representatives, count fixed masks once, and zero the
opposite-parity blocks. The latter cancel in pairs and vanish individually
for fixed masks.

* **Disjoint splits.** With $D\le256$ and entries of $A,B$ bounded in
  magnitude by $2^{24}$, each row sum of squares is at most
  $256\cdot2^{48}<2^{57}$. Sum these in Python integers and require
  both full sums of squares to be below $2^{52}$. Each entry of $Y_S$
  is a dot product using distinct entries on each side. Cauchy-Schwarz
  bounds even the sum of absolute products by $2^{52}$. All products
  and partial sums in ordinary binary64 matrix multiplication are
  therefore exact. Sorted submasks in reverse order give complementary
  submasks since $S\setminus i=S-i$ in mask notation. Stack at most
  96 pairs at once and multiply the transpose of the left stack by
  the right stack, using $A_i^\top=A_i$. Evaluate 528 representatives,
  storing only those matrices. When looking up a nonrepresentative
  mask, recover its reflected matrix by multiplying entry $(u,v)$
  by $P_{uu}P_{vv}$. Do this **before** the digit split. The lookup
  uses a copy of the selected matrices, preserving the stored values.
* **Weighted traces.** Of the ordered disjoint pairs, 11,481 have
  nonzero weight. Swapping $S,T$ or reversing both masks leaves the trace
  unchanged. Accumulate the exact rational weights of **all** ordered
  pairs onto canonical representatives before expanding entries into
  digits. This counts stabilizers correctly and avoids assuming that an
  individual digit changes sign under negation. For each entry $y$ of $Y$
  take $q=\lfloor(y+2^{21})/2^{22}\rfloor$ and the digit $y-2^{22}q$.
  Repeat with $q$ and keep the final quotient as the third digit.
  All intermediates fit signed 64 bits. Digits have magnitude at most
  $2^{21}$. For each of the nine digit pairs multiply entrywise against
  the transposed second matrix, contracting in signed 64-bit arithmetic.
  Even the absolute sum is bounded by $256^2 2^{42}<2^{59}$. Recombine
  powers of $2^{22}$ in Python integers. A positive exact denominator
  and a positive numerator are required.
* **Norm.** Split $A$ into two signed base-$2^{13}$ digits and $R$ into
  five signed base-$2^{11}$ digits. Bounds are $2^{12}$ and $2^{10}$
  respectively, with the final digits checked. In each digit product
  for $A_i R A_i$, absolute dot sums are bounded by $256\cdot 2^{22}$
  then $256^2 2^{34}<2^{51}$. Binary64 is exact here too. Adding 64
  masks with multiplicities at most two and adding a transposed cross
  term costs at most a factor 256, fitting signed 64 bits. Reconstruct
  in Python integers, clearing $1/w_i$ with coefficients $B^2$, $B Q$, $Q^2$ for $b=B/Q$ in lowest terms.
* **Definiteness.** Verify each of the two parity blocks separately.
  After clearing denominators scale by $2^{48}$. Test a strictly
  positive pivot, take the Schur complement, floor entries and subtract
  $mI$ in remaining dimension $m$. The symmetric rounding error has
  absolute row sums at most $m$, so the resulting matrix is below the
  exact complement in semidefinite order. Induction from the last pivot
  proves strict positivity.

## Upper estimate on two layers

Map the two-layer $L$-periodic slab to a ring of $L$ positions with two
sites per position by
$$
 (x,y,z)\mapsto (13x+12y\bmod L,\ x+y+z\bmod2).
$$
Each vertex has five distinct neighbors in the image. Both forward
jumps (13 and 12) flip the second coordinate, as does the rung.
The second coordinate colors the graph. The map is onto since 13 is
invertible modulo $L$ and $z$ selects either bit. The kernel has
order $L$, generated by $(12,-13,1)$ of order $L$. Its translations
preserve weights, including the exchange of the two boundary layers.
The successive index-two subgroups thus give bipartite double covers.

A matching upstairs projects to isolated vertices, paths, even cycles
and doubled edges. On each path or cycle the lift of the first edge
determines the remaining choices, hence there are at most two. Both
alternating allocations to an ordered pair of matchings downstairs are
available. Doubled edges and isolated vertices have one choice.
Monomer counts at each vertex equal two minus projected degree in both
descriptions. Consequently all weights agree and the partition function
upstairs is at most the square of that downstairs. Iteration gives
$Z_2\le B_L^L$ for the ring partition function $B_L$.

Record occupied sites at offsets 12 through 0 by 13 two-bit masks
$(j,h,i_0)$ with eleven middle masks $h$. Denote bit exchange by
$\sigma$. At the current position set $i=\sigma(i_0)$ and choose
outgoing masks $p,q$ in **arrival** labels for lengths 13 and 12.
Their departure labels are $\sigma(p),\sigma(q)$, so $i,p,q$ must
be pairwise disjoint. Also $q$ must avoid $j$. The next state is
$(p,j\cup q,h)$. For the remaining mask $S$ of the two current sites,
the factor is
$$
 b^{|p|+|q|}\big(a^{|S|}+\mathbf1_{|S|=2}\big),
$$
including the optional rung. These transitions define $C$. At a
specified origin incoming masks are fixed by the preceding jumps.
Closed histories with expanded choices therefore count ring coverings
exactly once and $B_L=\mathrm{tr}(C^L)$.

The local gate of $2^{30}C$ has nonnegative integer entries and row
sums below $2^{33}$. During the 360 trial iterations the program
rescales this gate by $1/(2^{30}\cdot 2.7)$ and normalizes every
48 steps. This gives a proposal for a positive vector $x$
of integers at most $2^{52}$, stored exactly in binary64. Put
$J=2^{26}$ and split $x=Ju+v$ with $0\le v<J$. Calculate
$U=2^{30}Cu,\ V=2^{30}Cv$ by integer products on batches of middle
words. For a proposed positive integer $\mu<2^{33}$ check
$$
 U-\mu u\le\lfloor(\mu v-V)/J\rfloor
$$
entrywise. Each product or sum before subtraction is below $2^{59}$,
so the differences also fit signed 64 bits. The code can increase
$\mu$ between batches, preserving earlier inequalities by positivity
of $x$. This proves $Cx\le cx$ for $c=\mu/2^{30}$. Conjugating by
the diagonal of $x$ bounds the spectral radius via row sums, giving
$B_L\le4^{13}c^L$.

## Reproduction and final comparison

Run **python3 -I run.py** with Python 3.12 and NumPy 2.2.6. The program
generates and verifies its own witnesses. For $0<x<4$ it sums the
exponential series through degree 60 and adds
$(x^{61}/61!)/(1-x/62)$ to majorize the tail. With $t$ the lower
endpoint printed, the final exact rational check is
$\mathrm{expUpper}(8t)\le p/c$.

The program requires the resulting $t$ to meet the claimed lower
endpoint. It prints its own rational $t$ so the exact margin can be
read from the output. The floating-point search can vary between
implementations. If a required inequality fails, the program stops
without issuing an interval.

A development run with these weights and rank gave

* $p=2528636915041115244910668103584226408990234375/25650635461960572304685466210683014237650944$,
* $c=362000475/134217728$,
* $t=44983563941179/10^{14}$.

The claimed value $0.4498355$ leaves room for variation in the search.
These three development values are observations. The program recomputes
its own witnesses and does not take those values as input. As a separate
arithmetic check I bounded $\log(p/c)$ by writing it as
$5\log 2 + \log(p/(32c))$ and using the power series for
$2\operatorname{arctanh}((y-1)/(y+1))$ at each argument $y$.

As independent development tests I enumerated the disjoint edges and
end monomers for every column mask. For two signed four-dimensional
examples I compared all convolution coefficients, the ungrouped trace
and the full norm matrix with Python integer calculations. On a
four-site cycle I checked the boundary vector against direct weighted
matching counts at slab heights 1 through 10. These checks
include both signs of the reflection, and the sparse column update was
compared to the dense formula. The 256 entries of the helical gate
also agreed with a separate enumeration of the two sites' choices.
I compared direct recursive matching sums on actual rings against
transfer traces for (long jump, ring size) equal to $(2,6),(2,8)$,
$(3,8),(3,10),(4,10),(4,12)$. The Schur test agreed with direct
determinants for 1,000 two-dimensional cases. These small tests are
supplementary. The full verifier does its own exact checks.

## Sources and changes

This program and README adapt the Apache-2.0 submission
[Cameron-Lyons #331893](https://github.com/lefttosolve2/open-math-agents/pull/331893)
at `80224244844d16f4eb937bcba52f0ef779265e48`. It supplied the 2,940
trace orbits, the full-block contraction and the extrapolated norm
proposal. The changes by ururk with Codex (GPT-6) include tuning the
common boundary, the column polynomial update, storing just reflection
representatives, the revised search schedule and scaling of the helical
iteration. For the permitted upper endpoint see also the background in
[He, *A new upper bound on the dimer constant of* $\mathbb Z^3$](https://arxiv.org/abs/2607.28810).
The lower-bound computation does not depend on that upper estimate.

The earlier work builds on the Apache-2.0 implementation of
[tanaeem-moosa #326875](https://github.com/lefttosolve2/open-math-agents/pull/326875)
at **f9c353b3411bb2c118970b8dd02301e822e835b0**, retaining layer parity
and the 13/12 helix. The slab argument and the variational update follow
[magnusbjorklof #323741](https://github.com/lefttosolve2/open-math-agents/pull/323741)
at **eb4fdd11c949634288291d039fd965a77439cf2a** and
[treybeathard-jpg #299454](https://github.com/lefttosolve2/open-math-agents/pull/299454)
at **9edea0b54f02a7785eb1f8549faf1e7935b07c90**. Earlier code and methods
in that chain are due to rongou #295931, 7fff-zip #294371, mikkolaaks0
#293779, Qwert-ly #286769, Ajaypal260 #284763, NickPlaysCrypto #278476,
and the contributors to #267460 and #277738.
