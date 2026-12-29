# Paying for a lost vertex in cubic self-avoiding walks

I obtain the lower bound **4.643569** for the
[connective constant of the simple cubic lattice](https://lefttosolve.com/physics/p/cubic-lattice-saw-connective-constant).
The submitted interval uses the permitted upper endpoint 5 from the
immediate-reversal rule. See [#245697](https://github.com/lefttosolve2/open-math-agents/pull/245697)
for a stronger upper proposal. The exact value is unknown.

Here $c_n$ counts nearest-neighbour walks of $n$ steps in
$\mathbb Z^3$ from the origin with no repeated vertex. Directions
are distinguished. Splitting at a fixed step gives
$c_{n+m}\le c_nc_m$, so $\mu_3=\lim c_n^{1/n}=\inf c_n^{1/n}$.
The improvement from 4.64242153 to 4.643569 thus multiplies the
corresponding lower estimate for $c_{10000}$ by more than eleven.

When we erase loops, an excursion must avoid the entire retained past.
If we keep a short list of forbidden vertices, we can still exploit
one more vertex. It may be known from the transition into the list.
Even if its location is lost, it had to be next to the last vertex
on the list. We price visits to this additional vertex using pairs of
paths, one taken in reverse. Each pair can fail at one exit. This
leads to a comparison using **two vectors**, for the sum of a row
and for its largest term. We also keep more history for testing
collisions than for evaluating the excursion integrals.

## Credits and scope

The calculation builds on [#294628](https://github.com/lefttosolve2/open-math-agents/pull/294628)
(7fff-zip, 4.64242153) and [#283861](https://github.com/lefttosolve2/open-math-agents/pull/283861)
(Ajaypal260, 4.642421). The program and parts of the description of
the Green calculation are adapted under Apache-2.0 from
[the former revision](https://github.com/7fff-zip/open-math-agents/tree/a4f4c904fb48407a63b1c03d21d8aabfa3df9873/evidence/physics/cubic-lattice-saw-connective-constant/7fff-zip-1).
I retain the single residual check via the first return matrix.
The additional vertex estimate, the incoming labels and the
two-vector comparison below are new to this certificate. The graph
and its use of the numerical systems have changed. The verifier takes
no previous numerical bound or auxiliary data as input.

I use the loop erasure of [Hara, Slade and Sokal](https://arxiv.org/abs/hep-lat/9302003)
and the turn-weighted method of [laurilehtinen, #234132](https://github.com/lefttosolve2/open-math-agents/pull/234132),
[rough93, #250435](https://github.com/lefttosolve2/open-math-agents/pull/250435),
[theopavlove, #257069](https://github.com/lefttosolve2/open-math-agents/pull/257069)
and [MoistGavin, #267653](https://github.com/lefttosolve2/open-math-agents/pull/267653).
The Green integral code is adapted under Apache-2.0 from the latter
[revision](https://github.com/MoistGavin/open-math-agents/blob/f4c02c46ecc5941805ed8068e6eb34b0029e5875/evidence/physics/cubic-lattice-saw-connective-constant/MoistGavin-1/run.py).

## From erasure to a row inequality

Let $W_{ei}$ be the probability of a direction $e$ given the incoming
direction $i$. It is $a=79/400$ for straight ahead, $b=321/1600$ for
each right-angle turn and zero for reversal. Since $a+4b=1$, the walk
with uniform initial direction has total mass one at every length.

Retain the origin, skip to its last occurrence, retain the next step if
present, and apply this rule successively. The retained walk is
self-avoiding. Before each step there is a closed excursion, possibly
empty, avoiding all previously retained vertices. There may be one more
such excursion at the end. This description recovers the original walk.

For displacement $x$ define matrices $Y(x)$ and $X(x)$ indexed by
directions. Starting with incoming $i$, $Y(x)_{li}$ sums the weights of
nonempty walks ending at $x$ in direction $l$. The entry $X(x)_{ei}$
sums over walks ending at $x$, including the empty walk, with the weight
of **choosing** $e$ included but without making that next move. Finiteness
is proved below. The superscript $A$ will mean that all visits to $A$
are forbidden. Thus at an interior retained vertex the full weight of
the excursion and next choice is $X^A(0)_{ei}$, with $A$ the retained
past relative to that vertex. Forgetting taboo sites only increases it.

The weights of the initial and final pieces are uniformly bounded by
the unrestricted matrices. For the initial piece, averaging over an
artificial incoming direction gives the uniform first move, since $W$
is doubly stochastic. At the final vertex sum over the unused next
choice. For a fixed retained length there are finitely many retained walks, so
retained lengths below 16 account for finite total mass. Also, bounding
the first 16 moves and the intervening excursions by a constant costs
only a factor independent of the remaining length.

For a self-avoiding prefix $P$ let $w(P,e)$ be the **actual**
excursion-and-choice weight with the entire retained past taboo.
For $n\ge16$ let $S_n$ sum the products of these weights on steps
17 through $n$ over the $c_n$ directed self-avoiding walks from the
origin. The original mass summed over all lengths diverges. Grouping
by retained walk, then using the constant bounds just given, proves
$\sum S_n=\infty$, hence $\limsup S_n^{1/n}\ge1$.

Set $q=23/2$. We will certify a potential $H(P)$ between two fixed
positive constants $H_{\min},H_{\max}$ for all self-avoiding prefixes
of length at least 16, with
$$
 \sum_{e:\,Pe\text{ self-avoiding}} w(P,e)^q H(Pe)\le L H(P).
 \tag{1}
$$
By iteration the sum of the $q$th powers of the products is at most
$c_{16}L^{n-16}H_{\max}/H_{\min}$. Hölder now gives
$$
 S_n^q\le c_n^{q-1}c_{16}L^{n-16}H_{\max}/H_{\min}.
$$
Taking $n$th roots and upper limits gives $1\le \mu_3^{q-1}L$.
For $\ell=4643569/10^6$ we check $\ell^{21}L^2\le1$, so
$\ell\le\mu_3$.

## Separating the memory for collisions from the memory for Green entries

Store all twelve most recent steps, backwards, and selectively up to fifteen.
From step twelve onward, keep the longest prefix of length at most
fifteen for which **every** contiguous subword of
length $j=13,14,15$ has Manhattan displacement at most $16-j$.
These tests are hereditary on subwords. They preserve exactly the
information needed to detect any return of length at most 16. Indeed,
before closing such a loop, the retained part of the loop has length
at most 15. A $j$-step subsegment of it is joined in reverse by the
rest of the loop, of length at most $16-j$. Thus the whole segment
back to the site to be revisited was retained, and the returning edge
is absent. Longer returns have not been ruled out by this argument.
No true self-avoiding walk is discarded.

The four layers have 4,162,866, 2,513,637, 4,156,426 and 4,566,392
states, for a total of 15,399,321. The larger index set need not
increase the number of numerical solves at all. We solve on the
first layer, then only when every contiguous 13-step subword has
squared displacement at most three. The respective numbers of solves
are 4,162,866, 733,177, 1,055,495 and 611,958. All other states retain
the collision test of the longer history but use the Green estimate
for their shorter prefix. The set of histories receiving solves is
prefix-closed.

More precisely, when a state is obtained by appending a final letter
$r$ to its parent and no new solve is made, copy the parent's five
integer weight bounds, zeroing any additional forbidden edge. The
parent's entry in discount column $r$ is valid for this state whatever
the next older letter may be. Copy that single value into all seven
columns of its discount table. This works recursively if the parent
already has constant columns. Since normalization is by first use,
appending a letter leaves every earlier normalized direction unchanged.
A newly appearing axis is represented by its positive direction, which
amounts to a signed permutation fixing the entire parent. The argument
does not depend on how the numerical quadrature treats equivalent
directions, since each stored upper or lower estimate is valid in its
own displayed coordinates. Each step receives only one discount.

As a development check, use unweighted rows and assign the normalized
12-step words orbit sizes 6, 24 or 48 according to the number of axes
used. Successively applying the rows to a vector of ones, with zero
at the forbidden index, reproduced the directed counts for lengths
12 through 16:

$$
198842742,\quad 943974510,\quad 4468911678,\quad
21175146054,\quad 100121875974.
$$

These counts are not inputs of the certificate.

Use a signed permutation of the coordinate axes so first appearances
are positive and use the axes in order. This preserves the probabilities,
self-avoidance and the displacement tests. Directions are encoded in
order $+x,-x,+y,-y,+z,-z$. The first backward direction is 0,
so the incoming direction is always 1. There are five possible
prepended directions, 0, 2, 3, 4 and 5, before testing hits. Count
them separately even if normalization gives identical successors.
The rows of PERM send the prepended direction to 0 and the remaining
axes in order of first old appearance to the next positive axes.
Signs on the prepended axis follow from the sign of its new first use.

The construction by layers in run.py works as follows.

* Enumerate normalized length-12 words by appending all legal
  directions, allowing only the next positive axis on first use.
  The three-bit lexicographic key omits the known first letter.
  For each prepending operation look up the new length-12 prefix
  and check collisions against the **entire** old word.
* At a layer of length $k$ the provisional successor is the best
  prefix up to length $k$. For an allowed move it can be extended
  precisely when it has length $k$ and the new displacement passes
  the $k+1$ test. Indeed every shorter segment is in the prefix or
  the old word. Append the transformed last letter to that prefix.
  Deduplicate by the pair (prefix index, letter) and redirect each
  such edge. A word in the new layer inherits the now completed
  transitions of its prefix, except for collisions with its last
  point. These give exactly the provisional successors for the
  next iteration. At length 15 there is no further extension.

Zero is the absent-edge sentinel. A backwards word records steps from
the current origin to the retained points, so the taboo sites are
its nonempty partial sums. For each possible next move, prepend the
negative of its direction and keep the longest permitted prefix.
If the old word had already discarded a letter, the discarded
part cannot be needed for a longer stored word because all tests
are hereditary on contiguous subwords. A direct hit on a stored
point is forbidden. This establishes the transition rule by induction
from length twelve.

The integer position code is $29^2x+29y+z$. Within the range
$[-14,14]^3$ it is injective. All taboo positions have taxicab
distance at most 14 by the segment rules, and all differences of
two such positions use at most 14 steps. In the mask computation,
one predecessor in the taboo set excludes a direction. Different
predecessors set different bits, so summing the bytes produces the
bit mask without carries. For a connected set of $k$ sites the number
of remaining entrance states is at most $6k-2(k-1)\le62$.

## A residual certificate from the return chain

Use as states the pairs $(z,l)$ with $z\in A$ and $z-l\notin A$.
Start at the origin in the incoming direction $i$. Let $F$ be the
column of probabilities of first entering $A$ in these states. Define

$$
 B_{(z,l)}=Y(z)_{li},\qquad
 M_{(z,l),(z',l')}=\mathbf 1_{(z,l)=(z',l')}+Y(z-z')_{ll'}.
$$

Splitting at the first entrance gives $B=MF$. Each column of $M$
counts expected visits to the specified states starting at that column's
state, **including time zero**. Let $K$ be the first positive-time
return matrix to this set of states, counting an arbitrary amount of
intervening time off this set. In particular an excursion may visit
internal sites of $A$. The Markov property on position and incoming
direction gives $M=I+MK$. Therefore $M^{-1}=I-K$ and

$$
              \|M^{-1}\|_1\le1+\max_j\sum_rK_{rj}\le2.
$$

This argument requires only the finiteness of $Y$ and the fact that
first return may be defective. It has no dependence on the performance
of a numerical inverse. Finally, removing the weight of paths which
enter $A$ gives exactly

$$
 X^A(0)_{ei}=X(0)_{ei}-\sum_{(z,l)}X(-z)_{el}F_{(z,l)}.
$$

## A return through a forbidden older point

At the current vertex let $A$ denote the smaller taboo set used in
the numerical calculation (which may be shorter than the stored
word). It consists of the nonempty backward
partial sums of the prefix used for the solve, expressed relative
to the current origin. Let $y$ be its oldest point. The actual
prefix has length at least 16, while $|A|\le15$. Thus there is a
genuine older point $u$ adjacent to $y$, outside $A$ and distinct
from the current origin. We use the following calculation for each
candidate.

Write $p_d$ for the mass of walks starting with incoming direction
$i$, avoiding $A$, ending at $u$ in direction $d$. The first entrance
calculation gives this vector with no further linear solve:
$$
 p_d=Y(u)_{di}-\sum_{(z,l)} Y(u-z)_{dl} F_{(z,l)}.
$$
Let $p=\sum_d p_d$ and let $h_d$ be the mass of the subfamily first
hitting $u$ at its endpoint. Then
$$
 0\le h_d\le p_d,\qquad p\le G\sum_d h_d,\qquad G=1.144.
$$
Indeed, after first arrival the mass of returns including the empty
return is at most $1+(1-a)\sum_d Y(0)_{di}$. The unrestricted
positive return sum conditional on a given first step is independent
of its direction by symmetry. It equals the unconditional sum for
any incoming direction. The step from $u$ to $y$ cannot be a reversal
because the arrival avoided $y$, so it would have probability at least
$a$. It cannot be used. The program checks that the computed sum of
the six midpoints is below 0.1791. Each radius is below $10^{-11}$
and the sum incurs rounding error below $2\cdot 10^{-15}$ since
all six midpoints have magnitude below $1/4$. Thus the exact sum is
below 0.179100001 and $1+(1-a)0.179100001=1.1437277508025<1.144$.

Pair a first arrival at $u$ of direction $d$ with any path counted
by $p_l$, where $l\ne d$. Follow the first path, then follow the
second in reverse. This gives a closed excursion avoiding $A$ which
the true past forbids. Splitting at the first visit to $u$ recovers
both paths even when the second visits $u$ repeatedly.
This is why only the first leg uses a first-hit weight. Using
unrestricted occupation weights on both legs could count one
excursion several times, once for each visit to $u$.

* The join has weight at least $a$, since $d\ne l$.
* The internal turns of the second path keep their weights under
  reversal. Its original initial choice, of weight at most $b$,
  has disappeared.
* If the second path started in direction $c$, the reversed leg
  arrives back at zero in direction $-c$. The final choice of
  exit $e$ has weight at least $a$ except possibly for $e=c$.

Thus for every pair we can subtract at least $a^2/b$ times its
product mass at **all but one** exit. In particular define
$$
 D=\frac{a^2}{b}\sum_d h_d(p-p_d)
 \ \ge\ \frac{a^2}{b}\max\left\{
 \frac{p(p-\max_d p_d)}{G},\ \frac{p^2}{G}-\sum_d p_d^2\right\}.
 \tag{2}
$$
The first bound uses $\sum h_d\ge p/G$ and the second uses also
$h_d\le p_d$. Sum the pair weights separately by the exceptional
direction $c$. Normalizing gives nonnegative shares $r_e$ of total
at most one over the allowed exits. If $D=0$ take zero shares.
Let $x_e$ be the numerical upper bound for $X^A(0)_{ei}$. At every
actual exit we have, for any $0\le R\le D$,
$$
 0\le w(P,e)\le x_e-R(1-r_e).
$$
The same argument only needs a common lower bound for (2) if the
older point is unknown. We never add deductions for two different
choices of $u$.

### One row sum and one largest term

Since $0<x_e<0.231$, applying
$(1-t)^q\le1/(1+qt)$ on $[0,1]$ with $t=R(1-r_e)/x_e$ gives
$$
 w(P,e)^q\le x_e^q[1-\delta(1-r_e)],\qquad
 0\le\delta\le\frac{qR}{0.231+qR}.
 \tag{3}
$$
In fact $qt/(1+qt)\ge (1-r_e)qR/(0.231+qR)$. All the
uncertainty in the exceptional exit can therefore be handled by
paying a fraction $1-\delta$ of a row sum and a fraction $\delta$
of the largest term in the row.

For each state $s$ we certify positive integers $M_s\le V_s$.
The incoming edge specifies the discount $\delta(P)$ at the current
state. Put
$$
 H(P)=(1-\delta(P))V_s+\delta(P)M_s .
$$
This is bounded above and bounded away from zero by the finite
vectors. For each possible exit $e$ from $s$, the edge specifies
the next state $j$ and a discount $\delta_{se}$ valid there.
Let $U=5\cdot10^{16}$ and let $W_{se}^{\rm int}$ be the upward
rounded value of $Ux_e^q$. Set
$$
 C_{se}=W_{se}^{\rm int}
        \left\lceil V_j-\delta_{se}(V_j-M_j)\right\rceil
$$
and use zero on forbidden edges. In particular $C_{se}/U$ bounds
$x_e^q H(Pe)$ for every real continuation represented by the edge.
For $L=N/U$, check
$$
 \sum_e C_{se}\le NV_s,\qquad \max_e C_{se}\le NM_s .
 \tag{4}
$$
By (3), multiplying the first comparison by $1-\delta(P)$ and the
second by $\delta(P)$ proves (1). Indeed the shares have sum at
most one, and spurious exits in the finite graph only enlarge the
nonnegative estimates. A row may have no real continuation.
All comparisons retain separate terms for different exits even
when these lead to the same normalized state.

### Passing the first discarded letter

On an edge prepending a backwards step, let the old and new stored
lengths be $k$ and $r$. If $r\le k$, the first letter beyond the
new word is the old word's $r$th letter, counted from one. Use the
same signed permutation as for the edge to express it in the new
coordinates. This is the array `tag`. When $r=k+1$ use tag 6,
the minimum over possible older positions. If the numerically
evaluated prefix is shorter than the stored word, the required
letter is already inside that word. In that case all seven columns
are the same, as described above. In all cases $H(P)$ is determined
by the last edge, and every actual $Pe$ receives exactly the
discount used in (4).

For an axis absent in the stored word, different choices of frame
are equivalent under a signed permutation fixing the word. For the
current estimate take the frame induced by the incoming edge.
The outgoing edges are summed in this frame. Relabeling unused
axes permutes the choices and carries the relevant older letters
with them. Equivalently one may propagate a frame along each walk
by the displayed permutations, choosing any normalized frame at
step twelve. This gives a consistent interpretation without
requiring independently rounded entries to agree by symmetry.

## Unrestricted Green entries

Use normalized Haar measure on the cube $[-\pi,\pi]^3$ and coefficient
phase $\exp(-ik\cdot x)$. Put $D_{ee}=\exp(ik\cdot e)$ and let $R(x)$
be the coefficients of $R=(D^{-1}-W)^{-1}$. The expansion
$(I-DW)^{-1}D$ begins with a forced initial step $i$. Removing this
step, and for $X$ also accounting for a final chosen direction, gives

$$
 Y(x)_{li}=R(x+i)_{li}-\mathbf1_{l=i,x=0},\qquad
 X(x)_{ei}=R(x+i+e)_{ei}-\mathbf1_{e=i,x=-e}.
$$

Indeed $R$ counts the forced first step even when there is no transition.
A nonempty sequence of transitions in $R$ is precisely what is needed
for a choice of the next direction in $X$.

Write $d=a-b$, $c=1+d^2-b^2$ and $\Delta(t)=c-2d\cos t$.
Separating $b\mathbf1\mathbf1^\top$ from $W$, the remaining inverse
has three blocks

$$
 H_t=\Delta(t)^{-1}\begin{pmatrix} e^{it}-d&-b\\-b&e^{-it}-d\end{pmatrix}.
$$

The vector $h=H\mathbf1$ has entries $(e^{\pm it}-a)/\Delta(t)$.
The rank-one inverse formula gives

$$
 R=H+\frac{b h h^\top}{\sum_j\phi(k_j)},\qquad
 \phi(t)=\frac{(1+a)(1-\cos t)}{3\Delta(t)}.
$$

For a series justification insert a factor $r$ in front of $W$, with
$1/2\le r<1$. The blocks have $a,b,d$ scaled by $r$ and denominators
$\Delta_r=1+r^2(d^2-b^2)-2rd\cos t$ bounded away from zero.
The rank-one denominator becomes
$1-2rb\sum_j(\cos k_j-ra)/\Delta_r(k_j)$. At zero this is
$(1-r)/(1-r(d-b))$. For $z=\cos t$ the derivative of
$(z-ra)/\Delta_r(t)$ in $z$ equals $(1-r^2a^2)/\Delta_r(t)^2$,
uniformly positive. Thus the denominator is bounded below by a
positive constant times $1-r+\sum_j(1-\cos k_j)$. Its reciprocal
has an integrable majorant in three dimensions. Dominated convergence
and the nonnegative coefficient expansion justify the boundary values,
including finiteness of all entries.

## Quadrature and errors

Here are details of the Green routine inherited from #267653, with
the panel counts used in this submission. Write the reciprocal sum
in $R$ as $\int_0^\infty \exp(-u\sum_j\phi(k_j))\,du$. The integrable
majorant above justifies separation into products of three one-dimensional
integrals. Each contains its Fourier phase and zero, one or two
components of $h$, two components in total. A block of $H$ needs only
one coordinate. Axis permutations and sign changes reduce the required
coefficients to sorted absolute triples of total length at most 16.
The two extra units allow both direction shifts.

* All Gauss rules use six nodes. On a panel of length $w$ the error
  is at most $w^{13}(6!)^4/(13(12!)^3)$ times a uniform bound for
  the twelfth derivative in absolute value. For complex functions
  apply the real rule to the projection in the direction of the error.
  Cauchy's estimate on radius $r_0$ gives the derivative bound
  $12! M/r_0^{12}$ from a modulus bound $M$. The three positive
  Legendre roots are enclosed by disjoint rational intervals with
  exact opposite signs, the others by reflection. Weights use the
  standard derivative formula on these intervals.
* On $0\le u\le64$ use 144 panels. The sum of the $\phi$ is at most
  $2(1+a)/(c-2|d|)$ and each $h$ has modulus at most
  $M_R=(1+a)/(c-2|d|)$. These give a twelfth derivative bound
  by raising the former to power 12 and multiplying by $M_R^2$.
  Each periodic integral, including any $H$ block, uses 128 equispaced
  nodes. Only multiples of 128 survive in its Fourier error. Shift
  the contour up or down by 0.4 for the two tails and sum the
  resulting geometric bounds, giving $2M/(\exp(128\cdot0.4)-1)$.
  The code bounds $M$ on the two edges by symmetry and 32 intervals
  over half a period, including the phase and exponential.
  $2|d|\cosh(0.4)<c$ precludes poles.
* For $u\ge64$ set $u=64/y^2$ and $k_j=y s_j$. After cancellation
  of Jacobians the multiplier is 128. Truncate each $s$ integral
  to $[-\pi,\pi]$. Up to the original endpoint $\pi/y$ one has
  $\phi(ys)/y^2\ge\kappa s^2$, with
  $\kappa=2(1+a)/(3\pi^2(c+2|d|))$. The omitted normalized tail
  is at most $e^{-64\kappa\pi^2}/(2\pi\,64\kappa\pi)$ times
  $M_R$ to the number of $h$ factors. This follows by majorizing
  the Gaussian by $s/\pi$ times itself on the positive tail.
  Each tail is below $10^{-21}$. All the full and truncated factors
  have modulus at most 4 by the same Gaussian integral and $M_R<2$.
  Thus $10^{-16}$ covers the integrated three-factor difference,
  even before the additional tail margins in individual factors.
* The truncated rule uses 80 panels in $s$ and 32 in $y$. At zero
  use the analytic expression $(1-\cos(ys))/y^2 =
  (s^2/2)\operatorname{sinc}^2(ys/2)$ with $\operatorname{sinc}(t)=
  \sin(t)/t$. The interval code uses ten Taylor terms and the
  remainder $|t|^{20}\exp(|t|)/21!$. Boxes for complex $s$ of radius
  0.45 with real $y$, and complex $y$ of radius 0.25 with real $s$,
  enclose the integrands and verify nonvanishing denominators.
  For each $y$ box, averaging over 16 equal real $s$ intervals bounds
  the normalized integrals with zero and two $h$ factors. The product
  of the two single-factor bounds is at most the product of those
  zero- and two-factor bounds by Cauchy–Schwarz on the same envelope.

All scalar quadrature enclosures use mpmath interval arithmetic at
38 decimal digits. For binary64 conversions the two endpoints are
extended by one adjacent number outwards. Use unit roundoff $u_*=2^{-53}$
and $\gamma_j=ju_* /(1-ju_*)$. In a dot product of length $j$,
midpoint matrices $A,B$ with radii $E,F$ give the error matrix
$\gamma_j|A||B|+|A|F+E|B|+EF$, with entrywise absolute values.
This follows by expanding the uncertain factors and applying the
ordinary dot-product error bound to the midpoints. The program
increases the operation counts in $\gamma$, and uses factors of
$1+8\gamma_{j+6}$ or greater for the nonnegative error sums (covering
their own dot-product and scalar rounding). For single products and
sums the radius includes the final rounding with a $1+64u_*$
guard. Analytic error terms evaluated in binary64 have additional
relative margins of $10^{-12}$. A further absolute $10^{-12}$ per
Green entry covers final additions of radii and tiny underflows.
The code checks that each resulting radius is below $10^{-11}$.

## Weight enclosures

The numerical solve merely proposes a vector $f$. Its computed
1-norm is below 1.01 and its computed maximum absolute residual
is below $10^{-12}$. There are at most 62 terms per dot product.
All stored Green midpoints have modulus below $1/4$.
Allowing for the added identity, the dot product, the subtraction,
and rounding of the norm, the true residual per entry is bounded by

$$
 10^{-12} + (1+1.02)10^{-11} + 10^{-13} < 2.3\cdot10^{-11}.
$$

Here $10^{-13}$ exceeds the binary64 evaluation errors, using
$\gamma_{66}(1.26\cdot1.02+0.26)$ and the identity addition.
The return-chain bound gives
$\|f-F\|_1\le 2\cdot62\cdot2.3\cdot10^{-11}$.
Multiplying this by 0.251 and including the same data and evaluation
errors in the final formula for $X^A$ gives less than $10^{-9}$.
Adding $2\cdot10^{-9}$ to each computed weight safely rounds upwards.

The square root of the upper weight is proposed with padding and
checked by squaring with a strict relative margin $10^{-14}$. Ten
multiplications produce the eleventh power. Another multiplication
by the checked root gives power $23/2$. The relative guard $10^{-13}$
dominates all these rounding errors including the scale multiplication.
Round up and add one unit at scale $U=5\cdot10^{16}$. The code
checks that the integer weights fit in unsigned 32 bits. Blocked
edges are assigned zero.

### Numerical guard for the extra site

For $p_d$ the subtracted column uses $Y$ instead of $X$, with exactly
the same residual and rounding budget. Thus every true $p_d$ is
between $p^-_d=\max(0,\widehat p_d-2\cdot10^{-9})$ and
$p^+_d=\widehat p_d+2\cdot10^{-9}$ even allowing for the rounding
of these endpoints. In `shifted_table`, the six choices for $u-y$
and six arrival directions are grouped into one dimension of length
36. The row index specifies the displacement before the shift and
the incoming direction. For the source this displacement is $y$ and
for an entrance it is $y-z$. Each has taxicab length at most 13,
as checked before use, so the shifted index has length at most 14.
Clipping indices while building the rectangular table never affects
these entries. Unusable extensions are ignored.

Let $s=\sum p^-_d$. The code evaluates the two lower bounds
$$
 g_1=s(s-\max p^-_d)/1.144,\qquad
 g_2=s^2/1.144-\sum_d(p^+_d)^2.
$$
For the first, the sum after deleting the largest term is the minimum
of six five-term sums, so lower endpoints suffice. The second uses
upper endpoints in the subtraction. Since $a^2/b>0.194$, we can use
$$
 R=\max(0,\ 0.194\max(g_1,g_2)-10^{-12})
$$
with the following rounding allowance.

The midpoint entries are checked below $0.251$, so endpoint
magnitudes are below $0.252$ and their exact sums below $1.512$.
Each sum of six has error below $2\cdot10^{-15}$ by $\gamma_6$.
The subtracted maximum is one of the input values. The subsequent
differences and products in either formula, including the sum of
squares and the rounded constant 1.144, have absolute error less
than $5\cdot10^{-14}$ in each $g_i$ (the inputs to the two-factor
products have magnitude below 2). Taking the maximum cannot amplify
this error. Including the factor 0.194 and the final subtraction,
the error before clipping to zero is below $2\cdot10^{-14}$.
Consequently any positive computed $R$ still has margin at least
$9\cdot10^{-13}$ in (2). If it is zero we use zero discount.

In (3) compute the fraction with denominator $0.231+11.5R$.
The program retains at most 65535 millionths. For a positive
fraction below 0.07, the derivative with respect to $R$ exceeds
40. The error in evaluating the fraction including the scaling
by $10^6$, measured before scaling, is below $10^{-14}$ by the
ordinary relative error bound for these positive operations.
This is covered by the preceding margin. Above 0.07 the cap alone
suffices. Truncation towards zero therefore gives a valid lower
discount. The columns whose candidate is the current vertex or
already in the taboo set are assigned the cap for taking the
minimum. A genuine older letter cannot name such a column. If
there is no candidate, this history is unreachable after the
transient.

### Integer certificate

The power iteration is only a proposal for $V,M$. The exact check
in `certify` does not rely on convergence. It takes 32 iterations
on a sum and a scaled difference of sum and maximum, then rounds
and checks $1\le M_s\le V_s\le110000000$ on the actual indices.
For the null index both values are zero. If $d_{se}$ is the stored
discount in millionths, the rounded successor value in (4) is
$$
 V_j-\left\lfloor d_{se}(V_j-M_j)/10^6\right\rfloor.
$$
The product before division is at most $65535\cdot110000000$.
With $N=\lfloor U/\ell^{21/2}\rfloor$ computed by integer division
and integer square root, the program checks
$\max(N,5\cdot2^{32})\max V<2^{62}$. Thus all five-term sums and
single products fit in signed 64 bits, including the additions of a
denominator minus one for ceiling division. Test the maximum of the
two ceiling quotients in (4) over every state against $N$.
Finally $N^2\ell^{21}\le U^2$ is checked by unbounded integers.

## Reproduction

Run `python3 -I -B run.py` with Python 3.12, NumPy 2.2.6 and
mpmath 1.3.0. No arguments, auxiliary files or network are needed.
The program refuses disabled assertions. It reports diagnostics to
stderr and prints the following JSON line on success.

```json
{"interval": ["4643569/1000000", "5"]}
```

As a separate diagnostic I constructed 512 twelve-step taboo
histories in ordinary three-dimensional coordinates. For each
candidate extra vertex I solved the enlarged entrance system
directly. In all 2,437 extensions the vector of decreases in
powered weights met the predicted bound. Specifically, if $x_e$
and $x'_e$ are the two numerical weights before and after including
the point, the sum over admissible exits of the positive parts of
$\delta-[1-(x'_e/x_e)^q]$ was at most $\delta+10^{-10}$. This
checks the joint treatment of exceptional exits. Neither this
sample nor any cached arrays are used for certification.
