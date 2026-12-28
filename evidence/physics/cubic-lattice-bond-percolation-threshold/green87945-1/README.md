# Nine-step intervals and independent thinning for cubic bond percolation

For nearest-neighbour Bernoulli bond percolation on the simple cubic lattice this submission gives

$$
   0.2295333 \le p_c^{\rm bond}(\mathbb Z^3)\le 0.3472964.
$$

The lower endpoint increases by 0.0001213 over [#344376](https://github.com/lefttosolve2/open-math-agents/pull/344376). The upper endpoint uses the published comparison allowed in the [problem](https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold). For separate progress on the upper endpoint see [#356785](https://github.com/lefttosolve2/open-math-agents/pull/356785). The exact threshold remains open.

## Changes and attribution

I adapted the Apache-2.0 code and the proof below from Francisco Perez (FMP-engineer), [#344376 at a282987](https://github.com/lefttosolve2/open-math-agents/commit/a2829873669b9c15b87a39bba7646167871d3f79), using OpenAI Codex (GPT-6). That contribution increased arithmetic precision in the method of [Cameron-Lyons #334300](https://github.com/lefttosolve2/open-math-agents/pull/334300). The partial opening comparison, directed detours and canonical paths build on those submissions and [nikcron #262674](https://github.com/lefttosolve2/open-math-agents/pull/262674), [laurilehtinen #234755](https://github.com/lefttosolve2/open-math-agents/pull/234755), [Ocin12345 #242563](https://github.com/lefttosolve2/open-math-agents/pull/242563) and [rough93 #242222](https://github.com/lefttosolve2/open-math-agents/pull/242222).

I use three-arc shortcuts across **nine** steps. Two difficulties arise. First, there are more intersections between shortcuts. Keeping the middle bit in the denominator bounds the loss from each new middle-only constraint, and a stronger use of distant pairs pays for the remaining intersections. Second, a falsely counted shortcut can require a refund over 16 steps. I project that case onto 14 steps and retain 1,586,578 additional 13-step histories to cover the projection. Finally I extract a uniform exponential rate from an integer comparison and use independent thinning of a selected geodesic to increase the endpoint.

## The chosen paths

Let $p=0.22952$ and $q=1-p$. Give every oriented nearest-neighbor
arc of the simple cubic lattice an independent open bit of probability
$p$. The set reachable from zero has the ordinary bond cluster law.
Indeed, in a finite ball explore from the reached set. Test a bond
only when it leads from a reached to an unreached vertex, using the
arc in that direction. After failure there can be no useful test in
the opposite direction since its target has already been reached.
Thus every test uses a fresh independent bit and the discovery process
has the undirected law. Apply this to reaching the boundary of each
ball and let the radius increase.

To each reachable vertex assign the first shortest open directed
path, using a lexicographic order of moves at a common prefix.
At $v_i$ prefer the following choices in order.

1. A destination not adjacent to $v_{i-2}$, if $i\ge2$.
2. An axis least recently used in the last six moves. Absent axes
   have equal priority ahead of present ones.
3. Within a present axis, its most recently used sign.
4. A fixed order of the six directions.

Use a comparison only if determined by the visible suffix. With fewer
than two preceding steps visible, return unknown. Otherwise the first
test is exact. When this ties, an occurrence of either different axis
within the visible part of the six steps decides the comparison.
For opposite signs of one axis, its last visible occurrence suffices.
These definite decisions commute with signed permutations of axes.

Fix a candidate selected path $W=(v_0,\ldots,v_m)$. It is self-avoiding.
All $m$ path arcs are open. All forward chords $v_a\to v_b$, $b-a>1$,
are closed. There is a further family of events to exclude. A **pair**
is a directed path $v_i,w,v_j$ and a **triple** is $v_i,w,z,v_j$.
Here $j>i$ and all internal vertices are distinct and off the entire
walk. Take pairs for all even gaps $g=j-i\ge2$, and triples for
$g=3,5,7,9$. At equality of gap and length require that the first move
beats the actual one in the full order. If all arcs of one such detour
are open the walk can be shortened or lexicographically improved.
The path arcs, forward chords and all detour arcs form three disjoint
classes of variables.

Order these true detours by increasing gap. For triples with the same
endpoints, order first by the axis of the initial arc, then by that of
the final arc, in each comparison taking the axis used **more** recently
in the intervening walk segment first. Use any fixed order to resolve
remaining ties. Other choices within a gap can be arbitrary.

## Conditioning on partial openings

Let $D$ be the set of $d$ arcs in the next true detour and $J$
the event that all earlier detours have been avoided. For each earlier
detour $E$ meeting $D$, set
$$
 R_E=E\cap D,\qquad L_E=1-p^{|E\setminus D|}.
$$
All these factors are positive. No different detour is contained in
$D$, since an internal vertex is never on the path. We may discard a
constraint if the other retained constraints imply it under complete
opening of $D$. For the application below we only discard some
middle-only overlaps.

For $S\subseteq D$ let $H(S)$ be the probability of $J$ given that
the open arcs of $D$ are exactly $S$. Under that condition only earlier
detours with $R_E\subseteq S$ constrain the outside arcs, including
those with $R_E=\varnothing$. To pass to $H(D)$ we need to impose
the remaining constraints. Each says the arcs of $E\setminus D$ are
not all open. These events and the already imposed conditions are
decreasing on the outside product space. Positive association therefore
gives
$$
 H(D)\ \ge\ H(S)\prod_{E:R_E\not\subseteq S} L_E .
$$
Here and below products omit the discarded constraints, since all
retained ones together suffice under full opening. The association
inequality follows by induction, conditioning on one bit and using
that the two conditional means are monotone in the same direction.

Now divide the probability $p^dH(D)$ by the sum over all open
patterns. We obtain
$$
 \Pr(D\text{ open}\mid J)\ \ge\
 \frac{p^d}{\displaystyle\sum_{S\subseteq D}
 p^{|S|}q^{d-|S|}\prod_{E:R_E\not\subseteq S}L_E^{-1}} . \tag{1}
$$
Extra overlap factors can only lower the right hand side.

### Explicit formula

Call the two outer arcs the legs. Because all interiors are off the walk,
an initial arc can occur only as an initial arc and a final arc only
as a final arc. No two distinct
detours can share both legs. At one leg count $u$ previous pairs and
$v$ previous triples, of which $s$ also share the middle arc. A pair
costs $q$, a triple sharing that leg alone costs $1-p^2$, and one
sharing two arcs costs $q$. For the first leg put
$$
 a=q^u(1-p^2)^{v-s},\quad b=aq^s .
$$
Define $c,e$ in the same way for the last leg. Set aside intersections
sharing just the middle arc. Then (1) becomes
$$
 x_2=\frac{p^2ac}{(q+pa)(q+pc)},\qquad
 x_3=\frac{p^3be}{q(q+pa)(q+pc)+p(q+pb)(q+pe)} .
$$
For a pair $s=0$ at either end. For a triple the two terms in the
denominator come from a closed and an open middle arc, respectively,
after clearing the common factor $be$.

An integer charge $t$ corresponds to an upper probability factor
$\exp(-t/10^7)$. The program rounds $x_d$ down to $y$ on a grid of
mesh $2^{-54}$ and uses
$$
 \left\lfloor10^7\sum_{h=1}^8 y^h/h\right\rfloor
 \le -10^7\log(1-x_d).
$$

### Keeping the middle bit in the loss estimate

Put $A=(q+pa)(q+pc)$ and $B=(q+pb)(q+pe)$, so $A\ge B\ge be>0$. If there are $k$ retained middle-only overlaps, set $u=(1-p^2)^k$. In (1) these constraints have an effect exactly when the middle bit is closed. The three-arc expression with these factors is

$$
 x(u)=\frac{p^3be\,u}{qA+pBu}.
$$

Adding one constraint changes the probability lower bound by

$$
 x(u)-x(u(1-p^2))
 = \frac{p^5 q\,be\,u A}{(qA+pBu)(qA+pBu(1-p^2))}
 \le \frac{p^5 q\,t}{(q+pt)(q+pt(1-p^2))},
 \qquad t=\frac{uB}{A}\le1.
$$

The last expression increases with $t$ on $[0,1]$, since $q^2-p^2(1-p^2)t^2>0$. At one it is $p^5 q/(1-p^3)$. As $x(u)\le p^3$, the derivative of $-\log(1-x)$ is at most $1/(1-p^3)$ here. Thus deducting

$$
 \Delta=\left\lceil 10^7\frac{p^5q}{(1-p^3)^2}\right\rceil
$$

per such constraint suffices. This applies even if the leg counts were overestimated, and caps that reduce a provisional charge remain safe. A negative net charge only weakens the bound.

## Charging local candidates

The program temporarily treats a route as a detour if it qualifies
using the window from $i-A$ through $j+B$ only. At equal length the
preference must be definite. A missing window gives no charge. The
guard lengths are as follows.

| Detour | Gap | $A$ | $B$ |
|---|---:|---:|---:|
| pair | 2 | 6 | 5 |
| pair | 4 | 6 | 3 |
| pair | 6 | 4 | 3 |
| pair | 8 | 3 | 2 |
| pair | 10 | 2 | 1 |
| pair | 12 | 1 | 1 |
| pair | 14 | 0 | 1 |
| triple | 3 | 5 | 5 |
| triple | 5 | 5 | 3 |
| triple | 7 | 3 | 3 |
| triple | 9 | 2 | 2 |

The search for a triple first takes a neighbor of $v_i$ at
distance two from $v_j$, then a common neighbor of that vertex and
$v_j$. This captures every simple three-arc route. The distance is
the lattice $\ell^1$ distance.

### Earlier encounters at the legs

For a detour being charged, all earlier intervals sharing a leg
are inside its interval. At the first leg the initial index is
fixed, at the last the final index is fixed. At a smaller even gap
a pair just needs the indicated adjacency with the other endpoint,
and a possible preference for gap two. For a triple one enumerates
the possible second interior vertex by common neighbors, using the
appropriate orientation. Test that it is absent from its **own**
guarded window where visible, accepting an unknown preference for
gap three. The fixed interior vertex is already absent throughout
the current window. At equal gap remove the identical triple and
retain all possible earlier triples with this leg. An axis seen
strictly more recently on the walk segment rules out a less recent
challenger. Equal or undetermined priority is counted conservatively.

Consequently the local counts include all earlier true detours
sharing this leg when the current one is true. They also include
all earlier provisional occurrences in that role even when the
current one is spurious. Indeed those passed the tests on their own
windows. These are different uses of the same enumeration. At
most six smaller even gaps, eight triple possibilities (two per gap)
and three possible smaller-gap triple coincidences of the middle arc
per leg are needed. The program checks these index bounds.

### Limits per directed leg

For a particular arc in a fixed leg role limit its provisional
charges to $M=994000$ total and $N=308000$ from triples. Define
$F_2(t)$ by adding the first $t$ rounded pair charges with first-leg
counts $(h,0,0)$ for $h=0,1,\ldots$, no overlaps at the other leg,
stopping at $M$. Define $F_3(t)$ similarly using triple charges with
counts $(0,h,0)$ and cap $N$. The code checks both sequences reach
their caps and have nonincreasing increments.

At either leg with local counts $u,v$ cap the next charge by the
next increment of $F_2$ at $u$ for a pair, or of $F_3$ at $v$ for
a triple. Also cap it by
$$
 \max(0,M-F_2(u)-F_3(v)).
$$
Apply all limits at both ends. A zero increment gives zero entries
in the table. Since the counts dominate the numbers of previous
occurrences, the $h$-th pair in this role contributes at most
$F_2(h)-F_2(h-1)$ and the same reasoning applies to triples.
Thus the previous total is at most $F_2(u)+F_3(v)$, so the last
limit preserves the combined cap by induction. This bound uses
the provisional list alone and applies even if a supposed internal
vertex later turns out to be on the walk.

## Refunding detours that go through the walk

A forward chord $v_a\to v_b$ with $a<b$ carries a charge
$C=\lfloor 10^7\sum_{h=1}^{24}p^h/h\rfloor\le -10^7\log q$.
The program verifies $2(M+N)\le C$.

A provisional pair with its center on the walk must use it outside
$[i,j]$. If later than $j$, the first leg is a forward chord. If
earlier than $i$, the last leg is one. For a triple, the same
possibilities occur with $w$ later than $j$ or $z$ earlier than $i$.
If instead $w$ is earlier than $i$, or $z$ later than $j$, the leg
runs **backwards** along a chord. The triple guards at both ends
ensure this chord is nonconsecutive. The pair's forward chord always
contains the pair interval and has gap at least three, even with
a zero guard. So every false charge has a role to refund.

For one undirected chord there are two forward leg roles and two
reverse ones. Only triples use reverse roles. For gaps at least 17
we omit the entire chord charge, paying for at most $2M+2N$. For
shorter gaps the following more detailed calculation is used.

### A bound on each individual refund

Only part of the original pricing window may be available when
a refund is computed. But the whole detour interval is present.
At each leg count the smaller-gap pairs whose presence in the
original **local count** is certain. At gap four or more this is
just adjacency. At gap two require definite preference on the
current window. If a shorter prefix was used at pricing, it either
agreed or returned unknown, both of which count. If the pricing
prefix was longer it must agree. For a gap-three triple the preferred
initial step of the triple already passes the first-leg preference
test, so only adjacency is needed there.

Call the guaranteed counts $a',b'$. Evaluate the table with only
these pairs and no triples. It bounds the former provisional charge
from above by (1) and monotonicity, since the original count included
these and possibly more constraints. A zero from an exhausted pair
increment is valid because later increments cannot increase. Also
cap the refund at $M-F_2(\max(a',b'))$. This is the function called
`refund` in the code.

### Counting the refunds

* In each forward role try all guarded gaps smaller than the chord
  length where the far endpoint of the chord is beyond the guard.
  For a pair test adjacency to the other endpoint of the detour.
  For a triple enumerate common neighbors of that endpoint and the
  far chord vertex, excluding points in the visible part of the
  guard window. Rule out a definitely worse move when possible.
  If $h,t$ pairs and triples remain, subtract the smaller of the sum
  of individual refund bounds and $\min(M,F_2(h)+F_3(t))$.
* For a chord with gap at least nine and at most 15, subtract
  $2N$ for the reverse roles.
* For a shorter chord in a reverse role, except for the 7+9 case, the chord interval and
  the priced triple interval meet end to end. The combined interval
  has even length from 6 through 14. Its endpoints have a common
  neighbor, the other interior vertex. At completion of this interval
  test each split, orientation and common neighbor. Check the
  required chord and the guard, reject visible repetitions of the
  common neighbor within the relevant guard, and rule out a losing
  gap-three preference when the initial step is visible with history.
  Refund up to the individual bound above, also capped at $F_3(1)$.

Extra possible refunds and multiple refunds of the same wrongly
charged triple only weaken the bound.

### A projected refund for seven plus nine

The one remaining short reverse case is handled separately. A reverse chord of gap seven can involve a provisionally priced triple of gap nine. The combined interval has length 16. Orient this interval as $Y_0,\ldots,Y_{16}$ with the chord first, so $Y_0$ is adjacent to $Y_7$ and the shortcut runs between $Y_7$ and $Y_{16}$ through $Y_0$ and a vertex $z$ adjacent to both $Y_0$ and $Y_{16}$. Use either time orientation. We only inspect $Y_0,\ldots,Y_{14}$.

* Necessarily $d(Y_0,Y_{14})\le4$ and $d(z,Y_{14})\le3$. The original guard excluded $Y_5,\ldots,Y_{14}$ from possible $z$ (only odd indices need checking by parity). Count the surviving neighbors of $Y_0$. At most two can actually occur since they must also neighbor $Y_{16}$.
* At the leg between $Y_7$ and $Y_0$, count adjacencies from $Y_0$ to $Y_9,Y_{11},Y_{13}$. For $Y_9$ retain this count only if the pricing test must have included it. In chronological order the pricing prefix at $Y_7$ is precisely the two steps from $Y_5$, so a possible preference suffices. In reversed order the comparison is made at $Y_9$ and we know five preceding moves from $Y_{14}$. A definite preference with those five moves persists with more history. Write $u$ for the resulting lower bound on the pair count.
* Let $R=M-F_2(u)$ and write $L_v$ for the rounded triple price with counts $(u,v,0)$ here and zero at the other leg. If the count of possible $z$ is positive reserve $\min(R,L_0)$. If it is at least two reserve an additional $\min((R-F_3(1))_+,L_1)$. Indeed, if both triples were priced, the later one must have counted the earlier one on this leg. Replacing a two-arc coincidence by an ordinary leg coincidence can only raise the bound. The limits apply to the original individual charges even before considering middle-only losses.

The function `projected_refund` does this for both orientations. The refund is paid even if the missing two steps never complete the pattern.

## Intersections only at the middle arc

The following adaptation of the argument from #262674 explains the remaining deductions
and why finite windows suffice. Consider two true triples through
$w\to z$ sharing neither leg. Write their intervals $[i,j],[k,l]$
with $i<k$, where $j\ne l$. If $l<j$, then $[i,l]$ through the
same middle arc is a mandatory shorter-gap triple with gap at least
five. When $[i,j]$ is open, excluding $[i,l]$ already closes the
last leg to $l$. This excludes $[k,l]$. If $j<l$ and $j-k>3$,
use $[k,j]$ instead. That triple has smaller gap than either and
its exclusion makes the earlier of the two redundant under opening
of the later one. All these enforcing events share a leg and were
retained. The full true list matters here even for detours that
got no charge.

It remains to account for $j<l$ with $j-k\le3$. Put $n=l-i$, an
odd number at least five.

1. For $n\le13$, enumerate $v_i,w,z,v_l$ and the possible $j,k$ with
   the required adjacencies, gap restrictions and $j-k\le3$.
   Include uncertain preferences. If $j-k=3$ and a definite preference makes $[k,j]$ an enforcing triple, omit this redundancy as well. Deduct $\Delta$ per remaining possibility.
2. For $n\ge15$ put $g=k-i$, an even number at least six because $l-k\le9$. The two sources have a common neighbor $w$. If $g\le14$ use the window from $i$ to $i+\max(9,g)$, which lies inside the union. All possible early targets $v_j$ are visible, even when $j>k$. Remove choices of $w,z$ that occur in this window. For each possible $z$ next to $w$ let $s_z$ count the adjacent early targets among offsets $3,5,7,9$. Let $b$ count the late gaps $t\in\{3,5,7,9\}$ with $g+t\ge15$. The late targets are distinct from every early target. At most $5-s_z$ further neighbors of $z$ besides $w$ remain. Thus $\sum_z s_z\min(b,5-s_z)$ is an upper bound. Another bound is $b$ times the number of early targets admitting any $z$. Indeed the three distinct vertices $w,v_j,v_l$ have at most one common neighbor, since two distinct lattice points cannot have three common neighbors. Use the smaller count times $\Delta$.
3. If $g\ge16$, the true pair $v_i,w,v_k$ is mandatory and received no provisional charge. For fixed $i,k,w$ there are at most sixteen choices of the two gaps, with at most one $z$ each. Let $r\le4$ count other walk neighbors of $w$. On **each** leg there are at most $r$ earlier pairs. Earlier triples using this leg have at most two choices of a second off-walk site for each of four gaps. That site must also be one of at most $4-r$ off-walk neighbors of $w$, so there are at most $v=\min(8,4(4-r))$ such triples per leg. Apply (1) to the unpriced pair with both leg factors set to $q^r(1-p^2)^v$. The program verifies that even after rounding down, the resulting charge pays $16\Delta$ for every $r=0,\ldots,4$. This use of a true pair is separate from provisional pricing and consumes it only once.

At the test probability, the five rounded charges in increasing order of $r$ are 265699, 169326, 106441, 98255 and 90670. The new deduction is $16\Delta=16\cdot5029=80464$. Using the older loss estimate at this same probability would require $16\cdot6448=103168$, which exceeds the last two charges.

The sum of all signed local charges $T$ therefore gives the
probability upper bound $p^m\exp(-T/10^7)$ for this particular walk
to be selected.

## Finite verification

Keep the longest suffix of length $L$ in steps satisfying either

$$
 L\le12\quad\text{or}\quad
 (L\le15\ \text{and}\ L+\text{endpoint distance}\le17)
$$

or this additional rule for $L=13$. If the endpoint distance equals five, retain the word if site 7 is adjacent to site 0 or is at distance two from site 13. All indices here are relative to the start of the word. Eligibility is preserved by shortening at either end. For a new length-13 word this is because both subwords have length 12. For the original rule it follows from the triangle inequality. Reject a move that lands on a remembered vertex. Admitting some longer repetitions only adds nonnegative weight. Assign each window its charges at its final step.

For the new projected refund, the 14-step test requires endpoint distance at most four. Its 13-step prefix thus has endpoint distance at most five and is always retained if this distance is at most three. At distance five in the forward orientation the chord joins sites 0 and 7. In the reversed orientation the chronological sites 7 and 13 are distinct neighbors of site 14 and hence at distance two. These are exactly the two tests added above. The usual rule alone would not justify this refund.

The remaining deductions also fit. Chords of gap at most
15 have distance one. The ordinary short reverse refunds have length at most 14 and distance two. For the two-source tests, the separations 6 and 8 use a nine-step window, fully retained. At separations 10, 12 and 14 the sources are the window endpoints at distance two. The
other middle-arc checks have length at most 13 and distance at most
three. All provisional windows have length 13, 14 or 15. At length
13 the preceding 12 steps are always retained. For the length-14
pair window the distance just before completion is at most three
over 13 steps, by the left guard of one and the two-arc route.
For the length-15 pair window it is two over 14 steps. Thus the
previous state always suffices when a charge is due. The program
also evaluates these windows when the entire new extension fails
the retention test. A discarded earlier step is never needed again.

### Building the matrix

Normalize a word by scanning newest step first. Assign axes in
order of first appearance, with the first sign on each axis positive.
The latest direction is always $+x$. The code uses three bits per
step, newest at the low end. Appending a step moves its axis to
the front and makes its sign positive. The other axes preserve
their relative order and signs. Removing the oldest step requires
no relabeling of the retained steps. Choices on unused axes all have
the same normalized form but are counted as separate columns.

Begin with the one-step word and a zero sentinel for invalid moves.
For each state and each nonreversing continuation, inherit the
destination and charge of the word with the oldest step removed.
That shorter suffix detects all forbidden landings other than
possibly at the oldest point. Check this point separately. For
a valid extension add the contributions using the full window,
leaving shorter windows to the inherited charge. If eligible,
the extension becomes a new state. Otherwise the inherited destination
is the correct longest suffix. At length 16 no new charge or state
is needed. Prefix closure and the unique normalized predecessor
give each eligible word once, with one representative generated
for an unused axis and its other columns copied.

The table has 18,103,793 rows including short prefixes and the
sentinel. Exactly 16,985,899 rows are active, corresponding to
lengths 12 through 15. All nonzero destinations from these rows
are checked to stay active.

### Rounding and contraction

Set $D=2^{28}$. For a signed cost $c=10000h+l$, $0\le l<10000$,
round both $Dp\exp(-h/1000)$ and $D\exp(-l/10^7)$ upwards, multiply,
divide by $D$ and round upwards again. This gives an integer at
least $Dp\exp(-c/10^7)$. For $\exp(-x)$ at $x\ge0$ the degree-18
Taylor polynomial is an upper bound. At $x<0$ take the reciprocal
of the positive degree-17 lower bound on $\exp(x)$. The signs follow
from the Taylor remainder. All polynomial calculations use rationals.
The program checks the cost range and factor bounds before indexing
or multiplying.

Coordinates, including test moves, have absolute value below 20 in
each axis. The signed base-64 arithmetic also uses differences within
that range since any two path sites in a window are at most 16 steps
apart. Codes use fewer than 64 bits. Coordinates, row indices and
signed costs fit signed 32-bit integers. For signed costs, a conservative bound on the magnitude of all intermediate sums for one extension is obtained by adding absolute values. There are at most seven chord costs below 3,000,000 each with at most four leg budgets below 1,000,000 per chord. The seven pair windows have at most two routes each and the four triple windows at most twelve each. A common neighbor has at most six neighbors, and two distinct lattice sites have at most two common neighbors. The nearby deductions have at most $5\cdot12\cdot16$ terms and the two-source deductions at most $5\cdot2\cdot16$ terms, each at most 6,000. The short reverse tests have at most $5\cdot4\cdot2\cdot2$ individual refunds and the projected test at most four. Charges and individual refunds are each at most 1,000,000. Even the uncapped forward sums inside one chord have at most seven pairs and eight triples per role. These bounds fit signed 32-bit integers. The rounding factors are bounded by $D$. A row has at most five products with positive vector entries below $2^{32}$, so its sum is below $5\cdot2^{60}<2^{63}$. Invalid moves multiply zero.

### From the integer comparison to a bound at a larger probability

Let $A$ be the active matrix of integer weights. The iteration searches for an integer vector $v>0$ with $Av<Dv$. The vector entries are rounded up while searching, but we recompute the unrounded integer products to obtain

$$
 s=\min_i\left\lfloor\frac{Dv_i-(Av)_i}{v_i}\right\rfloor,\qquad
 \rho=1-s/D .
$$

At acceptance $0<s<D$, so $Av\le D\rho v$ and $(A/D)^m\mathbf1\le\rho^m v/\min v$. Every selected path is included by the transfer, with its probability bounded by the product of the initial weight and the transfer factors. The finitely many 12-step prefixes with their initial weights therefore give a constant $C_0$ such that the probability of there being at least one selected geodesic of length $n\ge12$ from the origin is bounded by $C_0\rho^{n-12}$, by a union bound.

Take an arc probability $b\ge p$. In a configuration at $b$ with a selected geodesic of length $n$, choose one such path by a deterministic rule. Thin all open arcs independently with retention $p/b$. The resulting configuration has parameter $p$. With conditional probability $(p/b)^n$ the chosen path survives. Deletion cannot produce a shorter or lexicographically earlier competitor. Hence the probability at $b$ of any selected geodesic of length $n$ is at most

$$
 C_0\,\rho^{-12}\left(\rho b/p\right)^n.
$$

A connection to the boundary of the lattice ball of radius $n$ implies a selected geodesic of length at least $n$. Its length-$n$ prefix is selected too. Indeed a better prefix could be concatenated with the remaining segment, deleting any resulting cycles, to contradict selection. Thus if $\rho b<p$ the origin cannot percolate at $b$. The program takes $b=(\lceil10^7 p/\rho\rceil-1)/10^7$ and checks this strict inequality in rational arithmetic. This also gives exponential decay at the reported lower endpoint. Monotonicity extends nonpercolation to smaller probabilities.

The upper bound uses [Yu and Wierman](https://doi.org/10.1017/jpr.2020.111)
and independently [Gomes, Pereira and Sanchis, Table 1 and Remark 2.3](https://arxiv.org/abs/2106.10388).
They compare the cubic bond threshold to the triangular bond
threshold $2\sin(\pi/18)$. The triple-angle identity gives
$x^3-3x+1=0$ there, and the polynomial decreases strictly on
$[0,1/2]$. The program verifies its negative sign at $0.3472964$
as a rational number.

## Reproduction

Run `python3 -I -B run.py` with Python 3.12 and NumPy 2.2.6. All counts, charges and transfer entries are built from scratch. On the 16,985,899 active rows, the local replay at $p=2869/12500$ gave $\rho=268419883/268435456$ on sweep 32. The resulting reported endpoint is $b=0.2295333$, with $\rho b/p=32427000805581/32427003084800<1$.

As an extra diagnostic I generated 1,000 self-avoiding 32-step paths. A separate enumeration on the complete paths found 8,488 forward chords, 22,702 pairs and 40,693 triples, including 5,192 triples at gap nine. I evaluated (1) by summing over bit patterns using the exact overlaps, dropping redundant outside constraints, and checked that the local signed cost never exceeded the resulting whole-path budget on these samples. This diagnostic is separate from the proof and is not needed for the replay.
