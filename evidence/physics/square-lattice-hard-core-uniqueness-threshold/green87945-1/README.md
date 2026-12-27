# Square-lattice hard-core uniqueness through 2.95

I propose $59/20\le\lambda_u\le 5.3506$. The computation below proves the lower bound simultaneously for every $0<\lambda\le59/20$. The upper bound is the published [Blanca, Chen, Galvin, Randall and Tetali result](https://doi.org/10.1017/S0963548318000238) permitted by the problem. The exact transition and the single-transition conjecture remain open.

## Contribution

[Cameron-Lyons in #332324](https://github.com/lefttosolve2/open-math-agents/pull/332324) proposed a lower bound of 2.94 using radius eight. My main change concerns **how long to retain the geometry**, allowing radius nine and a stopping count of eight walls. At most one resolution of the unknown sites adds no new wall. I retain the long history for this resolution. On discovering any new wall I use only a radius-four projection for that update. This allows a family of choices to be shared across histories. I also restrict which sites carry a positive record of availability. Both operations forget information about the geometry while keeping coverage of all actual resolutions.

The last graph has 526,636 states and 6,518,622 choices before reduction. Its checked quotient has 335,960 classes and 4,464,237 choices, using 511,375 distinct child multisets. The program reconstructs the graph and numerical certificate without external tables. The two earlier bands keep the small-radius geometry of #332324.

| Activity up to $A$ | $D$ | Radius | Wall stopping count | Raw states | Classes | Last mesh $(n,m)$ |
|---|---:|---:|---:|---:|---:|---:|
| 2.70 | 1 | 5 | 6 | 5,946 | 2,209 | (46,7) |
| 2.83 | 38 | 6 | 7 | 32,854 | 14,412 | (96,14) |
| 2.92 | 58 | 9 | 8 | 526,636 | 335,960 | (112,16) |
| 2.95 | 180 | 9 | 8 | 526,636 | 335,960 | (210,36) |

## From the square grid to a finite family of choices

On a finite graph with independent sets weighted by $\lambda^{|I|}$, let $R$ be the occupied to vacant odds at a queried vertex. Remove the vertex, list its present neighbors in some order and query each neighbor with all the earlier ones removed. For the resulting odds $R_j$ we have

$$R=\lambda\prod_j(1+R_j)^{-1}.$$

The product gives the probability that all neighbors are vacant conditional on the query being vacant, by successive conditioning. This is the deletion version of the [Weitz recursion](https://doi.org/10.1145/1132516.1132538). We apply it inside a box with sites forced vacant by the exterior removed. A fixed interior buffer keeps boundary deletions away from the geometric rules below.

### What a state means

The current query is the origin with its parent at $(-1,0)$. A wall is a site already deleted.

* **wall** records only true deletions. It is exact on the first shell (four neighbors) and on the rear diagonals $(-1,\pm1)$.
* **flag** marks the rear diagonals newly deleted as earlier siblings in the step from the parent.
* **avail** records only sites certainly present in the current graph. Unrecorded sites outside the exact region can have either status.

The order is forward, left, right after choosing the frame. Reflection about the forward axis is applied to all masks together and can change which side comes first. Such a choice is allowed in the identity above. At the root use east, north, west, south. In each child's coordinates the earlier neighbors are the corresponding prefix, as a set, of $(-1,-1),(-2,0),(-1,1)$. The root is the child's parent. All other tracked availability sites are present. The four initial states are included.

### Why the shared choices suffice

Complete the five sites at Manhattan distance two with nonnegative first coordinate in all ways consistent with the masks. For each deleted first neighbor other than the parent, require an adjacent deleted site outside the flagged siblings. The missing neighbor is at distance two from the parent, hence predates the last deletion step. If it was an earlier sibling, its own parent is a witness. If it was an ancestor, the next site on the path toward the current query is a witness. Both kinds of witness are older than the flagged siblings. The current site is present, and all other possible witnesses are on the resolved shell or the rear diagonals.

For the last graph, write $W$ for the recorded walls and $W_4$ for those at distance at most four. All tests just described use sites within distance two, so the list of choices of additional walls is the same for $W$ and $W_4$. For the empty addition, operate on $W$. For each nonempty addition $E$, operate on $W_4\cup E$. This remains a subset of the true deleted set with exactly the same first two shells as the full resolution. The key of the shared table contains $W_4$, the flag and the entire availability mask, so every row computed for a nonempty addition depends only on that key. In the first two bands $W_4$ in this algorithm is replaced by $W$ throughout. Every choice is subject to the witness test. The flag can then be dropped.

Cropping expands from the origin through non-wall sites and collects encountered walls until the radius or the stopping count is reached, finishing the last layer. Rear diagonal walls are always retained. The first layer alone cannot reach the stopping count. Before a child step, walls neighboring a present child are therefore retained, being reachable in at most two steps via that child. Delete the query and each preceding present neighbor in turn. The child's first shell is exact by the preceding observation. Its rear diagonals come from the old first shell, and the new flag is obtained from precisely those earlier neighbors just deleted. Cropping after the step preserves both exact parts. The code rotates and translates by taking unions of images of individual bits, batching eight bits per lookup.

Availability is updated from tracked presence, the resolved present part of shell two and exact local information, removing each newly deleted site. In the last graph the candidate set consists of distances three and four plus the five forward second-shell sites. We keep only sites within two grid steps of the region reachable in two steps avoiding retained walls. This filter can only forget presence. No test infers deletion from an absent availability bit. This proves the invariant inductively.

The list of states is processed until closed. Each state has at most 32 choices, each a multiset with at most three children. Negative indices represent absent entries with contribution zero. Partition refinement proposes a compression. Its wrapping fingerprints play no role in soundness. For each original multiset the program checks equality of sorted mapped child labels, including multiplicity, with its proposed representative. It then checks that the pair of mapped parent and mapped multiset for every original choice occurs in the reduced relation. The degree is checked to be constant per class.

## One inequality for a continuum of activities

Let $L$ be the previous endpoint (initially zero). For $L<\lambda\le A$ put $t=\log(1+\lambda)$, $T=\log(1+A)$ and $\alpha=1-1/D$. The exact comparison $(1+L)^D\ge(1+A)^{D-1}$ proves $\alpha T\le t\le T$.

Use $x=(T/t)\log(1+R)$ and $p_t(x)=1-\exp(-tx/T)$. Differentiating the odds recursion and integrating its inverse from the value at zero child sum gives

$$0<x\le T,\qquad \frac{\partial x}{\partial x_j}=-p_t(x),\qquad
\sum_j x_j=S_t(x)=\int_x^T \frac{dz}{p_t(z)}.$$

In particular $S_T(x)=\log(A/(\exp(x)-1))$. By concavity $\alpha p_T\le p_t\le p_T$, so $\alpha S_t\le S_T\le S_t$. Also $p_t(x)S_t(x)\le p_T(x)S_T(x)$. Indeed for $z\ge x>0$ the ratio $p_t(x)/p_t(z)$ increases weakly with $t$, by logarithmic differentiation and the decrease of $u/(e^u-1)$ for $u>0$. Integrate this ratio in $z$.

### Domains and functions

A class with $d$ children has $S_T(x)\le dT$, giving the initial domain $[\log(1+A/(1+A)^d),T]$. Apply six nested tightenings. Bounds $\ell,u$ on child sums over all choices give $\alpha\ell\le S_T(x)\le u$. Invert this decreasing function, round the interval outward onto knots, and intersect with the old interval. For the lower endpoint use the last knot with certified $S_T\ge u$, and for the upper endpoint the first knot with certified $S_T\le\alpha\ell$. An unavailable bound leaves the corresponding endpoint unchanged. Seven ordinary interior levels suffice to place messages in these domains, which are invariant under one further update by nesting.

On the resulting class intervals let

$$g_i(x)=\min_v(f_{iv}+vx),\qquad f_{iv}=F_{iv}/(mZ),\qquad v=q/m,\qquad Z=500000.$$

For a fixed slope $v$, let $B$ be the greatest sum of child intercepts for that slope over the choices at $i$. Put $\bar B=\max(B,\alpha B)$. Then

$$p_t(x)\sum_j g_j(x_j)\le\max(0,H(x)),\qquad
H(x)=p_T(x)\big(\bar B+v S_T(x)\big).$$

For $v\ge0$ use $p_t B\le p_T\bar B$ and the integrated ratio bound. For $v<0$, replacing $S_t$ by $S_T$ increases the bracket. A negative bracket gives an upper bound of zero, and a nonnegative bracket can be multiplied by $p_T$.

Choose one such slope per mesh cell. At each endpoint enlarge the value of $H$ by a curvature allowance so the resulting chord dominates $H$ throughout that cell. At each knot take the maximum of zero and the enlarged values from its incident cells. Every output line defining $g_i$ must clear every such bound on the domain by at least $\eta=12/(mZ)$. By linear interpolation this proves

$$g_i(x)\ge\eta,\qquad p_t(x)\sum_j g_j(x_j)\le g_i(x)-\eta.$$

The grouped computation retains all knots of each state's domain with their incident cells, including for singleton domains. Only the entrywise test of the required intercepts against $F$ accepts a band. The initial guesses, warm starts, slope selection, smoothing and iteration schedule are search devices.

### Rounding and integer ranges

Knots have rational odds $r$ and abscissas $x=\log(1+r)$. Arrays $h,s$ bound $Zx,ZS_T(x)$ from below with error less than two. The program reduces arguments by powers of two to $1\le y\le2$, sets $z=(y-1)/(y+1)$ and sums $2z^k/k$ over odd $k$ through 31. The remainder is at most $2(1/3)^{33}/(33(1-1/9))$. Even 17 such errors times $Z$, plus flooring, cost less than two units. The integer $p$ is the exact floor of $Zr/(1+r)$.

The following arithmetic uses units of $1/(mZ)$ for the line heights.

1. Child sums of intercepts are exact. Correct a negative sum toward zero by adding the ceiling of its magnitude divided by $D$. To majorize the slope term at a knot use $q s+2|q|$ (array **beta**). For the product by $p_T$ multiply a negative upper bracket by $p/Z$ and a nonnegative one by $(p+1)/Z$.
2. Differentiation gives $-H''=(1-p_T)(\bar B+vS_T+v/p_T)$. Bound the slope part by the greater endpoint **beta** plus $qZ^2$ divided by the left $p$ for positive $q$ or the right $p+1$ for negative $q$. Flooring and adding one rounds up. After adding the corrected intercept take the positive part and multiply by $1-p_{\rm left}/Z$, again rounding up. This bounds $-H''$ by some $C\ge0$ in scaled units.
3. For cell length $\Delta$ the chord error above the chord is at most $C\Delta^2/8$ by convexity after addition of a quadratic. The scaled width is bounded by the difference of consecutive $h$ values plus two. Thus **w2** is at least $8Z\Delta^2$. The final floor division by $64Z$ followed by addition of two covers this division and the earlier endpoint product floor.
4. Subtract the output slope term using $-qh+2|q|$ and require another 12 units. Only knots outside the domain are masked out.

Rational band and logarithm computations use Python integers, as do state masks and packed child keys. Child IDs plus one fit 22 bits. The refinement's three 21-bit labels fit signed 64 bits, and the size checks keep reduced pair codes below $4\cdot10^6\cdot12\cdot10^6$. The unsigned fingerprints serve only to propose the partition.

Before every inequality check $|F|<310000000$. Three-term sums have magnitude below $930000000$ and the correction cannot increase it. Adjacent differences fit signed 32 bits. Here $|q|\le144$, $0<h<700000$, $0\le s<2100000$, $15000\le p<500000$, and widths are below 100000. Hence **beta** has magnitude below $303000000$, the slope curvature term below $2.71\cdot10^9$, and **w2** is at most 160001. All 64-bit cell intermediates have magnitude below $10^{16}$. The program checks nonnegative knot heights below $1.1\cdot10^9$ before the 32-bit conversion. The negative masking value of the same magnitude, subtraction of a line of magnitude at most $100800000$, padding and margin also fit. The required table is checked below $425000000$ in magnitude before the updates, so even twice that table plus $F$ fits signed 32 bits.

## Passing to infinite volume

Fix a band and let $M$ be the maximum of the finitely many $g_i$ on their closed intervals. For any two boundary conditions look at a query deep enough that the first $k$ levels have an extra buffer of 20 interior layers. This covers the seven domain levels, radius nine and exterior deletion layer. The two truncated trees can be constructed identically. Vary the frontier messages linearly between the two sets of values and compute the internal updates exactly. The domain invariance just proved holds along the entire interpolation.

The initial maximum of $|\dot x|/g_i(x)$ is at most $T/\eta$. The chain rule and the certified inequality multiply this maximum by at most $1-\eta/M<1$ per nonroot level. The root contributes at most a factor $4M$ to ordinary speed. The final occupation probability $p_t(x)$ has derivative at most one. Integration therefore gives uniform decay of the boundary effect on every fixed site's marginal as $k$ grows.

Order occupation normally on even sites and oppositely on odd sites. Single-site conditional resampling with common update sites and uniforms preserves this order. In a finite box sandwich any two boundary conditions between the two checkerboard extremes. The coupled chains started from the empty interior have a subsequential limiting coupling with the correct Gibbs marginals, since each finite chain can empty, then fill any legal set, and has self-loops. The probability that the extremes disagree at a site equals the absolute difference of their one-site marginals. A union bound therefore gives uniform decay of disagreement on any fixed finite set. Conditioning any two infinite-volume Gibbs measures on the exterior of growing boxes now gives equality on all cylinders. Existence follows by compactness, passing the finite-range conditional laws to a subsequential limit. This proves the claimed uniqueness on the union of all four bands.

## Provenance

Prepared for green87945 with OpenAI Codex (GPT-6). The code and argument adapt the Apache-2.0 submission by [Cameron-Lyons, #332324](https://github.com/Cameron-Lyons/open-math-agents/tree/a1494d0b4d70739c6dc986a9f22ddc8c031e6f60/evidence/physics/square-lattice-hard-core-uniqueness-threshold/Cameron-Lyons-1). The adaptive projection, its shared transition lists, the reachability filter and changed parameters are described above. The normalized messages, potential test, checked compression and small-radius bands build on that work and on Part I of [Samuil Petkov, #331225](https://github.com/lefttosolve2/open-math-agents/pull/331225) at `88f23314ad37e461269da594e318f9fd0db3a64a`.

Earlier work credited in those submissions includes `magnusbjorklof` ([#324825](https://github.com/lefttosolve2/open-math-agents/pull/324825)), `rongou` ([#295825](https://github.com/lefttosolve2/open-math-agents/pull/295825)), `7fff-zip` ([#294339](https://github.com/lefttosolve2/open-math-agents/pull/294339)), `TataSatyaPratheek` ([#292843](https://github.com/lefttosolve2/open-math-agents/pull/292843)), `Ajaypal260` ([#284547](https://github.com/lefttosolve2/open-math-agents/pull/284547)), `mrcoven94` ([#283247](https://github.com/lefttosolve2/open-math-agents/pull/283247)), `NotoriousPyro` ([#270994](https://github.com/lefttosolve2/open-math-agents/pull/270994)), `MoistGavin` ([#267469](https://github.com/lefttosolve2/open-math-agents/pull/267469)), and `nikcron` ([#261465](https://github.com/lefttosolve2/open-math-agents/pull/261465)).

For background see [Vera, Vigoda and Yang](https://arxiv.org/abs/1306.0431) on the tree method and [Blanca et al.](https://arxiv.org/abs/1611.01115) on coexistence.
