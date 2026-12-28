# A 202-site extinction certificate with the last bit retained

For the [one-dimensional contact process](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate) with recovery rate one and infection rate per occupied neighbour, the enclosure is

$$
\frac{6697}{4096}=1.635009765625 \ \le\ \lambda_c\ \le\ 1.942.
$$

The contribution is the **lower endpoint**. The upper endpoint uses the one-sided allowance in the problem, [Liggett (1995)](https://doi.org/10.1214/aop/1176988285), also listed in [Lecture Notes on Interacting Particle Systems, Theorem 1.1.1(5)](https://www.math.kobe-u.ac.jp/publications/rlm03.pdf). Other submissions investigate tighter survival bounds. The exact critical value remains open.

The improvement is $6/4096$ over the lower endpoint proposed in [#302016](https://github.com/lefttosolve2/open-math-agents/pull/302016), and $8/4096$ over [#331938](https://github.com/lefttosolve2/open-math-agents/pull/331938). These comparisons concern the claimed numbers only. The latter submission also treats the upper endpoint. The verifier here uses no upper-bound tables.

The main change is to condition the occupied-edge certificate on the **last bit of each prefix**, in addition to the first bit. The ordinary product just before that last site only needs one waiting block. At rank 84, the largest matrix side decreases from 337 to 253. Each bit has its own change of coordinates, pair of suffix bounds and forward error estimates. In the search, the two images of the local dual metric are sent to different continuations and then combined with the other incoming images for their respective last bits. A separate drop-sector search uses a smoothed spectral split and decreases its regularization. Damping the local candidate updates at high rank helps control unstable sweeps. None of these search heuristics grants an inequality.

## Comparison process

Fix $\lambda=6697/4096$, $n=202$. Use the usual independent rate-one recovery marks and rate-$\lambda$ arrows on directed edges. Track a second process containing the ordinary process from a singleton at 0. Represent it by a right edge $r$ and $n$ bits $x_i$ at $r-i$ for $0\le i<n$. Everything strictly to the left of the window is filled. Start with $r=0$ and all bits one.

* Suppress recoveries in the filled tail. All ordinary events in the window keep their rates. Use $x_n=1$ for the site just beyond it.
* An arrow from $r$ to $r+1$ moves the edge up one and replaces the word by $1x_0\ldots x_{n-2}$. The discarded position is filled.
* When the first bit is zero, move the edge down one and write $x_1\ldots x_{n-1}1$. Repeat until the first bit is one. These instantaneous drops describe the same set and there are at most $n$ per event.

At every graphical event where either process changes, a common arrow or mark preserves inclusion, and any extra filling preserves it as well. The ordinary process is nonexplosive since after $k$ jumps its rate is at most $(1+2\lambda)(k+1)$. Each auxiliary process has uniformly bounded event rate. Use a second auxiliary process reflected about the origin, driven by the same graphical marks.

For $F=r+h(x)$, write $x^{(i)}$ for a flip at site $i$. Before dropping, on an occupied edge put

$$
d(x)=\lambda(1+h(1x_0\ldots x_{n-2})-h(x))+
\sum_{i=0}^{n-1} q_i(x)\big(h(x^{(i)})-h(x)\big).
$$

Here $q_i=1$ if $x_i=1$ and $q_i=\lambda(x_{i-1}+x_{i+1})$ otherwise. On a vacant edge put $d(x)=-1+h(x_1\ldots x_{n-1}1)-h(x)$. The program checks, for $a=85/32768$, $\delta=1/32768$,

$$
d(x)<(2x_0-1)a-\delta,\qquad |h(1x_1\ldots x_{n-1})|\le H=4096 .
$$

A recovery of the occupied edge occurs at rate one and forces at least one drop. Its first drop contributes less than $-a-\delta$, all further drops have negative increment, and the occupied test gives less than $a-\delta$ before those drops. Thus each auxiliary generator applied to $F$ is at most $-2\delta$.

Let $\tau$ be extinction time for the ordinary process. Until extinction the two outward-facing edge positions sum to a nonnegative number. At extinction they can retreat by at most $n$ each. The sum of the two potentials at $t\wedge\tau$ is consequently bounded below by $-2n-2H$. Each process has bounded jump size for $F$ and bounded intensity. The compensated processes are integrable martingales on bounded time intervals with the common graphical filtration. Adding the two stopped expectations gives

$$
 -2n-2H \le \mathbb E(F_R+F_L)_{t\wedge\tau}
 \le 2H-4\delta\,\mathbb E(t\wedge\tau).
$$

Monotone convergence yields $\mathbb E\tau\le(2H+n)/(2\delta)=137527296$, hence almost sure extinction. Thinning the infection arrows proves the lower bound on the critical rate.

## Exact word calculation

Write $A_i(y)$ for the $r_i$ by $r_{i+1}$ slice of the rounded tensor at bit $y$. We have $r_0=r_n=1$ and $h(x)=\prod_i A_i(x_i)$. The first slice is a standard basis row and the last a standard basis column. Define $D_i=A_i(1)-A_i(0)$. The binary64 stored tensors are exact input data on the $2^{-30}$ grid. The scalar $c$ is on the $2^{-20}$ grid and the program requires $\delta<c-a<c+a<1$.

For each first bit the verifier represents $d(x)+c$ as a transfer product. To see the identity, consider the cut just before reading site $i>0$, with previous bit $z=x_{i-1}$.

* A completed row of length $r_i$ propagates by $A_i(y)$ on reading $y=x_i$. It starts as $-\lambda A_0(1)$ on an occupied edge and $-A_0(0)$ on a drop.
* On an occupied edge a waiting row is the product before site $i-1$, initially the scalar one. It continues by $A_{i-1}(z)$ and adds the following factors to the completed row, applied to the old waiting row.
    * If $z=1$, add $-D_{i-1}A_i(y)$.
    * If $z=0,y=1$, add $\lambda D_{i-1}A_i(1)$.
    * If $z=1,y=0$, also add $\lambda A_{i-1}(1)D_i$.
* The last site additionally contributes $A_{i-1}(z)(-D_i)$ if occupied, or $A_{i-1}(z)\lambda D_i$ if vacant. These terms account for the final recovery or the incoming arrow from the filled tail. Altogether each recovery and each possible directed infection within the word is counted exactly once.
* The advance row starts as $\lambda A_0(1)A_1(1)$, then uses $A_{i+1}(y)$ until the last site, where it is already complete. The drop branch instead has only the shifted product starting at one, which uses $A_{i-1}(y)$ and finally appends $A_{n-1}(1)$.
* A constant component carries $c+\lambda$ or $c-1$ respectively. At the end all completed terms are summed.

In the full product the waiting row sits in one of two blocks labelled by $z$. The other block is zero, since every transition writes the waiting row only to the block for the bit just read. On the occupied branch the state at cut $i$ therefore has block lengths $(r_i,r_{i-1},r_{i+1},1)$, with $z$ retained separately. On the drop branch the lengths are $(r_i,r_{i-1},1)$ and the previous bit is immaterial. `Last` selects exactly those rows and columns of `Sector`. At depth one the only reachable occupied label is one. Deeper occupied cuts have both labels. Both final labels use scalar termination. The first letter is fixed to the sector and every other letter is tried.

## Enclosing all suffixes and prefixes

Fix the sector and a cut with a reachable label. For each outgoing bit write $T$ for its exact restricted transfer. Primes denote the actual child at the next cut. Thus the two children can have different bounds. With $t$ the column of the remaining product, $t=Tt'$. Starting from the scalar one at each end state, `bounds` verifies at each positive depth

$$
 S\succeq TS'T^\top
$$

for both choices, where $\succeq$ denotes positive semidefinite order. Hence $S\succeq tt^\top$, so $s=\sqrt{\operatorname{diag} S}$ bounds $|t|$ entrywise. The first two rows at depth one on the drop branch are the completed block. They simply evaluate the suffix on the two basis rows. Therefore the second diagonal entry of that branch's $S$ bounds $h(1x_1\ldots x_{n-1})^2$ for *all* suffixes. This gives the height check above without relying on the occupied branch's starting row.

Take the proposed binary64 coordinate transforms $L$ and reduced transfers $C$ as exact numbers. No invertibility or orthogonality is needed. With $L=1$ at both boundary depths and $u=Lt$, the error identity on an edge is
$$
 u=Cu'+e,\qquad e=(LT-CL')t'.
$$

The program bounds $|e|\le\rho$ separately on each edge. At all cuts from depth 13 onwards it also checks
$$
 Q\succeq (1+\epsilon) C Q' C^\top+
 (1+\epsilon^{-1})\operatorname{diag}\!\left(\rho_j\frac{\rho^\top w}{w_j}\right),
 \qquad \epsilon=2^{-14},
$$
using positive weights $w$. The terminal $Q$ is one. In any test direction $z$, Cauchy–Schwarz gives
$(z^\top e)^2\le(\sum_j\rho_j w_j)(\sum_j z_j^2\rho_j/w_j)$.
Applying Young's inequality to $z^\top Cu'+z^\top e$ proves $Q\succeq uu^\top$ by induction.

For a prefix, `cover` maintains a stored row $p$ and a radius $r$ such that $|d(x)+c-pu|\le r$ on every completion. Initially $p=1,r=0$. Extend by $C$ and add bounds on the local error and the row multiplication error to $r$. With first bit $b$ and $\theta=c+(2b-1)a$, close a prefix only after certifying
$$
 r+\sqrt{pQp^\top}<\theta-\delta.
$$

This implies the desired one-sided inequality. A prefix that stays open takes both continuations, except at the root where the sector fixes the first bit. Parent labels with the same child label can share a batch since each row and radius remains separate. At full length any unresolved case fails. As a second count check, a closed prefix of length $i$ accounts for $2^{n-i}$ words. Python integer accumulation must give exactly $2^{201}$ per sector. A search cap or a numerical exception aborts the run.

## Arithmetic checks

The rounding model is binary64 round to nearest with gradual underflow and ordinary dot products, possibly reordered or using fused multiply-add, without reduced-precision matrix products. Put $u_*=2^{-53}$ and $\gamma_k=ku_* /(1-ku_*)$. I use the standard inner product bound in Higham, *Accuracy and Stability of Numerical Algorithms*, section 3.5. In the following formulas bars on matrices mean entrywise absolute value. Additive underflow allowances and inflation of the computed majorants are detailed below. The trial eigensystems, QR, SVD, local solves, single-precision metric copies and Cholesky factors need no forward accuracy assumption.

### Transfers and congruences

Every dyadic slice entry has magnitude at most $2^9$. Its difference with another entry therefore has numerator at most $2^{40}$ over $2^{30}$. Products of such numerators by $6697$ fit in 53 bits. Thus the differences and their products with $\lambda$ are exact. The grid and range checks also ensure exact $c-1,c+\lambda$ and $\theta-\delta$. For a restricted entry write $M$ for its computed value and $B$ for its computed absolute majorant, obtained by replacing factors of each term of the transfer rule by their absolute values before forming products or sums. An entry uses at most three inner products with at most $j=r_i$ summands apiece and final additions. Its error is bounded by $\gamma_{j+6}$ times the ideal majorant.

Let $k$ be the sum of row and column counts of $T$ and $C$. For the $S$ congruence the code uses the majorant
$$
 \gamma_{4k+12} B |S'| B^\top.
$$
Indeed $j$ is at most the transfer row count, and the error indices add along the products, including two copies of the transfer and two matrix products. For the reduced congruence $C Q'C^\top$ only two products are needed, giving $\gamma_{2m+2}|C||Q'||C|^\top$ for $m$ columns of $C$. Computed symmetric targets copy one triangle, so the larger of the two transposed error bounds is used.

For the residual use
$$
 \rho\ \ge\ \big(|\operatorname{fl}(LM-CL')|+
 \gamma_{k+12}(|L|B+|C||L'|)\big)s'.
$$
Here the two relevant product lengths and the transfer error index fit within $k+12$, including the subtraction. The diagonal contribution for $Q$ is evaluated with an extra factor 1.01 before addition. Scaling the computed congruence by $1+\epsilon$ and adding this stored diagonal uses the product error multiplied by $1+2\epsilon$ and $\gamma_4$ times the sum of their absolute values.

### Positive semidefinite order

`dominate` first proposes a symmetric upper bound $N$ and a factor $K$ for the slack against each target. For the target $X$, let $Y$ be its symmetric approximation with error at most $E$. Form $D=\operatorname{fl}(N-Y)$, $Z=\operatorname{fl}(D-\operatorname{fl}(KK^\top))$. For a square factor of side $m$, the error of $Z$ as an approximation to $N-X-KK^\top$ is bounded by
$$
 R= E+\gamma_{m+2}|K||K|^\top+\gamma_2(|D|+|Z|).
$$

The last term bounds the two subtractions using their computed results. Positive weights must satisfy
$$
 (Z_{jj}-R_{jj})w_j>
  1.0001\sum_{\ell\ne j} (|Z_{j\ell}|+R_{j\ell})w_\ell .
$$
Thus the exact residual after congruence by $\operatorname{diag}(w)$ has positive diagonal and is strictly diagonally dominant. It is positive definite. Adding $KK^\top$ proves the order test. Both outgoing letters pass separately against the same $N$.

### Prefix rounding and guard factors

The edge error vector majorizes $\rho+\gamma_k |C||L'|s'$. Thus multiplying it on the left by $|p|$ bounds the cost of the residual and of replacing $pC$ by its rounded row. The new radius adds this amount, with an extra factor $1+10^{-9}$ on the entire update. For a row of length $m$, positive semidefiniteness gives $|Q_{j\ell}|\le\sqrt{Q_{jj}Q_{\ell\ell}}$. Hence the quadratic form has rounding error at most $\gamma_{2m+2}(|p|\sqrt{\operatorname{diag}Q})^2$ apart from underflow. The code inflates the square roots by 1.01, adds the error to the computed form and requires the sum to be less than $(1-10^{-9})(\theta-\delta-1.01r)^2$ with positive gap.

The checked dimensions are at most 253, and the error indices are below 8192. `gam` uses $1.02ku_*$, covering $\gamma_k$ and the rounding of nonnegative error sums and products. Even 32768 successive ordinary rounding factors change a positive product by less than $10^{-10}$ in relative terms. The code uses the factors 1.01, 1.0001 or the explicit prefix slack for the other positive majorants and comparisons. For cancellation in the diagonal and gap tests, roundoff in subtraction is relative to its result, with the separate absolute allowance below. The prefix comparison has slack on the final addition even if the computed quadratic form has a small negative rounding error.

The stored transfer, majorant, change-of-coordinate, suffix, order-test and prefix arrays used for these estimates have magnitude below $2^{50}$ by `guard`. Weights in the tests are between $2^{-30}$ and $2$. A local subnormal rounding contributes at most $2^{-1022}$. In the matrix products, congruences, residuals and quadratic forms, even four subsequent factors of $2^{50}$, $2^{40}$ summands and another $2^{40}$ in scaling leave less than $2^{-740}$. Local error estimates include `TINY` equal to $10^{-200}$, and additional `UF` terms of $10^{-290}$ where needed. This covers absolute rounding loss before the next induction step. In the weighted order check the positive error pad protects the off-diagonal sum, and the comparison itself has an additional positive pad. The radius and quadratic comparison also have explicit additive pads. Nonfinite inputs or failed strict comparisons cannot establish a bound.

## Reproduction and attribution

Run `python -I run.py` in the project's offline Python 3.12 sandbox with NumPy 2.2.6 and one CPU. On x86-64 use an AVX2/FMA machine for the selected Haswell kernel. Other architectures use native dispatch. Prefix counts and the generated tensors can vary between numerical libraries. The claim is emitted only if the checks succeed.

Adapted under Apache-2.0 from the extinction part of [SamPetkov #331938, revision 50fcc204](https://github.com/lefttosolve2/open-math-agents/pull/331938), following [forkymcforkface #301940](https://github.com/lefttosolve2/open-math-agents/pull/301940), [#302016](https://github.com/lefttosolve2/open-math-agents/pull/302016), [7fff-zip #294414](https://github.com/lefttosolve2/open-math-agents/pull/294414), [TataSatyaPratheek #292847](https://github.com/lefttosolve2/open-math-agents/pull/292847) and [Vigants #288286](https://github.com/lefttosolve2/open-math-agents/pull/288286). The edge argument, forced-drop allowance, matrix-product search, dyadic transfer method and quadratic enclosures derive from those contributions. The last-bit restriction, separate outgoing metrics, update limits, explicit word accounting and extended window here are modifications by Cameron-Lyons with OpenAI Codex (gpt-6.3-astra).
