# A second local redistribution for survival of the one-dimensional contact process

For the [nearest-neighbor process on the integer line](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate), at recovery rate one and birth rate $\lambda$ **per occupied neighbor**, I propose

$$
 1.5517 \le \lambda_c \le 1.72232334379.
$$

The contribution is the upper bound. At the stated rational rate $172232334379/100000000000$ the probability of survival from a singleton is at least $338367606/10^9$. The lower endpoint is the explicit Sudbury (2001) allowance in the problem. A separate lower proposal [#332690](https://github.com/lefttosolve2/open-math-agents/pull/332690) reaches $6697/4096$. The critical value is still open.

### What changed

The upper endpoint is $0.00007665621$ below the proposed $1.7224$ in [#331938](https://github.com/lefttosolve2/open-math-agents/pull/331938). The potential uses overlapping five-bit letters. A flip affects a nine-site expression. We give its signed terms a second chance to cancel by using a ten-bit scalar at each cut between centers. The resulting local inequality sees eleven sites. This permits new choices of the potential and the original correction. Simply looking farther into the exterior while still requiring the old nine-site terms to be positive would fail on this witness.

For example, take a singleton and the comparison at its occupied center. With these fitted tables the nine-site contribution $r_0 o^T B(000010000)o$ is approximately $-3.296\cdot10^{-6}$. In the eleven-site comparison the center contributes about $+1.306\cdot10^{-9}$. The neighboring terms change as well, with exactly zero change in the total. This example illustrates the role of the new correction. The proof uses the full test below.

We also use a direct index-path support bound, share exact exterior columns across local comparisons, and filter the resulting inequalities by two directed matrix products with exact fallback. All data for verification are in the file. No earlier proposed result needs to be assumed.

### Provenance

This is an Apache-2.0 adaptation of **stage 2** of [SamPetkov #331938, commit 50fcc204](https://github.com/SamPetkov/open-math-agents/commit/50fcc204e572ed28f2e9d0afbfe04ae98c4c0a79), including the structural integer checks, signed grounded matrix, band data and starting coefficients. The argument also draws on [magnusbjorklof #324824, commit 15df7208](https://github.com/magnusbjorklof/open-math-agents/commit/15df7208e1ed323f76406faf1328a1699456b426). The upper-bound lineage includes [lee-pedri #330870](https://github.com/lefttosolve2/open-math-agents/pull/330870), [rongou #295780](https://github.com/lefttosolve2/open-math-agents/pull/295780), #285907, #294496, #273673, #267121, #264012 and #260497. I retain the five-site construction and invariant cone, alter the HEAD and GAUGE arrays, add EXTRA and replace the exterior algorithm. I used Codex, Python, NumPy and offline SciPy/HiGHS optimization.

## From a finite test to survival on the whole line

For a finite occupied set $A$ write $a_i=\mathbf 1_{i\in A}$. With $\lambda=\mathrm{NUM}/\mathrm{DEN}$, define
$$
 c_i(A)=
 \begin{cases}
 1 & a_i=1,\\
 \lambda(a_{i-1}+a_{i+1}) & a_i=0,
 \end{cases}
 \qquad
 (\mathcal L H)(A)=\sum_i c_i(A)\big[H(A\mathbin{\triangle}\{i\})-H(A)\big].
$$
This counts each occupied neighbor separately. Only finitely many terms can have positive rate.

We construct $0\le H\le 1$ with $H(\varnothing)=1$, $H(\{0\})<1$ and $\mathcal L H\le0$ on every finite set. At a nonempty state, the expected increment of $H$ at the next jump equals $\mathcal L H$ divided by the total exit rate. Let $X_n$ be the embedded jump chain from the singleton, kept at the empty set after absorption. Then $H(X_n)$ is a supermartingale, so
$$
 \Pr(X_n=\varnothing)\le\mathbb E[H(X_n)]\le H(\{0\}).
$$

To pass to continuous time, after $j$ jumps from a singleton the total exit rate is at most $(1+2\lambda)(j+1)$. Use independent mean-one exponential variables $E_j$ divided by the actual rates for holding times while alive. Almost surely $\sum_j E_j/(j+1)$ diverges, for example by the strong law applied to the partial sums and then grouping into dyadic blocks. Thus there is no explosion. Taking $n\to\infty$ proves
$$
 \rho(\lambda)\ge1-H(\{0\})>0,\qquad \lambda_c\le\lambda.
$$

### Matrices and the potential

The matrix indices are $0,1,\ldots$. We use finite-support columns, banded matrices and the summation row $\mathbf 1^T$. Let $o$ be the coordinate column at zero. Each matrix product below acts on a column from right to left. In a fixed-width binary word the first bit is most significant, $\bar w$ reverses the bits including leading zeros, and $w_{a:b}$ takes positions $a$ through $b-1$ starting from zero. In the formulas, entries of all weight and coefficient arrays stand for their tabulated integers divided by $D=10^{18}$.

Set $r_i=\texttt{R}[\min(i,13)]$ and start with the tridiagonal matrix
$$
 L_{ii}=r_i+r_{i+1},\qquad L_{i,i+1}=L_{i+1,i}=-r_{i+1}.
$$
For each $0\le i<j\le6$ with $j-i\ge2$ add $w_{ij}(u_i-u_j)(u_i-u_j)^T$, where $u_i$ is the coordinate column at $i$ and the weights come from `LHEAD` in lexicographic pair order. These terms have zero column sums for either sign of $w_{ij}$. Consequently $L=L^T$ and $\mathbf 1^T L=r_0 o^T$ with $r_0>0$. Write $L^0$ for the tridiagonal matrix formed from `R_BASE` alone.

For a three-bit word $b$, fill the upper triangle of $K^0_b$ at $(i,j)$ from `K_DATA` at $(b,\min(i,12),j-i)$, using zero for offsets greater than 3. Fill its strict lower triangle by $K_b^0=(K_{\bar b}^0)^T$. The four-bit family $Y_b$ uses `Y_DATA` in the same way with maximum offset 8 and $Y_b=-Y_{\bar b}^T$. The diagonals are checked for these identities. Both tables have a common last row across their respective words. Define
$$
 P_b^0=I-L^0 K_b^0.
$$
For each **five-bit** word $e$, take $K^0_{e_{1:4}}$ and replace its leading $7\times 7$ square by `HEAD[e]` to form $K_e$. Put
$$
 P_e=I-LK_e.
$$
The replacement respects $K_e=K_{\bar e}^T$, so
$$
 P_e L=L-LK_e L=L P_{\bar e}^T,\qquad
 \mathbf 1^T P_e=\mathbf 1^T-r_0 o^T K_e .
$$
The tests give $P_e\ge0$ entrywise and $K_e(0,j)\ge0$. These checks extend from the finite leading columns to the full matrices. Indeed, outside the leading square, a step of $L$ changes the index by at most 1 and a step of $K$ by at most 3. Starting at a column $j\ge22$ of $P_e$, all contributing paths stay at indices at least 18, where the data are translation invariant and independent of the word. These columns are translates of column 22, with $K_e(0,j)=0$. For the earlier columns all possible contributing rows have index at most 25. The all-zero letter also has $o^T K_0=0$ and $K_0o=0$, giving $\mathbf 1^T P_0=\mathbf 1^T$ and $P_0 o=o$.

Write $e_i=a_{i-2}\cdots a_{i+2}$ for the letter centered at $i$. On an interval $[l,r]$ containing every nonzero letter, set
$$
 H(A)=\mathbf 1^T P_{e_l}P_{e_{l+1}}\cdots P_{e_r}o .
$$
Either end may be padded with zeros. All transfers preserve nonnegativity and do not increase column mass, hence $0\le H\le1$ and $H(\varnothing)=1$. The singleton check evaluates $\mathbf 1^T P_1 P_2 P_4 P_8 P_{16} o$ exactly and verifies it is less than 1. The indices reached in this calculation are at most $6+5\cdot4=26$, by counting ordinary steps after the last visit to the modified square.

### Rewriting the generator as a sum of local comparisons

A flip at $i$ affects only the five consecutive factors centered from $i-2$ to $i+2$. Let $w=a_{i-4}\cdots a_{i+4}$ and $f_j=w_{j:j+5}$ for $0\le j\le4$. Define
$$
 Q(w)=\sum_{j=0}^4 K_{f_j}P_{f_{j+1}}\cdots P_{f_4},
 \qquad P_{f_0}\cdots P_{f_4}=I-LQ(w)
$$
by telescoping, with the final summand just $K_{f_4}$. Write $\Delta(w)=Q(w^{(1)})-Q(w^{(0)})$ with $w^{(b)}$ obtained by setting the middle bit to $b$. Put $\gamma(w)=-1$ if $w_4=1$ and $\gamma(w)=\lambda(w_3+w_5)$ otherwise.

Pad the interval for $H$ so that all flips to be compared have their entire five-factor blocks inside it. Write $F$ for the product preceding the five factors and $y$ for the product following them applied to $o$. Obtain $x$ by reversing the order of factors in $F$, reversing each letter, and applying this new product to $o$. Intertwining gives $\mathbf 1^T F L=r_0x^T$. The contribution of the flip to $-\mathcal L H/r_0$ is therefore $x^T\gamma(w)\Delta(w)y$.

We may redistribute contributions between neighboring sites. For an eight-bit word $h$ form
$$
 (P^0_{\overline{h_{1:4}}})^T Y_{h_{2:6}} P^0_{h_{4:7}},
$$
then modify it as follows. With $c=\mathrm{C\_GAUGE}$ in the range $4\le c\le16$ (here $c=8$), overwrite the first $c\times c$ square with `GAUGE[h]` to obtain $G_h$. Reversal swaps the two outer factors in the indicated transposed order, $Y$ changes sign under reversed transpose, and the replacement satisfies the same skew rule. Thus $G_h=-G_{\bar h}^T$. The check of $G_0 o=0$ and $o^T G_0=0$ covers the full first column and row, including outside the overwrite, since the base product has half-bandwidth at most $4+8+4=16$. Define
$$
 B(w)=\gamma(w)\Delta(w)+G_{w_{0:8}} P_{f_4}-P_{\bar f_0}^T G_{w_{1:9}}.
$$
At the next site the new left column is $P_{\bar f_0}x$, the new first eight bits equal $w_{1:9}$, and the new rightmost affected factor applied to the new right column gives $y$. Thus the negative correction here cancels the positive correction at the next site. Sum over a finite interval of sites containing every positive rate and extending far enough on both sides to have zero end words and vacuum exterior columns on the respective ends. The remaining end corrections vanish. It follows that
$$
 -\mathcal L H(A)/r_0=\sum_i x_i^T B(w_i)y_i .
$$
The subscript here indicates the site of comparison. We will further redistribute these summands before checking their signs.

In $Q$, expanding the transfers gives all nonempty ordered subsequences of the five kernels, each with $-L$ between consecutive kernels. Transposition reverses each product and reverses each kernel word. Thus $Q(\bar w)=Q(w)^T$, and the gauge identity gives $B(\bar w)=B(w)^T$. Reflection also exchanges the exterior columns. The $2^5$ palindromes and the remaining reversal pairs give $(512+32)/2=272$ comparisons.

### Why finite matrix sizes suffice

Expand an entry into paths of intermediate matrix indices. The elementary factors $K,L,K^0,L^0,Y$ have respective ordinary step bounds $3,1,3,1,8$. The first two allow larger jumps only when **both** indices belong to $0,\ldots,6$. The sum of ordinary step bounds in any $Q$ term is at most $5\cdot3+4=19$. In the two correction terms it is at most $4+8+4+4=20$, counting the unmodified gauge as two base transfers and $Y$. In a correction using a replaced gauge entry, both indices of that entry are at most 15. Its other factor is a single transfer, so neither endpoint of that correction can exceed 19.

If **either** endpoint is at least 33, follow the path from that end. Even the full allowance of 20 keeps all indices at least 13, precluding any exceptional jump or overwrite. All elementary steps there have word-independent translation-invariant coefficients. Hence $\Delta$ vanishes, and the two correction products agree. In detail, the tail transfers are symmetric convolutions since both factors of $LK$ there are symmetric scalar convolutions. The tail gauge is also a scalar convolution. Their products commute, with no boundary effect because every contributing path stays in the common tail. This proves
$$
 B(w)_{ij}=0\quad\text{if }\max(i,j)\ge33 .
$$
For endpoints below 33, every intermediate index is at most $32+20=52$. To see this, walk from one endpoint, counting ordinary steps. After any exceptional jump of $L$ or $K$ one can restart the count from an index at most 6. Paths using an overwritten gauge entry satisfy the bound directly. Thus forming the leading $33\times33$ comparison requires only indices through 52. In particular this argument does not assume that the modified transfers have global half-bandwidth four.

### A cone for the exterior columns

Let $m=8$, $h_i=(i-m+1)2^{i-m}$ for $i\ge m$. Consider the cone $C$ of nonnegative finite-support columns with $v_i/h_i$ nonincreasing for $i\ge m$. Its generators are $u_j$ for $j<m$ and
$$
 g_t=\sum_{j=m}^t h_j u_j,\qquad t\ge m.
$$
Indeed the coefficient at $g_t$ is $v_t/h_t-v_{t+1}/h_{t+1}$. We have $o\in C$. To show $P_e C\subseteq C$, test
$$
 h_{i+1}(P_ev)_i-h_i(P_ev)_{i+1}\ge0
$$
on the generators. Nonnegativity of $P_ev$ is already known. Rows $i\ge8$ of $P_e$ have half-bandwidth four since the intermediate index of $L$ is at least 7 and cannot use the modified kernel square. For $8\le i<22$, test the first eight generators and all $g_t$ through $t=i+5$. Later truncations give the same two row values.

For $i\ge22$ write $n=i-m+1\ge15$, $p_j=P_e(i,i+j)$ and $b_j=2^{j+4}p_j$ for $-4\le j\le4$. The $p_j$ are common across all these rows and all letters. The first eight generators give zero. For $t=i+\ell$, divide the displayed inequality by $h_i h_{i+1}$ and multiply by $16n(n+1)$. When $-4\le\ell\le4$ its left side becomes
$$
 \sum_{j<\ell} j b_j+(n+\ell)(n+1)b_\ell.
$$
Each shared offset contributes $b_j[(n+j)(n+1)-(n+1+j)n]=j b_j$. The final offset occurs only in row $i$. The expression is nondecreasing for $n\ge15$, so the test at 15 suffices. For $\ell<-4$ the result is zero, and for $\ell>4$ it is $\sum_j j b_j$, also checked. This proves invariance for arbitrary exterior lengths.

### An eleven-site redistribution

This is the extra comparison used here. A nine-site term can be negative even when its sum with neighboring terms is positive. Retain the preceding eight-bit gauge but now allow a second transfer of signed terms between neighboring comparisons. This second transfer sees ten bits across each cut and uses only the first coordinate on each side.

In the eleven-bit window $awb$, where $a,b$ are the bits immediately beyond the nine-bit word $w$, set
$$
 e=\overline{w_{0:4}}\,a,\qquad f=w_{5:9}\,b,\qquad
 D_h=(\texttt{EXTRA}[h]/10^{18})\,oo^T \quad (|h|=10).
$$
Here juxtaposition of bit strings denotes concatenation. Write $x=P_e X$ and $y=P_f Y$ for the exterior columns used in the nine-site formula, taking one more transfer from each. Define
$$
 W(awb)=P_e^T B(w)P_f + D_{aw}P_f - P_e^T D_{wb}.
$$
It suffices that $X^TW(awb)Y\ge0$ at each site. Indeed the first term yields the original $x^TB(w)y$. At the next site the new left exterior is $P_e X$, the new prefix of length ten is $wb$, and the new outermost right letter applied to the new right exterior gives $Y$. Thus the last term at this site cancels the second term at the next site, exactly. The ends vanish after zero padding since $D_{0^{10}}=0$. The program verifies $D_h=-D_{\bar h}^T$, so reversing the eleven bits transposes $W$. It checks all four choices of the outer bits for each of the 272 representatives of $w$, even where this repeats a comparison.

The index support of $W$ lies in the first 37 indices on either side. Indeed $B$ uses the first 33. From a row below 33 a transfer can reach a column below 37, since a path with an exceptional jump in the leading square stays below 10 and an ordinary path moves by at most four. The rank-one corrections need only row zero of each transfer. In particular the program need not truncate an infinite matrix product by approximation.

### Finite exterior tests

The tags to start the remaining exterior products are the last four bits of $e$ and $f$ respectively. Proceed outwards on each side. Append either bit to the current tag, use that five-bit letter and keep its last four bits as the next tag. This generates the transfer products in the order starting nearest the comparison. For total depth $d=6$ counting the first outward bits $a,b$, let $U,V$ be these remaining products of $k=d-1$ letters each. Any finite exterior may be padded with zeros. The columns $X=Uu$, $Y=Vv$ have $u,v\in C$ by invariance and $o\in C$. It therefore suffices by bilinearity to test
$$
 u^T U^T W(awb)Vv\ge0
$$
for the generators on each side, with every possible outward extension. For $s\ge37$, rows below $s$ can reach only columns below $s+4$ in one transfer, by the same path argument. Consequently only the first $37+4k$ coordinates of the input are needed. Every later truncated generator has identical restriction to these coordinates. Each tag needs at most $2^k(37+4k)$ columns. A branch may be certified at any earlier depth if its remaining cone is already covered. This gives a test for arbitrary finite sets on the whole integer line.

### Exact construction and an integer-valued filter

Use $S=D^2$. The program works in Python integers through construction of the comparison matrices and the exterior columns. Denominators for $P$, $Q$ and $G$ are respectively $S$, $DS^4$ and $DS^2$. The gauge difference therefore takes the multiplier $\mathrm{DEN}\,S$ in the numerator of $B$ over $\mathrm{DEN}\,DS^4$. The singleton calculation uses denominator $S^5$. Its displayed lower bound on survival is rounded down by integer division.

For each tag the checker shares exact products across all comparisons. Here $T=37$. The two extra transfers raise the comparison denominator to $\mathrm{DEN}\,DS^6$, so the numerator of each scalar correction multiplies a transfer numerator and $\mathrm{DEN}\,S^5$. The first outward bit on each side is already in this larger comparison, leaving one fewer depth for the column tables. At exterior depth $k$ it has the first $T$ rows of the product, multiplied by $S^k$, with $T+4k$ columns. Applying the cone generators takes the first eight columns individually and weighted cumulative sums of the others. It suffices to use full depth on the left. For each such left column the right test can stop at any tested depth if all right words and generators at that depth give nonnegative pairings, by cone invariance. The program tries shorter depths 3 and 5 when available. A left product row already nonnegative entrywise passes directly.

The filter divides each integer array by a common power of two so the magnitudes are at most $2^{240}$. For a lower endpoint, shift right with floor, then clear low bits with another floor so the result is exactly representable as a binary64 integer (at most 52 significant bits or a signed power of two). Negation gives upper endpoints. Suppose $A$ is a lower array and $0\le L'\le X\le U'$ brackets a column table. The exact product with $X$ is bounded below, entrywise, by
$$
 p_0-n_0=A_+L' - (-A)_+U'.
$$
The filter computes the two nonnegative dot products as $p,n$ and uses
$$
 \left\lfloor (p-n)-2^{-40}(p+n)\right\rfloor
$$
with the operations inside evaluated in binary64. For ordinary nearest-rounded products and sums in any order, including fused multiply-add, the relative error of each dot of length at most 37 is bounded by $(1+2^{-52})^{74}-1<2^{-45}$. Thus the computed difference exceeds $p_0-n_0$ by at most $2^{-43}(p+n)$, while the computed pad is at least $2^{-41}(p+n)$. Rounding the final subtraction costs at most $2^{-51}(p+n)$, so the floor remains a lower bound. All dot inputs are integer-valued. The pad uses only 40 fractional places, and the two stages have magnitudes below $2^{489}$ and $2^{738}$ respectively by the length bound. There is no underflow or overflow.

First apply this to the transposed comparison and left columns, then to the resulting lower rows and right columns. All rescalings are positive. Every remaining negative filter output at full depth triggers an exact integer evaluation of that individual bilinear form on the original arrays. A negative exact value rejects the certificate.

### Data and reproduction

Run `python -I run.py` with NumPy. The witness is a set of signed integers. Conductances and small parameters are decimal. The larger tables are hexadecimal with an optional minus sign and whitespace between entries. The band tables are in word, row, offset order. For HEAD and GAUGE keep words no greater than their reversals, in increasing order. Each uses row-major order with only the upper triangle for a palindrome. For EXTRA use words strictly below their reversals, reconstruct by antisymmetry and put zero on palindromes. The checker verifies the symmetries after reconstruction.

The offline search used successive linearizations of violated bilinear inequalities with bounded changes in the leading matrix coefficients. For a fixed potential the changes due to the two correction tables are linear. A cut in the ten-bit table involves only two scalar coefficients per extended word. The search sampled exterior products and used the violations to add constraints. Its stopping rule, sampled products and solver tolerances are irrelevant to verification. The verifier tests every exterior branch via the cone argument with the fixed integer data.

As an independent development check I evaluated every configuration on six sites surrounded by zeros. I compared the direct generator, by recomputing the score after individual flips, against the redistributed sum with the factors restored. All 64 identities agreed in exact integer arithmetic, and all 1,024 local terms were nonnegative. This diagnostic is separate from the full-line proof.
