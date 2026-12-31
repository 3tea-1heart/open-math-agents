# The sharp constant for one family of FIFO weights

This note treats [Alexandersson's MO 424040](https://mathoverflow.net/questions/424040)
and the growth question in [Oberwolfach Report 57/2022, Problem 3, p. 82 of the PDF](https://publications.mfo.de/bitstream/handle/mfo/4019/OWR_2022_57.pdf#page=82).
It supplements [the earlier FIFO argument](BOUNDS.md). Sharpness here concerns a
particular local inequality. The actual growth constants could be smaller.

## Two parities, two patterns

Write $A_n^{(\delta)}$ for the number of 321-avoiding permutations of $[n]$
with $\pi(i)\equiv i+\delta\pmod 2$, where $\delta=0,1$. Let $C_n$ count
parity-preserving 123-avoiders. Complementing values, $\pi(i)\mapsto n+1-\pi(i)$,
reverses every strict comparison and changes the parity offset by $n+1$ modulo two.
Consequently $C_n=A_n^{((n+1)\bmod 2)}$. In particular $C_4=3$ while
$A_4^{(0)}=2$. Both counts include the empty permutation.

Use the [two-queue bijection](README.md#two-fifo-queues-why-the-correspondence-works).
Store a true bit if an item can be popped at the next index, i.e. if the
stored parity differs from that index by $\delta$. After a step, retained bits
flip and newly stored bits equal $\delta$. At the empty pair, the fixed-point
loop exists exactly for $\delta=0$. There is always a double push. All
nonempty transition rules stay the same. The FIFO argument is unchanged
because it uses only the increasing order in each class and the pop legality test.

Let $T$ be the sum over successors with multiplicity. For positive $g,x,y$ take

$$
W=g^h x^{m-e}y^t.
$$

Here $h$ is the common length, $m$ the number of true heads, $e$ the total
number of equal adjacent pairs within the queues, and $t$ the number of tails
**different from** $\delta$. All statistics vanish at the empty pair $o$.
Let $a,b$ denote the two head bits and $p,q$ the two tail indicators in that order.

## A factorization across the two queues

At depth at least two, popping a true head leaves its contribution to
$m-e$ unchanged. Either the next bit flips to true, or the deleted edge
was a repetition. Appending creates a repetition precisely when the old
tail indicator is one. The ratio for a double push is therefore
$g x^{2-2a-2b-p-q} y^{-p-q}$. Relative to this move, popping U instead
of appending to V introduces the factor $x^{1+q}y^{1-q}/g$ when $a=1$.
The other choice introduces $x^{1+p}y^{1-p}/g$ when $b=1$.
These factors multiply for a double pop. Hence

$$
\frac{TW}{W}=g F(a,q)F(b,p),\qquad
F=\begin{pmatrix}
x & 1/y\\
1/x+y/g & (1/x^2+1/g)/y
\end{pmatrix}.
$$

The cross pairing matters. Each head is coupled to the **opposite** tail.

Let $M$ be the largest entry of $F$. Over all equal-length states of depth
at least two the maximum ratio is exactly $R=gM^2$. Both pairs can
simultaneously attain a maximizing entry by choosing equal queues with
the desired first and last bits. This maximization includes states that
might be unreachable.

## Minimizing the worst ratio

Since $x\le M$, the last row gives $y\le g(M-1/M)$ and
$My\ge 1/M^2+1/g$. Combining these and substituting $R=gM^2$ gives

$$
R\ge g(1+1/R)+1/g\ge 2\sqrt{1+1/R}.
$$

Thus $R^3\ge4R+4$. Let $\lambda=2.382975767906\ldots$ be the unique
positive root of $\lambda^3=4\lambda+4$. Choose

$$
g=2/\lambda,\qquad x=\lambda/\sqrt{2},\qquad y=g(x-1/x).
$$

Then $gx^2=\lambda$ and $g(1+1/\lambda)=1/g$. Substitution gives
$F_{00}=F_{10}=F_{11}=x$, while $F_{01}<x$ since $xy=\lambda-g>1$.

At depth one the push and single-swap ratios still obey the same formula:
a popped true singleton immediately replaced by $\delta$ changes $m-e$
by $\delta-1=-p$ for that queue. A double pop requires $a=b=1$.
Its actual ratio is $1/(gx^2y^{2(1-\delta)})$, i.e. the interior
double-pop term multiplied by $1/(x^2y^{2\delta})<1$. At zero the ratios sum to
$1+g$ for offset zero and $gx^2$ for offset one. Both are at most $\lambda$.

This proves optimality for the full state space in the displayed three-parameter
family. Since $W(o)=1$ and $T$ is positive, $A_n^{(\delta)}\le\lambda^n$
and $C_n\le\lambda^n$ for every $n$. A sharper bound will need more
information than this one-step maximum uses.

[OffsetBounds.lean](OffsetBounds.lean) certifies a nearby rational bound
$10^{9n}R_n^{(\delta)}(o)\le2382975780^n$ for both unrestricted FIFO
return counts using kernel arithmetic. The real optimization, bijection
and limit arguments above are in prose.

## Lower certificates from a different walk

For the lower estimates we use the [compressed binary word recurrence](https://github.com/mafei-12/parity-pattern-avoidance/blob/f83df8f57b35e02d3e925263c94162c4fdacbfbb/proof-en.md)
by [mafei-12](https://github.com/mafei-12), discussed in
[Left to Solve #375270](https://github.com/lefttosolve2/open-math-agents/issues/375270).
Their [section 5.1](https://github.com/mafei-12/parity-pattern-avoidance/blob/f83df8f57b35e02d3e925263c94162c4fdacbfbb/proof.md)
obtains 2.30001 at cutoff 30. Their [all-length Lean development](https://github.com/mafei-12/parity-pattern-avoidance/blob/f83df8f57b35e02d3e925263c94162c4fdacbfbb/AllLengths.lean)
concerns the 321 recurrence at offset zero. The offset-one extension here
uses the written argument for both offsets. We used their mathematics and
implemented the computations independently.

For clarity, the following specifies the graph in [compressed_lower.cpp](compressed_lower.cpp).
Begin at the empty word. If the first bit is zero, one move removes it,
and an additional move prepends a zero when the first zero run has odd length.
In the other family of moves, complement every bit to get $u$, and put
$c=1-\delta$. When the input length has parity $\delta$, take $u$ or $ucc$.
Otherwise take $uc$, with an additional choice $uccc$ if the final run of
$c$ in $u$ has odd length. Both families contribute, with multiplicities.
For the walk derivation via generating functions of individual runs see the
linked recurrence, sections 1–3.

The cost of a nonempty word of length $h$ with alternating run lengths
$m_0,\ldots,m_t$ starting with zeros (possibly $m_0=0$) is
$h+t+\sum_{j<t}((m_j+\mathbf1_{j=0}(h+\delta))\bmod 2)$.
The empty word costs zero. Retain vertices reachable while staying within
the stated cost cutoff. Any deletion gives a valid lower bound, so no
claim about the sharpness of this cutoff is needed.

Write $B$ for the retained adjacency matrix, $e_o$ for the empty-word
indicator and $D=10^6$. Start at $v=e_o$. For $k$ steps replace $v$ by
$Bv$, then right-shift all its coordinates by the smallest common number
of bits that keeps them below $2^{102}$. This is a search for an integer
witness. Rounding down preserves $0\le v\le B^k e_o$. The final check uses
**unrounded** products and verifies $v_o>0$ and $D B^r v\ge P v$ in
every coordinate. Each row has at most four children, so even
$D B^2 v$ has entries below $2^{126}$. No floating-point arithmetic enters.

| Offset | Cutoff | Vertices | $k$ | $r$ | $P$ | Positive coordinates |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 38 | 3,375,646 | 740 | 1 | 2,304,746 | 3,375,646 |
| 1 | 36 | 2,844,630 | 640 | 2 | 5,269,552 | 1,478,763 |

By positivity $A_{k+rj}^{(\delta)}\ge(B^{k+rj}e_o)_o\ge(P/D)^j v_o$.
Offset one requires a two-step comparison because odd lengths cannot
return. Direct sum makes each sequence supermultiplicative on its
respective domain (all lengths or even lengths). Both are positive there:
use the identity for offset zero and direct sums of 21 for offset one.
Applying Fekete's lemma gives the bounds

$$
2.304746\le L_0=\lim_{n\to\infty}(A_n^{(0)})^{1/n}\le\lambda,\qquad
\sqrt{5.269552}\le L_1=\lim_{j\to\infty}(A_{2j}^{(1)})^{1/(2j)}\le\lambda.
$$

Thus the odd subsequence of $C_n^{1/n}$ tends to $L_0$, and the even
subsequence to $L_1$. We do not establish $L_0=L_1$.

## Reproduce

Run in this directory with Lean 4.19.0, Python 3.10+ and GCC supporting
unsigned 128-bit integers. Only the finite **upper** certificate and its
all-length FIFO consequence are machine-checked in Lean in this update.
The lower certificates are exact C++ computations. The Python option
independently recomputes the original unscaled cutoff-30 certificate using
arbitrary-precision integers. The finite comparisons are regression tests.

```sh
lean -DwarningAsError=true OffsetBounds.lean
python3 audit_offsets.py --baseline
g++ -std=c++17 -O3 -Wall -Wextra -Werror compressed_lower.cpp -o compressed_lower
./compressed_lower 38 740 2304746 0
./compressed_lower 36 640 5269552 1
```

The Lean axiom report for `OffsetBounds.upper` lists only `propext`,
`Classical.choice` and `Quot.sound`. For the numerical output see
[verification.txt](verification.txt).
