# A two-sided growth certificate for MO 424040

Write $a_n$ for the number of parity-preserving 321-avoiders on $[n]$, including
$a_0=1$. The bounds obtained here are

$$
2.251893 \leq L=\lim_{n\to\infty}a_n^{1/n}\leq 2.3832.
$$

The [FIFO bijection](README.md#two-fifo-queues-why-the-correspondence-works)
identifies $a_n$ with the number of length-$n$ returns to the empty pair.
The all-size integer inequalities below are formalized in
[QueueBounds.lean](QueueBounds.lean) for this **queue count**. The bijection
and passage to the growth constant are mathematical arguments in the notes.
The precise value of $L$ and the nature of the generating function remain
undetermined by these bounds.

## One operator, two inequalities

Let $o$ be the empty pair. In a queue a bit is true if its stored index
has the parity of the *next* index. Thus advancing the clock complements
all retained bits. A newly inserted bit becomes false. Define

$$
(Tf)(s)=\sum_{s\to t} f(t),\qquad R_n=T^n\mathbf{1}_{\{o\}}.
$$

Edges are counted with their multiplicities. In particular the two single
swaps must both be counted even if their target states coincide. The relative
parity convention makes $T$ independent of time.

### Lower bound by a finite return vector

Start from $o$, advance 32 times while excluding queues of length greater
than 8, and call the resulting set $S$. Waiting at $o$ is legal, so this
includes every state reached earlier within the cap. Put $P_S f=f$ on
$S$ and zero elsewhere. Define

$$
v=(P_S T)^{160}P_S\mathbf{1}_{\{o\}}.
$$

Every entry is a nonnegative integer. Zero extension matters here.
The checks are $v(o)>0$ and

$$
2251893 v \leq 1000000 T v.
$$

Outside the table the left side is zero. No assumption about when the
search stabilizes, irreducibility, or the accuracy of an eigenvalue
approximation is needed. Since $0\leq v\leq R_{160}$ and $T$ preserves
order, iteration gives

$$
2251893^n \leq 2251893^n v(o)
\leq 1000000^n R_{160+n}(o) \qquad(n\geq 0).
$$

This is `Parity321.lower`. The auxiliary result `propagate` works with
any list of states, any number of preparation steps and any certified ratio.
A fixed shift by 160 disappears after taking $(n+160)$-th roots and limits.

### Upper bound by counting adjacent repetitions

Let $h$ be the common length, $m$ the number of matching heads, $t$ the
number of matching tails and $e$ the **total number of equal adjacent
pairs** within the two queues. At $o$ all four statistics are zero. Use

$$
W(s)=g^h x^{m-e} y^t,\qquad
(g,x,y)=\left(\frac{8344}{10000},\frac{169}{100},\frac{9164}{10000}\right).
$$

Why charge repetitions? When a matching head is removed, the new head
matches after the clock flip exactly when the first two bits differed.
If they agreed, deleting their edge removes one repetition. In both cases
the change in the head contribution minus the repetition contribution
is zero. Appending a new bit creates a repetition precisely when the old
tail matches. This explains both the minus sign and the extra tail statistic.

For $h\geq 2$ write $a,b$ for the two head indicators and $p,q$ for the
two tail indicators. The ratios $W(\mathrm{child})/W(s)$ are

| Move | Condition | Ratio |
| --- | --- | --- |
| Push both | always | $g x^{2-2a-2b-p-q} y^{-p-q}$ |
| Swap U | $a=1$ | $x^{1-2b-p} y^{1-2q-p}$ |
| Swap V | $b=1$ | $x^{1-2a-q} y^{1-2p-q}$ |
| Pop both | $a=b=1$ | $g^{-1} y^{2-2p-2q}$ |

Lean keeps the second bits explicit and factors out the common height and
internal repetitions. This gives 64 Boolean cases before cancellation. At
height one it checks all four pairs separately, including the fact that
popping both queues leaves no tails. At zero the successor sum is $1+g$.

For each child Lean rounds **up** $10^6$ times the ratio to an integer
budget, checks the cross-multiplied inequality and verifies that all
budgets at the parent sum to at most 2383200. The arithmetic is entirely
over natural numbers. Thus $TW\leq 2.3832W$. From
$R_0\leq W$ and $W(o)=1$ it follows that

$$
1000000^n R_n(o)\leq 2383200^n\qquad(n\geq0).
$$

This is `Parity321.upper`. Direct sum preserves parity and avoidance, so
$a_{n+k}\geq a_n a_k$. Since $a_n\geq 1$ and the upper bound is exponential,
Fekete's lemma applied to $\log a_n$ gives the asserted limit.

## Verification boundary and reproduction

Run from this directory with Lean 4.19.0 and Python 3.10 or newer.

```sh
lean -DwarningAsError=true QueueBounds.lean
python3 audit_bounds.py
```

The Lean file imports only `Std`. It prints the axiom dependencies of both
results. The large finite lower certificate uses `native_decide`, so its
trust base includes `Lean.ofReduceBool` and the Lean compiler. The upper
certificate uses `decide +kernel`. No floating-point data enter either
proof. The separate Python audit uses absolute parity and bit-packed
queues, explores the height-eight graph to exhaustion, and checks the
integer ratio, rounded budgets and small direct permutation counts.
The audit does not supply any data to Lean.

Expected audit results include 14,145 states, 11,637 positive entries,
a minimum ratio with floor 2,251,893 after scaling by one million, and
a largest rounded budget of 2,383,130. All three counts agree for $0\leq n\leq 11$.
