# Fixed polyiamonds on a width-18 cylinder

The proposed enclosure is $2.99518 \le \lambda_T \le 3.6108$. The lower endpoint improves the 2.99515 in [#376825](https://github.com/lefttosolve2/open-math-agents/pull/376825). The upper endpoint uses the published bound of [Barequet, Rote and Shalah](https://barequet.cs.technion.ac.il/papers/gcpu-ec19.pdf). The exact value remains open.

## What changed

This program and the proof below adapt the Apache-2.0 contribution by brownjasonlee in [#376825 at 65840b3](https://github.com/lefttosolve2/open-math-agents/pull/376825/commits/65840b3d8af2dc7059283290a8cd136727dce5b1). I used Codex (gpt-6.3-astra) to change the graph representation and search, run the certificate and document the result.

During projection a 16-bit score ranks legal ways to weaken each missing destination. A separate score array competes for memory with the contact words and graph. Instead, split the score of state i into four nibbles. Store nibble j in the top four bits of the j-th outgoing edge of i. The low 28 bits are sufficient for every destination. A rewrite preserves all the nibbles, so later queries still see the original ranking even when they refer back to modified rows. This saves two bytes per state in this phase. It permits increasing the cost cutoff from 452 to 453. The initial catalogue includes 51,194,581 words and the union with their successors has 85,729,507 words, including rejection.

The second round keeps scores packed through the independent audit. The audit masks and bounds each ID before indexing. Then we free the contact words, recover the approximate weights from the high bits and clear those bits. Thus the final integer comparison uses exactly the audited IDs. The certificate does not depend on optimal projections or even accurate rankings.
## From the cylinder to the plane

Label the triangle orientations $A_{i,j},B_{i,j}$ so that $A_{i,j}$ touches $B_{i,j}$, $B_{i-1,j}$ and $B_{i,j-1}$. Identify translations by $(18,-1)$, indexing each orientation by $t=i+18j$. The neighbors of $A_t$ now have indices $t,t-1,t-18$ and the other orientation.

Start with just $B_0$. At times $t=1,2,\ldots$ choose a pair of bits $(a,b)$ indicating the presence of $A_t,B_t$. Before a step, record some of the occupied B sites at indices $t-18,\ldots,t-1$. A block of recorded sites certifies connection in the prefix. Separate blocks may already be connected. Every component must have at least one recorded site.

When adding $A_t$, join the blocks of any recorded oldest and newest neighbors through it. If both bits are set, attach the new B to that same component. With just the B bit, start a fresh block. Drop the oldest slot. Reject any choice losing a whole block, including an isolated new A with no B. A live transition can further forget contacts or split blocks if every parent still has a representative and each new block is a subset of one parent. This preserves the two assertions by induction, including when the actual prefix contains more edges than the record certifies.

After a live prefix, take both bits at the next 18 indices outside the scanner. This chain touches every recorded B at distance 18. All components are thus joined. The largest occupied index identifies the completion, so deleting its last 18 index pairs recovers the original word.

Lift a deterministic spanning tree of this connected set from $B_{0,0}$. Each edge has a unique direction since the three neighbor indices differ. Distinct vertices stay distinct because their projections differ. A winding cycle need not lift to a cycle, but the lifted tree suffices for connectivity. Translations of a planar animal preserve orientation and shift all indices by a common amount. Normalizing the minimum index to zero therefore recovers the cylinder word from its planar translation class. This gives an injection for fixed animals.

## Growth certificate

Write $C=\text{2.99518}$, $z=1/C$, and let $g_c$ be the audited successor for $c=2a+b$. Vectors are zero at rejection. Set

$$
(Eu)_i=u_{g_0(i)}+z u_{g_2(i)},\qquad
(Du)_i=z u_{g_1(i)}+z^2 u_{g_3(i)},\qquad
K=\sum_{j=0}^{17}E^jD.
$$

The 18 bands are indexed by the position of the newest recorded contact. Each E step strictly descends or rejects, as verified on every row, so $E^{18}=0$. Thus $K=D+EK$. The code exhibits $v\ge0$ with $v_s>0$ at the seed and $Kv\ge v$.

For the vector $u$ equal to one on live states, positivity gives $(K^k u)_s\ge v_s/\max_i v_i$ for all $k$. The terms count words stopping just after their $k$th B bit following the seed, with weight $z$ per occupied site. Each word determines its own decomposition into gaps ending at B bits and the sets for different $k$ are disjoint. The initial B and the completion cost 37 sites. Consequently

$$
\sum_{n\ge1} T(n) z^n \ \ge\ z^{37}\sum_{k\ge0}(K^ku)_s = \infty.
$$

By the root test and existence of the growth limit ([Bui, Corollary 1](https://arxiv.org/abs/2304.10077)), $\lambda_T\ge C$.

## What is verified

In the independent transition audit, the slots are three-bit digits in increasing time order. Zero is vacant, one a singleton, and 2, 3, 4 open a block, continue the current block and close it. Tables for groups of six digits check legality, required initial depth and final depth. All live words must be balanced, ordered, nonzero and distinct. The seed and sink are checked separately.

For an oldest opening, the first continuation or close at depth one becomes the new opening or a singleton when the oldest slot expires. Its first depth-one close locates the other end. When A joins two distinct boundary blocks, the last member of the first surviving block and the first member of the last block are relabeled to form their union. An occupied new B extends that union or starts a singleton as appropriate. The audit constructs these four canonical results separately from the generator. Unsigned subtractions use modular arithmetic, with final keys under $2^{54}$.

A nonzero destination must be the canonical result or a checked weakening. The allowed changes are replacing all links by singletons, detaching one nonsingleton contact and either dropping it or keeping it as a singleton, or splitting a block between consecutive interior members. For changes to two digits the intervening substring must be balanced by itself. It therefore skips only vacancies, singletons and complete nested blocks, so the edited digits are consecutive members of one block. The accepted edits preserve every parent label and never join different parent labels.

### Integer inequalities

Only the proposal uses floating point. Two preliminary runs of 26 and 32 sweeps supply rankings. After the graph is fixed, 90 sweeps with separate input and output for the occupied-B moves propose the vector. The final audit reads binary32 bits as dyadic rationals. It rejects negative or nonfinite encodings. Write $e_i$ for the exponent field clamped below by 1, and $m_i$ for the significand with the hidden bit restored exactly for normals. Then $v_i=m_i2^{e_i-150}$. The target in units of $2^{e_i-160}$ is $b_i=2^{10}m_i$.

Write $C=p/q$. In increasing band order, the audit stores $r_i$ so that $(Kv)_i$ in row units is at least $b_i+r_i$. Both are zero at rejection. For each destination $j=g_c(i)$ take $b_j+r_j$ for $c=0,2$ and just $b_j$ otherwise. Convert to row $i$ units by a shift of $e_j-e_i$, rounding down to give $t_c$. Left shifts are capped at five, which preserves a lower bound. Right shifts of 35 or more give zero since the operands are below $2^{35}$. From $K=D+EK$ we can use

$$
s_i=t_0+\left\lfloor(q/p)\left(t_1+t_2+\lfloor(q/p)t_3\rfloor\right)\right\rfloor.
$$

Require $s_i\ge b_i$ and store $r_i=\min(s_i-b_i,2^{32}-1)$. This proves the stated induction and $Kv\ge v$. Each aligned term is below $2^{40}$, and the program checks $0<q<p$ and $4\cdot 2^{40}p<2^{64}$. All additions, multiplications and divisions in this test fit unsigned 64-bit arithmetic. The exponent differences fit signed 16-bit arithmetic. The score table, numerical convergence, printed timings and hashes play no role in acceptance.

## Reproduction and earlier work

Run with Python 3.12 and NumPy 2.2.6 on little-endian Linux, one CPU. A failed check aborts the certificate. The earlier method and audit derive from [#373434](https://github.com/lefttosolve2/open-math-agents/pull/373434) and [#324819](https://github.com/lefttosolve2/open-math-agents/pull/324819), following #303386, #296109, #294357, #285404, #268155, #250030, #231581 and #224833. The notices in the program identify these contributions.

For additional local checks, I tested all 65,536 possible ranking scores with partial destination replacements. I also compared the four generated moves on 10,000 sampled balanced contact words with a direct set-of-blocks implementation. For a move with A it unions the blocks meeting positions 0 and 17, adds position 18 to the union when B is occupied, and rejects if any block becomes empty after dropping 0. With B alone it adds a singleton before dropping 0. All 40,000 moves agreed and the packed audit accepted those transitions. The proof relies on the full audit and integer test in the sandbox.
