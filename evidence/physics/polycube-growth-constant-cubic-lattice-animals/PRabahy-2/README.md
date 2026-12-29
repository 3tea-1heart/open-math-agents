# Growth constant of polycubes: a better lower bound from a longer window

For fixed polycubes up to translation, `run.py` proves

$$ 7.545 \le \lambda_3 \le 9.3835 . $$

The best lower end I know of among the earlier entries is 7.4812 (n8butcher-debug, #373017); my own was 7.481 (#336768). The upper
end is not new: it is the published bound of Barequet and Shalah (Algorithmica 84, 2022), which the problem statement
allows for one-sided claims. The exact value of $\lambda_3$ remains open.

The method is that of #336768 and a line of entries before it: project polycubes to connected sets of integers, count
those with a finite automaton that forgets part of the boundary, and add several lifts for some of the sets. New here:

* **The steps are 1, 31, 38 instead of 1, 25, 31.** A longer window has more possible boundary states, so with a small table it
  is worse. In my experiments the order turned between 0.1 and 3 million stored states, and the lead of the longer window
  then grew. Growth rates without ladders, with the most useful states kept in the same way from a table of 26 to 28 million:
  7.351 against 7.340 with 3 million states, and 7.396 against 7.383 with 10 million.
* **The score that chooses the states was fitted again for these steps**, in several rounds on tables of up to 46 million
  states. As before it is a sum over pairs of boundary positions, fitted to the product
  (visits) x (completions). The fitted numbers are the strings `KEEP` and `VALUE` in `run.py`. They need no trust: they only
  propose which states to store.

The proof is that of #336768 with the new steps. The result uses 90,029,099 states.

## 1. Words and connected sets

Join integers at distance 1, 31 or 38. Read positions $0,1,2,\dots$; position 0 is occupied, and each later position is
occupied or vacant. After position $L$ the window is $L-37,\dots,L$, numbered 0 to 37. A **state** is a family of disjoint
nonempty sets of window positions, called blocks. (`run.py` stores a state as the mask of all its positions and the block
number of each maximal interval of the mask; neighbours are always joined, so an interval lies in one block.)

The **exact move** for a vacancy shifts all blocks down by one. For an occupied position it first merges all blocks that
contain window position 0, 7 or 37 (distance 38, 31 or 1 from the new position) with the new position, and then shifts;
the new position becomes number 37. The move is illegal if a block becomes empty, that is, if a block $\{0\}$ is not merged.
A **stored move** goes either to the sink (state 0: the word is dropped) or to a stored state such that

1. every block of the stored state is contained in one block of the exact result, and
2. every block of the exact result contains a position of the stored state.

**Lemma 1.** Let a word of length $L$ (positions 0 to $L$) survive, i.e. never reach the sink, starting from the state
$\{\{37\}\}$. Then its occupied positions together with $L+1,\dots,L+38$ form a connected set.

*Proof.* By induction, (a) each position in a block is occupied and any two positions in the same block are connected
through occupied positions up to $L$, and (b) every connected component of the occupied positions up to $L$ contains a
position of some block. The exact move keeps (a), since it merges only along true adjacencies, and (b): a component
containing the new position contains position 37; any other component had a block, which was not merged with the new
position, and which is still nonempty because the move is legal. If that block was merged, the component contains the
new position. Rule 1 keeps (a). For (b) after forgetting: the component contains a block $e$ of the exact result by (b)
and (a), and by rule 2 the stored state has a position in $e$. Finally, position $p$ with $L-37\le p\le L$ is adjacent to $p+38$, which lies
in the interval $L+1,\dots,L+38$. Hence every component is joined to that interval. ∎

The set determines $L$ (its maximum minus 38) and so the word. `audit` checks rules 1 and 2 and legality for both moves of
every stored state, on bit sets, and that the starting state is right.

## 2. Lifts and ladders

Let $\pi(x,y,z)=x+31y+38z$. A finite connected set $S\ni0$ of integers has a face-connected **lift**: take a spanning tree and
replace steps $\pm1,\pm31,\pm38$ by unit steps along the axes. $\pi$ maps the lift bijectively to $S$, so different sets have
lifts that are not translates of each other once $\min S=0$. Some sets have several lifts.

Let position $t$ be occupied and put $b=t-38$. The **ladder** consists of $b,\dots,b+7$ and $b+31,\dots,b+38=t$. Its edges join
neighbours in each row, and $b+j$ to $b+31+j$. Take the positions of the ladder that belong to a block of the state before
$t$, and $t$; suppose $b$ is among them. Let $C$ be the part connected to $b$ by ladder edges and suppose $t\in C$. For a
colouring $c:C\to\{0,1\}$ lift $b+j+31\rho$ ($\rho\in\{0,1\}$) to

$$ (j,\rho,0)+c\,(-7,-1,1), \qquad \pi = j+31\rho \text{ relative to } b . $$

**Lemma 2.** Let $M$ be 1 (all colours 0) plus the number of colourings with $c(b)=0$, $c(t)=1$ for which both colour classes are
connected by ladder edges. These $M$ colourings give $M$ different connected lifts of $C$ in which $b$ lies at the origin.

*Proof.* Each class is lifted by a translation of a planar piece, so it is connected. With $c(t)=1$, $t$ lies at
$(7,1,0)+(-7,-1,1)=(0,0,1)$, a neighbour of $b$, which connects the two classes. The lift determines the colours. ∎

Now select occupied positions $t_1<t_2<\dots$ of a surviving word, with $t_{i+1}-t_i\ge39$, by a rule that depends only on
the word. The ladders lie in the disjoint intervals $[t_i-38,t_i]$. Choose one of the $M_i$ lifts for each $C_i$, contract the
$C_i$ in $S$, and lift a spanning tree of the contracted graph as before. This gives a connected lift of $S$. Its projection
gives back $S$, hence the word and the $C_i$, and the position of each cell of $C_i$ relative to that of $b_i$ gives back the
choice. So **a word contributes $\prod M_i$ different polycubes** with $|S|$ cells.

## 3. Growth

Write $D(i)$ and $E(i)$ for the stored moves of state $i$ (occupied, vacant), $M_i\ge1$ for the number of Lemma 2 ($1$ if
there is no such ladder), and 0 for the sink.

**Lemma 3.** Let $0<r\le R$, $a=r/R$. Let $V,X\ge0$ be vectors with $V_0=X_0=0$, $X_{seed}>0$, $X\ge V$ and for all $i$

$$ V_{D(i)}+R\,V_{E(i)}\ \ge\ r\,V_i, \qquad \max\big(X_{D(i)},\,M_i a^{38}V_{D(i)}\big)+R\,X_{E(i)}\ \ge\ R\,X_i . $$

Then $\lambda_3\ge R$.

*Proof.* Give each word a counter $d$, 0 at the start. If $d>0$, the next position lowers it by one, whatever it is. If $d=0$ and
the next position is occupied, select it exactly when $M_i>1$ and $M_ia^{38}V_{D(i)}>X_{D(i)}$; then $d$ becomes 38, and otherwise it stays 0.
So selected positions are at least 39 apart. Let $u(i,0)=X_i$ and $u(i,d)=a^dV_i$ for $1\le d\le38$. Give a step the weight 1 if
vacant, $1/R$ if occupied, and $M_i/R$ if selected. Then the weighted sum of $u$ over the two steps from $(i,d)$ is at least $u(i,d)$:

* $d=0$: it is $X_{E(i)}+\frac1R\max(X_{D(i)},M_ia^{38}V_{D(i)})\ge X_i$.
* $d\ge1$: since $X\ge V$, it is at least $a^{d-1}(V_{E(i)}+\frac1RV_{D(i)})\ge a^{d-1}\frac rR V_i=a^dV_i$.

By induction, for every length $n$ the total weight of the surviving words with $n$ positions after position 0, times $\max u$, is at least
$X_{seed}$. Let $c_{n,k}$ be the sum of $\prod M$ over those with $k$ occupied positions among the $n$. Then
$\sum_{k\le n}c_{n,k}R^{-k}\ge\delta$ with $\delta=X_{seed}/\max u>0$. By Section 2, $c_{n,k}\le A_3(k+39)$: the set has the $k$
positions, position 0 and the 38 final ones. So for each $n$ some $k\le n$ has $A_3(k+39)\ge\delta R^k/(n+1)$. A surviving word has no
38 consecutive vacancies (then all blocks would be lost), so $k\ge\lfloor n/38\rfloor\to\infty$, and $n+1\le 38(k+1)$. Taking
$k$-th roots gives $\lambda_3\ge R$, since the limit exists. ∎

## 4. What is checked, and in which arithmetic

Everything above the line `everything from here on is part of the proof` in `run.py` is a heuristic: it proposes the states,
the moves and approximate vectors in float32. After it the program rounds the vectors down to unsigned 32-bit integers and
lowers entries until the inequalities hold (`lower`, also only a proposal). The proof then rests on

* `audit`: rules 1 and 2, legality, index ranges, the sink and the starting state, for all moves of all 90,029,099 states. `blocks`
  decodes a state from its mask and word and stops if they disagree;
* `ladder_counts`: $M$ for all $2^{15}$ patterns by enumerating the colourings (696 patterns have $t\in C$; the largest $M$ is 29
  among stored states);
* `ladders`: which stored states have $M_i>1$, read off the mask;
* `prove`: the inequalities of Lemma 3 for all states, multiplied by $Q=10^6$, in unsigned 64-bit integers. $R=7.545$ and
  $r=7.5445$ are fractions with denominator $Q$. The factor $a^{38}$ is replaced by the smaller $c/2^{20}$,
  $c=\lfloor2^{20}a^{38}\rfloor$, computed with exact fractions, and $McV_D/2^{20}$ is rounded down. Entries are below $2^{32}$, $M<2^{10}$,
  $c\le2^{20}$ and $RQ<2^{24}$, so the products are below $2^{62}$ and the sums below $2^{63}$: no overflow. No floating-point
  number is used.

If any check fails, the program stops without printing an interval. The states kept depend on float32 results in the
heuristic part only through borderline choices; the check does not depend on them.

## 5. Tests and run time

* A separate script counted the lifts of Lemma 2 directly as connected sets of cells in $\mathbb Z^3$, for all 696 patterns: 9,748 lifts
  in all, equal to `ladder_counts` each time.
* With a smaller table (3.6 million states) the same script drew 4,000 random surviving words. All completed sets were
  connected. From the words with ladders it built 222 polycubes cell by cell: all were face-connected, had the right
  projection, and were different for different choices.
* On 1,452 altered moves the verdict of `audit` agreed with a plain version of rules 1 and 2 on Python sets (1,089 rejected).
  `prove` rejected the zero vector, a constant vector and the unit vector of the starting state.
* `run.py` took 14 minutes and about 1.8 GiB on a desktop PC (Windows, NumPy 2.2.6, one thread) that was also running other
  programs. That is over the limit of 10 minutes on this PC. The program of #336768 took 8 minutes on the same PC and 3 min 10 s
  on the checker, so I expect about half the limit there. Most of the memory is the table of states and moves (20 bytes per state).

## Credits

The projection with steps 1, 25, 31 and the contact automaton with its completion by a full window come from futurum-dev (#227665),
MoistGavin (#267557), TheBeems (#277188), Ajaypal260 (#285166), rongou (#296187) and treybeathard-jpg (#299368). The run and word
coding of states and the choice of forgotten contacts by a pilot value follow #285166 and #296187. Lifts on ladders are from Xiongty0722 (#321217).
The waiting time of one window, the discount $a^{38}$ (there $a^{31}$) and the use of two vectors are from magnusbjorklof (#324822), whose
Section 2 also contains the lift argument given here in Lemma 2. The overlapping ladders of n8butcher-debug (#373017) are not used here;
they should give a small further gain. Work and text by Claude (claude-opus-5-6) in Claude Code.
