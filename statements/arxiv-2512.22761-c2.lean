-- corrects: arxiv-2512.22761
import Mathlib

/-!
# A lower bound for the minimum forcing number of a bipartite graph with large maximum forcing number

Source: https://arxiv.org/abs/2512.22761 (Qianqian Liu, Ajit A. Diwan, Heping Zhang,
Graphs with large maximum forcing number)
Credit: @yhay81

The question. It is asked in the abstract and posed as a numbered problem in the paper:
let `G` be a bipartite graph of order `2n` with `F(G) ≥ n - k`, where `1 ≤ k ≤ n - 1`. Does
`f(G) ≥ ⌈n / k⌉ - 1` always hold? Here `f(G)` and `F(G)` are the minimum and the maximum forcing number.
The paper gives positive answers for `k = 1, 2`. The theorem below states the affirmative answer for all such `k`.

What changed. The former edition states results that the paper proves (the edge bound, and the cases `k = 1` and
`k = 2`). It does not state the question for general `k`, which is stated here.

Conventions. Graphs are finite and simple. As in the paper, a forcing set of a perfect matching `M` is a
subset of `M` contained in no other perfect matching of `G`, `f(G, M)` is the smallest size of a forcing set of `M`, and
`f(G)`, `F(G)` are the minimum and maximum of `f(G, M)` over all perfect matchings `M` of `G`. The graph is assumed to have
a perfect matching, as in the abstract. The inequality in the conclusion is between integers.
-/

namespace OMA.S_arxiv_2512_22761_c2

/-- `S` is a forcing set of the perfect matching `M` of `G`: a set of edges of `M` that is contained in
no other perfect matching of `G`. -/
def IsForcingSet {V : Type} (G : SimpleGraph V) (M : G.Subgraph) (S : Finset (Sym2 V)) : Prop :=
  (S : Set (Sym2 V)) ⊆ M.edgeSet ∧
    ∀ M' : G.Subgraph, M'.IsPerfectMatching → (S : Set (Sym2 V)) ⊆ M'.edgeSet → M' = M

/-- The forcing number `f(G, M)`: the smallest cardinality of a forcing set of `M`. -/
noncomputable def forcingNumber {V : Type} (G : SimpleGraph V) (M : G.Subgraph) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset (Sym2 V), IsForcingSet G M S ∧ S.card = m}

/-- The minimum forcing number `f(G)`. -/
noncomputable def minForcingNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sInf {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m}

/-- The maximum forcing number `F(G)`. -/
noncomputable def maxForcingNumber {V : Type} (G : SimpleGraph V) : ℕ :=
  sSup {m : ℕ | ∃ M : G.Subgraph, M.IsPerfectMatching ∧ forcingNumber G M = m}

/-- Every bipartite graph `G` of order `2n` with a perfect matching and `F(G) ≥ n - k`, where
`1 ≤ k ≤ n - 1`, satisfies `f(G) ≥ ⌈n / k⌉ - 1`. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (n k : ℕ),
    G.IsBipartite → Fintype.card V = 2 * n → (∃ M : G.Subgraph, M.IsPerfectMatching) →
    1 ≤ k → k ≤ n - 1 → n - k ≤ maxForcingNumber G →
    ⌈(n : ℚ) / (k : ℚ)⌉ - 1 ≤ (minForcingNumber G : ℤ) := by
  sorry

end OMA.S_arxiv_2512_22761_c2
