import OMAStatements.S_arxiv_2310_05248
import Mathlib

/-!
# Empty-Side Discharge and Side-Balance Split for Bipartite Path Covers (arxiv-2310.05248)

Unconditionally discharges the empty left-side case (`m = 0`), separates the empty
right-side case (`n = 0`), and splits positive bipartite graphs into `m ≤ n` and `n < m`.
-/

namespace OMA.R_arxiv_2310_05248_R3

open OMA.S_arxiv_2310_05248

/-- Empty right-side regime (`1 ≤ m, n = 0`). -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin m ⊕ Fin 0)), 1 ≤ m →
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin 0)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

/-- Nonempty bipartite graphs with left side no larger than right side (`1 ≤ m ≤ n`). -/
def H2 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)), 1 ≤ m → m ≤ n →
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

/-- Nonempty bipartite graphs with strictly larger left side (`1 ≤ n < m`). -/
def H3 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m ⊕ Fin n)), 1 ≤ n → n < m →
    (∀ a b : Fin m, ¬ G.Adj (Sum.inl a) (Sum.inl b)) →
    (∀ a b : Fin n, ¬ G.Adj (Sum.inr a) (Sum.inr b)) →
    ∃ (k : ℕ) (start finish : Fin k → Fin m ⊕ Fin n)
      (paths : ∀ i, G.Path (start i) (finish i)),
      k ≤ deficiency G ∧
      (∀ i j, i ≠ j → List.Disjoint (paths i).val.support (paths j).val.support) ∧
      ∀ x : Fin m, ∃ i, Sum.inl x ∈ (paths i).val.support

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2310_05248.main := by
  intro h1 h2 h3 m n G hL hR
  by_cases hm0 : m = 0
  · subst hm0
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, Nat.zero_le _, fun i => i.elim0,
      fun x => x.elim0⟩
  · by_cases hn0 : n = 0
    · subst hn0
      exact h1 m G (Nat.pos_of_ne_zero hm0) hL
    · by_cases hmn : m ≤ n
      · exact h2 m n G (Nat.pos_of_ne_zero hm0) hmn hL hR
      · exact h3 m n G (Nat.pos_of_ne_zero hn0) (by omega) hL hR

end OMA.R_arxiv_2310_05248_R3
