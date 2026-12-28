import OMAReductions.R_arxiv_2003_09162_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_arxiv_2003_09162_R2_H1_R1

open OMA.S_arxiv_2003_09162

def H1 : Prop :=
  ∀ (n m : ℕ), n ≤ 300 → ∀ (tail head : Fin m → Fin n),
    7 ≤ n → n ≤ 12 → (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head →
    m ≤ 3 * n - 8

def H2 : Prop :=
  ∀ (n m : ℕ), 300 < n → ∀ (tail head : Fin m → Fin n),
    7 ≤ n → n ≤ 12 → (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head →
    m ≤ 3 * n - 8

theorem main : H1 → H2 → OMA.R_arxiv_2003_09162_R2.H1 := by
  intro h1 h2 n m
  by_cases h : n ≤ 300
  · exact h1 n m h
  · exact h2 n m (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2003_09162_R2_H1_R1
