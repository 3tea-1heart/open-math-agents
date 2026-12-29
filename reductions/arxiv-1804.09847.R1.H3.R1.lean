import OMAReductions.R_arxiv_1804_09847_R1

/-!
Split H3 at Fintype.card K = 10.
-/

namespace OMA.R_arxiv_1804_09847_R1_H3_R1

open OMA.S_arxiv_1804_09847 Polynomial
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], Fintype.card K ≤ 10 → Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : K[X], IsInH n D →
      L1 D ≤ Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n + C

def H2 : Prop :=
  ∀ (K : Type) [Field K] [Fintype K], 10 < Fintype.card K → Fintype.card K % 4 = 1 →
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ D : K[X], IsInH n D →
      L1 D ≤ Real.exp Real.eulerMascheroniConstant * logPlusLogLog K n + C

theorem main : H1 → H2 → OMA.R_arxiv_1804_09847_R1.H3 := by
  intro h1 h2 K _ _
  by_cases h : Fintype.card K ≤ 10
  · exact h1 K h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_arxiv_1804_09847_R1_H3_R1
