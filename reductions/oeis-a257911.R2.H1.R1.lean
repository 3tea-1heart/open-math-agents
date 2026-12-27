import OMAReductions.R_oeis_a257911_R2

/-!
Split H1 at s = 300.
-/

namespace OMA.R_oeis_a257911_R2_H1_R1

open OMA.S_oeis_a257911
open Finset

def H1 : Prop :=
  ∀ (s : ℕ), s ≤ 300 → ∀ (d : ℤ), 0 ≤ d → ∀ k : ℕ, 0 < k → ∀ N : ℕ,
    ∃ i j : ℕ, N ≤ i ∧ i < j ∧ aSeq s d (i+1) < aSeq s d (i+2) ∧
      aSeq s d (j+1) = aSeq s d (i+1) + k

def H2 : Prop :=
  ∀ (s : ℕ), 300 < s → ∀ (d : ℤ), 0 ≤ d → ∀ k : ℕ, 0 < k → ∀ N : ℕ,
    ∃ i j : ℕ, N ≤ i ∧ i < j ∧ aSeq s d (i+1) < aSeq s d (i+2) ∧
      aSeq s d (j+1) = aSeq s d (i+1) + k

theorem main : H1 → H2 → OMA.R_oeis_a257911_R2.H1 := by
  intro h1 h2 s
  by_cases h : s ≤ 300
  · exact h1 s h
  · exact h2 s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257911_R2_H1_R1
