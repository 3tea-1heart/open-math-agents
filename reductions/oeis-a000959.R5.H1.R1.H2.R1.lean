import OMAReductions.R_oeis_a000959_R5_H1_R1

/-!
Split H2 at i = 499.
-/

namespace OMA.R_oeis_a000959_R5_H1_R1_H2_R1

open OMA.S_oeis_a000959

def H1 : Prop :=
  ∀ i : ℕ, 199 ≤ i → i ≤ 499 → gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j)

def H2 : Prop :=
  ∀ i : ℕ, 499 < i → gilbreath (b 2) 1 (i + 1) ≤
      2 + ∑ j ∈ Finset.range i, gilbreath (b 2) (1 + j) (i - j)

theorem main : H1 → H2 → OMA.R_oeis_a000959_R5_H1_R1.H2 := by
  intro h1 h2 i hn
  by_cases h : i ≤ 499
  · exact h1 i hn h
  · exact h2 i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000959_R5_H1_R1_H2_R1
