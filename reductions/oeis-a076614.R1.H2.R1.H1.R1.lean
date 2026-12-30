import OMAReductions.R_oeis_a076614_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a076614_R1_H2_R1_H1_R1

open OMA.S_oeis_a076614

def H1 : Prop :=
  ∀ k n l : ℕ, k ≤ 300 → 1 ≤ k → k < l → 7 ≤ n →
    ¬ (Even k ∧ Even l) → n ≡ 1 [MOD 2] → S k n = S l 1 → S k n = 160

def H2 : Prop :=
  ∀ k n l : ℕ, 300 < k → 1 ≤ k → k < l → 7 ≤ n →
    ¬ (Even k ∧ Even l) → n ≡ 1 [MOD 2] → S k n = S l 1 → S k n = 160

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1_H2_R1.H1 := by
  intro h1 h2 k n l
  by_cases h : k ≤ 300
  · exact h1 k n l h
  · exact h2 k n l (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076614_R1_H2_R1_H1_R1
