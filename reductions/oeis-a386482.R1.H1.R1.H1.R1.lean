import OMAReductions.R_oeis_a386482_R1_H1_R1

/-!
Bisect H1 at k = 150.
-/

namespace OMA.R_oeis_a386482_R1_H1_R1_H1_R1

open OMA.S_oeis_a386482

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 150 → Odd k → 1 < k → ¬ k.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = k

def H2 : Prop :=
  ∀ k : ℕ, 150 < k → k ≤ 300 → Odd k → 1 < k → ¬ k.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = k

theorem main : H1 → H2 → OMA.R_oeis_a386482_R1_H1_R1.H1 := by
  intro h1 h2 k hhi
  by_cases h : k ≤ 150
  · exact h1 k h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a386482_R1_H1_R1_H1_R1
