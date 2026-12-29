import OMAReductions.R_oeis_a014321_R1_H2_R1

/-!
Refine H2 at d = 800.
-/

namespace OMA.R_oeis_a014321_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 400 < d → d ≤ 800 → ∃ p : ℕ, p.Prime ∧ (p + 2 * d).Prime ∧ ∀ k : ℕ, 0 < k → k < 2 * d → ¬ (p + k).Prime

def H2 : Prop :=
  ∀ d : ℕ, 800 < d → ∃ p : ℕ, p.Prime ∧ (p + 2 * d).Prime ∧ ∀ k : ℕ, 0 < k → k < 2 * d → ¬ (p + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a014321_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 800
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a014321_R1_H2_R1_H2_R1
