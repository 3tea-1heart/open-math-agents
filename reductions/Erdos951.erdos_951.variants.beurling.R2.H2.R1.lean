import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R2

/-!
Split H2 by a 0 ≤ 1 vs 1 < a 0.
-/

namespace OMA.R_Erdos951_erdos_951_variants_beurling_R2_H2_R1

open Filter
open scoped Asymptotics Finsupp

def H1 : Prop :=
  ∀ (a : ℕ → ℝ), a 0 ≤ 1 → IsBeurlingPrimes a →
    (∃ i, ¬ ∃ p : ℕ, p.Prime ∧ a i = (p : ℝ)) →
    ¬ ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop]
      Real.log)

def H2 : Prop :=
  ∀ (a : ℕ → ℝ), 1 < a 0 → IsBeurlingPrimes a →
    (∃ i, ¬ ∃ p : ℕ, p.Prime ∧ a i = (p : ℝ)) →
    ¬ ((fun x => ({k : ℕ →₀ ℕ | beurlingInteger a k ≤ x}.ncard : ℝ) - x) =o[atTop]
      Real.log)

theorem main : H1 → H2 → OMA.R_Erdos951_erdos_951_variants_beurling_R2.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 1
  · exact h1 a h
  · exact h2 a (lt_of_not_ge h)

end OMA.R_Erdos951_erdos_951_variants_beurling_R2_H2_R1
