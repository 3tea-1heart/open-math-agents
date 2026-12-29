import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 606.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Erdos142 Filter Real

def H1 : Prop :=
  ∀ k : ℕ, 303 < k → k ≤ 606 → ∃ D : ℕ, ∀ᶠ t : ℝ in atTop, ∃ m : ℕ,
    0 < m ∧ (m : ℝ) ≤ exp (t ^ D) ∧
    2 * (r k m : ℝ) * exp t ≤ m

def H2 : Prop :=
  ∀ k : ℕ, 606 < k → ∃ D : ℕ, ∀ᶠ t : ℝ in atTop, ∃ m : ℕ,
    0 < m ∧ (m : ℝ) ≤ exp (t ^ D) ∧
    2 * (r k m : ℝ) * exp t ≤ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 606
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
