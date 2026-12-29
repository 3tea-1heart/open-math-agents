import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r (2 * m) N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    (Erdos142.r (2 * m) N : ℝ) ≤
      (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos142_erdos_142_variants_lower_R10_H1_R1_H3_R1_H2_R1_H2_R1
