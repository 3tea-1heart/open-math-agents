import OMAReductions.R_mo_171428_R1

/-!
# Reduction of mo-171428.R1.H2 to uncountable sub-continuum subgroups `ℵ₀ < #H < 𝔠`

Every countable subset of `ℝ` has Hausdorff dimension zero, so any additive subgroup
`H : AddSubgroup ℝ` with `0 < dimH (H : Set ℝ)` must satisfy `ℵ₀ < #H`.
-/

namespace OMA.R_mo_171428_R1_H2_R1

open Set MeasureTheory Cardinal
open scoped Cardinal ENNReal

/-- Positive Hausdorff dimension forces uncountability `ℵ₀ < #H`. -/
def H1 : Prop :=
  ∀ H : AddSubgroup ℝ, 0 < dimH (H : Set ℝ) → ℵ₀ < #H

/-- Cardinal-lowering step restricted to uncountable sub-continuum intermediate subgroups. -/
def H2 : Prop :=
  ∀ H : AddSubgroup ℝ, ℵ₀ < #H → #H < 𝔠 →
    0 < dimH (H : Set ℝ) → dimH (H : Set ℝ) < 1 →
    ∃ G : AddSubgroup ℝ, dimH (G : Set ℝ) = 1 ∧
      ∀ K : AddSubgroup ℝ, K ≤ G → 0 < dimH (K : Set ℝ) → dimH (K : Set ℝ) < 1 → #K < #H

theorem main : H1 → H2 → OMA.R_mo_171428_R1.H2 := by
  intro h1 h2 H hlt hpos hdim
  exact h2 H (h1 H hpos) hlt hpos hdim

end OMA.R_mo_171428_R1_H2_R1
