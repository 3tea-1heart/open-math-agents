import OMAReductions.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1

/-!
# Split of `AlgebraicNormality.irrational_algebraic_normal_in_some_base.R1.H3` into Cubic vs Degree >= 4

Separates irrational algebraic integers of degree `≥ 3` into cubic algebraic integers
(`(minpoly ℚ x).natDegree = 3`) and higher-degree algebraic integers
(`4 ≤ (minpoly ℚ x).natDegree`).
-/

open AlgebraicNormality NormalNumber Polynomial

namespace OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R2

/-- Normality in some base `b ≥ 2` for cubic irrational algebraic integers (`deg = 3`). -/
def H1 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → (minpoly ℚ x).natDegree = 3 →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

/-- Normality in some base `b ≥ 2` for irrational algebraic integers of degree `4 ≤ deg`. -/
def H2 : Prop :=
  ∀ x : ℝ, IsIntegral ℤ x → Irrational x → 4 ≤ (minpoly ℚ x).natDegree →
    ∃ b : ℕ, 2 ≤ b ∧ IsNormalInBase b x

theorem main : H1 → H2 →
    OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1.H3 := by
  intro h1 h2 x hint hirr hdeg
  by_cases h3 : (minpoly ℚ x).natDegree = 3
  · exact h1 x hint hirr h3
  · exact h2 x hint hirr (by omega)

end OMA.R_AlgebraicNormality_irrational_algebraic_normal_in_some_base_R1_H3_R2
