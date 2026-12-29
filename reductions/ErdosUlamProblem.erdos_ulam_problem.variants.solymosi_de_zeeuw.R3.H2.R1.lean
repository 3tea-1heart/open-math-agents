import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3

/-!
Split H2 at v = 0.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3_H2_R1

open Set Complex Module EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace
open AffineSubspace in

def H1 : Prop :=
  ∀ (v w : ℚ), v ≤ 0 → v ≠ 0 → w ≠ 0 → 1 ≠ v^2 → 1 ≠ w^2 → v^2 ≠ w^2 →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * 1^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * v^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * w^2)}.Finite

def H2 : Prop :=
  ∀ (v w : ℚ), 0 < v → v ≠ 0 → w ≠ 0 → 1 ≠ v^2 → 1 ≠ w^2 → v^2 ≠ w^2 →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * 1^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * v^2) ∧ (∃ y : ℚ, y^2 = (t - 0)^2 + 1 * w^2)}.Finite

theorem main : H1 → H2 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3.H2 := by
  intro h1 h2 v w
  rcases le_or_gt v 0 with hle | hgt
  · exact h1 v w hle
  · exact h2 v w hgt

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3_H2_R1
