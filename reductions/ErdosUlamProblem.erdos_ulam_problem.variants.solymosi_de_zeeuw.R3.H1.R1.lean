import OMAReductions.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3

/-!
Split H1 at D = 0.
-/

namespace OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3_H1_R1

open Set Complex Module EuclideanGeometry
open scoped ComplexConjugate RealInnerProductSpace
open AffineSubspace in

def H1 : Prop :=
  ∀ (D a b c v w : ℚ), D ≤ 0 → 0 < D → v ≠ 0 → w ≠ 0 →
    (a,D) ≠ (b,D*v^2) → (a,D) ≠ (c,D*w^2) → (b,D*v^2) ≠ (c,D*w^2) →
    ¬ (a = b ∧ a = c) →
    (∃ y : ℚ, y^2 = (a - b)^2 + D * (1-v)^2) → (∃ y : ℚ, y^2 = (a - c)^2 + D * (1-w)^2) → (∃ y : ℚ, y^2 = (b - c)^2 + D * (v-w)^2) →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - a)^2 + D * 1^2) ∧ (∃ y : ℚ, y^2 = (t - b)^2 + D * v^2) ∧ (∃ y : ℚ, y^2 = (t - c)^2 + D * w^2)}.Finite

def H2 : Prop :=
  ∀ (D a b c v w : ℚ), 0 < D → 0 < D → v ≠ 0 → w ≠ 0 →
    (a,D) ≠ (b,D*v^2) → (a,D) ≠ (c,D*w^2) → (b,D*v^2) ≠ (c,D*w^2) →
    ¬ (a = b ∧ a = c) →
    (∃ y : ℚ, y^2 = (a - b)^2 + D * (1-v)^2) → (∃ y : ℚ, y^2 = (a - c)^2 + D * (1-w)^2) → (∃ y : ℚ, y^2 = (b - c)^2 + D * (v-w)^2) →
    {t : ℚ | (∃ y : ℚ, y^2 = (t - a)^2 + D * 1^2) ∧ (∃ y : ℚ, y^2 = (t - b)^2 + D * v^2) ∧ (∃ y : ℚ, y^2 = (t - c)^2 + D * w^2)}.Finite

theorem main : H1 → H2 → OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3.H1 := by
  intro h1 h2 D a b c v w
  rcases le_or_gt D 0 with hle | hgt
  · exact h1 D a b c v w hle
  · exact h2 D a b c v w hgt

end OMA.R_ErdosUlamProblem_erdos_ulam_problem_variants_solymosi_de_zeeuw_R3_H1_R1
