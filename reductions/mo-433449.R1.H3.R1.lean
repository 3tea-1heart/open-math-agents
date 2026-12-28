import OMAReductions.R_mo_433449_R1

/-!
Split H3 into abelian and non-abelian groups.
-/

namespace OMA.R_mo_433449_R1_H3_R1

open OMA.S_mo_433449 (SubIso Extends homogeneity)

def H1 : Prop :=
  ∀ (W : Type) [Group W], (∀ a b : W, a * b = b * a) → Finite W → IsSimpleGroup W → homogeneity W < 1 →
    (¬ ∀ x y : W, x * y = y * x) →
    (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
      Nonempty (W ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
    ∃ (G₀ : Type) (_ : Group G₀), Finite G₀ ∧ IsSimpleGroup G₀ ∧ homogeneity G₀ < 1 ∧
      (¬ ∀ x y : G₀, x * y = y * x) ∧
      (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
        Nonempty (G₀ ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∧
      ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G → homogeneity G < 1 →
        (¬ ∀ x y : G, x * y = y * x) →
        (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
        homogeneity G ≤ homogeneity G₀

def H2 : Prop :=
  ∀ (W : Type) [Group W], ¬ (∀ a b : W, a * b = b * a) → Finite W → IsSimpleGroup W → homogeneity W < 1 →
    (¬ ∀ x y : W, x * y = y * x) →
    (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
      Nonempty (W ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
    ∃ (G₀ : Type) (_ : Group G₀), Finite G₀ ∧ IsSimpleGroup G₀ ∧ homogeneity G₀ < 1 ∧
      (¬ ∀ x y : G₀, x * y = y * x) ∧
      (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
        Nonempty (G₀ ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) ∧
      ∀ (G : Type) [Group G], Finite G → IsSimpleGroup G → homogeneity G < 1 →
        (¬ ∀ x y : G, x * y = y * x) →
        (¬ ∃ (F : Type) (_ : Field F), Finite F ∧
          Nonempty (G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)) →
        homogeneity G ≤ homogeneity G₀

theorem main : H1 → H2 → OMA.R_mo_433449_R1.H3 := by
  intro h1 h2 W _
  by_cases h : ∀ a b : W, a * b = b * a
  · exact h1 W h
  · exact h2 W h

end OMA.R_mo_433449_R1_H3_R1
