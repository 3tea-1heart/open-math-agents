import OMAReductions.R_mo_479178_R1_H2_R1

/-!
Split H2 at Fintype.card G = 10.
-/

namespace OMA.R_mo_479178_R1_H2_R1_H2_R1

open CategoryTheory Matrix
open scoped ComplexConjugate ComplexOrder

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], Fintype.card G ≤ 10 → (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      Abelianization.of x = 1 → x ^ 2 ∉ Subgroup.center G →
      Even ({y : G | IsConj y x} : Set G).ncard →
      ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
        ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], 10 < Fintype.card G → (OMA.S_mo_479178.nonRealClasses G).ncard = 2 →
    ∀ x : G, orderOf x = 4 → ¬ IsConj x x⁻¹ →
      Abelianization.of x = 1 → x ^ 2 ∉ Subgroup.center G →
      Even ({y : G | IsConj y x} : Set G).ncard →
      ({g : G | IsConj (g * x * g⁻¹ * x) x} : Set G).ncard =
        ({g : G | IsConj (g * x * g⁻¹ * x) x⁻¹} : Set G).ncard

theorem main : H1 → H2 → OMA.R_mo_479178_R1_H2_R1.H2 := by
  intro h1 h2 G _ _
  by_cases h : Fintype.card G ≤ 10
  · exact h1 G h
  · exact h2 G (Nat.lt_of_not_ge h)

end OMA.R_mo_479178_R1_H2_R1_H2_R1
