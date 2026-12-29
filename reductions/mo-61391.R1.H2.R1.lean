import OMAReductions.R_mo_61391_R1

/-!
Split H2 into abelian and non-abelian groups.
-/

namespace OMA.R_mo_61391_R1_H2_R1

open OMA.S_mo_61391 (HasZipperAction IsSofic permDist)

def H1 : Prop :=
  ∀ (Γ : Type) [Group Γ], (∀ a b : Γ, a * b = b * a) → ¬ Group.ResiduallyFinite Γ → HasZipperAction Γ → IsSofic Γ

def H2 : Prop :=
  ∀ (Γ : Type) [Group Γ], ¬ (∀ a b : Γ, a * b = b * a) → ¬ Group.ResiduallyFinite Γ → HasZipperAction Γ → IsSofic Γ

theorem main : H1 → H2 → OMA.R_mo_61391_R1.H2 := by
  intro h1 h2 Γ _
  by_cases h : ∀ a b : Γ, a * b = b * a
  · exact h1 Γ h
  · exact h2 Γ h

end OMA.R_mo_61391_R1_H2_R1
