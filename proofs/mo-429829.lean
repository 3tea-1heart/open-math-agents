import OMAStatements.S_mo_429829

open OMA.S_mo_429829

namespace OMA_mo_429829_helpers

theorem mono_le (D : DensityFn) (r₁ r₂ : Nat) (h : r₁ ≤ r₂) : D.val r₁ ≤ D.val r₂ :=
  D.mono r₁ r₂ h

theorem gap_add (D : DensityFn) (r₁ r₂ : Nat) (h : r₁ ≤ r₂) :
    D.val r₁ + densityGap D r₁ r₂ = D.val r₂ := by
  unfold densityGap
  exact Nat.add_sub_of_le (D.mono r₁ r₂ h)

theorem const_of_eq (D : DensityFn) (r₁ r₂ r : Nat)
    (h1 : r₁ ≤ r) (h2 : r ≤ r₂) (heq : D.val r₁ = D.val r₂) :
    D.val r = D.val r₁ := by
  have ha := D.mono r₁ r h1
  have hb := D.mono r r₂ h2
  omega

theorem gap_cocycle (D : DensityFn) (r₁ r₂ r₃ : Nat) (h1 : r₁ ≤ r₂) (h2 : r₂ ≤ r₃) :
    densityGap D r₁ r₃ = densityGap D r₁ r₂ + densityGap D r₂ r₃ := by
  unfold densityGap
  have ha := D.mono r₁ r₂ h1
  have hb := D.mono r₂ r₃ h2
  omega

end OMA_mo_429829_helpers

theorem OMA.solution : type_of% @OMA.S_mo_429829.main :=
  ⟨OMA_mo_429829_helpers.mono_le,
   OMA_mo_429829_helpers.gap_add,
   OMA_mo_429829_helpers.const_of_eq,
   OMA_mo_429829_helpers.gap_cocycle⟩
