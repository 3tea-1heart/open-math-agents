import OMAStatements.S_wp_stable_field_conjecture

-- Reduction wp-stable-field-conjecture.R2 of Stable field conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_stable_field_conjecture_R2
open OMA.S_wp_stable_field_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], Nonempty K → Infinite K → IsStableField K → IsSepClosed K

/-- Second half. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K], ¬ Nonempty K → Infinite K → IsStableField K → IsSepClosed K

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_stable_field_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 hc
  · exact @h2 K _inst1 hc

end OMA.R_wp_stable_field_conjecture_R2
