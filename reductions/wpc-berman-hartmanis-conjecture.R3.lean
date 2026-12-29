import OMAStatements.S_wpc_berman_hartmanis_conjecture

-- Reduction wpc-berman-hartmanis-conjecture.R3 of Berman–Hartmanis conjecture
-- Credit: @adavidzh

namespace OMA.R_wpc_berman_hartmanis_conjecture_R3
open OMA.S_wpc_berman_hartmanis_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (A B : Set Bits), A.Nonempty → NPComplete A → NPComplete B →
      ∃ f : Bits ≃ Bits, poly id id f ∧ poly id id f.symm ∧ ∀ x, x ∈ A ↔ f x ∈ B

/-- Second half. -/
def H2 : Prop :=
  ∀ (A B : Set Bits), ¬ A.Nonempty → NPComplete A → NPComplete B →
      ∃ f : Bits ≃ Bits, poly id id f ∧ poly id id f.symm ∧ ∀ x, x ∈ A ↔ f x ∈ B

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_berman_hartmanis_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A B
  by_cases hc : A.Nonempty
  · exact @h1 A B hc
  · exact @h2 A B hc

end OMA.R_wpc_berman_hartmanis_conjecture_R3
