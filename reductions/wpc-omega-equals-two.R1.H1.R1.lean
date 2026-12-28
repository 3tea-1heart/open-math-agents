import OMAReductions.R_wpc_omega_equals_two_R1

/-!
Split H1 by Finite F vs ¬ Finite F.
-/

namespace OMA.R_wpc_omega_equals_two_R1_H1_R1

open MvPolynomial
open OMA.S_wpc_omega_equals_two

def H1 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], Finite F → omega F ≤ 2

def H2 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F], ¬ Finite F → omega F ≤ 2

theorem main : H1 → H2 → OMA.R_wpc_omega_equals_two_R1.H1 := by
  intro h1 h2 F _ _
  by_cases h : Finite F
  · exact h1 F h
  · exact h2 F (h)

end OMA.R_wpc_omega_equals_two_R1_H1_R1
