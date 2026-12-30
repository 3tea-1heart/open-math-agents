import OMAReductions.R_wpc_omega_equals_two_R1

/-!
Split H2 by Finite F vs ¬ Finite F.
-/

namespace OMA.R_wpc_omega_equals_two_R1_H2_R1

open MvPolynomial
open OMA.S_wpc_omega_equals_two

def H1 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p], Finite F → omega F ≤ 2

def H2 : Prop :=
  ∀ (F : Type) [Field F] (p : ℕ) [Fact p.Prime] [CharP F p], ¬ Finite F → omega F ≤ 2

theorem main : H1 → H2 → OMA.R_wpc_omega_equals_two_R1.H2 := by
  intro h1 h2 F _ p _ _
  by_cases h : Finite F
  · exact h1 F p h
  · exact h2 F p (h)

end OMA.R_wpc_omega_equals_two_R1_H2_R1
