import OMAReductions.R_wpc_omega_equals_two_R2

/-!
Split H3 at p = 300.
-/

namespace OMA.R_wpc_omega_equals_two_R2_H3_R1

def H1 : Prop :=
  ∀ (p : ℕ), p ≤ 300 → ∀ [Fact (Nat.Prime p)], OMA.S_wpc_omega_equals_two.omega (ZMod p) ≤ 2

def H2 : Prop :=
  ∀ (p : ℕ), 300 < p → ∀ [Fact (Nat.Prime p)], OMA.S_wpc_omega_equals_two.omega (ZMod p) ≤ 2

theorem main : H1 → H2 → OMA.R_wpc_omega_equals_two_R2.H3 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_wpc_omega_equals_two_R2_H3_R1
