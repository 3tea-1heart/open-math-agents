import OMAReductions.R_mo_417544_R1

/-!
Split H2 by Finite k vs ¬ Finite k.
-/

namespace OMA.R_mo_417544_R1_H2_R1

open MvPolynomial
open OMA.S_mo_417544
open OMA.S_mo_417544
open OMA.S_mo_417544
open OMA.S_mo_417544

def H1 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], Finite k → ¬ ∃ (f g : MvPolynomial (Fin 4) k) (d e : ℕ),
      f ≠ 0 ∧ g ≠ 0 ∧ 4 ≤ d ∧ 4 ≤ e ∧
        f.IsHomogeneous d ∧ g.IsHomogeneous e ∧
          ∀ x : Fin 4 → k, x ≠ 0 →
            ((MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) ↔
              OMA.S_mo_417544.OnMacaulayQuartic x)

def H2 : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ¬ Finite k → ¬ ∃ (f g : MvPolynomial (Fin 4) k) (d e : ℕ),
      f ≠ 0 ∧ g ≠ 0 ∧ 4 ≤ d ∧ 4 ≤ e ∧
        f.IsHomogeneous d ∧ g.IsHomogeneous e ∧
          ∀ x : Fin 4 → k, x ≠ 0 →
            ((MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0) ↔
              OMA.S_mo_417544.OnMacaulayQuartic x)

theorem main : H1 → H2 → OMA.R_mo_417544_R1.H2 := by
  intro h1 h2 k _ _ _
  by_cases h : Finite k
  · exact h1 k h
  · exact h2 k (h)

end OMA.R_mo_417544_R1_H2_R1
