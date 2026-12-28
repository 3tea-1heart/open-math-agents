import OMAReductions.R_mo_283719_R1

/-!
Split H4 at p = 300.
-/

namespace OMA.R_mo_283719_R1_H4_R1

def H1 : Prop :=
  ∀ p : Nat, p ≤ 300 → Nat.Prime p → p % 4 = 3 →
    (minpoly ℚ ((OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p))) ^ 4)).coeff 0 =
      -1 / (p : ℚ)

def H2 : Prop :=
  ∀ p : Nat, 300 < p → Nat.Prime p → p % 4 = 3 →
    (minpoly ℚ ((OMA.S_mo_283719.etaQuotientF (Complex.I / (2 * p))) ^ 4)).coeff 0 =
      -1 / (p : ℚ)

theorem main : H1 → H2 → OMA.R_mo_283719_R1.H4 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_mo_283719_R1_H4_R1
