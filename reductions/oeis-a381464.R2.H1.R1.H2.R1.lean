import OMAReductions.R_oeis_a381464_R2_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a381464_R2_H1_R1_H2_R1

open OMA.S_oeis_a381464

def H1 : Prop :=
  ∀ q r t : ℕ, q ≤ 300 → 2 ≤ q → (r = q + 1 ∨ r = q + 2) →
    (t*(t+1) = q*r^2 ∨ t*(t+2) = q*r^2) →
    (q = 3 ∧ r = 4 ∧ t = 6) ∨ (q = 12 ∧ r = 14 ∧ t = 48)

def H2 : Prop :=
  ∀ q r t : ℕ, 300 < q → 2 ≤ q → (r = q + 1 ∨ r = q + 2) →
    (t*(t+1) = q*r^2 ∨ t*(t+2) = q*r^2) →
    (q = 3 ∧ r = 4 ∧ t = 6) ∨ (q = 12 ∧ r = 14 ∧ t = 48)

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H1_R1.H2 := by
  intro h1 h2 q r t
  by_cases h : q ≤ 300
  · exact h1 q r t h
  · exact h2 q r t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381464_R2_H1_R1_H2_R1
