import OMAReductions.R_mo_490214_R3_H2_R1

/-!
Refine H2 at a = 15.
-/

namespace OMA.R_mo_490214_R3_H2_R1_H2_R1

open Polynomial
open OMA.S_mo_490214 (faulhaber)

def H1 : Prop :=
  ∀ a b : ℕ, 5 < a → a ≤ 15 → a < b → a % 2 = 1 →
    ∀ P Q : ℚ[X],
      faulhaber (2 * a) = faulhaber 2 * P.comp (X * (X + 1)) →
      faulhaber (2 * b) = faulhaber 2 * Q.comp (X * (X + 1)) →
      IsCoprime P Q

def H2 : Prop :=
  ∀ a b : ℕ, 15 < a → a < b → a % 2 = 1 →
    ∀ P Q : ℚ[X],
      faulhaber (2 * a) = faulhaber 2 * P.comp (X * (X + 1)) →
      faulhaber (2 * b) = faulhaber 2 * Q.comp (X * (X + 1)) →
      IsCoprime P Q

theorem main : H1 → H2 → OMA.R_mo_490214_R3_H2_R1.H2 := by
  intro h1 h2 a b hlo
  by_cases h : a ≤ 15
  · exact h1 a b hlo h
  · exact h2 a b (Nat.lt_of_not_ge h)

end OMA.R_mo_490214_R3_H2_R1_H2_R1
