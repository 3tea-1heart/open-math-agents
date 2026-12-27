import OMAReductions.R_oeis_a108519_R1

namespace OMA.R_oeis_a108519_R1_H1_R1

open Nat

/-- Base odd exponent `n = 1` (`n ≤ 1`): `(10^1)! - 11 = 3628789` is prime with `11 ≤ 100`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 1 → n % 2 = 1 → ∃ m : ℕ, m ≤ (10 ^ n) ^ 2 ∧ ((10 ^ n)! - m).Prime

/-- Higher odd exponents `3 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ m : ℕ, m ≤ (10 ^ n) ^ 2 ∧ ((10 ^ n)! - m).Prime

theorem main : H1 → H2 → OMA.R_oeis_a108519_R1.H1 := by
  intro h1 h2 n hodd
  by_cases hle : n ≤ 1
  · exact h1 n hle hodd
  · exact h2 n (by omega) hodd

end OMA.R_oeis_a108519_R1_H1_R1
