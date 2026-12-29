import OMAReductions.R_oeis_a273003_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a273003_R1_H2_R1_H1_R1

open OMA.S_oeis_a273003

def H1 : Prop :=
  ∀ n e d : ℕ, n ≤ 300 → 500 ≤ n → n < 10 ^ e → d < 10 → IsDescendingDigits (Nat.fib n) →
    (Nat.digits 10 (Nat.fib n)).countP (fun t => d ≤ t) + 1 ≤
      ((Nat.digits 10 (Nat.fib n)).countP (fun t => d + 1 ≤ t) + 1) *
        (10 ^ 14 * (1 + 3 * e))

def H2 : Prop :=
  ∀ n e d : ℕ, 300 < n → 500 ≤ n → n < 10 ^ e → d < 10 → IsDescendingDigits (Nat.fib n) →
    (Nat.digits 10 (Nat.fib n)).countP (fun t => d ≤ t) + 1 ≤
      ((Nat.digits 10 (Nat.fib n)).countP (fun t => d + 1 ≤ t) + 1) *
        (10 ^ 14 * (1 + 3 * e))

theorem main : H1 → H2 → OMA.R_oeis_a273003_R1_H2_R1.H1 := by
  intro h1 h2 n e d
  by_cases h : n ≤ 300
  · exact h1 n e d h
  · exact h2 n e d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a273003_R1_H2_R1_H1_R1
