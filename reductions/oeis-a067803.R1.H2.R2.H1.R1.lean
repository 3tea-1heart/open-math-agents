import OMAReductions.R_oeis_a067803_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a067803_R1_H2_R2_H1_R1

open ArithmeticFunction Finset

def H1 : Prop :=
  ∀ n s p : ℕ, n ≤ 300 → n % 4 = 3 → Even s → n + 1 = s ^ 2 →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ n + 1 → sigma 1 (n + 1) % 4 = 1 →
    11 * n + 7 ≤ 4 * sigma 1 n → sigma 1 n ≠ sigma 1 (n + 1) + n

def H2 : Prop :=
  ∀ n s p : ℕ, 300 < n → n % 4 = 3 → Even s → n + 1 = s ^ 2 →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ n + 1 → sigma 1 (n + 1) % 4 = 1 →
    11 * n + 7 ≤ 4 * sigma 1 n → sigma 1 n ≠ sigma 1 (n + 1) + n

theorem main : H1 → H2 → OMA.R_oeis_a067803_R1_H2_R2.H1 := by
  intro h1 h2 n s p
  by_cases h : n ≤ 300
  · exact h1 n s p h
  · exact h2 n s p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067803_R1_H2_R2_H1_R1
