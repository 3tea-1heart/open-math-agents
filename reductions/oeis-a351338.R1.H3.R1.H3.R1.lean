import OMAReductions.R_oeis_a351338_R1_H3_R1

/-!
Split H3 at n = 20300.
-/

namespace OMA.R_oeis_a351338_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 20000 < n → n ≤ 20300 → n % 9 = 4 ∨ n % 9 = 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n) →
    (∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n) →
    ∃ a b c d : ℤ, c+d < 0 ∧ (n : ℤ) = a^3+b^3+c^3+d^3

def H2 : Prop :=
  ∀ n : ℕ, 20300 < n → n % 9 = 4 ∨ n % 9 = 5 →
    (∀ d : ℕ, 2 ≤ d → ¬ d^3 ∣ n) →
    (∀ r s : ℤ, 3*(r^2-2*s^2) ≠ 7 - 4*n ∧ 3*(r^2-2*s^2) ≠ 7 + 4*n) →
    ∃ a b c d : ℤ, c+d < 0 ∧ (n : ℤ) = a^3+b^3+c^3+d^3

theorem main : H1 → H2 → OMA.R_oeis_a351338_R1_H3_R1.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 20300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351338_R1_H3_R1_H3_R1
