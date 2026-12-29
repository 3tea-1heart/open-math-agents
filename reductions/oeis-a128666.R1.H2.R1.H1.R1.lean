import OMAReductions.R_oeis_a128666_R1_H2_R1

/-!
Bisect H1 band (7, 50] at n = 28.
-/

namespace OMA.R_oeis_a128666_R1_H2_R1_H1_R1

open OMA.S_oeis_a128666

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 28 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

def H2 : Prop :=
  ∀ n : ℕ, 28 < n → n ≤ 50 → ∃ p : ℕ, p.Prime ∧ n ≤ p ∧ ((p : ℤ) ^ 2 ∣ ((p - 1).factorial : ℤ) - (-1 : ℤ) ^ n * ((p - 1).choose (n - 1) : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a128666_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 28
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a128666_R1_H2_R1_H1_R1
