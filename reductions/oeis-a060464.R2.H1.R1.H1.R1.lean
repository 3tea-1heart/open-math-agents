import OMAReductions.R_oeis_a060464_R2_H1_R1

/-!
Bisect H1 band (74, 374] at n = 224.
-/

namespace OMA.R_oeis_a060464_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 74 < n → n ≤ 224 → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 224 < n → n ≤ 374 → n % 3 = 0 → ∃ x y z : ℤ, (n : ℤ) = x ^ 3 + y ^ 3 + z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a060464_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 224
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a060464_R2_H1_R1_H1_R1
