import OMAReductions.R_oeis_a283273_R1_H2_R2_H1_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_oeis_a283273_R1_H2_R2_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R2_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a283273_R1_H2_R2_H1_R1_H1_R1
