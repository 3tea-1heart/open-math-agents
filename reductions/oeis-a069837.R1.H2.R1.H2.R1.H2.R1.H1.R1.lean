import OMAReductions.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (128, 428] at n = 278.
-/

namespace OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 128 < n → n ≤ 278 → n ≠ 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

def H2 : Prop :=
  ∀ n : ℕ, 278 < n → n ≤ 428 → n ≠ 129 → ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧
    ∀ d ∈ Nat.digits 10 p, d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 7

theorem main : H1 → H2 → OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 278
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a069837_R1_H2_R1_H2_R1_H2_R1_H1_R1
