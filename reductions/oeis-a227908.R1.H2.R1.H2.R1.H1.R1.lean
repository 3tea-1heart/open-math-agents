import OMAReductions.R_oeis_a227908_R1_H2_R1_H2_R1

/-!
Bisect H1 band (1000000, 1001000] at n = 1000500.
-/

namespace OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1000500 → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1000500 < n → n ≤ 1001000 → n ∉ ({1, 16, 292} : Finset ℕ) →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 2 * n ∧ ((p - 1) ^ 2 + q ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a227908_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 1000500
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a227908_R1_H2_R1_H2_R1_H1_R1
