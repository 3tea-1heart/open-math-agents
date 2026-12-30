import OMAReductions.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (250, 550] at k = 400.
-/

namespace OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 250 < k → k ≤ 400 → ∃ p : ℕ, p.Prime ∧ (p + 10 * k).Prime ∧ ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime

def H2 : Prop :=
  ∀ k : ℕ, 400 < k → k ≤ 550 → ∃ p : ℕ, p.Prime ∧ (p + 10 * k).Prime ∧ ∀ q : ℕ, p < q → q < p + 10 * k → ¬ q.Prime

theorem main : H1 → H2 → OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k hlo hhi
  by_cases h : k ≤ 400
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a392116_R1_H1_R1_H2_R1_H2_R1_H1_R1
