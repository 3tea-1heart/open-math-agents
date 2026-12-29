import OMAReductions.R_oeis_a120292_R2_H2_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a120292_R2_H2_R1_H2_R1

open OMA.S_oeis_a120292 Matrix

def H1 : Prop :=
  ∀ q k : ℕ, 300 < q → q ≤ 600 → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

def H2 : Prop :=
  ∀ q k : ℕ, 600 < q → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

theorem main : H1 → H2 → OMA.R_oeis_a120292_R2_H2_R1.H2 := by
  intro h1 h2 q k hlo
  by_cases h : q ≤ 600
  · exact h1 q k hlo h
  · exact h2 q k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a120292_R2_H2_R1_H2_R1
