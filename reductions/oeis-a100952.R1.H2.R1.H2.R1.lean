import OMAReductions.R_oeis_a100952_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a100952_R1_H2_R1_H2_R1

open OMA.S_oeis_a100952

def H1 : Prop :=
  ∀ n p : ℕ, 300 < n → n ≤ 600 → 1 ≤ n → n ∉ knownTerms →
    p.Prime → p ≤ 5 → (¬ p ∣ n) → (∀ a : ℕ, a.Prime → a < p → a ∣ n) →
    ∀ s t : ℕ, s.Prime → t.Prime →
      n = p * p + s → n = (p + 1) * t →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ p ∧ q ≠ t ∧ n = p * q + r

def H2 : Prop :=
  ∀ n p : ℕ, 600 < n → 1 ≤ n → n ∉ knownTerms →
    p.Prime → p ≤ 5 → (¬ p ∣ n) → (∀ a : ℕ, a.Prime → a < p → a ∣ n) →
    ∀ s t : ℕ, s.Prime → t.Prime →
      n = p * p + s → n = (p + 1) * t →
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ p ∧ q ≠ t ∧ n = p * q + r

theorem main : H1 → H2 → OMA.R_oeis_a100952_R1_H2_R1.H2 := by
  intro h1 h2 n p hlo
  by_cases h : n ≤ 600
  · exact h1 n p hlo h
  · exact h2 n p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a100952_R1_H2_R1_H2_R1
