import OMAReductions.R_oeis_a242194_R1

/-!
Split H1 by e 0 = 0 vs e 0 ≠ 0.
-/

namespace OMA.R_oeis_a242194_R1_H1_R1

def H1 : Prop :=
  ∀ (e : ℕ → ℤ), e 0 = 0 → e 0 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
    ∀ n : ℕ, 8 ≤ n → Even n →
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs

def H2 : Prop :=
  ∀ (e : ℕ → ℤ), e 0 ≠ 0 → e 0 = 1 →
    (∀ m : ℕ, 1 ≤ m →
      ∑ k ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * k) : ℤ) * e k = 0) →
    ∀ n : ℕ, 8 ≤ n → Even n →
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ (e n).natAbs ∧ ∀ k < n, ¬ p ∣ (e k).natAbs

theorem main : H1 → H2 → OMA.R_oeis_a242194_R1.H1 := by
  intro h1 h2 e
  by_cases h : e 0 = 0
  · exact h1 e h
  · exact h2 e (h)

end OMA.R_oeis_a242194_R1_H1_R1
