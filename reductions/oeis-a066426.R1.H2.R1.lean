import OMAReductions.R_oeis_a066426_R1

/-!
Split H2 at k = 301.
-/

namespace OMA.R_oeis_a066426_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ((k.primeFactors.erase 2).card ≤ 3 ∨ ((15 + k).primeFactors.erase 2).card ≤ 3) →
    (((∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 1) ∧ ¬ 9 ∣ k) ∨
      ((∀ p : ℕ, p.Prime → p ∣ 15 + k → p % 3 ≠ 1) ∧ ¬ 9 ∣ 15 + k)) →
      Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ((k.primeFactors.erase 2).card ≤ 3 ∨ ((15 + k).primeFactors.erase 2).card ≤ 3) →
    (((∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 1) ∧ ¬ 9 ∣ k) ∨
      ((∀ p : ℕ, p.Prime → p ∣ 15 + k → p % 3 ≠ 1) ∧ ¬ 9 ∣ 15 + k)) →
      Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k

theorem main : H1 → H2 → OMA.R_oeis_a066426_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 301
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066426_R1_H2_R1
