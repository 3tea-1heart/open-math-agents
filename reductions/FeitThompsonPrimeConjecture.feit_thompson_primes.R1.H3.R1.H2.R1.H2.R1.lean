import OMAReductions.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (p q : ℕ), p ≤ 300 → 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)

def H2 : Prop :=
  ∀ (p q : ℕ), 300 < p → 3 ≤ p → p.Prime → q.Prime → p < q → q % p ≠ 1 →
    ¬ (p % 4 = 3 ∧ q % 4 = 1) →
    (∀ r : ℕ, r.Prime → r ∣ ∑ i ∈ Finset.range p, q ^ i → q ∣ r - 1) →
    ¬ (∑ i ∈ Finset.range p, q ^ i) ∣ (∑ j ∈ Finset.range q, p ^ j)

theorem main : H1 → H2 → OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p q
  by_cases h : p ≤ 300
  · exact h1 p q h
  · exact h2 p q (Nat.lt_of_not_ge h)

end OMA.R_FeitThompsonPrimeConjecture_feit_thompson_primes_R1_H3_R1_H2_R1_H2_R1
