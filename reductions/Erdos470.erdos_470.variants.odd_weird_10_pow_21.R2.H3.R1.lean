import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2

/-!
Split H3 at n = 10300.
-/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n ≤ 10300 → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    ((3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
     (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
     (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) →
    n.Pseudoperfect

def H2 : Prop :=
  ∀ n : ℕ, 10300 < n → n < 10 ^ 21 → Odd n → n.Abundant →
    (∀ d ∈ n.properDivisors, d.Deficient) →
    ((3 ∣ n ∧ 5 ∣ n ∧ 3 ≤ n.primeFactors.card) ∨
     (3 ∣ n ∧ ¬ 5 ∣ n ∧ 4 ≤ n.primeFactors.card) ∨
     (¬ 3 ∣ n ∧ 5 ∣ n ∧ 7 ≤ n.primeFactors.card)) →
    n.Pseudoperfect

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2.H3 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 10300
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R2_H3_R1
