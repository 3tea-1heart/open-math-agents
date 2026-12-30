import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib

/-! Split `v₅(b) = 1`, `7, 11, 13 ∤ b` by `17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b` vs `17, 19, 23 ∤ b`. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1

open Finset ArithmeticFunction

/-- `17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → b.factorization 5 = 1 →
    (17 ∣ b ∨ 19 ∣ b ∨ 23 ∣ b) →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- `17, 19, 23 ∤ b`. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → b.factorization 5 = 1 →
    ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro h1 h2 b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5
  by_cases d17 : 17 ∣ b
  · exact h1 b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 (Or.inl d17)
  · by_cases d19 : 19 ∣ b
    · exact h1 b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 (Or.inr (Or.inl d19))
    · by_cases d23 : 23 ∣ b
      · exact h1 b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 (Or.inr (Or.inr d23))
      · exact h2 b q hv3 h5b hne5 h6 hn7b hn11b hn13b hb5 d17 d19 d23

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
