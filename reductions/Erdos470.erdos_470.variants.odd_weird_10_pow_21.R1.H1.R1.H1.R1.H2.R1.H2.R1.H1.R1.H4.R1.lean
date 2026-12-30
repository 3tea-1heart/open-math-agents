import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Split `v₃(b) = 2`, `5 ∣ b`, `ω(b*q) ≠ 5`, `(ω = 6 → 11 ∣ b*q ∨ 17 ∣ b*q)` by divisibility of `b` by `7`, `11`, `13`. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1

open Finset ArithmeticFunction

/-- `7 ∣ b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    7 ∣ b →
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

/-- `7 ∤ b` and `11 ∣ b`. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → 11 ∣ b →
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

/-- `7 ∤ b`, `11 ∤ b`, and `13 ∣ b`. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b →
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

/-- `7 ∤ b`, `11 ∤ b`, and `13 ∤ b`. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 b q hv h5 hne5 h6
  by_cases d7 : 7 ∣ b
  · exact h1 b q hv h5 hne5 h6 d7
  · by_cases d11 : 11 ∣ b
    · exact h2 b q hv h5 hne5 h6 d7 d11
    · by_cases d13 : 13 ∣ b
      · exact h3 b q hv h5 hne5 h6 d7 d11 d13
      · exact h4 b q hv h5 hne5 h6 d7 d11 d13

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
