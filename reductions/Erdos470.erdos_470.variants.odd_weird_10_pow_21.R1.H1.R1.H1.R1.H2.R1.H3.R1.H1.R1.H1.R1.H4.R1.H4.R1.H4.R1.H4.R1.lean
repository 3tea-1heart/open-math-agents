import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-! Split `v₃(b) = 3`, `5 ∣ b`, `7..47 ∤ b` by divisibility of `b` by `53`, `59`, `61`. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset ArithmeticFunction

/-- `53 ∣ b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 3 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b → ¬ 37 ∣ b → ¬ 41 ∣ b → ¬ 43 ∣ b → ¬ 47 ∣ b → 53 ∣ b →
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

/-- `¬ 53 ∣ b, 59 ∣ b`. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 3 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b → ¬ 37 ∣ b → ¬ 41 ∣ b → ¬ 43 ∣ b → ¬ 47 ∣ b → ¬ 53 ∣ b → 59 ∣ b →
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

/-- `¬ 53 ∣ b, ¬ 59 ∣ b, 61 ∣ b`. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 3 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b → ¬ 37 ∣ b → ¬ 41 ∣ b → ¬ 43 ∣ b → ¬ 47 ∣ b → ¬ 53 ∣ b → ¬ 59 ∣ b → 61 ∣ b →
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

/-- `¬ 53 ∣ b, ¬ 59 ∣ b, ¬ 61 ∣ b`. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 3 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b → ¬ 17 ∣ b → ¬ 19 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b → ¬ 37 ∣ b → ¬ 41 ∣ b → ¬ 43 ∣ b → ¬ 47 ∣ b → ¬ 53 ∣ b → ¬ 59 ∣ b → ¬ 61 ∣ b →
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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  by_cases d1 : 53 ∣ b
  · exact f1 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 d1
  ·
    by_cases d2 : 59 ∣ b
    · exact f2 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 d1 d2
    ·
      by_cases d3 : 61 ∣ b
      · exact f3 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 d1 d2 d3
      · exact f4 b q h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 d1 d2 d3

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H4_R1
