import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-! Split `v₃(b) = 4`, `5 ∣ b`, `7, 11 ∤ b`, `13 ∣ b` by `25 ∣ b` and smallest prime factor above `13` (`<510`, `[510,660)`, `≥660`). -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

open Finset ArithmeticFunction

/-- `¬ 25 ∣ b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 4 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b → ¬ 25 ∣ b →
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

/-- `25 ∣ b` and `b` has a prime factor `r` with `13 < r < 510`. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 4 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b → 25 ∣ b → (∃ r ∈ b.primeFactors, 13 < r ∧ r < 510) →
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

/-- `25 ∣ b`, all prime factors `> 13` of `b` are `≥ 510`, and one is `< 660`. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 4 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b → 25 ∣ b → (∀ r ∈ b.primeFactors, 13 < r → 510 ≤ r) → (∃ r ∈ b.primeFactors, 13 < r ∧ r < 660) →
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

/-- `25 ∣ b` and every prime factor `r` of `b` above `13` satisfies `660 ≤ r`. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 4 → 5 ∣ b → ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b → 25 ∣ b → (∀ r ∈ b.primeFactors, 13 < r → 660 ≤ r) →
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
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4 h5
  by_cases d25 : 25 ∣ b
  · by_cases d1 : ∃ r ∈ b.primeFactors, 13 < r ∧ r < 510
    · exact f2 b q h1 h2 h3 h4 h5 d25 d1
    · push_neg at d1
      by_cases d2 : ∃ r ∈ b.primeFactors, 13 < r ∧ r < 660
      · exact f3 b q h1 h2 h3 h4 h5 d25 d1 d2
      · push_neg at d2
        exact f4 b q h1 h2 h3 h4 h5 d25 d2
  · exact f1 b q h1 h2 h3 h4 h5 d25

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
