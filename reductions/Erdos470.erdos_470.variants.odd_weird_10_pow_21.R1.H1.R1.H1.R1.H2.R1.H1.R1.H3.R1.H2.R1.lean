import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
import Mathlib

/-! Split `v₃(b) ≤ 1`, `3 ≤ v₅(b) < 16` (no good prefix) by divisibility of `b` by `7`, `11`, `13`. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1

open Finset ArithmeticFunction

/-- `7 ∣ b`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 → 7 ∣ b →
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
    G ∣ E → 0 < E → E % 4 = 2 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- `¬ 7 ∣ b`, `11 ∣ b`. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 → ¬ 7 ∣ b → 11 ∣ b →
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
    G ∣ E → 0 < E → E % 4 = 2 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- `¬ 7 ∣ b`, `¬ 11 ∣ b`, `13 ∣ b`. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 → ¬ 7 ∣ b → ¬ 11 ∣ b → 13 ∣ b →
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
    G ∣ E → 0 < E → E % 4 = 2 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- `¬ 7 ∣ b`, `¬ 11 ∣ b`, `¬ 13 ∣ b`. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → 3 ≤ b.factorization 5 → b.factorization 5 < 16 → ¬ 7 ∣ b → ¬ 11 ∣ b → ¬ 13 ∣ b →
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
    G ∣ E → 0 < E → E % 4 = 2 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro f1 f2 f3 f4 b q h1 h2 h3 h4
  by_cases d7 : 7 ∣ b
  · exact f1 b q h1 h2 h3 h4 d7
  · by_cases d11 : 11 ∣ b
    · exact f2 b q h1 h2 h3 h4 d7 d11
    · by_cases d13 : 13 ∣ b
      · exact f3 b q h1 h2 h3 h4 d7 d11 d13
      · exact f4 b q h1 h2 h3 h4 d7 d11 d13

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
