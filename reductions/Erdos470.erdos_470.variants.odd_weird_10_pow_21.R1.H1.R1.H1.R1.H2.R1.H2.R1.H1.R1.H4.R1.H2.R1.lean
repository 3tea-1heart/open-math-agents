import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-! Split `v₃(b) = 2`, `5 ∣ b`, `7 ∤ b`, `11 ∣ b` by `(v₅(b), v₁₁(b))` parity and `E = 2`. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1

open Finset ArithmeticFunction

/-- `v₅(b) = 1` and `v₁₁(b) = 1`. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → 11 ∣ b →
    b.factorization 5 = 1 → b.factorization 11 = 1 →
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

/-- `¬ (v₅(b) = 1 ∧ v₁₁(b) = 1)` and (`Odd (v₅(b)) ∨ Odd (v₁₁(b))`). -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → 11 ∣ b →
    ¬ (b.factorization 5 = 1 ∧ b.factorization 11 = 1) →
    (Odd (b.factorization 5) ∨ Odd (b.factorization 11)) →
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

/-- `Even (v₅(b))`, `Even (v₁₁(b))`, and `E = 2`. -/
def H3 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → 11 ∣ b →
    Even (b.factorization 5) → Even (b.factorization 11) →
    (sigma 1 (b*q) : ℤ) - 2*(b*q : ℤ) = 2 →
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

/-- `Even (v₅(b))`, `Even (v₁₁(b))`, and `E ≠ 2`. -/
def H4 : Prop :=
  ∀ b q : ℕ, b.factorization 3 = 2 → 5 ∣ b → (b*q).primeFactors.card ≠ 5 → ((b*q).primeFactors.card = 6 → 11 ∣ b*q ∨ 17 ∣ b*q) →
    ¬ 7 ∣ b → 11 ∣ b →
    Even (b.factorization 5) → Even (b.factorization 11) →
    (sigma 1 (b*q) : ℤ) - 2*(b*q : ℤ) ≠ 2 →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4 b q hv3 h5b hne5 h6 hn7b h11b
  by_cases h11 : b.factorization 5 = 1 ∧ b.factorization 11 = 1
  · exact h1 b q hv3 h5b hne5 h6 hn7b h11b h11.1 h11.2
  · rcases Nat.even_or_odd (b.factorization 5) with he5 | ho5
    · rcases Nat.even_or_odd (b.factorization 11) with he11 | ho11
      · by_cases hE2 : (sigma 1 (b*q) : ℤ) - 2*(b*q : ℤ) = 2
        · exact h3 b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hE2
        · exact h4 b q hv3 h5b hne5 h6 hn7b h11b he5 he11 hE2
      · exact h2 b q hv3 h5b hne5 h6 hn7b h11b h11 (Or.inr ho11)
    · exact h2 b q hv3 h5b hne5 h6 hn7b h11b h11 (Or.inl ho5)

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
