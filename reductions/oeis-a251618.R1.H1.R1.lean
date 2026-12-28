import OMAReductions.R_oeis_a251618_R1

/-!
Split H1 by n ≤ 10000 vs 10000 < n.
-/

namespace OMA.R_oeis_a251618_R1_H1_R1

open OMA.S_oeis_a251618

def H1 : Prop :=
  ¬ ∃ n j p u : ℕ, n ≤ 10000 ∧ (25 < n ∧ OMA.S_oeis_a251618.a n ≠ 2 * OMA.S_oeis_a251618.prime n ∧
    215 ≤ j ∧ j ≤ sInf {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a251618.prime n ∣ OMA.S_oeis_a251618.yellowstone k} ∧
    p.Prime ∧ 101 ≤ p ∧
    OMA.S_oeis_a251618.yellowstone (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a251618.yellowstone i) ∧
    (∀ i q : ℕ, 213 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a251618.yellowstone i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a251618.yellowstone t) →
      OMA.S_oeis_a251618.yellowstone i = 2 * q ∧
        (i + 2 < j → OMA.S_oeis_a251618.yellowstone (i + 2) = q)) ∧
    1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a251618.yellowstone j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a251618.yellowstone (j - 1)) ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a251618.yellowstone i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a251618.yellowstone i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a251618.yellowstone (k - 2) →
      2 * u < OMA.S_oeis_a251618.yellowstone k →
        1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (k - 1))))

def H2 : Prop :=
  ¬ ∃ n j p u : ℕ, 10000 < n ∧ (25 < n ∧ OMA.S_oeis_a251618.a n ≠ 2 * OMA.S_oeis_a251618.prime n ∧
    215 ≤ j ∧ j ≤ sInf {k : ℕ | 1 ≤ k ∧ OMA.S_oeis_a251618.prime n ∣ OMA.S_oeis_a251618.yellowstone k} ∧
    p.Prime ∧ 101 ≤ p ∧
    OMA.S_oeis_a251618.yellowstone (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a251618.yellowstone i) ∧
    (∀ i q : ℕ, 213 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a251618.yellowstone i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a251618.yellowstone t) →
      OMA.S_oeis_a251618.yellowstone i = 2 * q ∧
        (i + 2 < j → OMA.S_oeis_a251618.yellowstone (i + 2) = q)) ∧
    1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a251618.yellowstone j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a251618.yellowstone (j - 1)) ∧
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a251618.yellowstone i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a251618.yellowstone i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a251618.yellowstone (k - 2) →
      2 * u < OMA.S_oeis_a251618.yellowstone k →
        1 < Nat.gcd u (OMA.S_oeis_a251618.yellowstone (k - 1))))

theorem main : H1 → H2 → OMA.R_oeis_a251618_R1.H1 := by
  intro h1 h2 ⟨n, j, p, u, hS⟩
  by_cases hd : n ≤ 10000
  · exact h1 ⟨n, j, p, u, hd, hS⟩
  · exact h2 ⟨n, j, p, u, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_oeis_a251618_R1_H1_R1
