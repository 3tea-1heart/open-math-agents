import OMAReductions.R_oeis_a252865_R1

/-!
Split H1 by n ≤ 10000 vs 10000 < n.
-/

namespace OMA.R_oeis_a252865_R1_H1_R1

open OMA.S_oeis_a252865

def H1 : Prop :=
  ¬ ∃ n j p u : ℕ, n ≤ 10000 ∧ (60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    62 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    Odd u ∧ Squarefree u ∧ 1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a252865.a j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a252865.a (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a252865.a (j - 1)) ∧
    (∀ q : ℕ, q.Prime → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a252865.a i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a252865.a i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a252865.a (k - 2) →
      2 * u < OMA.S_oeis_a252865.a k → 1 < Nat.gcd u (OMA.S_oeis_a252865.a (k - 1))))

def H2 : Prop :=
  ¬ ∃ n j p u : ℕ, 10000 < n ∧ (60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    62 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a (j - 2) = 2 * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j - 2 → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    Odd u ∧ Squarefree u ∧ 1 < u ∧ ¬ u.Prime ∧ 2 * u < p ∧
    OMA.S_oeis_a252865.a j = 2 * u ∧
    1 < Nat.gcd u (OMA.S_oeis_a252865.a (j - 3)) ∧
    Nat.Coprime u (OMA.S_oeis_a252865.a (j - 1)) ∧
    (∀ q : ℕ, q.Prime → q ∣ u →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 3 ∧ OMA.S_oeis_a252865.a i = 2 * q) ∧
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ j - 1 ∧ OMA.S_oeis_a252865.a i = q)) ∧
    (∀ k : ℕ, 4 ≤ k → k < j → 2 ∣ OMA.S_oeis_a252865.a (k - 2) →
      2 * u < OMA.S_oeis_a252865.a k → 1 < Nat.gcd u (OMA.S_oeis_a252865.a (k - 1))))

theorem main : H1 → H2 → OMA.R_oeis_a252865_R1.H1 := by
  intro h1 h2 ⟨n, j, p, u, hS⟩
  by_cases hd : n ≤ 10000
  · exact h1 ⟨n, j, p, u, hd, hS⟩
  · exact h2 ⟨n, j, p, u, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_oeis_a252865_R1_H1_R1
