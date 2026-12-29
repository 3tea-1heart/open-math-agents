import OMAReductions.R_oeis_a252865_R1

/-!
Split H2 by n ≤ 10000 vs 10000 < n.
-/

namespace OMA.R_oeis_a252865_R1_H2_R1

open OMA.S_oeis_a252865

def H1 : Prop :=
  ¬ ∃ n j p r : ℕ, n ≤ 10000 ∧ (60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    60 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a j = r * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ q : ℕ, q.Prime → q < p → ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ q ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 1 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i → q < p) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    r = (OMA.S_oeis_a252865.a (j - 2)).minFac ∧
    r.Prime ∧ Odd r ∧ 3 ≤ r ∧
    Odd (OMA.S_oeis_a252865.a (j - 2)) ∧ ¬ (OMA.S_oeis_a252865.a (j - 2)).Prime ∧
    OMA.S_oeis_a252865.a (j - 1) < p ^ 2 ∧
    (∀ u : ℕ, 0 < u → u < p → Squarefree u →
      Nat.Coprime u (r * OMA.S_oeis_a252865.a (j - 1)) →
      ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ OMA.S_oeis_a252865.a i = r * u))

def H2 : Prop :=
  ¬ ∃ n j p r : ℕ, 10000 < n ∧ (60 ≤ n ∧ (OMA.S_oeis_a252865.a n).Prime ∧ (OMA.S_oeis_a252865.a (n + 1)).Prime ∧
    60 ≤ j ∧ j ≤ n - 1 ∧
    p.Prime ∧ 59 ≤ p ∧
    OMA.S_oeis_a252865.a j = r * p ∧
    (∀ i : ℕ, 1 ≤ i → i < j → ¬ p ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ q : ℕ, q.Prime → q < p → ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ q ∣ OMA.S_oeis_a252865.a i) ∧
    (∀ i q : ℕ, 1 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i → q < p) ∧
    (∀ i q : ℕ, 60 ≤ i → i < j → q.Prime → q ∣ OMA.S_oeis_a252865.a i →
      (∀ t : ℕ, 1 ≤ t → t < i → ¬ q ∣ OMA.S_oeis_a252865.a t) →
      OMA.S_oeis_a252865.a i = 2 * q ∧ (i + 2 < j → OMA.S_oeis_a252865.a (i + 2) = q)) ∧
    r = (OMA.S_oeis_a252865.a (j - 2)).minFac ∧
    r.Prime ∧ Odd r ∧ 3 ≤ r ∧
    Odd (OMA.S_oeis_a252865.a (j - 2)) ∧ ¬ (OMA.S_oeis_a252865.a (j - 2)).Prime ∧
    OMA.S_oeis_a252865.a (j - 1) < p ^ 2 ∧
    (∀ u : ℕ, 0 < u → u < p → Squarefree u →
      Nat.Coprime u (r * OMA.S_oeis_a252865.a (j - 1)) →
      ∃ i : ℕ, 1 ≤ i ∧ i < j ∧ OMA.S_oeis_a252865.a i = r * u))

theorem main : H1 → H2 → OMA.R_oeis_a252865_R1.H2 := by
  intro h1 h2 ⟨n, j, p, r, hS⟩
  by_cases hd : n ≤ 10000
  · exact h1 ⟨n, j, p, r, hd, hS⟩
  · exact h2 ⟨n, j, p, r, Nat.lt_of_not_ge hd, hS⟩

end OMA.R_oeis_a252865_R1_H2_R1
