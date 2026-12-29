import OMAReductions.R_oeis_a086469_R1_H2_R1_H2_R1

/-!
Split H2 at R = 300.
-/

namespace OMA.R_oeis_a086469_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a086469 Finset

def H1 : Prop :=
  ∀ (R t P : ℕ), R ≤ 300 → Squarefree R → t.primeFactors ⊆ R.primeFactors →
    3 ≤ t.primeFactors.card → R.minFac ∈ t.primeFactors →
    (∃ q ∈ t.primeFactors, t.factorization R.minFac < t.factorization q) →
    P.Prime → (∀ r ∈ R.primeFactors, r < P) →
    psigma t < 2*t → R ∣ psigma (R*t) →
    (∀ q ∈ R.primeFactors, R.minFac < q →
      (∀ r ∈ R.primeFactors, r = R.minFac ∨ q ≤ r) →
      (∀ r ∈ R.primeFactors, q < r → t.factorization r ≤ t.factorization q) →
      q ∣ ∑ i ∈ range (t.factorization R.minFac + 2), R.minFac^i) →
    (∀ M q a b : ℕ, M ≠ 0 → q.Prime → ¬ q ∣ M → q^b*M = P*(R*t) →
      (∀ r : ℕ, M.factorization r ≤ a) → a < b →
      q^b ≤ q^(a+1)*psigma M ∧ q^(a+1) ∣ psigma (q^a*M)) →
    psigma (R*t) ≠ P*R*(2*t - psigma t)

def H2 : Prop :=
  ∀ (R t P : ℕ), 300 < R → Squarefree R → t.primeFactors ⊆ R.primeFactors →
    3 ≤ t.primeFactors.card → R.minFac ∈ t.primeFactors →
    (∃ q ∈ t.primeFactors, t.factorization R.minFac < t.factorization q) →
    P.Prime → (∀ r ∈ R.primeFactors, r < P) →
    psigma t < 2*t → R ∣ psigma (R*t) →
    (∀ q ∈ R.primeFactors, R.minFac < q →
      (∀ r ∈ R.primeFactors, r = R.minFac ∨ q ≤ r) →
      (∀ r ∈ R.primeFactors, q < r → t.factorization r ≤ t.factorization q) →
      q ∣ ∑ i ∈ range (t.factorization R.minFac + 2), R.minFac^i) →
    (∀ M q a b : ℕ, M ≠ 0 → q.Prime → ¬ q ∣ M → q^b*M = P*(R*t) →
      (∀ r : ℕ, M.factorization r ≤ a) → a < b →
      q^b ≤ q^(a+1)*psigma M ∧ q^(a+1) ∣ psigma (q^a*M)) →
    psigma (R*t) ≠ P*R*(2*t - psigma t)

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 R t P
  by_cases h : R ≤ 300
  · exact h1 R t P h
  · exact h2 R t P (Nat.lt_of_not_ge h)

end OMA.R_oeis_a086469_R1_H2_R1_H2_R1_H2_R1
