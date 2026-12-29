import OMAReductions.R_oeis_a086469_R1_H2_R1_H2_R1

-- Reduction oeis-a086469.R1.H2.R1.H2.R1.H2.R2 of step oeis-a086469.R1.H2.R1.H2.R1.H2
-- Credit: @hkhz-97

namespace OMA.R_oeis_a086469_R1_H2_R1_H2_R1_H2_R2

open OMA.S_oeis_a086469 Finset

-- The missing prime is determined by the two signature sums.
-- Treat even and odd radicals separately.
def H1 : Prop :=
  ∀ (R t : ℕ), 2 ∣ R →
    let P := psigma (R*t) / (R * (2*t - psigma t))
    Squarefree R → t.primeFactors ⊆ R.primeFactors →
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
    ¬ R * (2*t - psigma t) ∣ psigma (R*t)

def H2 : Prop :=
  ∀ (R t : ℕ), ¬ 2 ∣ R →
    let P := psigma (R*t) / (R * (2*t - psigma t))
    Squarefree R → t.primeFactors ⊆ R.primeFactors →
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
    ¬ R * (2*t - psigma t) ∣ psigma (R*t)

theorem main : H1 → H2 → OMA.R_oeis_a086469_R1_H2_R1_H2_R1.H2 := by
  intro he ho R t P hs ht hc hm hx hp hb hd hr hq hu eq
  have hR : 0 < R := Nat.pos_of_ne_zero hs.ne_zero
  have hD := Nat.mul_pos hR (Nat.sub_pos_of_lt hd)
  rw [Nat.mul_assoc] at eq
  have hP : psigma (R*t) / (R * (2*t - psigma t)) = P := by
    rw [eq, Nat.mul_div_cancel _ hD]
  have dvd : R * (2*t - psigma t) ∣ psigma (R*t) :=
    ⟨P, eq.trans (Nat.mul_comm _ _)⟩
  by_cases h : 2 ∣ R
  · have hh := he R t h
    dsimp only at hh
    rw [hP] at hh
    exact hh hs ht hc hm hx hp hb hd hr hq hu dvd
  · have hh := ho R t h
    dsimp only at hh
    rw [hP] at hh
    exact hh hs ht hc hm hx hp hb hd hr hq hu dvd

end OMA.R_oeis_a086469_R1_H2_R1_H2_R1_H2_R2
