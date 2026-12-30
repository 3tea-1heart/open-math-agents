import OMAReductions.R_arxiv_2609_16392_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_arxiv_2609_16392_R1_H1_R1

open OMA.S_arxiv_2609_16392 IsDedekindDomain
open scoped NumberField

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K), Module.finrank ℚ K ≤ 2 → (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (coeff : Fin 2 → R) (base : Fin 2 → Rˣ),
      (∀ i, coeff i ≠ 0) → Function.Injective base →
      HasZeroAtEveryPrime (recurrence coeff base) →
      ∃ n : ℤ, recurrence coeff base n = 0

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : Subring K), 2 < Module.finrank ℚ K → (∀ x : K, IsIntegral ℤ x → x ∈ R) →
    (∃ N : ℕ, N ≠ 0 ∧ ∀ x ∈ R, ∃ k : ℕ, IsIntegral ℤ ((N : K) ^ k * x)) →
    ∀ (coeff : Fin 2 → R) (base : Fin 2 → Rˣ),
      (∀ i, coeff i ≠ 0) → Function.Injective base →
      HasZeroAtEveryPrime (recurrence coeff base) →
      ∃ n : ℤ, recurrence coeff base n = 0

theorem main : H1 → H2 → OMA.R_arxiv_2609_16392_R1.H1 := by
  intro h1 h2 K _ _ R
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K R h
  · exact h2 K R (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2609_16392_R1_H1_R1
