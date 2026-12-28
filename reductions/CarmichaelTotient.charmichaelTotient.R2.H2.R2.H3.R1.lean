import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2

/-!
Split H3 by 5 ∈ S vs 5 ∉ S.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H3_R1

open Nat

def H1 : Prop :=
  ¬ ∃ (S : Finset ℕ) (v : ℕ → ℕ), 5 ∈ S ∧ ((∀ p ∈ S, p.Prime ∧ 2 ≤ v p) ∧ 2 ∈ S ∧ v 2 = 2 ∧ 3 ∈ S ∧ 3 ≤ v 3 ∧
    7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧ (∃ p ∈ S, 5 ≤ v p) ∧
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S \ U, (P - 1).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ∧
    (∀ (k : ℕ) (U F : Finset ℕ), 2 ≤ k → U ⊆ S → 2 ∉ U →
      (∀ p ∈ U, v p = k) →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ S \ U, r ≠ 2 → (P - 1).factorization r ≤ 1 ∧ (r ∣ P - 1 → k ≤ v r)) ∧
        (k - 1) * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ k - 2))

def H2 : Prop :=
  ¬ ∃ (S : Finset ℕ) (v : ℕ → ℕ), 5 ∉ S ∧ ((∀ p ∈ S, p.Prime ∧ 2 ≤ v p) ∧ 2 ∈ S ∧ v 2 = 2 ∧ 3 ∈ S ∧ 3 ≤ v 3 ∧
    7 ∈ S ∧ 19 ∈ S ∧ 43 ∈ S ∧ 127 ∈ S ∧ (∃ p ∈ S, 5 ≤ v p) ∧
    (∀ (U : Finset ℕ) (P : ℕ), U ⊆ S → P.Prime →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) →
      (∀ r ∈ U, (P - 1).factorization r = (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      (∀ r ∈ S \ U, (P - 1).factorization r ≤ (v r - 1) + ∑ p ∈ U, (p - 1).factorization r) →
      P ∈ S) ∧
    (∀ (k : ℕ) (U F : Finset ℕ), 2 ≤ k → U ⊆ S → 2 ∉ U →
      (∀ p ∈ U, v p = k) →
      (∀ p ∈ U, ∀ r : ℕ, r.Prime → r ∣ p - 1 → r ∈ S) →
      (∀ p ∈ U, ∀ r ∈ U, ¬ r ∣ p - 1) →
      (∀ P ∈ F, P.Prime ∧ (∀ r : ℕ, r.Prime → r ∣ P - 1 → r ∈ S) ∧
        (∀ r ∈ U, (P - 1).factorization r = 1) ∧
        (∀ r ∈ S \ U, r ≠ 2 → (P - 1).factorization r ≤ 1 ∧ (r ∣ P - 1 → k ≤ v r)) ∧
        (k - 1) * (P - 1).factorization 2 ≤ 1 + ∑ p ∈ U, (p - 1).factorization 2) →
      (F \ S).card ≤ k - 2))

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2.H3 := by
  intro h1 h2 ⟨S, v, hS⟩
  by_cases hp : 5 ∈ S
  · exact h1 ⟨S, v, hp, hS⟩
  · exact h2 ⟨S, v, hp, hS⟩

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H2_R2_H3_R1
