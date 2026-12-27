import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2

/-!
Split H2 by Finite K vs ¬ Finite K.
-/

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (n l : ℕ) (S : Finset ℕ) (c : ℕ → K), Finite K → l + 1 < n → 2 ≤ S.card → (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) →
    (∑ j ∈ S, c j) = (n.choose l : K) - 1 →
    (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
      1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
      (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
        (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) → False

variable {K : Type} [Field K]

def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (n l : ℕ) (S : Finset ℕ) (c : ℕ → K), ¬ Finite K → l + 1 < n → 2 ≤ S.card → (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) →
    (∑ j ∈ S, c j) = (n.choose l : K) - 1 →
    (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
      1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
      (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
        (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) → False

variable {K : Type} [Field K]

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2.H2 := by
  intro h1 h2 K _ _ n l S c
  by_cases h : Finite K
  · exact h1 n l S c h
  · exact h2 n l S c (h)

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R2_H2_R1
