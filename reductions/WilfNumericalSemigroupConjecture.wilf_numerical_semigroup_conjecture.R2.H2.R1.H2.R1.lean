import OMAReductions.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1

/-!
Split H2 at A.card = 10.
-/

namespace OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1_H2_R1

open AddSubmonoid WilfNumericalSemigroupConjecture Finset
open scoped Classical

def H1 : Prop :=
  ∀ (A : Finset ℕ), A.card ≤ 10 → ∀ (c : ℕ), 0 < c →
    (∀ g ∈ A, A.card < g ∧ g < 2*c) →
    (¬ ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c-1) →
    (∀ r < 2*c, ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c+r) →
    ∀ b : ℕ → ℕ → ℕ,
    (∀ g ∈ A, ∀ r < g, ∀ x : ℕ → ℕ,
       ∑ a ∈ A, x a * a = c+r → x g ≤ b g r) →
    c ≤ ∑ g ∈ A, ∑ r ∈ range g, b g r

def H2 : Prop :=
  ∀ (A : Finset ℕ), 10 < A.card → ∀ (c : ℕ), 0 < c →
    (∀ g ∈ A, A.card < g ∧ g < 2*c) →
    (¬ ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c-1) →
    (∀ r < 2*c, ∃ x : ℕ → ℕ, ∑ g ∈ A, x g * g = c+r) →
    ∀ b : ℕ → ℕ → ℕ,
    (∀ g ∈ A, ∀ r < g, ∀ x : ℕ → ℕ,
       ∑ a ∈ A, x a * a = c+r → x g ≤ b g r) →
    c ≤ ∑ g ∈ A, ∑ r ∈ range g, b g r

theorem main : H1 → H2 → OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 A
  by_cases h : A.card ≤ 10
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_WilfNumericalSemigroupConjecture_wilf_numerical_semigroup_conjecture_R2_H2_R1_H2_R1
