import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1

/-!
Split H1 by 5 ∈ S vs 5 ∉ S.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1_H1_R1

open Nat

def H1 : Prop :=
  ¬ ∃ S : Finset ℕ, 5 ∈ S ∧ ((∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (29 ∈ S ∨ 53 ∈ S ∨ 173 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → 3 ∉ T → (6 * ∏ r ∈ T, r + 1).Prime → 6 * ∏ r ∈ T, r + 1 ∈ S))

def H2 : Prop :=
  ¬ ∃ S : Finset ℕ, 5 ∉ S ∧ ((∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (29 ∈ S ∨ 53 ∈ S ∨ 173 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → (∏ r ∈ T, r + 1).Prime → ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S → 3 ∉ T → (6 * ∏ r ∈ T, r + 1).Prime → 6 * ∏ r ∈ T, r + 1 ∈ S))

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1.H1 := by
  intro h1 h2 ⟨S, hS⟩
  by_cases hp : 5 ∈ S
  · exact h1 ⟨S, hp, hS⟩
  · exact h2 ⟨S, hp, hS⟩

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1_H1_R1
