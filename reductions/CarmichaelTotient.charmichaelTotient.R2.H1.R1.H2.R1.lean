import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1

/-!
Split H2 by 5 ∈ S vs 5 ∉ S.
-/

namespace OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1_H2_R1

open Nat

def H1 : Prop :=
  ¬ ∃ S : Finset ℕ, 5 ∈ S ∧ ((∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (∀ T : Finset ℕ, T ⊆ S \ {7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1).Prime →
      7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S \ {3, 7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1).Prime →
      6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1 ∈ S))

def H2 : Prop :=
  ¬ ∃ S : Finset ℕ, 5 ∉ S ∧ ((∀ p ∈ S, p.Prime) ∧ 2 ∈ S ∧ 3 ∈ S ∧ 7 ∈ S ∧ 13 ∈ S ∧ 43 ∈ S ∧
    (∀ T : Finset ℕ, T ⊆ S \ {7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1).Prime →
      7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r + 1 ∈ S) ∧
    (∀ T : Finset ℕ, T ⊆ S \ {3, 7, 13, 43} → ∀ a7 a13 a43 : ℕ, a7 ≤ 2 → a13 ≤ 2 → a43 ≤ 2 →
      (6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1).Prime →
      6 * (7 ^ a7 * 13 ^ a13 * 43 ^ a43 * ∏ r ∈ T, r) + 1 ∈ S))

theorem main : H1 → H2 → OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1.H2 := by
  intro h1 h2 ⟨S, hS⟩
  by_cases hp : 5 ∈ S
  · exact h1 ⟨S, hp, hS⟩
  · exact h2 ⟨S, hp, hS⟩

end OMA.R_CarmichaelTotient_charmichaelTotient_R2_H1_R1_H2_R1
