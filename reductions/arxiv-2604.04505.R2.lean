import OMAStatements.S_arxiv_2604_04505

-- Reduction arxiv-2604.04505.R2 of Bicompact torsion classes and conjectures on brick infinite algebras
-- Credit: @adavidzh

namespace OMA.R_arxiv_2604_04505_R2
open OMA.S_arxiv_2604_04505

/-- First half. -/
def H1 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A], Nonempty K → (∃ M : ℕ → RightModule K A, (∀ i, IsBrick (M i)) ∧
        ∀ i j, i ≠ j → ¬ Isomorphic (M i) (M j)) →
      ∃ N : ℕ → RightModule K A, (∀ i, IsBrick (N i)) ∧
        ∀ i j, i ≠ j →
          ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
            Intertwines (N i) (N j) f → f = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A], ¬ Nonempty K → (∃ M : ℕ → RightModule K A, (∀ i, IsBrick (M i)) ∧
        ∀ i j, i ≠ j → ¬ Isomorphic (M i) (M j)) →
      ∃ N : ℕ → RightModule K A, (∀ i, IsBrick (N i)) ∧
        ∀ i j, i ≠ j →
          ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
            Intertwines (N i) (N j) f → f = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2604_04505.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K A _inst1 _inst2 _inst3 _inst4
  by_cases hc : Nonempty K
  · exact @h1 K A _inst1 _inst2 _inst3 _inst4 hc
  · exact @h2 K A _inst1 _inst2 _inst3 _inst4 hc

end OMA.R_arxiv_2604_04505_R2
