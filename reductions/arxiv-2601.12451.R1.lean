import OMAStatements.S_arxiv_2601_12451

-- Reduction arxiv-2601.12451.R1 of Even Sets and Dual Projective Geometric Codes: A Tale of Cylinders
-- Credit: @adavidzh

namespace OMA.R_arxiv_2601_12451_R1
open OMA.S_arxiv_2601_12451

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
      ∀ n : ℕ, 2 < n →
        let V := Fin (n + 1) → K
        let W : Submodule K V := ⊤
        ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
          ∃ R plane : Submodule K V,
            Module.finrank K R = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R plane ∧
            ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
              ∀ P : PointIn W,
                (P.val ≤ R → f P = 0) ∧
                (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q)

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → ∀ (K : Type) [Field K] [Fintype K] [CharP K p],
      ∀ n : ℕ, 2 < n →
        let V := Fin (n + 1) → K
        let W : Submodule K V := ⊤
        ∀ f : PointIn W → ZMod p, IsMinimumWord W f →
          ∃ R plane : Submodule K V,
            Module.finrank K R = n - 2 ∧ Module.finrank K plane = 3 ∧ IsCompl R plane ∧
            ∃ g : PointIn plane → ZMod p, IsMinimumWord plane g ∧
              ∀ P : PointIn W,
                (P.val ≤ R → f P = 0) ∧
                (¬ P.val ≤ R → ∃ Q : PointIn plane, Q.val = (R ⊔ P.val) ⊓ plane ∧ f P = g Q)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2601_12451.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_arxiv_2601_12451_R1
