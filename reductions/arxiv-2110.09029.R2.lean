import OMAStatements.S_arxiv_2110_09029

-- Reduction arxiv-2110.09029.R2 of The Fitting height of finite groups with a fixed-point-free automorphism satisfying an identity
-- Credit: @adavidzh

namespace OMA.R_arxiv_2110_09029_R2
open OMA.S_arxiv_2110_09029

/-- First half. -/
def H1 : Prop :=
  ∀ (f : Polynomial ℤ), Nonempty (Polynomial ℤ) → f ≠ 0 → ∃ k : ℕ, 0 < k ∧
    ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
      (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
      IsOrderedIdentity α f → FittingHeightLE G (irr f)

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : Polynomial ℤ), ¬ Nonempty (Polynomial ℤ) → f ≠ 0 → ∃ k : ℕ, 0 < k ∧
    ∀ (G : Type) [Group G] [Finite G] (α : MulAut G),
      (∀ g : G, α g = g → g = 1) → Nat.Coprime (Nat.card G) k →
      IsOrderedIdentity α f → FittingHeightLE G (irr f)

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2110_09029.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Nonempty (Polynomial ℤ)
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_arxiv_2110_09029_R2
