import OMAStatements.S_arxiv_1908_03801

-- Reduction arxiv-1908.03801.R2 of Some Orbits of Free Words that are Determined by Measures on Finite Groups
-- Credit: @adavidzh

namespace OMA.R_arxiv_1908_03801_R2
open OMA.S_arxiv_1908_03801

/-- Even residues. -/
def H1 : Prop :=
  ∀ (r : ℕ), r % 2 = 0 → 1 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
      (∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
          Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
      ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (r : ℕ), r % 2 ≠ 0 → 1 ≤ r → ∀ w₁ w₂ : FreeGroup (Fin r),
      (∀ (G : Type) [Group G] [Finite G] (g : G),
        Nat.card {x : Fin r → G // FreeGroup.lift x w₁ = g} =
          Nat.card {x : Fin r → G // FreeGroup.lift x w₂ = g}) →
      ∃ φ : FreeGroup (Fin r) ≃* FreeGroup (Fin r), φ w₁ = w₂

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_1908_03801.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro r
  by_cases hc : r % 2 = 0
  · exact @h1 r hc
  · exact @h2 r hc

end OMA.R_arxiv_1908_03801_R2
