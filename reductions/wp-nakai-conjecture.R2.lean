import OMAStatements.S_wp_nakai_conjecture

-- Reduction wp-nakai-conjecture.R2 of Nakai conjecture
-- Credit: @adavidzh

namespace OMA.R_wp_nakai_conjecture_R2
open OMA.S_wp_nakai_conjecture

/-- First half. -/
def H1 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A], Nonempty A → (∀ (n : ℕ) (D : Module.End ℂ A),
        HasOrderAtMost n D → D ∈ generatedByDerivations A) →
      Algebra.Smooth ℂ A

/-- Second half. -/
def H2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [IsReduced A] [Algebra.FiniteType ℂ A], ¬ Nonempty A → (∀ (n : ℕ) (D : Module.End ℂ A),
        HasOrderAtMost n D → D ∈ generatedByDerivations A) →
      Algebra.Smooth ℂ A

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_nakai_conjecture.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro A _inst1 _inst2 _inst3 _inst4
  by_cases hc : Nonempty A
  · exact @h1 A _inst1 _inst2 _inst3 _inst4 hc
  · exact @h2 A _inst1 _inst2 _inst3 _inst4 hc

end OMA.R_wp_nakai_conjecture_R2
