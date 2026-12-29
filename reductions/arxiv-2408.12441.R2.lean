import OMAStatements.S_arxiv_2408_12441

-- Reduction arxiv-2408.12441.R2 of Automorphism Groups of Finite Extensions of Fields and the Minimal Ramification Problem
-- Credit: @adavidzh

namespace OMA.R_arxiv_2408_12441_R2
open OMA.S_arxiv_2408_12441

/-- First half. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : Type) [Group G] [Finite G], Nonempty F → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
        FiniteDimensional F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
          (ramifiedPlaces F K).Subsingleton

/-- Second half. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : Type) [Group G] [Finite G], ¬ Nonempty F → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K),
        FiniteDimensional F K ∧ Nonempty ((K ≃ₐ[F] K) ≃* G) ∧
          (ramifiedPlaces F K).Subsingleton

theorem main : H1 → H2 →
    type_of% @OMA.S_arxiv_2408_12441.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro F _inst1 _inst2 G _inst4 _inst5
  by_cases hc : Nonempty F
  · exact @h1 F _inst1 _inst2 G _inst4 _inst5 hc
  · exact @h2 F _inst1 _inst2 G _inst4 _inst5 hc

end OMA.R_arxiv_2408_12441_R2
