import OMAStatements.S_mo_278287

-- Reduction mo-278287.R1 of Is there a version of Robertson-Seymour's graph minor theorem for odd minors?
-- Credit: @adavidzh

namespace OMA.R_mo_278287_R1
open OMA.S_mo_278287

/-- First half. -/
def H1 : Prop :=
  ∀ (ℱ : Set ((n : ℕ) × SimpleGraph (Fin n))), ℱ.Nonempty → ∃ ℱ₀ : Finset ((n : ℕ) × SimpleGraph (Fin n)),
        (↑ℱ₀ : Set ((n : ℕ) × SimpleGraph (Fin n))) ⊆ ℱ ∧
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
          (∀ F ∈ ℱ, ¬ IsOddMinor F.2 G) ↔ (∀ F ∈ ℱ₀, ¬ IsOddMinor F.2 G)

/-- Second half. -/
def H2 : Prop :=
  ∀ (ℱ : Set ((n : ℕ) × SimpleGraph (Fin n))), ¬ ℱ.Nonempty → ∃ ℱ₀ : Finset ((n : ℕ) × SimpleGraph (Fin n)),
        (↑ℱ₀ : Set ((n : ℕ) × SimpleGraph (Fin n))) ⊆ ℱ ∧
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
          (∀ F ∈ ℱ, ¬ IsOddMinor F.2 G) ↔ (∀ F ∈ ℱ₀, ¬ IsOddMinor F.2 G)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_278287.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ℱ
  by_cases hc : ℱ.Nonempty
  · exact @h1 ℱ hc
  · exact @h2 ℱ hc

end OMA.R_mo_278287_R1
