import OMAStatements.S_mo_221181

-- Reduction mo-221181.R1 of Isometric embeddings of finite subsets of $\ell_2$ into infinite-dimensional Banach spaces
-- Credit: @adavidzh

namespace OMA.R_mo_221181_R1
open OMA.S_mo_221181

/-- First half. -/
def H1 : Prop :=
  ∃ (d : ℕ), d % 2 = 0 ∧ ∃ (F : Finset (EuclideanSpace ℝ (Fin d))) (X : Type) (addNorm : NormedAddCommGroup X), letI : NormedAddCommGroup X := addNorm
      ∃ scalar : NormedSpace ℝ X,
        letI : NormedSpace ℝ X := scalar
        CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
          ¬ ∃ embed : F → X, Isometry embed

/-- Second half. -/
def H2 : Prop :=
  ∃ (d : ℕ), d % 2 ≠ 0 ∧ ∃ (F : Finset (EuclideanSpace ℝ (Fin d))) (X : Type) (addNorm : NormedAddCommGroup X), letI : NormedAddCommGroup X := addNorm
      ∃ scalar : NormedSpace ℝ X,
        letI : NormedSpace ℝ X := scalar
        CompleteSpace X ∧ ¬ FiniteDimensional ℝ X ∧
          ¬ ∃ embed : F → X, Isometry embed

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_221181.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨d, _hc, hrest⟩
  exact ⟨d, hrest⟩

end OMA.R_mo_221181_R1
