import OMAStatements.S_mo_346293

-- Reduction mo-346293.R2 of Does the sheaf $\mathcal{O}^*$ on a complex manifold have an acyclic cover?
-- Credit: @adavidzh

namespace OMA.R_mo_346293_R2
open OMA.S_mo_346293
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X], d % 2 = 0 → ∃ C : Set (Opens X), sSup C = ⊤ ∧
        ∀ S : Finset (Opens X), (S.Nonempty →
          (((↑S : Set (Opens X)) ⊆ C) →
            ∀ k : ℕ, Subsingleton ((holomorphicUnits d X).H' (k + 1) (S.inf id))))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X], d % 2 ≠ 0 → ∃ C : Set (Opens X), sSup C = ⊤ ∧
        ∀ S : Finset (Opens X), (S.Nonempty →
          (((↑S : Set (Opens X)) ⊆ C) →
            ∀ k : ℕ, Subsingleton ((holomorphicUnits d X).H' (k + 1) (S.inf id))))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_346293.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d X _inst2 _inst3 _inst4 _inst5 _inst6
  by_cases hc : d % 2 = 0
  · exact @h1 d X _inst2 _inst3 _inst4 _inst5 _inst6 hc
  · exact @h2 d X _inst2 _inst3 _inst4 _inst5 _inst6 hc

end OMA.R_mo_346293_R2
