import OMAStatements.S_wpc_morton_silverman

-- Reduction wpc-morton-silverman.R2 of Morton–Silverman uniform boundedness conjecture
-- Credit: @adavidzh

namespace OMA.R_wpc_morton_silverman_R2
open OMA.S_wpc_morton_silverman
open Polynomial
open Classical in

/-- Even residues. -/
def H1 : Prop :=
  ∀ (d D : ℕ), d % 2 = 0 → 2 ≤ d → 1 ≤ D → ∃ C : ℕ,
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
        ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
          {P : Option K | IsPreperiodic (act p q) P}.ncard ≤ C ∧
            {P : Option K | IsPreperiodic (act p q) P}.Finite

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (d D : ℕ), d % 2 ≠ 0 → 2 ≤ d → 1 ≤ D → ∃ C : ℕ,
      ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = D →
        ∀ p q : K[X], IsCoprime p q → max p.natDegree q.natDegree = d →
          {P : Option K | IsPreperiodic (act p q) P}.ncard ≤ C ∧
            {P : Option K | IsPreperiodic (act p q) P}.Finite

theorem main : H1 → H2 →
    type_of% @OMA.S_wpc_morton_silverman.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro d D
  by_cases hc : d % 2 = 0
  · exact @h1 d D hc
  · exact @h2 d D hc

end OMA.R_wpc_morton_silverman_R2
