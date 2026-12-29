import OMAStatements.S_mo_313049

-- Reduction mo-313049.R1 of To what extent can we characterise the image of the topological Chern character?
-- Credit: @adavidzh

namespace OMA.R_mo_313049_R1
open OMA.S_mo_313049

/-- First half. -/
def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (H K : Submodule ℤ V), Nonempty V → FullLattice H → FullLattice K →
      (Realizable H K ↔ Subsingleton V ∨ CommonSummand H K)

/-- Second half. -/
def H2 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (H K : Submodule ℤ V), ¬ Nonempty V → FullLattice H → FullLattice K →
      (Realizable H K ↔ Subsingleton V ∨ CommonSummand H K)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_313049.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro V _inst1 _inst2 _inst3 H K
  by_cases hc : Nonempty V
  · exact @h1 V _inst1 _inst2 _inst3 H K hc
  · exact @h2 V _inst1 _inst2 _inst3 H K hc

end OMA.R_mo_313049_R1
