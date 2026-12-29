import OMAReductions.R_mo_486488_R1

/-!
Split H1 by Γ = ⊤ vs Γ ≠ ⊤.
-/

namespace OMA.R_mo_486488_R1_H1_R1

open UpperHalfPlane Real MeasureTheory Matrix Filter Asymptotics
open scoped MatrixGroups UpperHalfPlane BigOperators Interval Asymptotics
open OMA.S_mo_486488 (fourierCoeffAtInfty)

def H1 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex], Γ = ⊤ → ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
    ∀ k : ℤ, Submodule.span ℂ ({g : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k |
      ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
        ∀ n : ℕ, fourierCoeffAtInfty Γ k g n ∈ K}) = ⊤

def H2 : Prop :=
  ∀ (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex], Γ ≠ ⊤ → ¬ CongruenceSubgroup.IsCongruenceSubgroup Γ →
    ∀ k : ℤ, Submodule.span ℂ ({g : CuspForm (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)) k |
      ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
        ∀ n : ℕ, fourierCoeffAtInfty Γ k g n ∈ K}) = ⊤

theorem main : H1 → H2 → OMA.R_mo_486488_R1.H1 := by
  intro h1 h2 Γ _
  by_cases h : Γ = ⊤
  · exact h1 Γ h
  · exact h2 Γ (h)

end OMA.R_mo_486488_R1_H1_R1
