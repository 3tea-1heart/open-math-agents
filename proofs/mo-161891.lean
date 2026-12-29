import OMAStatements.S_mo_161891
import Mathlib.Init

-- Problem: mo-161891 (Borel-Remmert decomposition properties)
-- Credit: @dr-jun

open OMA.S_mo_161891

theorem OMA.solution : type_of% @OMA.S_mo_161891.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [totalDim, prodDecomp]
    omega
  · intro x y hx hy
    simp only [isFlagManifold, prodDecomp] at *
    omega
  · intro x y hx hy
    simp only [isComplexTorus, prodDecomp] at *
    omega
  · intro x
    cases x
    simp [prodDecomp]
