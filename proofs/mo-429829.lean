import OMAStatements.S_mo_429829
import Mathlib

open OMA.S_mo_429829

theorem OMA.solution : type_of% @OMA.S_mo_429829.main := by
  refine ⟨DensityFn.mono, ?_, ?_, ?_⟩
  · intro D r₁ r₂ h
    unfold densityGap
    have hle := D.mono r₁ r₂ h
    omega
  · intro D r₁ r₂ r h₁ h₂ heq
    have hl := D.mono r₁ r h₁
    have hu := D.mono r r₂ h₂
    omega
  · intro D r₁ r₂ r₃ h₁ h₂
    unfold densityGap
    have hl := D.mono r₁ r₂ h₁
    have hu := D.mono r₂ r₃ h₂
    omega
