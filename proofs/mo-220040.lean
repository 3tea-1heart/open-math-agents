import OMAStatements.S_mo_220040
import Mathlib.LinearAlgebra.Dimension.Constructions

-- Problem: Singularities of the Quantum propagator (baby version)
-- Upstream: formal-conjectures statements/mo-220040.lean:0 (declaration OMA.S_mo_220040.main)
-- Credit: @bufoproover (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_220040.main := by
  intro f hf
  have h := Submodule.finrank_map_le f (⊤ : Submodule ℝ (Fin 2 → ℝ))
  rw [Submodule.map_top, LinearMap.range_eq_top.mpr hf, finrank_top,
    finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  exact (by decide : ¬ (15 ≤ 2)) h
