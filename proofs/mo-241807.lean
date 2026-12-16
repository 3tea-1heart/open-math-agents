import OMAStatements.S_mo_241807
import Mathlib.LinearAlgebra.Determinant

-- Problem: Is the determinant of cohomology a TQFT?
-- Upstream: formal-conjectures statements/mo-241807.lean:0 (declaration OMA.S_mo_241807.main)

open OMA.S_mo_241807
open scoped TensorProduct

abbrev OMA.PairIndex := Fin 2 × Fin 1

theorem OMA.swap_invol (a : OMA.PairIndex) : swapComponents 1 (swapComponents 1 a) = a := by
  fin_cases a <;> rfl

theorem OMA.swap_basis (a : OMA.PairIndex) :
    (LinearMap.funLeft ℂ ℂ (swapComponents 1)) (Pi.basisFun ℂ OMA.PairIndex a) =
      Pi.basisFun ℂ OMA.PairIndex (swapComponents 1 a) := by
  classical
  ext i
  have hh : swapComponents 1 i = a ↔ i = swapComponents 1 a := by
    constructor <;> intro h <;> simpa only [OMA.swap_invol] using congrArg (swapComponents 1) h
  simp [Pi.basisFun_apply, LinearMap.funLeft_apply, Pi.single_apply, hh]

theorem OMA.swap_other (a b : OMA.PairIndex) (h : a ≠ b) : swapComponents 1 a = b := by
  fin_cases a <;> fin_cases b <;> first | contradiction | rfl

theorem OMA.aux_swap (z : DetLine OMA.PairIndex) : detSwap 1 z = -z := by
  classical
  have eq : detSwap 1 = -(LinearMap.id : DetLine OMA.PairIndex →ₗ[ℂ] DetLine OMA.PairIndex) := by
    unfold detSwap
    apply exteriorPower.linearMap_ext
    apply (Pi.basisFun ℂ OMA.PairIndex).ext_alternating
    intro v hv
    change (exteriorPower.map 2 (LinearMap.funLeft ℂ ℂ (swapComponents 1)))
        (exteriorPower.ιMulti ℂ 2 (fun i => Pi.basisFun ℂ OMA.PairIndex (v i))) =
      -(exteriorPower.ιMulti ℂ 2 (fun i => Pi.basisFun ℂ OMA.PairIndex (v i)))
    rw [exteriorPower.map_apply_ιMulti]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have ht : (LinearMap.funLeft ℂ ℂ (swapComponents 1)) ∘ (fun i : Fin 2 => Pi.basisFun ℂ OMA.PairIndex (v i)) =
        (fun i : Fin 2 => Pi.basisFun ℂ OMA.PairIndex (v i)) ∘ Equiv.swap 0 1 := by
      funext i
      simp only [Function.comp_apply, OMA.swap_basis]
      apply congrArg (Pi.basisFun ℂ OMA.PairIndex)
      have hne : v 0 ≠ v 1 := fun h => h01 (hv h)
      fin_cases i
      · change swapComponents 1 (v 0) = v (Equiv.swap (0 : Fin 2) 1 0)
        rw [Equiv.swap_apply_left, OMA.swap_other _ _ hne] <;> rfl
      · change swapComponents 1 (v 1) = v (Equiv.swap (0 : Fin 2) 1 1)
        rw [Equiv.swap_apply_right, OMA.swap_other _ _ (Ne.symm hne)] <;> rfl
    rw [ht]
    exact (exteriorPower.ιMulti ℂ 2).map_swap _ h01
  rw [eq]
  rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241807.main) := by
  intro h
  obtain ⟨μ, hμ⟩ := h 1
  let b := Pi.basisFun ℂ (Fin 1)
  let x : DetLine (Fin 1) := exteriorPower.ιMulti ℂ 1 b
  let f : DetLine (Fin 1) →ₗ[ℂ] ℂ := exteriorPower.alternatingMapLinearEquiv b.det
  have hx : f x = 1 := by
    exact (exteriorPower.alternatingMapLinearEquiv_apply_ιMulti b.det b).trans b.det_self
  have hne : x ⊗ₜ[ℂ] x ≠ 0 := by
    intro hz
    have he := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map f f)) hz
    simp [hx] at he
  have he := hμ x x
  rw [OMA.aux_swap] at he
  have hs : (2 : ℂ) • μ (x ⊗ₜ[ℂ] x) = 0 := by
    rw [two_smul]
    nth_rw 1 [← he]
    exact neg_add_cancel _
  have hz : μ (x ⊗ₜ[ℂ] x) = 0 := (smul_eq_zero.mp hs).resolve_left (by norm_num)
  exact hne (μ.map_eq_zero_iff.mp hz)