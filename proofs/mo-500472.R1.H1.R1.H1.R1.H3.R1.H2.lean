import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @benfavre
-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/500472

open Polynomial

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro F _ a z q r hq sq ha hr sr hz
  let E := IntermediateField.adjoin F ((q * r).rootSet (AlgebraicClosure F))
  have h : (q * r).IsSplittingField F E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let e := IsSplittingField.algEquiv E (q * r)
  have s : Group.IsSolvable ((q * r).SplittingField ≃ₐ[F] (q * r).SplittingField) :=
    gal_mul_isSolvable sq sr
  have mem (x : AlgebraicClosure F) (hx : aeval x (q*r) = 0) : x ∈ E :=
    IntermediateField.subset_adjoin F _
      ((mem_rootSet_of_ne (mul_ne_zero hq.ne_zero hr.ne_zero)).mpr hx)
  refine ⟨E, IsSplittingField.finiteDimensional E (q*r),
    isGalois_iff.mpr ⟨?_, Normal.of_isSplittingField (q*r)⟩,
    Group.isSolvable_of_isSolvable_injective (f := e.autCongr.toMonoidHom) e.autCongr.injective,
    mem a (by simp [ha]), mem z (by simp [hz])⟩
  apply (IntermediateField.isSeparable_adjoin_iff_isSeparable F (AlgebraicClosure F)).mpr
  intro x hx
  have t := aeval_eq_zero_of_mem_rootSet hx
  rw [map_mul, mul_eq_zero] at t
  exact t.elim (fun h => hq.of_dvd (minpoly.dvd F x h)) (fun h => hr.of_dvd (minpoly.dvd F x h))
