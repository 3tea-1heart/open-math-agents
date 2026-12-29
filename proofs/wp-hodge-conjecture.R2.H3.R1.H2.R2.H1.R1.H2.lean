import OMAReductions.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! If projected evaluation has no kernel, the sample count forces it
to be onto. Interpolate a diagonal matrix with the column scale factors
removed, then pull the polynomials back to the original coordinates. -/

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R2 (normSum_ne_zero')
open OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2 (pull column eval_smul)
open MvPolynomial Module

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R1_H2_R2_H1_R1.H2 := by
  classical
  intro n j e K N noId L A samples bound
  let V := homogeneousSubmodule (Fin (j+2)) ℂ e
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  let point (z : Fin (n+1) → ℂ) := fun i => ∑ r, L i r * z r
  let F : V →ₗ[ℂ] (A → ℂ) := LinearMap.pi fun z =>
    (aeval (R := ℂ) (point z.val)).toLinearMap.comp V.subtype
  have evalF (p : V) (z : A) : F p z = eval (point z.val) p.val := rfl
  by_contra none
  have inj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro p hp
    by_contra ne
    refine none ⟨p.val,fun h => ne (Subtype.ext h),p.property,?_⟩
    intro z hz
    exact (evalF p ⟨z,hz⟩).symm.trans (congrFun hp ⟨z,hz⟩)
  have dim : N = A.card := by
    refine le_antisymm ?_ bound
    simpa only [N,V,finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective inj
  have onto : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simpa only [finrank_pi,Fintype.card_coe] using dim)).mp inj
  let index : A ≃ Fin N := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,dim])
  let z : Fin N → (Fin (n+1) → ℂ) := fun i => (index.symm i).val
  have hz (i : Fin N) : z i ≠ 0 ∧ projPt (z i) ∈ K :=
    samples _ (index.symm i).property
  have coord (i : Fin N) : ∃ b, z i b ≠ 0 := by
    by_contra! h
    exact (hz i).1 (funext h)
  choose b hb using coord
  let c := fun i => star (z i (b i)) / ∑ a, z i a * star (z i a)
  have nz (i) : c i ≠ 0 := div_ne_zero (star_ne_zero.mpr (hb i)) (normSum_ne_zero' (hz i).1)
  -- Correct each diagonal value before passing to a projective column.
  have interp (l : Fin N) : ∃ q : MvPolynomial (Fin (n+1)) ℂ, q.IsHomogeneous e ∧
      ∀ i : Fin N, eval (fun r => projPt (z i) (r,b i)) q = if i = l then (1:ℂ) else 0 := by
    obtain ⟨p,hp⟩ := onto (fun x => if index x = l then (c l ^ e)⁻¹ else 0)
    obtain ⟨q,hq,eq⟩ := pull L (p := p.val) (d := e) p.property
    refine ⟨q,hq,?_⟩
    intro i
    rw [column, eval_smul hq, eq]
    change c i ^ e * eval (point (index.symm i).val) p.val = _
    rw [← evalF, hp]
    simp only [index.apply_symm_apply]
    split
    · subst i
      exact mul_inv_cancel₀ (pow_ne_zero _ (nz l))
    · exact mul_zero _
  choose q hq mat using interp
  obtain ⟨i,l,ne⟩ := noId (fun i => projPt (z i)) (fun i => (hz i).2) b q hq
  exact ne (mat l i)
