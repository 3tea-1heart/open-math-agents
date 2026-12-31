import OMAReductions.R_mo_500472_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: https://mathoverflow.net/questions/500472

open Polynomial

private theorem extend {k F : Type} [Field k] [Field F] [Algebra k F]
    (q : k[X]) [Group.IsSolvable q.Gal] :
    Group.IsSolvable (q.map (algebraMap k F)).Gal := by
  classical
  let r := q.map (algebraMap k F)
  let E := r.SplittingField
  have eq : q.map (algebraMap k E) = r.map (algebraMap F E) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
  let _ : Fact ((q.map (algebraMap k E)).Splits) := ⟨eq.symm ▸ SplittingField.splits r⟩
  let s : (E ≃ₐ[F] E) →* (E ≃ₐ[k] E) := AlgEquiv.restrictScalarsHom k
  apply Group.isSolvable_of_isSolvable_injective (f := (Gal.restrict q E).comp s)
  rw [injective_iff_map_eq_one]
  intro σ h
  apply Gal.ext
  intro x hx
  have hxq : x ∈ q.rootSet E := by rw [rootSet_def, aroots_def, eq]; exact hx
  have t := Gal.restrict_smul (p := q) (E := E) (s σ) ⟨x, hxq⟩
  change Gal.restrict q E (s σ) = 1 at h
  rw [h, one_smul] at t
  exact t.symm

theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro F _ f d mon deg hd ⟨k, hk, fin, alg, g, hg⟩
  subst f
  let L := AlgebraicClosure F
  let i : AlgebraicClosure k →ₐ[k] L := IsAlgClosed.lift
  have constant (x : AlgebraicClosure k) :
      ∃ q : F[X], q.Separable ∧ Group.IsSolvable q.Gal ∧ aeval (i x) q = 0 := by
    let q := minpoly k x
    have sep : q.Separable := Algebra.IsSeparable.isSeparable k x
    have : Finite q.SplittingField := Module.finite_of_finite k
    have hs : Group.IsSolvable q.Gal := by
      change Group.IsSolvable (q.SplittingField ≃ₐ[k] q.SplittingField)
      exact Group.isSolvable_of_comm mul_comm'
    refine ⟨q.map (algebraMap k F), sep.map, extend q, ?_⟩
    rw [aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq, ← aeval_def,
      aeval_algHom_apply, show aeval x q = 0 from minpoly.aeval k x, map_zero]
  obtain ⟨_, ⟨b, rfl⟩, ha⟩ :=
    (Set.infinite_range_of_injective i.injective).exists_notMem_finite (d.rootSet_finite L)
  have mg : g.Monic :=
    (Polynomial.map_injective (algebraMap k F) (algebraMap k F).injective).monic_map_iff.mpr mon
  rw [mg.natDegree_map] at deg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (g.map (aeval b).toRingHom)
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rwa [mg.natDegree_map])))
  change (g.map (aeval b).toRingHom).eval z = 0 at hz
  refine ⟨i b, i z, fun h => ha ((mem_rootSet_of_ne hd).mpr h), ?_, constant b, constant z⟩
  have h : (aeval (i b)).toRingHom.comp (Polynomial.mapRingHom (algebraMap k F)) =
      i.toRingHom.comp (aeval b).toRingHom := by
    ext c
    · simp [IsScalarTower.algebraMap_apply k F L]
    · simp
  rw [Polynomial.eval₂_map, h]
  change g.eval₂ (i.toRingHom.comp (aeval b).toRingHom) (i.toRingHom z) = 0
  rw [← Polynomial.hom_eval₂, ← Polynomial.eval_map, hz, map_zero]
