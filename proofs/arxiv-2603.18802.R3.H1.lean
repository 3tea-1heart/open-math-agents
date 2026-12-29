import OMAReductions.R_arxiv_2603_18802_R3
import Mathlib

-- Credit: @jmillertasirio
/-!
# The negative parameter of the Shanks family

The only possible parameter is minus one. Reduction modulo two gives an
irreducible cubic. Its conjugates are polynomials in one root, and the
power discriminant is 49. Minkowski's inequality then suffices.
-/

open Polynomial NumberField NumberField.InfinitePlace Module
open OMA.S_arxiv_2603_18802

private noncomputable def cubic (R : Type) [CommRing R] : R[X] := X ^ 3 + X ^ 2 - 2 * X - 1

private theorem cubic_monic (R : Type) [CommRing R] [Nontrivial R] :
    (cubic R).Monic := by
  unfold cubic
  monicity!

private theorem cubic_deg (R : Type) [CommRing R] [Nontrivial R] :
    (cubic R).natDegree = 3 := by
  unfold cubic
  compute_degree!

private theorem cubic_irr : Irreducible (cubic ℚ) := by
  have hz : Irreducible (cubic ℤ) := by
    apply Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ (cubic_monic ℤ)
    have hm : (cubic ℤ).map (Int.castRingHom (ZMod 2)) = cubic (ZMod 2) := by
      simp [cubic]
    rw [hm]
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [cubic_deg]
      decide
    · intro x
      simp [IsRoot, cubic]
      revert x
      decide
  simpa [cubic] using
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast
      (cubic_monic ℤ).isPrimitive).mp hz

private theorem generator {K : Type} [Field K] [NumberField K]
    [IsSplittingField ℚ K (cubic ℚ)] {x : K} (hx : x^3+x^2-2*x-1 = 0) :
    Algebra.adjoin ℚ ({x} : Set K) = ⊤ := by
  apply top_unique
  rw [← IsSplittingField.adjoin_rootSet K (cubic ℚ)]
  apply Algebra.adjoin_le
  intro y hy
  have hy' : y^3+y^2-2*y-1 = 0 := by
    simpa [cubic, map_ofNat] using (mem_rootSet.mp hy).2
  have h : (y-x) * (y-(x^2-2)) * (y-(1-x-x^2)) = 0 := by
    linear_combination hy' - (1+x*(y-x)) * hx
  have ax : x ∈ Algebra.adjoin ℚ ({x} : Set K) := Algebra.subset_adjoin (by simp)
  have b : (2 : K) ∈ Algebra.adjoin ℚ ({x} : Set K) := by
    simp
  simp only [mul_eq_zero, sub_eq_zero] at h
  rcases h with (rfl | rfl) | rfl
  · exact ax
  · exact sub_mem (pow_mem ax _) b
  · exact sub_mem (sub_mem (one_mem _) ax) (pow_mem ax _)

private theorem bound_discriminant {K : Type} [Field K] [NumberField K]
    (deg : finrank ℚ K = 3) (v : Fin 3 → K)
    (integers : ∀ i, IsIntegral ℤ (v i)) (hd : Algebra.discr ℚ v = 49) :
    |NumberField.discr K| ≤ 49 := by
  classical
  let e : Free.ChooseBasisIndex ℤ (𝓞 K) ≃ Fin 3 :=
    Fintype.equivOfCardEq (by rw [← finrank_eq_card_basis (integralBasis K), deg, Fintype.card_fin])
  let b := (integralBasis K).reindex e
  have hb : Algebra.discr ℚ b = (NumberField.discr K : ℚ) := by
    rw [coe_discr]
    unfold b
    rw [Basis.coe_reindex, Algebra.discr_reindex]
  have hmat : IsIntegral ℤ (b.toMatrix v).det := by
    apply IsIntegral.det
    intro i j
    rw [Basis.toMatrix_apply, Basis.repr_reindex_apply]
    let w : 𝓞 K := ⟨v j, integers j⟩
    change IsIntegral ℤ ((integralBasis K).repr (algebraMap (𝓞 K) K w) _)
    rw [integralBasis_repr_apply]
    exact isIntegral_algebraMap
  obtain ⟨d, hd'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hmat
  have h := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [Basis.toMatrix_map_vecMul, hd, hb, ← hd'] at h
  change (49 : ℚ) = (d : ℚ)^2 * (NumberField.discr K : ℚ) at h
  have hi : (49 : ℤ) = d ^ 2 * NumberField.discr K := by exact_mod_cast h
  have dvd : NumberField.discr K ∣ 49 := ⟨d^2, by rw [hi, mul_comm]⟩
  exact Int.le_of_dvd (by decide) ((abs_dvd _ _).mpr dvd)

private theorem vandermonde (u v w : ℂ) (hu : u^3+u^2-2*u-1 = 0)
    (hv : v^3+v^2-2*v-1 = 0) (hw : w^3+w^2-2*w-1 = 0)
    (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    (v*w^2-w*v^2-u*w^2+w*u^2+u*v^2-v*u^2)^2 = 49 := by
  have a : u^2+u*v+v^2+u+v-2 = 0 := by
    apply (mul_eq_zero.mp (show (u-v)*(u^2+u*v+v^2+u+v-2)=0 by
      linear_combination hu - hv)).resolve_left (sub_ne_zero.mpr uv)
  have b : u^2+u*w+w^2+u+w-2 = 0 := by
    apply (mul_eq_zero.mp (show (u-w)*(u^2+u*w+w^2+u+w-2)=0 by
      linear_combination hu - hw)).resolve_left (sub_ne_zero.mpr uw)
  have s : u+v+w = -1 := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (v-w)*(u+v+w- -1)=0 by
      linear_combination a - b)).resolve_left (sub_ne_zero.mpr vw)
  have t : u*v+u*w+v*w = -2 := by linear_combination (u+v)*s - a
  have r : u*v*w = 1 := by linear_combination hu - u^2*s + u*t
  calc
    _ = (u+v+w)^2*(u*v+u*w+v*w)^2 - 4*(u*v+u*w+v*w)^3 -
        4*(u+v+w)^3*(u*v*w) - 27*(u*v*w)^2 +
        18*(u+v+w)*(u*v+u*w+v*w)*(u*v*w) := by ring
    _ = 49 := by rw [s,t,r]; norm_num

private theorem small_field {K : Type} [Field K] [NumberField K]
    [IsSplittingField ℚ K (cubic ℚ)] : classNumber K = 1 := by
  classical
  obtain ⟨x, hx⟩ := (IsSplittingField.splits K (cubic ℚ)).exists_eval_eq_zero (by
    rw [degree_map, degree_eq_natDegree (cubic_monic ℚ).ne_zero, cubic_deg]
    decide)
  rw [eval_map_algebraMap] at hx
  have hx' : x^3+x^2-2*x-1 = 0 := by simpa [cubic, map_ofNat] using hx
  have hint : IsIntegral ℤ x := by
    refine ⟨cubic ℤ, cubic_monic ℤ, ?_⟩
    simpa [cubic, map_ofNat] using hx'
  have ha := generator hx'
  have deg : finrank ℚ K = 3 := by
    let h : IsIntegral ℚ x := ⟨cubic ℚ, cubic_monic ℚ, hx⟩
    rw [(PowerBasis.ofAdjoinEqTop h ha).finrank, PowerBasis.ofAdjoinEqTop_dim,
      ← minpoly.eq_of_irreducible_of_monic cubic_irr hx (cubic_monic ℚ), cubic_deg]
  let e : Fin 3 ≃ (K →ₐ[ℚ] ℂ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, AlgHom.card, deg])
  let c (i : Fin 3) := e i x
  have hc (i : Fin 3) : (c i)^3+(c i)^2-2*c i-1 = 0 := by
    simpa [c, map_ofNat] using congrArg (e i) hx'
  have distinct : Function.Injective c := by
    intro i j hij
    apply e.injective
    apply AlgHom.ext_of_adjoin_eq_top ha
    rintro _ (rfl : _ = x)
    exact hij
  let v : Fin 3 → K := fun i => x ^ i.val
  have hv : Algebra.discr ℚ v = 49 := by
    apply (algebraMap ℚ ℂ).injective
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ v e, Matrix.det_fin_three]
    have V := vandermonde (c 0) (c 1) (c 2) (hc _) (hc _) (hc _)
      (distinct.ne (by decide)) (distinct.ne (by decide)) (distinct.ne (by decide))
    simpa [Algebra.embeddingsMatrixReindex, Matrix.reindex_apply, Algebra.embeddingsMatrix_apply,
      v, c, map_ofNat] using V
  have hd := bound_discriminant deg v (fun i => hint.pow _) hv
  rw [classNumber_eq_one_iff]
  apply RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt
  have size : (↑|NumberField.discr K| : ℝ) ≤ 49 := by exact_mod_cast hd
  rw [Int.cast_abs] at size
  have place := card_add_two_mul_card_eq_rank K
  have h : nrComplexPlaces K ≤ 1 := by omega
  rw [deg]
  interval_cases nrComplexPlaces K <;> norm_num [Nat.factorial] <;>
    nlinarith only [size, Real.pi_gt_d2, sq_nonneg (Real.pi - 3.14)]

theorem OMA.solution : OMA.R_arxiv_2603_18802_R3.H1 := by
  intro m neg lo
  have : m = -1 := by omega
  subst m
  have he : shanksPoly (-1) = cubic ℚ := by
    unfold shanksPoly cubic
    norm_num [map_ofNat]
  let : IsSplittingField ℚ (L (-1)) (cubic ℚ) := by
    rw [← he]
    convert! IsSplittingField.splittingField (shanksPoly (-1)) using 1 <;>
      exact Subsingleton.elim _ _
  have h := small_field (K := L (-1))
  simp [h]
