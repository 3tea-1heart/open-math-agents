import OMAReductions.R_mo_11212_R2_H1_R1
/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Source: https://github.com/rwst/Subspace-Theorems (c98e05f).
Adapted for Lean 4.33.1. Unused declarations removed, module boundaries
flattened, and interfaces specialized for the reduction of mo-11212.
-/

-- ArithmeticHeights.FinitePlaceIdeal
section
open Ideal IsDedekindDomain
namespace NumberField.FinitePlace
variable {K : Type*} [Field K] [NumberField K] {σ : Type*} [Finite σ]
private theorem one_lt_absNorm_real (v : FinitePlace K) :
    (1 : ℝ) < (absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast HeightOneSpectrum.one_lt_absNorm v.maximalIdeal
private theorem apply_eq_inv_pow (v : FinitePlace K) {x : 𝓞 K} (hx : x ≠ 0) :
    v (x : K) = (((absNorm v.maximalIdeal.asIdeal : ℝ))
      ^ (multiplicity v.maximalIdeal.asIdeal (span {x})))⁻¹ :=
  eq_inv_of_mul_eq_one_left (FinitePlace.apply_mul_absNorm_pow_eq_one v hx)
theorem apply_le_one (v : FinitePlace K) (z : 𝓞 K) : v ((z : K)) ≤ 1 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · rw [apply_eq_inv_pow v h,
      inv_le_one₀ (pow_pos (lt_trans zero_lt_one (one_lt_absNorm_real v)) _)]
    exact one_le_pow₀ (one_lt_absNorm_real v).le
end NumberField.FinitePlace
end
-- ArithmeticHeights.Northcott
section
namespace Height
private lemma pair_eq_comp {α ι : Type*} (x : ι → α) (i j : ι) : ![x i, x j] = x ∘ ![i, j] := by
  funext k
  fin_cases k <;> rfl
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
lemma mulHeight₁_div_le_mulHeight (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  rw [mulHeight₁_div_eq_mulHeight, pair_eq_comp]
  exact mulHeight_comp_le _ x
end Height
namespace Projectivization
open Height
section Rep
variable {K : Type*} [Field K] {ι : Type*}
lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧ mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_nonzero,
    inv_mul_cancel₀ hi, fun j ↦ (div_eq_inv_mul _ _).symm, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_nonzero).mpr ⟨_, rfl⟩
lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧
      mk K v hv = x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp x.rep_nonzero
  let ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  ⟨v, hv, i, h1, hratio, hmk⟩
end Rep
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
variable [Northcott (mulHeight₁ (K := K))]
theorem finite_setOfPred_mulHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | mulHeight x ≤ B}.Finite := by
  have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
    (Set.Finite.pi fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B).subset
      fun v hv i _ ↦ hv i
  have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
      Set {w : ι → K // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (mk' K)).subset ?_
  rintro x hx
  obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
  refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
  have h := mulHeight₁_div_le_mulHeight v i i₀
  rw [hi₀, div_one] at h
  exact h.trans (by rwa [← mulHeight_mk hv])
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOfPred_mulHeight_le
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩
section Examples
end Examples
end Projectivization
end

-- ArithmeticHeights.Arakelov
section
namespace NumberField
open Finset Function Height Real
variable {K : Type*} [Field K] [NumberField K] {ι ι' : Type*} [Fintype ι] [Fintype ι']
noncomputable def arakelovMulHeight (x : ι → K) : ℝ :=
  have : Decidable (x = 0) := Classical.propDecidable _
  if x = 0 then 1 else
    (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)
lemma arakelovMulHeight_eq {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight x =
      (∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ)) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  simp [arakelovMulHeight, hx]
noncomputable def arakelovLogHeight (x : ι → K) : ℝ := log (arakelovMulHeight x)
lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : ι → K) :
    arakelovLogHeight x = log (arakelovMulHeight x) :=
  rfl
private lemma sq_rpow_div_two {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : (a ^ 2) ^ ((n : ℝ) / 2) = a ^ n := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_natCast a 2, ← Real.rpow_mul ha]
  congr 1
  push_cast
  ring
section Smul
variable {κ : Type*}
omit [NumberField K] in
private lemma iSup_smul_eq {F : Type*} [FunLike F K ℝ] [MonoidWithZeroHomClass F K ℝ]
    [NonnegHomClass F K ℝ] (v : F) (c : K) (x : κ → K) :
    ⨆ i, v ((c • x) i) = v c * ⨆ i, v (x i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Real.mul_iSup_of_nonneg (apply_nonneg v c)]
private lemma prod_infinitePlace_mul_finprod_iSup_smul [Finite κ] {x : κ → K} (hx : x ≠ 0)
    {c : K} (hc : c ≠ 0) :
    (∏ v : InfinitePlace K, v c ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v ((c • x) i) =
      ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have hA : (0 : ℝ) < ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
    exact prod_pos fun v _ ↦ pow_pos
      ((v.pos_iff.mpr hi).trans_le (Finite.le_ciSup_of_le i le_rfl)) _
  have h := Height.mulHeight_smul_eq_mulHeight x hc
  rw [NumberField.mulHeight_eq hcx, NumberField.mulHeight_eq hx] at h
  simp only [iSup_smul_eq, mul_pow, prod_mul_distrib] at h ⊢
  exact mul_left_cancel₀ hA.ne' (by linear_combination h)
lemma arakelovMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) :
    arakelovMulHeight (c • x) = arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [smul_zero]
  have hcx : c • x ≠ 0 := by simp [hc, hx]
  have harch (v : InfinitePlace K) :
      (∑ i, v ((c • x) i) ^ 2) ^ (v.mult / 2 : ℝ)
        = v c ^ v.mult * (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
    have hsum : ∑ i, v ((c • x) i) ^ 2 = v c ^ 2 * ∑ i, v (x i) ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by simp [mul_pow]
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      sq_rpow_div_two (apply_nonneg v c) v.mult]
  rw [arakelovMulHeight_eq hcx, arakelovMulHeight_eq hx]
  simp only [harch, prod_mul_distrib]
  rw [mul_right_comm, prod_infinitePlace_mul_finprod_iSup_smul hx hc, mul_comm]
end Smul
lemma one_le_arakelovMulHeight (x : ι → K) : 1 ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [arakelovMulHeight]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := ne_iff.mp hx
  have hx' : (x i)⁻¹ • x ≠ 0 := by simp [hi, hx]
  have hi' : ((x i)⁻¹ • x) i = 1 := by simp [hi]
  rw [← arakelovMulHeight_smul_eq x (inv_ne_zero hi), arakelovMulHeight_eq hx']
  refine one_le_mul_of_one_le_of_one_le (Finset.one_le_prod fun v _ ↦ ?_)
    (one_le_finprod fun v ↦ Finite.le_ciSup_of_le i (by simp [hi']))
  have h1 : (1 : ℝ) ≤ ∑ j, v (((x i)⁻¹ • x) j) ^ 2 :=
    le_trans (le_of_eq (by simp [hi']))
      (single_le_sum (f := fun j ↦ v (((x i)⁻¹ • x) j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i))
  exact Real.one_le_rpow h1 (by positivity)
lemma arakelovMulHeight_pos (x : ι → K) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x
section Comparison
omit [NumberField K] in
private lemma iSup_pow_two_le_sum_pow_two [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ 2 ≤ ∑ i, v (x i) ^ 2 := by
  obtain ⟨i, hi⟩ : ∃ i, v (x i) = ⨆ j, v (x j) := exists_eq_ciSup_of_finite
  rw [← hi]
  exact single_le_sum (f := fun j ↦ v (x j) ^ 2) (fun j _ ↦ by positivity) (mem_univ i)
omit [NumberField K] in
private lemma iSup_pow_mult_le_sum_rpow [Nonempty ι] (v : InfinitePlace K) (x : ι → K) :
    (⨆ i, v (x i)) ^ v.mult ≤ (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) := by
  have h0 : (0 : ℝ) ≤ ⨆ i, v (x i) := Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
  rw [← sq_rpow_div_two h0 v.mult]
  exact Real.rpow_le_rpow (by positivity) (iSup_pow_two_le_sum_pow_two v x) (by positivity)
private lemma prod_iSup_pow_mult_le [Nonempty ι] (x : ι → K) :
    ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult ≤
      ∏ v : InfinitePlace K, (∑ i, v (x i) ^ 2) ^ (v.mult / 2 : ℝ) :=
  Finset.prod_le_prod (fun v _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)) _)
    fun v _ ↦ iSup_pow_mult_le_sum_rpow v x
omit [Fintype ι] in
private lemma finprod_finitePlace_nonneg (x : ι → K) :
    (0 : ℝ) ≤ ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) :=
  finprod_nonneg fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg v (x i)
lemma mulHeight_le_arakelovMulHeight (x : ι → K) : Height.mulHeight x ≤ arakelovMulHeight x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [arakelovMulHeight]
  have : Nonempty ι := (ne_iff.mp hx).nonempty
  rw [NumberField.mulHeight_eq hx, arakelovMulHeight_eq hx]
  exact mul_le_mul_of_nonneg_right (prod_iSup_pow_mult_le x) (finprod_finitePlace_nonneg x)
end Comparison
end NumberField
namespace Projectivization
open NumberField Real
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
private lemma arakelovMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovMulHeight a.val = NumberField.arakelovMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ arakelovMulHeight_smul_eq _ ht
private lemma arakelovLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K)
    (h : a.val = t • b.val) :
    NumberField.arakelovLogHeight a.val = NumberField.arakelovLogHeight b.val := by
  simp only [arakelovLogHeight_eq_log_arakelovMulHeight, arakelovMulHeight_aux a b t h]
noncomputable def arakelovMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovMulHeight r.val) arakelovMulHeight_aux
noncomputable def arakelovLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.arakelovLogHeight r.val) arakelovLogHeight_aux
lemma arakelovMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovMulHeight (mk K x hx) = NumberField.arakelovMulHeight x := by
  rfl
lemma arakelovLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    arakelovLogHeight (mk K x hx) = NumberField.arakelovLogHeight x := by
  rfl
lemma arakelovLogHeight_eq_log_arakelovMulHeight (x : Projectivization K (ι → K)) :
    arakelovLogHeight x = log (arakelovMulHeight x) := by
  rw [← x.mk_rep, arakelovMulHeight_mk, arakelovLogHeight_mk,
    NumberField.arakelovLogHeight_eq_log_arakelovMulHeight]
lemma one_le_arakelovMulHeight (x : Projectivization K (ι → K)) : 1 ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, arakelovMulHeight_mk]
  exact NumberField.one_le_arakelovMulHeight _
lemma arakelovMulHeight_pos (x : Projectivization K (ι → K)) : 0 < arakelovMulHeight x :=
  zero_lt_one.trans_le <| one_le_arakelovMulHeight x
lemma mulHeight_le_arakelovMulHeight (x : Projectivization K (ι → K)) :
    mulHeight x ≤ arakelovMulHeight x := by
  rw [← x.mk_rep, mulHeight_mk, arakelovMulHeight_mk]
  exact NumberField.mulHeight_le_arakelovMulHeight _
end Projectivization
section Examples
open Height NumberField
end Examples
end

-- ArithmeticHeights.Extension
section
namespace NumberField
open Finset Function Height InfinitePlace Module
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
variable {ι : Type*} [Finite ι]
section Archimedean
private lemma prod_embeddings_eq {M : Type*} [CommMonoid M] (f : InfinitePlace K → M) :
    ∏ φ : K →+* ℂ, f (InfinitePlace.mk φ) = ∏ w : InfinitePlace K, f w ^ w.mult := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ ↦ f (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_mk_eq]
open scoped Classical in
private lemma card_filter_comp_eq (ψ : K →+* ℂ) :
    #{φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ]
  refine (Finset.card_nbij AlgHom.toRingHom (fun σ _ ↦ ?_) AlgHom.coe_ringHom_injective.injOn
    (fun φ hφ ↦ ?_)).symm
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    ext r
    simp [RingHom.algebraMap_toAlgebra]
  · simp only [Finset.coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hφ
    exact ⟨⟨φ, fun r ↦ by simp [RingHom.algebraMap_toAlgebra, ← hφ]⟩, mem_univ _, rfl⟩
open scoped Classical in
private lemma prod_comp_eq_prod_pow (F : (K →+* ℂ) → ℝ) :
    ∏ φ : L →+* ℂ, F (φ.comp (algebraMap K L)) = (∏ ψ : K →+* ℂ, F ψ) ^ finrank K L := by
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ ↦ φ.comp (algebraMap K L))
    (fun φ ↦ F (φ.comp (algebraMap K L))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  rw [Finset.prod_congr rfl (fun φ hφ ↦ by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, card_filter_comp_eq]
theorem prod_infinitePlace_pow_mult_eq (f : InfinitePlace K → ℝ) (g : InfinitePlace L → ℝ)
    (h : ∀ φ : L →+* ℂ, g (InfinitePlace.mk φ) = f (InfinitePlace.mk (φ.comp (algebraMap K L)))) :
    ∏ w : InfinitePlace L, g w ^ w.mult = (∏ v : InfinitePlace K, f v ^ v.mult) ^ finrank K L := by
  rw [← prod_embeddings_eq (K := L) g, ← prod_embeddings_eq (K := K) f,
    ← prod_comp_eq_prod_pow (fun ψ ↦ f (InfinitePlace.mk ψ))]
  exact Finset.prod_congr rfl fun φ _ ↦ h φ
omit [Finite ι] in
private lemma prod_infinitePlace_algebraMap (x : ι → K) :
    ∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) ^ finrank K L :=
  prod_infinitePlace_pow_mult_eq _ _ fun φ ↦ iSup_congr fun i ↦ by simp [InfinitePlace.apply]
end Archimedean
section NonArchimedean
private lemma absNorm_map_eq (I : Ideal (𝓞 K)) :
    Ideal.absNorm (I.map (algebraMap (𝓞 K) (𝓞 L))) = Ideal.absNorm I ^ finrank K L := by
  rw [← Ideal.absNorm_relNorm (𝓞 K), Ideal.relNorm_algebraMap, map_pow,
    IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
omit [NumberField K] [NumberField L] in
private lemma coe_algebraMap_ringOfIntegers (a : 𝓞 K) :
    ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) = algebraMap K L (a : K) :=
  (IsScalarTower.algebraMap_apply K K L a).symm
private lemma finprod_finitePlace_algebraMap_int {y : ι → 𝓞 K} (hy : y ≠ 0) :
    ∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (y i : K)) =
      (∏ᶠ v : FinitePlace K, ⨆ i, v (y i : K)) ^ finrank K L := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have hy' : (fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (hinj (h.trans (map_zero _).symm))⟩
  have hspan : Ideal.span (Set.range fun i ↦ algebraMap (𝓞 K) (𝓞 L) (y i)) =
      (Ideal.span (Set.range y)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  have hK := absNorm_mul_finprod_finitePlace_eq_one hy
  have hL := absNorm_mul_finprod_finitePlace_eq_one hy'
  rw [hspan, absNorm_map_eq] at hL
  simp_rw [coe_algebraMap_ringOfIntegers (L := L)] at hL
  have hN : ((Ideal.span (Set.range y)).absNorm : ℝ) ≠ 0 := by
    have : Ideal.span (Set.range y) ≠ ⊥ := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
      exact fun h ↦ hi (by simpa using (Ideal.span_eq_bot.mp h) (y i) ⟨i, rfl⟩)
    exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr this
  refine mul_left_cancel₀ (pow_ne_zero (finrank K L) hN) ?_
  rw [← mul_pow, hK, one_pow]
  exact_mod_cast hL
end NonArchimedean
private lemma exists_integer_tuple (x : ι → K) :
    ∃ (d : K) (y : ι → 𝓞 K), d ≠ 0 ∧ ∀ i, (y i : K) = d * x i := by
  have := Fintype.ofFinite ι
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 K))
    (Finset.univ : Finset ι) x
  refine ⟨algebraMap (𝓞 K) K (b : 𝓞 K), fun i ↦ (hb i (Finset.mem_univ i)).choose, ?_, fun i ↦ ?_⟩
  · exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).mpr
      (nonZeroDivisors.coe_ne_zero b)
  · have h := (hb i (Finset.mem_univ i)).choose_spec
    rw [show (((hb i (Finset.mem_univ i)).choose : 𝓞 K) : K)
      = algebraMap (𝓞 K) K (hb i (Finset.mem_univ i)).choose from rfl, h, Algebra.smul_def]
private lemma mulHeight_pow_finrank_int (y : ι → 𝓞 K) :
    Height.mulHeight (fun i ↦ (y i : K)) ^ finrank K L
      = Height.mulHeight (fun i ↦ algebraMap K L (y i : K)) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hz : (fun i ↦ (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact Function.ne_iff.mpr ⟨i, by simpa using hi⟩
  have hz' : (fun i ↦ algebraMap K L (y i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
    exact Function.ne_iff.mpr ⟨i, fun h ↦ hi (FaithfulSMul.algebraMap_injective K L
      (by simpa using h))⟩
  rw [NumberField.mulHeight_eq hz, NumberField.mulHeight_eq hz', mul_pow,
    prod_infinitePlace_algebraMap (L := L), finprod_finitePlace_algebraMap_int hy]
theorem mulHeight_pow_finrank (x : ι → K) :
    Height.mulHeight x ^ finrank K L = Height.mulHeight (algebraMap K L ∘ x) := by
  obtain ⟨d, y, hd, hy⟩ := exists_integer_tuple (K := K) x
  have hd' : algebraMap K L d ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective K L)).mpr hd
  have h1 : (fun i ↦ (y i : K)) = d • x := _root_.funext fun i ↦ by rw [hy i]; rfl
  have h2 : (fun i ↦ algebraMap K L (y i : K)) = algebraMap K L d • (algebraMap K L ∘ x) := by
    funext i
    simp [hy i]
  have e1 : Height.mulHeight (fun i ↦ (y i : K)) = Height.mulHeight x :=
    h1 ▸ Height.mulHeight_smul_eq_mulHeight x hd
  have e2 : Height.mulHeight (fun i ↦ algebraMap K L (y i : K))
      = Height.mulHeight (algebraMap K L ∘ x) :=
    h2 ▸ Height.mulHeight_smul_eq_mulHeight _ hd'
  rw [← e1, ← e2]
  exact mulHeight_pow_finrank_int y
section Arakelov
variable {κ : Type*} [Fintype κ]
end Arakelov
section Examples
end Examples
end NumberField
end

-- ArithmeticHeights.Absolute
section
namespace NumberField
open Function IntermediateField Module
section Def
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]
private lemma numberField_adjoin_range {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    NumberField (adjoin ℚ (Set.range x)) :=
  have : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
    finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
  {}
open scoped Classical in
noncomputable def absMulHeight (x : ι → K) : ℝ :=
  if hx : ∀ i, IsIntegral ℚ (x i) then
    haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range x)) :=
      finiteDimensional_adjoin fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact hx i
    haveI : NumberField (adjoin ℚ (Set.range x)) := {}
    Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹
  else 1
noncomputable def absLogHeight (x : ι → K) : ℝ := Real.log (absMulHeight x)
lemma absLogHeight_eq_log_absMulHeight (x : ι → K) :
    absLogHeight x = Real.log (absMulHeight x) :=
  rfl
private lemma absMulHeight_def {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i))
    [NumberField (adjoin ℚ (Set.range x))] :
    absMulHeight x =
      Height.mulHeight (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
        ^ ((finrank ℚ (adjoin ℚ (Set.range x)) : ℝ))⁻¹ := by
  rw [absMulHeight, dif_pos hx]
open scoped Classical in
lemma absMulHeight_eq_one_of_not_isIntegral {x : ι → K} (hx : ¬ ∀ i, IsIntegral ℚ (x i)) :
    absMulHeight x = 1 := by
  rw [absMulHeight, dif_neg hx]
end Def
section RingEquiv
variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] {ι : Type*} [Finite ι]
end RingEquiv
section FieldOfDefinition
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]
private lemma rpow_inv_natCast_mul {a : ℝ} (ha : 0 ≤ a) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    (a ^ n) ^ (((m * n : ℕ) : ℝ))⁻¹ = a ^ ((m : ℝ))⁻¹ := by
  rw [← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 1
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  push_cast
  field_simp
theorem absMulHeight_eq_of_mem {E : IntermediateField ℚ K} [NumberField E] {x : ι → K}
    (hx : ∀ i, x i ∈ E) :
    absMulHeight x = Height.mulHeight (fun i ↦ (⟨x i, hx i⟩ : E)) ^ ((finrank ℚ E : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦
    (Algebra.IsIntegral.isIntegral (⟨x i, hx i⟩ : E)).map E.val
  have hFE : adjoin ℚ (Set.range x) ≤ E := adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  have := numberField_adjoin_range hint
  let : Algebra (adjoin ℚ (Set.range x)) E := (inclusion hFE).toAlgebra
  have : IsScalarTower ℚ (adjoin ℚ (Set.range x)) E :=
    IsScalarTower.of_algebraMap_eq fun r ↦ ((inclusion hFE).commutes r).symm
  have : Module.Finite (adjoin ℚ (Set.range x)) E :=
    Module.Finite.of_restrictScalars_finite ℚ _ E
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) E) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x)))
      = fun i ↦ (⟨x i, hx i⟩ : E) := rfl
  rw [absMulHeight_def hint, ← hcomp, ← mulHeight_pow_finrank,
    ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) E,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := E)).ne']
end FieldOfDefinition
section NumberFieldBase
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]
theorem absMulHeight_eq (x : ι → K) :
    absMulHeight x = Height.mulHeight x ^ ((finrank ℚ K : ℝ))⁻¹ := by
  have hint : ∀ i, IsIntegral ℚ (x i) := fun i ↦ Algebra.IsIntegral.isIntegral _
  have := numberField_adjoin_range hint
  have : Module.Finite (adjoin ℚ (Set.range x)) K :=
    Module.Finite.of_restrictScalars_finite ℚ _ K
  have hcomp : (algebraMap (adjoin ℚ (Set.range x)) K) ∘
      (fun i ↦ (⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin ℚ (Set.range x))) = x := rfl
  rw [absMulHeight_def hint]
  conv_rhs => rw [← hcomp]
  rw [← mulHeight_pow_finrank, ← Module.finrank_mul_finrank ℚ (adjoin ℚ (Set.range x)) K,
    rpow_inv_natCast_mul (Height.mulHeight_pos _).le
      (Module.finrank_pos (R := ℚ) (M := adjoin ℚ (Set.range x))).ne'
      (Module.finrank_pos (R := adjoin ℚ (Set.range x)) (M := K)).ne']
end NumberFieldBase
section Comp
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {ι : Type*} [Finite ι]
end Comp
section ArakelovComp
variable {F L : Type*} [Field F] [NumberField F] [Field L] [NumberField L]
variable {κ : Type*} [Fintype κ]
end ArakelovComp
section Basic
variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Finite ι]
theorem absMulHeight_smul_eq (x : ι → K) {c : K} (hc : c ≠ 0) (hc' : IsAlgebraic ℚ c) :
    absMulHeight (c • x) = absMulHeight x := by
  by_cases hx : ∀ i, IsIntegral ℚ (x i)
  · have hfin : (insert c (Set.range x)).Finite := (Set.finite_range x).insert c
    have := hfin.to_subtype
    have hfd : FiniteDimensional ℚ (adjoin ℚ (insert c (Set.range x))) :=
      finiteDimensional_adjoin fun y hy ↦ by
        rcases hy with rfl | ⟨i, rfl⟩
        · exact hc'.isIntegral
        · exact hx i
    have : NumberField (adjoin ℚ (insert c (Set.range x))) := {}
    have hcE : c ∈ adjoin ℚ (insert c (Set.range x)) := subset_adjoin ℚ _ (Set.mem_insert _ _)
    have hxE : ∀ i, x i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦
      subset_adjoin ℚ _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    have hcxE : ∀ i, (c • x) i ∈ adjoin ℚ (insert c (Set.range x)) := fun i ↦ mul_mem hcE (hxE i)
    have hsmul : (fun i ↦ (⟨(c • x) i, hcxE i⟩ : adjoin ℚ (insert c (Set.range x))))
        = (⟨c, hcE⟩ : adjoin ℚ (insert c (Set.range x))) •
          fun i ↦ (⟨x i, hxE i⟩ : adjoin ℚ (insert c (Set.range x))) := by
      funext i
      exact Subtype.ext rfl
    rw [absMulHeight_eq_of_mem hcxE, absMulHeight_eq_of_mem hxE, hsmul,
      Height.mulHeight_smul_eq_mulHeight _ (fun h ↦ hc (congrArg Subtype.val h))]
  · rw [absMulHeight_eq_one_of_not_isIntegral hx, absMulHeight_eq_one_of_not_isIntegral]
    intro h
    refine hx fun i ↦ ?_
    have hxi : x i = c⁻¹ * (c * x i) := by field_simp
    rw [hxi]
    exact hc'.inv.isIntegral.mul (h i)
end Basic
end NumberField
namespace Projectivization
open NumberField Real
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Finite ι]
private lemma absMulHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absMulHeight a.val = NumberField.absMulHeight b.val :=
  have ht : t ≠ 0 := by
    contrapose! h
    simpa [h] using a.prop
  h ▸ absMulHeight_smul_eq _ ht (Algebra.IsAlgebraic.isAlgebraic t)
private lemma absLogHeight_aux (a b : { v : ι → K // v ≠ 0 }) (t : K) (h : a.val = t • b.val) :
    NumberField.absLogHeight a.val = NumberField.absLogHeight b.val := by
  simp only [absLogHeight_eq_log_absMulHeight, absMulHeight_aux a b t h]
noncomputable def absMulHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absMulHeight r.val) absMulHeight_aux
noncomputable def absLogHeight (x : Projectivization K (ι → K)) : ℝ :=
  x.lift (fun r ↦ NumberField.absLogHeight r.val) absLogHeight_aux
lemma absMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absMulHeight (mk K x hx) = NumberField.absMulHeight x := by
  rfl
lemma absLogHeight_mk {x : ι → K} (hx : x ≠ 0) :
    absLogHeight (mk K x hx) = NumberField.absLogHeight x := by
  rfl
lemma absLogHeight_eq_log_absMulHeight (x : Projectivization K (ι → K)) :
    absLogHeight x = log (absMulHeight x) := by
  rw [← x.mk_rep, absMulHeight_mk, absLogHeight_mk,
    NumberField.absLogHeight_eq_log_absMulHeight]
lemma absMulHeight_eq [NumberField K] (x : Projectivization K (ι → K)) :
    absMulHeight x = Projectivization.mulHeight x ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [← x.mk_rep, absMulHeight_mk, mulHeight_mk, NumberField.absMulHeight_eq]
end Projectivization
namespace NumberField
section Examples
open Function IntermediateField Module
end Examples
end NumberField
end

-- ArithmeticHeights.Plucker
section
open Module
section LinearIndependent
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
theorem linearIndependent_fin1 {f : Fin 1 → V} : LinearIndependent K f ↔ f 0 ≠ 0 :=
  linearIndependent_unique_iff
end LinearIndependent
namespace exteriorPower
private lemma ofFinEmbEquiv_symm_fin {k : ℕ} (s : Set.powersetCard (Fin k) k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = (id : Fin k → Fin k) := by
  have hs : (s : Finset (Fin k)) = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique _ (fun x ↦ hs ▸ Finset.mem_univ x) strictMono_id).symm
section Field
variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {k : ℕ}
theorem ιMulti_ne_zero {v : Fin k → E} (hv : LinearIndependent K v) : ιMulti K k v ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_field k hv).ne_zero
    (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k)
  rwa [ιMulti_family, ofFinEmbEquiv_symm_fin, Function.comp_id] at h
theorem ιMulti_eq_zero_iff (v : Fin k → E) : ιMulti K k v = 0 ↔ ¬ LinearIndependent K v :=
  ⟨fun h hv ↦ ιMulti_ne_zero hv h, AlternatingMap.map_linearDependent _ v⟩
theorem ιMulti_snoc_eq_zero_iff {v : Fin k → E} (hv : LinearIndependent K v) (x : E) :
    ιMulti K (k + 1) (Fin.snoc v x) = 0 ↔ x ∈ Submodule.span K (Set.range v) := by
  rw [ιMulti_eq_zero_iff, linearIndependent_finSnoc]
  simp [hv]
end Field
section Snoc
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}
theorem coe_ιMulti_snoc (v : Fin k → M) (x : M) :
    ((ιMulti R (k + 1) (Fin.snoc v x) : ⋀[R]^(k + 1) M) : ExteriorAlgebra R M)
      = (ιMulti R k v : ExteriorAlgebra R M) * ExteriorAlgebra.ι R x := by
  have hap : Fin.append v ![x] = Fin.snoc v x := by
    rw [Fin.append_right_eq_snoc]
    simp
  rw [ιMulti_apply_coe, ιMulti_apply_coe, ← hap, ← ExteriorAlgebra.ιMulti_mul_ιMulti]
  simp [ExteriorAlgebra.ιMulti_apply]
theorem ιMulti_snoc_smul {c : R} {v w : Fin k → M} (h : ιMulti R k v = c • ιMulti R k w) (x : M) :
    ιMulti R (k + 1) (Fin.snoc v x) = c • ιMulti R (k + 1) (Fin.snoc w x) := by
  apply Subtype.val_injective
  rw [coe_ιMulti_snoc, SetLike.val_smul, coe_ιMulti_snoc, h, SetLike.val_smul, smul_mul_assoc]
end Snoc
section Plucker
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]
noncomputable def plucker (k : ℕ) (v : Fin k → (ι → R)) : Set.powersetCard ι k → R :=
  ((Pi.basisFun R ι).exteriorPower k).equivFun (ιMulti R k v)
theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp
theorem plucker_one_ofSingleton (x : ι → R) (i : ι) :
    plucker 1 ![x] (Set.powersetCard.ofSingleton i) = x i := by
  rw [plucker_apply, Matrix.det_fin_one]
  simp [Set.powersetCard.ofSingleton, Set.powersetCard.ofFinEmbEquiv_symm_apply]
theorem plucker_one_comp (x : ι → R) : plucker 1 ![x] ∘ Set.powersetCard.ofSingleton = x :=
  funext (plucker_one_ofSingleton x)
theorem plucker_eq_smul_iff (k : ℕ) (c : R) (v w : Fin k → (ι → R)) :
    plucker k v = c • plucker k w ↔ ιMulti R k v = c • ιMulti R k w := by
  rw [plucker, plucker, ← map_smul]
  exact (LinearEquiv.injective _).eq_iff
theorem plucker_smul (k : ℕ) (c : Fin k → R) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) :
    plucker k (fun i ↦ c i • v i) s = (∏ i, c i) * plucker k v s := by
  rw [plucker, plucker,
    show ((ιMulti R k) fun i ↦ c i • v i) = (∏ i, c i) • (ιMulti R k) v from
      MultilinearMap.map_smul_univ (ιMulti R k).toMultilinearMap c v]
  simp
variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}
theorem plucker_eq_zero_iff (k : ℕ) (v : Fin k → (ι → K)) :
    plucker k v = 0 ↔ ¬ LinearIndependent K v := by
  rw [← ιMulti_eq_zero_iff (K := K) v, plucker,
    map_eq_zero_iff _ (LinearEquiv.injective _)]
theorem plucker_ne_zero (hv : LinearIndependent K v) : plucker k v ≠ 0 :=
  fun h ↦ (plucker_eq_zero_iff k v).1 h hv
theorem plucker_one_ne_zero {x : ι → K} (hx : x ≠ 0) : plucker 1 ![x] ≠ 0 :=
  plucker_ne_zero (linearIndependent_fin1.2 (by simpa using hx))
end Plucker
end exteriorPower
namespace Submodule
open exteriorPower
section Basis
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {κ : Type*}
  {V : Submodule R M}
theorem linearIndependent_coe_basis (b : Basis κ R V) : LinearIndependent R fun i ↦ ((b i : M)) :=
  b.linearIndependent.map' V.subtype V.ker_subtype
theorem span_range_coe_basis (b : Basis κ R V) :
    Submodule.span R (Set.range fun i ↦ ((b i : M))) = V := by
  rw [show (fun i ↦ ((b i : M))) = V.subtype ∘ ⇑b from rfl, Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top, Submodule.range_subtype]
end Basis
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}
private lemma exists_plucker_eq_smul (hV : finrank K V = k) (b b' : Basis (Fin k) K V) :
    ∃ c : K, plucker k (fun i ↦ ((b' i : ι → K))) = c • plucker k fun i ↦ ((b i : ι → K)) := by
  have h1 : finrank K (⋀[K]^k V) = 1 := by rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (ιMulti K k ⇑b)
    (ιMulti_ne_zero b.linearIndependent)).1 h1 (ιMulti K k ⇑b')
  refine ⟨c, (plucker_eq_smul_iff ..).2 ?_⟩
  have := congrArg (exteriorPower.map k V.subtype) hc
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, eq_comm] at this
noncomputable def pluckerPoint (V : Submodule K (ι → K)) (hV : finrank K V = k) :
    Projectivization K (Set.powersetCard ι k → K) :=
  Projectivization.mk K (plucker k fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)))
    (plucker_ne_zero (linearIndependent_coe_basis _))
theorem pluckerPoint_eq_mk (hV : finrank K V = k) (b : Basis (Fin k) K V)
    (hb : plucker k (fun i ↦ ((b i : ι → K))) ≠ 0) :
    pluckerPoint V hV = Projectivization.mk K (plucker k fun i ↦ ((b i : ι → K))) hb := by
  obtain ⟨c, hc⟩ := exists_plucker_eq_smul hV b (finBasisOfFinrankEq K V hV)
  refine ((Projectivization.mk_eq_mk_iff' K _ _ _ hb).2 ⟨c, hc.symm⟩)
theorem pluckerPoint_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v)
    (hV : finrank K (Submodule.span K (Set.range v)) = k) :
    pluckerPoint (Submodule.span K (Set.range v)) hV =
      Projectivization.mk K (plucker k v) (plucker_ne_zero hv) := by
  have hfun : (fun i ↦ ((Basis.span hv i : ι → K))) = v :=
    _root_.funext fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  rw [pluckerPoint_eq_mk hV (Basis.span hv) (by rw [hfun]; exact plucker_ne_zero hv)]
  simp only [hfun]
theorem pluckerPoint_congr {V W : Submodule K (ι → K)} (h : V = W) (hV : finrank K V = k)
    (hW : finrank K W = k) : pluckerPoint V hV = pluckerPoint W hW := by
  subst h
  rfl
theorem pluckerPoint_span_singleton {x : ι → K} (hx : x ≠ 0)
    (hV : finrank K (Submodule.span K {x}) = 1) :
    pluckerPoint (Submodule.span K {x}) hV =
      Projectivization.mk K (plucker 1 ![x]) (plucker_one_ne_zero hx) := by
  have hr : Submodule.span K (Set.range ![x]) = Submodule.span K {x} := by simp
  have hV' : finrank K (Submodule.span K (Set.range ![x])) = 1 := by rw [hr]; exact hV
  rw [← pluckerPoint_congr hr hV' hV]
  exact pluckerPoint_span_range (linearIndependent_fin1.2 (by simpa using hx)) hV'
theorem pluckerPoint_injective (k : ℕ) :
    Function.Injective fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦
      pluckerPoint V.1 V.2 := by
  rintro ⟨V, hV⟩ ⟨W, hW⟩ h
  set v : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)) with hvdef
  set w : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K W hW) i : ι → K)) with hwdef
  have hv : LinearIndependent K v := linearIndependent_coe_basis _
  have hw : LinearIndependent K w := linearIndependent_coe_basis _
  simp only [pluckerPoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hcw : ιMulti K k v = c • ιMulti K k w := (plucker_eq_smul_iff ..).1 hc.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ιMulti_ne_zero hv (by simpa using hcw)
  have hVs : V = Submodule.span K (Set.range v) := (span_range_coe_basis _).symm
  have hWs : W = Submodule.span K (Set.range w) := (span_range_coe_basis _).symm
  refine Subtype.ext ?_
  change V = W
  rw [hVs, hWs]
  refine Submodule.ext fun x ↦ ?_
  rw [← ιMulti_snoc_eq_zero_iff hv, ← ιMulti_snoc_eq_zero_iff hw, ιMulti_snoc_smul hcw x,
    smul_eq_zero, or_iff_right hc0]
end Submodule
section Examples
open Submodule exteriorPower
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
end Examples
end

-- ArithmeticHeights.Subspace
section
open Module
namespace Set.powersetCard
end Set.powersetCard
namespace Projectivization
variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι]
@[simp]
theorem mulHeight_eq_one_of_subsingleton [Subsingleton ι] (x : Projectivization K (ι → K)) :
    mulHeight x = 1 := by
  rw [← x.mk_rep, mulHeight_mk]
  exact Height.mulHeight_eq_one_of_subsingleton _
end Projectivization
namespace Submodule
open exteriorPower
section Degenerate
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {V : Submodule K (ι → K)}
end Degenerate
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}
section Relative
variable [Height.AdmissibleAbsValues K]
noncomputable def mulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.mulHeight (V.pluckerPoint rfl)
noncomputable def logHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.logHeight (V.pluckerPoint rfl)
theorem mulHeight_eq_mulHeight_pluckerPoint (hV : finrank K V = k) :
    V.mulHeight = Projectivization.mulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl
theorem logHeight_eq_log_mulHeight (V : Submodule K (ι → K)) :
    V.logHeight = Real.log V.mulHeight :=
  Projectivization.logHeight_eq_log_mulHeight _
theorem one_le_mulHeight (V : Submodule K (ι → K)) : 1 ≤ V.mulHeight :=
  Projectivization.one_le_mulHeight _
theorem mulHeight_pos (V : Submodule K (ι → K)) : 0 < V.mulHeight :=
  Projectivization.mulHeight_pos _
theorem logHeight_nonneg (V : Submodule K (ι → K)) : 0 ≤ V.logHeight :=
  Projectivization.logHeight_nonneg _
theorem mulHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).mulHeight = Height.mulHeight x := by
  have hV : finrank K (span K {x} : Submodule K (ι → K)) = 1 := finrank_span_singleton hx
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_singleton hx hV,
    Projectivization.mulHeight_mk,
    ← Height.mulHeight_comp_equiv Set.powersetCard.ofSingleton (plucker 1 ![x]), plucker_one_comp]
theorem logHeight_span_singleton {x : ι → K} (hx : x ≠ 0) :
    (span K {x}).logHeight = Height.logHeight x := by
  rw [logHeight_eq_log_mulHeight, mulHeight_span_singleton hx,
    Height.logHeight_eq_log_mulHeight]
theorem mulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).mulHeight = Height.mulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [mulHeight_eq_mulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.mulHeight_mk]
end Relative
section Arakelov
variable [NumberField K]
noncomputable def arakelovMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovMulHeight (V.pluckerPoint rfl)
noncomputable def arakelovLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.arakelovLogHeight (V.pluckerPoint rfl)
theorem arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (hV : finrank K V = k) :
    V.arakelovMulHeight = Projectivization.arakelovMulHeight (V.pluckerPoint hV) := by
  subst hV
  rfl
theorem arakelovLogHeight_eq_log_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.arakelovLogHeight = Real.log V.arakelovMulHeight :=
  Projectivization.arakelovLogHeight_eq_log_arakelovMulHeight _
theorem arakelovMulHeight_pos (V : Submodule K (ι → K)) : 0 < V.arakelovMulHeight :=
  Projectivization.arakelovMulHeight_pos _
theorem arakelovMulHeight_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v) :
    (span K (Set.range v)).arakelovMulHeight = NumberField.arakelovMulHeight (plucker k v) := by
  have hV : finrank K (span K (Set.range v)) = k :=
    (finrank_span_eq_card hv).trans (Fintype.card_fin k)
  rw [arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint hV, pluckerPoint_span_range hv hV,
    Projectivization.arakelovMulHeight_mk]
theorem mulHeight_le_arakelovMulHeight (V : Submodule K (ι → K)) :
    V.mulHeight ≤ V.arakelovMulHeight := by
  rw [mulHeight_eq_mulHeight_pluckerPoint (k := finrank K V) rfl,
    arakelovMulHeight_eq_arakelovMulHeight_pluckerPoint (k := finrank K V) rfl]
  exact Projectivization.mulHeight_le_arakelovMulHeight _
end Arakelov
section Absolute
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
noncomputable def absMulHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absMulHeight (V.pluckerPoint rfl)
noncomputable def absLogHeight (V : Submodule K (ι → K)) : ℝ :=
  Projectivization.absLogHeight (V.pluckerPoint rfl)
theorem absLogHeight_eq_log_absMulHeight (V : Submodule K (ι → K)) :
    V.absLogHeight = Real.log V.absMulHeight :=
  Projectivization.absLogHeight_eq_log_absMulHeight _
theorem absMulHeight_eq [NumberField K] (V : Submodule K (ι → K)) :
    V.absMulHeight = V.mulHeight ^ ((finrank ℚ K : ℝ))⁻¹ :=
  Projectivization.absMulHeight_eq _
end Absolute
end Submodule
section Examples
open Submodule
end Examples
end

-- ArithmeticHeights.NorthcottSubspace
section
open Module
namespace Submodule
private lemma bddAbove_log_preimage (c : ℝ) : BddAbove (Real.log ⁻¹' {x : ℝ | x ≤ c}) :=
  bddAbove_def.mpr ⟨Real.exp c, fun _ ↦ Real.le_exp_of_log_le⟩
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
section Relative
variable [Height.AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]
theorem finite_setOf_finrank_eq_and_mulHeight_le (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite := by
  have hfin : ((fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦ V.1.pluckerPoint V.2) ⁻¹'
      {x : Projectivization K (Set.powersetCard ι k → K) |
        Projectivization.mulHeight x ≤ B}).Finite :=
    (Projectivization.finite_setOfPred_mulHeight_le B).preimage (pluckerPoint_injective k).injOn
  refine (hfin.image Subtype.val).subset ?_
  rintro V ⟨hV, hB⟩
  refine ⟨⟨V, hV⟩, ?_, rfl⟩
  have : Projectivization.mulHeight (V.pluckerPoint hV) ≤ B := by
    rwa [← mulHeight_eq_mulHeight_pluckerPoint hV]
  exact this
theorem finite_setOf_mulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite := by
  refine ((Set.finite_Iic (Fintype.card ι)).biUnion
    fun k _ ↦ finite_setOf_finrank_eq_and_mulHeight_le k B).subset fun V hV ↦ ?_
  have hle : finrank K V ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  exact Set.mem_biUnion (Set.mem_Iic.2 hle) ⟨rfl, hV⟩
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_mulHeight_le
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage
theorem finite_setOf_logHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.logHeight ≤ B}.Finite :=
  Northcott.finite_le B
end Relative
section Arakelov
variable [NumberField K]
theorem finite_setOf_arakelovMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite :=
  (finite_setOf_mulHeight_le B).subset fun V hV ↦ (mulHeight_le_arakelovMulHeight V).trans hV
instance instNorthcottArakelovMulHeight : Northcott (arakelovMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_arakelovMulHeight_le
instance instNorthcottArakelovLogHeight : Northcott (arakelovLogHeight (K := K) (ι := ι)) := by
  rw [show arakelovLogHeight (K := K) (ι := ι) = Real.log ∘ arakelovMulHeight from
    funext arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage
end Arakelov
section Absolute
variable [NumberField K]
theorem finite_setOf_absMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite := by
  refine (finite_setOf_mulHeight_le (B ^ (finrank ℚ K : ℝ))).subset fun V hV ↦ ?_
  simp only [Set.mem_ofPred_eq, absMulHeight_eq] at hV ⊢
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hH : (0 : ℝ) < V.mulHeight := mulHeight_pos V
  have key := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hV hd.le
  rwa [← Real.rpow_mul hH.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at key
instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_absMulHeight_le
instance instNorthcottAbsLogHeight : Northcott (absLogHeight (K := K) (ι := ι)) := by
  rw [show absLogHeight (K := K) (ι := ι) = Real.log ∘ absMulHeight from
    funext absLogHeight_eq_log_absMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bddAbove_log_preimage
end Absolute
end Submodule
section Examples
open Submodule
end Examples
end

-- ArithmeticHeights.Matrix
section
open Finset Function Height AdmissibleAbsValues Real
namespace Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α ι κ : Type*}
end Height
namespace Matrix
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {m n p m' n' : Type*}
noncomputable def mulHeight (A : Matrix m n K) : ℝ :=
  Height.mulHeight fun q : m × n ↦ A q.1 q.2
noncomputable def logHeight (A : Matrix m n K) : ℝ := log (mulHeight A)
theorem logHeight_eq_log_mulHeight (A : Matrix m n K) : logHeight A = log (mulHeight A) := rfl
theorem logHeight_eq (A : Matrix m n K) :
    logHeight A = Height.logHeight fun q : m × n ↦ A q.1 q.2 := rfl
@[simp]
theorem mulHeight_zero : mulHeight (0 : Matrix m n K) = 1 := Height.mulHeight_zero
section Basic
variable [Finite m] [Finite n]
theorem one_le_mulHeight (A : Matrix m n K) : 1 ≤ mulHeight A := Height.one_le_mulHeight _
theorem mulHeight_pos (A : Matrix m n K) : 0 < mulHeight A := Height.mulHeight_pos _
theorem logHeight_nonneg (A : Matrix m n K) : 0 ≤ logHeight A := Height.logHeight_nonneg _
end Basic
section Mul
variable [Finite m] [Fintype n] [Finite p]
end Mul
section Det
variable [Fintype n] [DecidableEq n]
end Det
end Matrix
namespace Matrix
variable {K : Type*} [Field K] [NumberField K] {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
noncomputable def arakelovMulHeight (A : Matrix m n K) : ℝ :=
  NumberField.arakelovMulHeight fun q : m × n ↦ A q.1 q.2
theorem arakelovMulHeight_pos (A : Matrix m n K) : 0 < arakelovMulHeight A :=
  NumberField.arakelovMulHeight_pos _
end Matrix
section Examples
open Height NumberField
end Examples
end

-- ArithmeticHeights.RowSpace
section
namespace Matrix
open Module Submodule exteriorPower
section Minors
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl
end Minors
section RowOps
variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
end RowOps
section Plucker
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
end Plucker
section Span
variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]
end Span
section Rank
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}
end Rank
section Height
variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}
end Height
section ArakelovHeight
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}
end ArakelovHeight
section AbsoluteHeight
variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}
end AbsoluteHeight
end Matrix
section Examples
open Matrix Submodule exteriorPower
end Examples
end

-- ArithmeticHeights.Duality
section
open Finset Module Set.powersetCard exteriorPower
namespace Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
theorem mulHeight_eq_of_forall_eq_or_eq_neg {x y : ι → K} (h : ∀ i, y i = x i ∨ y i = -x i) :
    mulHeight y = mulHeight x := by
  have hv (v : AbsoluteValue K ℝ) (i : ι) : v (y i) = v (x i) := by
    rcases h i with hi | hi
    · rw [hi]
    · rw [hi, v.map_neg]
  have hzero : y = 0 ↔ x = 0 := by
    simp only [funext_iff, Pi.zero_apply]
    refine ⟨fun h0 i ↦ ?_, fun h0 i ↦ ?_⟩ <;> rcases h i with hi | hi
    · rw [← hi]; exact h0 i
    · have := h0 i; rw [hi, neg_eq_zero] at this; exact this
    · rw [hi, h0 i]
    · rw [hi, h0 i, neg_zero]
  rcases eq_or_ne x 0 with rfl | hx
  · rw [hzero.2 rfl]
  · have hy : y ≠ 0 := fun h0 ↦ hx (hzero.1 h0)
    rw [mulHeight_eq hx, mulHeight_eq hy]
    congr 1
    · exact congrArg Multiset.prod (Multiset.map_congr rfl fun v _ ↦ iSup_congr (hv v))
    · exact finprod_congr fun v ↦ iSup_congr (hv v.val)
end Height
namespace NumberField
variable {K : Type*} [Field K] {ι : Type*}
section Arakelov
variable [NumberField K] [Fintype ι]
end Arakelov
section Absolute
variable [CharZero K] [Finite ι]
end Absolute
end NumberField
namespace Matrix
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] {k l : ℕ}
private lemma mul_eq_submatrix_mul_submatrix {m p r : Type*} [Fintype r]
    (X : Matrix m ι R) (Y : Matrix ι p R) (e : r ≃ ι) :
    X * Y = X.submatrix id e * Y.submatrix e id := by
  rw [Matrix.submatrix_mul_equiv X Y id e id, Matrix.submatrix_id_id]
variable [LinearOrder ι]
private noncomputable def enumEquiv {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    Fin k ⊕ Fin l ≃ ι :=
  (Equiv.sumCongr (s.orderIsoOfFin hs).toEquiv
    ((sᶜ.orderIsoOfFin hsc).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))
private lemma enumEquiv_inl {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (a : Fin k) :
    enumEquiv hs hsc (Sum.inl a) = s.orderEmbOfFin hs a :=
  Finset.coe_orderIsoOfFin_apply s hs a
private lemma enumEquiv_inr {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) (b : Fin l) :
    enumEquiv hs hsc (Sum.inr b) = sᶜ.orderEmbOfFin hsc b :=
  Finset.coe_orderIsoOfFin_apply sᶜ hsc b
private theorem det_submatrix_inl_eq_mul (C D : Matrix (Fin k ⊕ Fin l) ι R) (hCD : C * Dᵀ = 1)
    {s : Finset ι} (hs : s.card = k) (hsc : sᶜ.card = l) :
    ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det
      = (C.submatrix id (enumEquiv hs hsc)).det *
          ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc)).det := by
  classical
  have hdual (r c : Fin k ⊕ Fin l) :
      ∑ i, C r i * D c i = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) R) r c := by
    rw [← hCD, Matrix.mul_apply]
    rfl
  set E : Matrix ι (Fin k ⊕ Fin l) R :=
    Matrix.of fun i r ↦ Sum.elim (fun a ↦ if i = s.orderEmbOfFin hs a then 1 else 0)
      (fun b ↦ D (Sum.inr b) i) r with hE
  have hCE : C * E = Matrix.fromBlocks
      ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)) 0
      ((C.submatrix Sum.inr id).submatrix id (s.orderEmbOfFin hs)) 1 := by
    ext r c
    rcases c with a | b
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, mul_ite, Finset.sum_ite_eq' Finset.univ]
    · rcases r with a' | b' <;>
        simp [Matrix.mul_apply, hE, hdual _ (Sum.inr b), Matrix.one_apply]
  have hEσ : E.submatrix (enumEquiv hs hsc) id = Matrix.fromBlocks 1
      (Matrix.of fun a' b ↦ D (Sum.inr b) (s.orderEmbOfFin hs a')) 0
      ((D.submatrix Sum.inr id).submatrix id (sᶜ.orderEmbOfFin hsc))ᵀ := by
    ext r c
    rcases r with a' | b' <;> rcases c with a | b
    · simp only [Matrix.submatrix_apply, id_eq, enumEquiv_inl, hE, Matrix.of_apply, Sum.elim_inl,
        Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
      exact if_congr ⟨fun h ↦ (s.orderEmbOfFin hs).injective h, fun h ↦ by rw [h]⟩ rfl rfl
    · simp [hE, enumEquiv_inl]
    · have hne : sᶜ.orderEmbOfFin hsc b' ≠ s.orderEmbOfFin hs a := by
        intro hcon
        have h1 : sᶜ.orderEmbOfFin hsc b' ∈ sᶜ := sᶜ.orderEmbOfFin_mem hsc b'
        rw [hcon, Finset.mem_compl] at h1
        exact h1 (s.orderEmbOfFin_mem hs a)
      simp [hE, enumEquiv_inr, hne]
    · simp [hE, enumEquiv_inr, Matrix.transpose_apply]
  have hdet : (C * E).det = ((C.submatrix Sum.inl id).submatrix id (s.orderEmbOfFin hs)).det := by
    rw [hCE, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  rw [← hdet, mul_eq_submatrix_mul_submatrix C E (enumEquiv hs hsc), Matrix.det_mul, hEσ,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_transpose]
end Matrix
namespace Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {r : Type*} [Fintype r] [DecidableEq r]
omit [Fintype ι] in
private lemma det_submatrix_equiv_eq_or_eq_neg (X : Matrix r ι K) (e₁ e₂ : r ≃ ι) :
    (X.submatrix id e₁).det = (X.submatrix id e₂).det ∨
      (X.submatrix id e₁).det = -(X.submatrix id e₂).det := by
  have h : X.submatrix id e₁ = (X.submatrix id e₂).submatrix id (e₁.trans e₂.symm) := by
    ext i j
    simp
  rw [h, Matrix.det_permute']
  rcases Int.units_eq_one_or (Equiv.Perm.sign (e₁.trans e₂.symm)) with hs | hs <;> rw [hs] <;> simp
private lemma isUnit_det_submatrix_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) (e : r ≃ ι) : IsUnit (C.submatrix id e).det :=
  IsUnit.of_mul_eq_one ((Dᵀ).submatrix e id).det <| by
    rw [← Matrix.det_mul, ← mul_eq_submatrix_mul_submatrix, hCD, Matrix.det_one]
omit [Fintype r] in
private lemma linearIndependent_row_of_mul_transpose_eq_one {C D : Matrix r ι K}
    (hCD : C * Dᵀ = 1) : LinearIndependent K C.row := by
  refine linearIndependent_iff'.2 fun t g hg i hi ↦ ?_
  have h := congrArg (· ⬝ᵥ D.row i) hg
  simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at h
  rw [Finset.sum_congr rfl fun j _ ↦ by
    rw [show C.row j ⬝ᵥ D.row i = (C * Dᵀ) j i from rfl, hCD]] at h
  simpa [Matrix.one_apply, Finset.sum_ite_eq' t, hi] using h
private lemma eq_sum_dotProduct_smul_row {C D : Matrix r ι K} (hCD : C * Dᵀ = 1)
    (hcard : Fintype.card r = Fintype.card ι) (x : ι → K) :
    x = ∑ j, (C.row j ⬝ᵥ x) • D.row j := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivOfCardEq hcard
  have hsq : (Dᵀ.submatrix e id) * (C.submatrix id e) = 1 := by
    refine mul_eq_one_comm.1 ?_
    rw [← mul_eq_submatrix_mul_submatrix, hCD]
  have hDC : Dᵀ * C = 1 := by
    have hsub : (Dᵀ * C).submatrix e e = (Dᵀ.submatrix e id) * (C.submatrix id e) := by
      ext a b
      simp [Matrix.mul_apply]
    have h : (Dᵀ * C).submatrix e e = (1 : Matrix ι ι K).submatrix e e := by
      rw [hsub, hsq, Matrix.submatrix_one_equiv]
    have h2 := congrArg (fun M ↦ M.submatrix e.symm e.symm) h
    simpa [Matrix.submatrix_submatrix] using h2
  funext i
  have hx : x i = ∑ a, (Dᵀ * C) i a * x a := by
    rw [hDC]
    simp [Matrix.one_apply, Finset.sum_ite_eq]
  rw [hx, Finset.sum_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Matrix.row, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
end Matrix
namespace Submodule
open Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {k l : ℕ}
theorem mem_comap_piEquiv_dualAnnihilator {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ↔ ∀ v ∈ V, v ⬝ᵥ x = 0 := by
  simp only [Submodule.mem_comap, Submodule.mem_dualAnnihilator]
  refine forall₂_congr fun v _ ↦ ?_
  rw [show ((Module.piEquiv ι K K).toLinearMap x) v = Module.piEquiv ι K K x v from rfl,
    Module.piEquiv_apply_apply]
  simp [dotProduct]
private lemma span_le_ker_piEquiv {s : Set (ι → K)} {x : ι → K} (h : ∀ v ∈ s, v ⬝ᵥ x = 0) :
    span K s ≤ LinearMap.ker (Module.piEquiv ι K K x) := by
  rw [Submodule.span_le]
  intro v hv
  simpa only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul,
    dotProduct] using h v hv
private lemma exists_dual_matrices (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ C D : Matrix (Fin k ⊕ Fin l) ι K, C * Dᵀ = 1 ∧
      span K (Set.range (C.submatrix Sum.inl id).row) = V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  have hWrank : finrank K W = l := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hW.sup_eq_top, hW.inf_eq_bot, finrank_top, finrank_bot, hk, Module.finrank_pi] at h
    omega
  let bV := Module.finBasisOfFinrankEq K V hk
  let bW := Module.finBasisOfFinrankEq K W hWrank
  let c : Module.Basis (Fin k ⊕ Fin l) K (ι → K) :=
    (bV.prod bW).map (V.prodEquivOfIsCompl W hW)
  have hcl (a : Fin k) : c (Sum.inl a) = (bV a : ι → K) := by
    simp only [c, Module.Basis.map_apply]
    rw [show (bV.prod bW) (Sum.inl a) = ((bV a : V), (0 : W)) from
      Prod.ext (bV.prod_apply_inl_fst bW a) (bV.prod_apply_inl_snd bW a)]
    simp [V.coe_prodEquivOfIsCompl' W hW ((bV a : V), (0 : W))]
  refine ⟨Matrix.of fun r ↦ (c r), Matrix.of fun s i ↦ c.coord s (Pi.basisFun K ι i), ?_, ?_⟩
  · ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    have : ∑ i, c r i * c.coord s (Pi.basisFun K ι i) = c.coord s (c r) := by
      conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (c r)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, smul_eq_mul, Pi.basisFun_repr]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [this, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  · have hrange : Set.range ((Matrix.of fun r ↦ (c r) : Matrix (Fin k ⊕ Fin l) ι K).submatrix
        Sum.inl id).row = V.subtype '' (Set.range bV) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (_root_.funext fun a ↦ hcl a)
    rw [hrange, Submodule.span_image, bV.span_eq, Submodule.map_top,
      Submodule.range_subtype]
variable [LinearOrder ι]
omit [LinearOrder ι] in
private lemma span_range_inr_row_eq {V : Submodule K (ι → K)} {C D : Matrix (Fin k ⊕ Fin l) ι K}
    (hCD : C * Dᵀ = 1) (hlk : l + k = Fintype.card ι)
    (hV : span K (Set.range (C.submatrix Sum.inl id).row) = V) :
    span K (Set.range (D.submatrix Sum.inr id).row)
      = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
  have hdual (r t : Fin k ⊕ Fin l) :
      C.row r ⬝ᵥ D.row t = (1 : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) K) r t := by
    rw [← hCD]
    rfl
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
  · rintro _ ⟨b, rfl⟩
    rw [SetLike.mem_coe, mem_comap_piEquiv_dualAnnihilator]
    intro v hv
    rw [← hV] at hv
    have hker := span_le_ker_piEquiv (s := Set.range (C.submatrix Sum.inl id).row)
      (x := (D.submatrix Sum.inr id).row b) (fun y hy ↦ ?_) hv
    · simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct]
        using hker
    · obtain ⟨a, rfl⟩ := hy
      rw [show (C.submatrix Sum.inl id).row a ⬝ᵥ (D.submatrix Sum.inr id).row b
        = C.row (Sum.inl a) ⬝ᵥ D.row (Sum.inr b) from rfl, hdual]
      simp
  · rw [mem_comap_piEquiv_dualAnnihilator] at hx
    have hzero (a : Fin k) : C.row (Sum.inl a) ⬝ᵥ x = 0 :=
      hx _ (hV ▸ Submodule.subset_span ⟨a, rfl⟩)
    have hmem : (∑ j, (C.row j ⬝ᵥ x) • D.row j)
        ∈ span K (Set.range (D.submatrix Sum.inr id).row) := by
      rw [Fintype.sum_sum_type]
      simp only [hzero, zero_smul, Finset.sum_const_zero, zero_add]
      exact Submodule.sum_mem _ fun b _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
    rwa [← Matrix.eq_sum_dotProduct_smul_row hCD hcard x] at hmem
theorem exists_plucker_eq_plucker_compl (V : Submodule K (ι → K)) (hk : finrank K V = k)
    (hlk : l + k = Fintype.card ι) :
    ∃ (v : Fin k → (ι → K)) (w : Fin l → (ι → K)) (c : K), c ≠ 0 ∧
      LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        exteriorPower.plucker k v s
            = c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s) ∨
          exteriorPower.plucker k v s
            = -(c * exteriorPower.plucker l w (Set.powersetCard.compl hlk s)) := by
  classical
  obtain ⟨C, D, hCD, hV⟩ := exists_dual_matrices V hk hlk
  have hcard : Fintype.card (Fin k ⊕ Fin l) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq hcard
  have hDC : D * Cᵀ = 1 := by
    have h := congrArg Matrix.transpose hCD
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at h
  refine ⟨(C.submatrix Sum.inl id).row, (D.submatrix Sum.inr id).row, (C.submatrix id e₀).det,
    (Matrix.isUnit_det_submatrix_of_mul_transpose_eq_one hCD e₀).ne_zero,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hCD).comp _ Sum.inl_injective,
    (Matrix.linearIndependent_row_of_mul_transpose_eq_one hDC).comp _ Sum.inr_injective,
    hV, span_range_inr_row_eq hCD hlk hV, fun s ↦ ?_⟩
  have hs : (s : Finset ι).card = k := Set.powersetCard.card_eq s
  have hsc : ((s : Finset ι))ᶜ.card = l := by
    rw [Finset.card_compl, hs]
    omega
  rw [Matrix.plucker_row_eq_det_submatrix, Matrix.plucker_row_eq_det_submatrix,
    Matrix.det_submatrix_inl_eq_mul C D hCD hs hsc]
  rcases Matrix.det_submatrix_equiv_eq_or_eq_neg C (Matrix.enumEquiv hs hsc) e₀ with hsign | hsign
  · refine Or.inl ?_
    rw [hsign]
    rfl
  · refine Or.inr ?_
    rw [hsign, neg_mul]
    rfl
end Submodule
namespace Submodule
open Matrix exteriorPower
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
private lemma exists_plucker_pair (V : Submodule K (ι → K)) :
    ∃ (k l : ℕ) (hlk : l + k = Fintype.card ι) (v : Fin k → (ι → K)) (w : Fin l → (ι → K))
      (c : K), c ≠ 0 ∧ LinearIndependent K v ∧ LinearIndependent K w ∧
      span K (Set.range v) = V ∧
      span K (Set.range w) = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap ∧
      ∀ s : Set.powersetCard ι k,
        plucker k v s = c * plucker l w (Set.powersetCard.compl hlk s) ∨
          plucker k v s = -(c * plucker l w (Set.powersetCard.compl hlk s)) := by
  have hle : Module.finrank K V ≤ Fintype.card ι := by
    have h := V.finrank_le (R := K)
    rwa [Module.finrank_pi] at h
  obtain ⟨v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V (l := Fintype.card ι - Module.finrank K V) rfl (by omega)
  exact ⟨_, _, _, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩
section Relative
variable [Height.AdmissibleAbsValues K]
theorem mulHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).mulHeight = V.mulHeight := by
  obtain ⟨k, l, hlk, v, w, c, hc, hv, hw, hVv, hWw, hpl⟩ := exists_plucker_pair V
  rw [← hWw, ← hVv, mulHeight_span_range hv, mulHeight_span_range hw,
    Height.mulHeight_eq_of_forall_eq_or_eq_neg hpl,
    show (fun s ↦ c * plucker l w (Set.powersetCard.compl hlk s))
      = c • (plucker l w ∘ (Set.powersetCard.compl hlk)) from rfl,
    Height.mulHeight_smul_eq_mulHeight _ hc, Height.mulHeight_comp_equiv]
theorem logHeight_comap_piEquiv_dualAnnihilator (V : Submodule K (ι → K)) :
    (V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap).logHeight = V.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_comap_piEquiv_dualAnnihilator]
end Relative
section Arakelov
variable [NumberField K]
end Arakelov
section Absolute
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
end Absolute
end Submodule
namespace Submodule
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
theorem eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero
    {V W : Submodule K (ι → K)} (h : ∀ x, x ∈ W ↔ ∀ v ∈ V, v ⬝ᵥ x = 0) :
    W = V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap :=
  SetLike.ext fun x ↦ (h x).trans mem_comap_piEquiv_dualAnnihilator.symm
end Submodule
namespace Matrix
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : Type*}
omit [LinearOrder ι] in
theorem ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator (A : Matrix m ι K) :
    LinearMap.ker A.mulVecLin =
      (Submodule.span K (Set.range A.row)).dualAnnihilator.comap
        (Module.piEquiv ι K K).toLinearMap := by
  refine Submodule.eq_comap_piEquiv_dualAnnihilator_of_forall_dotProduct_eq_zero fun x ↦ ?_
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ _root_.funext fun i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  have hker := Submodule.span_le_ker_piEquiv (s := Set.range A.row) (x := x)
    (fun y hy ↦ by obtain ⟨i, rfl⟩ := hy; exact congrFun h i) hv
  simpa only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul, dotProduct] using hker
section Relative
variable [Height.AdmissibleAbsValues K]
theorem logHeight_ker_mulVecLin (A : Matrix m ι K) :
    (LinearMap.ker A.mulVecLin).logHeight = (Submodule.span K (Set.range A.row)).logHeight := by
  rw [ker_mulVecLin_eq_comap_piEquiv_dualAnnihilator,
    Submodule.logHeight_comap_piEquiv_dualAnnihilator]
end Relative
section Arakelov
variable [NumberField K]
end Arakelov
section Absolute
variable [CharZero K] [Algebra.IsAlgebraic ℚ K]
end Absolute
end Matrix
section Examples
open Matrix Submodule
end Examples
end

-- ArithmeticHeights.CauchyBinet
section
namespace exteriorPower
open Matrix Module
section Dual
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem _root_.Pi.basisFun_toDual_apply (x y : ι → R) :
    (Pi.basisFun R ι).toDual x y = x ⬝ᵥ y := by
  conv_lhs => rw [← (Pi.basisFun R ι).sum_repr y]
  rw [map_sum]
  simp only [map_smul, Basis.toDual_apply_left, Pi.basisFun_repr, smul_eq_mul, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
end Dual
section Basis
variable {R : Type*} [CommRing R] {ι : Type*} [Finite ι] [LinearOrder ι]
private lemma pairingDual_map_toDual_basis (k : ℕ) (s : Set.powersetCard ι k)
    (y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k
        (map k (Pi.basisFun R ι).toDual ((Pi.basisFun R ι).exteriorPower k s)) y
      = ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  rw [basis_apply, map_apply_ιMulti_family,
    show (Pi.basisFun R ι).toDual ∘ (Pi.basisFun R ι) = (Pi.basisFun R ι).coord from
      _root_.funext fun i ↦ Basis.coe_toDual_self _ i, basis_repr_apply]
  rfl
end Basis
section CauchyBinet
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
private lemma pairingDual_map_toDual (k : ℕ) (x y : ⋀[R]^k (ι → R)) :
    pairingDual R (ι → R) k (map k (Pi.basisFun R ι).toDual x) y
      = ∑ s : Set.powersetCard ι k, ((Pi.basisFun R ι).exteriorPower k).repr x s *
          ((Pi.basisFun R ι).exteriorPower k).repr y s := by
  conv_lhs => rw [← ((Pi.basisFun R ι).exteriorPower k).sum_repr x]
  rw [map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, pairingDual_map_toDual_basis, smul_eq_mul]
theorem sum_plucker_mul_plucker (k : ℕ) (v w : Fin k → (ι → R)) :
    ∑ s : Set.powersetCard ι k, plucker k v s * plucker k w s
      = (Matrix.of fun i j ↦ v i ⬝ᵥ w j).det := by
  have h := pairingDual_map_toDual k (ιMulti R k v) (ιMulti R k w)
  rw [map_apply_ιMulti, pairingDual_ιMulti_ιMulti] at h
  simp only [plucker, Basis.equivFun_apply]
  rw [← h]
  simp only [Function.comp_apply, Pi.basisFun_toDual_apply]
  rw [← Matrix.det_transpose (Matrix.of fun i j ↦ v i ⬝ᵥ w j)]
  rfl
theorem plucker_map {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) : plucker k (fun i ↦ f ∘ v i) s = f (plucker k v s) := by
  rw [plucker_apply, plucker_apply, RingHom.map_det]
  rfl
end CauchyBinet
end exteriorPower
namespace Matrix
open Module exteriorPower
section CauchyBinet
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
theorem plucker_row_map {S : Type*} [CommRing S] (f : R →+* S) (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) : plucker m (A.map f).row s = f (plucker m A.row s) :=
  plucker_map f m A.row s
theorem det_mul_transpose_eq_sum_plucker (A B : Matrix (Fin m) ι R) :
    (A * Bᵀ).det = ∑ s : Set.powersetCard ι m, plucker m A.row s * plucker m B.row s :=
  (sum_plucker_mul_plucker m A.row B.row).symm
end CauchyBinet
section Gram
variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
variable {S : Type*} [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
end Gram
section Star
variable {R : Type*} [CommRing R] [StarRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
theorem det_mul_conjTranspose_self_eq_sum (A : Matrix (Fin m) ι R) :
    (A * Aᴴ).det =
      ∑ s : Set.powersetCard ι m, plucker m A.row s * star (plucker m A.row s) := by
  rw [show Aᴴ = (A.map (starRingEnd R))ᵀ from rfl, det_mul_transpose_eq_sum_plucker]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [plucker_row_map]; rfl
variable {K : Type*} [RCLike K]
end Star
end Matrix
namespace NumberField.InfinitePlace
open Matrix exteriorPower
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
end NumberField.InfinitePlace
section Examples
open Matrix exteriorPower
end Examples
end

-- DiophantineApproximation.WedgeForm
section
open Module
namespace AbsoluteValue
variable {K : Type*} [Field K]
private theorem apply_sign_smul (v : AbsoluteValue K ℝ) {p : ℕ} (σ : Equiv.Perm (Fin p)) (a : K) :
    v (Equiv.Perm.sign σ • a) = v a := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
theorem apply_det_le (v : AbsoluteValue K ℝ) {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ}
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ p.factorial * b := by
  rw [Matrix.det_apply]
  calc v (∑ σ : Equiv.Perm (Fin p), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin p), v (Equiv.Perm.sign σ • ∏ i, M (σ i) i) := v.sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin p), b := Finset.sum_le_sum fun σ _ ↦ by
        rw [apply_sign_smul, map_prod]; exact h σ
    _ = p.factorial * b := by simp [Fintype.card_perm]
theorem apply_det_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p : ℕ} (M : Matrix (Fin p) (Fin p) K) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ σ : Equiv.Perm (Fin p), ∏ i, v (M (σ i) i) ≤ b) : v M.det ≤ b := by
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (fun y ↦ v y ≤ b) (fun a c ha hc ↦ (hv a c).trans (max_le ha hc))
    (by simpa using hb) fun σ _ ↦ ?_
  rw [apply_sign_smul, map_prod]
  exact h σ
end AbsoluteValue
namespace Set.powersetCard
theorem prod_comp_ofFinEmbEquiv_symm {ι : Type*} [LinearOrder ι] {M : Type*} [CommMonoid M]
    {p : ℕ} (T : Set.powersetCard ι p) (g : ι → M) :
    ∏ a, g (Set.powersetCard.ofFinEmbEquiv.symm T a) = ∏ t ∈ (T : Finset ι), g t := by
  refine (Fintype.prod_equiv ((T : Finset ι).orderIsoOfFin T.prop).toEquiv _
    (fun t : (T : Finset ι) ↦ g t) fun a ↦ ?_).trans (Finset.prod_coe_sort _ _)
  exact congrArg g (Finset.coe_orderIsoOfFin_apply _ _ a).symm
variable {ι : Type*} [Fintype ι]
end Set.powersetCard
namespace exteriorPower
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]
noncomputable def wedgeForm (p : ℕ) (l : Fin p → Dual K (ι → K)) :
    Dual K (Set.powersetCard ι p → K) :=
  ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s • LinearMap.proj s
theorem wedgeForm_apply (p : ℕ) (l : Fin p → Dual K (ι → K)) (z : Set.powersetCard ι p → K) :
    wedgeForm p l z = ∑ s, plucker p (fun a j ↦ l a (Pi.basisFun K ι j)) s * z s := by
  simp [wedgeForm]
theorem wedgeForm_plucker (p : ℕ) (l : Fin p → Dual K (ι → K)) (y : Fin p → ι → K) :
    wedgeForm p l (plucker p y) = (Matrix.of fun a b ↦ l a (y b)).det := by
  rw [wedgeForm_apply, sum_plucker_mul_plucker]
  congr 1
  ext a b
  simp only [Matrix.of_apply, dotProduct]
  conv_rhs => rw [← (Pi.basisFun K ι).sum_repr (y b)]
  simp [map_sum, mul_comm]
noncomputable def wedgeForms {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ) :
    Set.powersetCard κ p → Dual K (Set.powersetCard ι p → K) :=
  fun T ↦ wedgeForm p (l ∘ Set.powersetCard.ofFinEmbEquiv.symm T)
theorem wedgeForms_plucker {κ : Type*} [LinearOrder κ] (l : κ → Dual K (ι → K)) (p : ℕ)
    (T : Set.powersetCard κ p) (y : Fin p → ι → K) :
    wedgeForms l p T (plucker p y) =
      (Matrix.of fun a b ↦ l (Set.powersetCard.ofFinEmbEquiv.symm T a) (y b)).det :=
  wedgeForm_plucker p _ y
theorem wedgeForms_plucker_eq_ite {κ : Type*} [LinearOrder κ] {l : κ → Dual K (ι → K)}
    {y : κ → ι → K} (h : ∀ i j, l i (y j) = if i = j then 1 else 0) (p : ℕ)
    (T T' : Set.powersetCard κ p) :
    wedgeForms l p T (plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm T')) =
      if T = T' then 1 else 0 := by
  rw [wedgeForms_plucker]
  split_ifs with hT
  · subst hT
    convert Matrix.det_one (R := K) (n := Fin p)
    ext a b
    simp only [Matrix.of_apply, Function.comp_apply, h, Matrix.one_apply,
      (Set.powersetCard.ofFinEmbEquiv.symm T).injective.eq_iff]
  · obtain ⟨t, htT, htT'⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T T').1 hT
    obtain ⟨a, ha⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).2 htT
    refine Matrix.det_eq_zero_of_row_eq_zero a fun b ↦ ?_
    simp only [Matrix.of_apply, Function.comp_apply, h, ha]
    rw [ite_eq_right_iff]
    rintro rfl
    exact (htT' ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T' _).1 ⟨b, rfl⟩)).elim
private theorem linearIndependent_of_apply_eq_ite {V κ : Type*} [AddCommGroup V] [Module K V]
    [Finite κ] [DecidableEq κ] {l : κ → Dual K V} {y : κ → V}
    (h : ∀ i j, l i (y j) = if i = j then 1 else 0) : LinearIndependent K l := by
  have := Fintype.ofFinite κ
  refine Fintype.linearIndependent_iff.2 fun g hg i ↦ ?_
  have := congrArg (fun φ : Dual K V ↦ φ (y i)) hg
  simpa [Finset.sum_apply, h] using this
private theorem exists_apply_eq_ite_of_linearIndependent {ι : Type*} [Finite ι] [DecidableEq ι]
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ y : ι → ι → K, ∀ i j, l i (y j) = if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  let b : Basis ι K (Dual K (ι → K)) :=
    Basis.mk hl (hl.span_eq_top_of_card_eq_finrank' (by simp)).ge
  refine ⟨fun j ↦ (Module.evalEquiv K (ι → K)).symm (b.dualBasis j), fun i j ↦ ?_⟩
  have hb : l i = b i := by simp [b]
  rw [hb, Module.apply_evalEquiv_symm_apply, Basis.dualBasis_apply_self]
theorem linearIndependent_wedgeForms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (p : ℕ) : LinearIndependent K (wedgeForms l p) := by
  classical
  obtain ⟨y, hy⟩ := exists_apply_eq_ite_of_linearIndependent hl
  exact linearIndependent_of_apply_eq_ite (wedgeForms_plucker_eq_ite hy p)
theorem apply_plucker_le_one {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p : ℕ}
    {y : Fin p → ι → K} (hy : ∀ b i, v (y b i) ≤ 1) (s : Set.powersetCard ι p) :
    v (plucker p y s) ≤ 1 := by
  rw [plucker_apply]
  exact AbsoluteValue.apply_det_le_of_isNonarchimedean hv _ zero_le_one fun σ ↦
    Finset.prod_le_one (fun _ _ ↦ v.nonneg _) fun _ _ ↦ hy _ _
section Subspace
variable {N : ℕ}
variable {x : Fin (Fintype.card ι) → ι → K} {f : Fin (Fintype.card ι) → Dual K (ι → K)}
end Subspace
end exteriorPower
open exteriorPower
section Tests
end Tests
end

-- DiophantineApproximation.SubspaceNormal
section
noncomputable section
open Finset Module exteriorPower Matrix
namespace Submodule
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem exists_linearIndependent_fin {s : Set V} {n : ℕ} (hs : finrank K (span K s) = n) :
    ∃ y : Fin n → V, (∀ j, y j ∈ s) ∧ LinearIndependent K y ∧
      span K (Set.range y) = span K s := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K s
  have hrange : Set.range ((↑) : b → V) = b := Subtype.range_coe
  have hfin : Fintype b := by
    have : FiniteDimensional K (span K (Set.range ((↑) : b → V))) := inferInstance
    exact (hbli.setFinite).fintype
  have hcard : Fintype.card b = n := by
    have hbas : Basis b K (span K (Set.range ((↑) : b → V))) := Basis.span hbli
    have hfr := finrank_eq_card_basis hbas
    rw [hrange] at hfr
    rw [← hs, ← hbspan, hfr]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  have hr : Set.range (fun j ↦ ((e.symm j : b) : V)) = b := by
    rw [show (fun j ↦ ((e.symm j : b) : V)) = Subtype.val ∘ e.symm from rfl,
      Set.range_comp, e.symm.range_eq_univ, Set.image_univ, hrange]
  exact ⟨fun j ↦ ((e.symm j : b) : V), fun j ↦ hbsub (e.symm j).2,
    hbli.comp _ e.symm.injective, by rw [hr]; exact hbspan⟩
end Submodule
namespace Set.powersetCard
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
def omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) : Set.powersetCard ι n :=
  (Set.powersetCard.compl hlk).symm (Set.powersetCard.ofSingleton k)
theorem compl_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    Set.powersetCard.compl hlk (omitOne hlk k) = Set.powersetCard.ofSingleton k :=
  Equiv.apply_symm_apply _ _
@[simp]
theorem coe_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    ((omitOne hlk k : Set.powersetCard ι n) : Finset ι) = ({k}ᶜ : Finset ι) := rfl
end Set.powersetCard
namespace exteriorPower
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
theorem plucker_pi_apply (l : ι → Dual K (ι → K)) (y : Fin n → ι → K)
    (s : Set.powersetCard ι n) :
    plucker n (fun j i ↦ l i (y j)) s = wedgeForms l n s (plucker n y) := by
  rw [plucker_apply, wedgeForms_plucker, ← Matrix.det_transpose]
  rfl
def wedgeFormCoeff (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n) :
    Set.powersetCard ι n → K :=
  plucker n fun a j ↦ l (Set.powersetCard.ofFinEmbEquiv.symm s a) (Pi.basisFun K ι j)
theorem wedgeForms_eq_sum (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n)
    (z : Set.powersetCard ι n → K) :
    wedgeForms l n s z = ∑ t, wedgeFormCoeff l n s t * z t :=
  wedgeForm_apply n _ z
theorem wedgeCoeff_ne_zero {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (s : Set.powersetCard ι n) : wedgeFormCoeff l n s ≠ 0 := by
  intro h
  refine (linearIndependent_wedgeForms hl n).ne_zero s (LinearMap.ext fun z ↦ ?_)
  rw [wedgeForms_eq_sum]
  simp [show ∀ t, wedgeFormCoeff l n s t = 0 from fun t ↦ congrFun h t]
theorem apply_plucker_pi_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (y : Fin n → ι → K) {b : ι → ℝ} (hb : ∀ i j, v (l i (y j)) ≤ b i)
    (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s)
      ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _
theorem apply_plucker_le (v : AbsoluteValue K ℝ) (y : Fin n → ι → K) {b : ι → ℝ}
    (hb : ∀ i j, v (y j i) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n y s) ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _
theorem apply_plucker_pi_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : ι → Dual K (ι → K)) (y : Fin n → ι → K) {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, v (l i (y j)) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s) ≤ ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le_of_isNonarchimedean hv _
    (Finset.prod_nonneg fun i _ ↦ hb0 i) fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _
end exteriorPower
namespace Submodule
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}
theorem exists_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hy : LinearIndependent K y) (hVy : span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) :
    ∃ ζ : ι → K, ζ ≠ 0 ∧ (∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) ∧
      ∀ k : ι, (plucker n y (Set.powersetCard.omitOne hlk k) = 0 ↔ ζ k = 0) := by
  have hV : finrank K V = n := by
    rw [← hVy]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin n)
  obtain ⟨v, w, c, hc, hv, hw, hspanv, hspanw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V hV hlk
  refine ⟨w 0, hw.ne_zero 0, ?_, ?_⟩
  ·
    have hmem : ∀ x ∈ V, w 0 ⬝ᵥ x = 0 := by
      intro x hx
      have hz : w 0 ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
        rw [← hspanw]; exact subset_span ⟨0, rfl⟩
      rw [mem_comap_piEquiv_dualAnnihilator] at hz
      rw [dotProduct_comm]
      exact hz x hx
    have hf0 : Module.piEquiv ι K K (w 0) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr (hw.ne_zero 0)
    have hle : V ≤ LinearMap.ker (Module.piEquiv ι K K (w 0)) := by
      intro x hx
      simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
      have := hmem x hx
      rw [dotProduct_comm] at this
      simpa [dotProduct] using this
    have hlt : finrank K (LinearMap.ker (Module.piEquiv ι K K (w 0))) < Fintype.card ι := by
      have := Submodule.finrank_lt (K := K) (V := ι → K)
        (s := LinearMap.ker (Module.piEquiv ι K K (w 0))) (by rwa [Ne, LinearMap.ker_eq_top])
      rwa [finrank_fintype_fun_eq_card] at this
    have heq : V = LinearMap.ker (Module.piEquiv ι K K (w 0)) :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hV]; omega)
    intro x
    rw [heq]
    simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    rw [dotProduct_comm]
    simp [dotProduct]
  · intro k
    have h1 : finrank K (span K (Set.range y)) = n := by rw [hVy]; exact hV
    have h2 : finrank K (span K (Set.range v)) = n := by rw [hspanv]; exact hV
    have hpt : Projectivization.mk K (plucker n y) (plucker_ne_zero hy)
        = Projectivization.mk K (plucker n v) (plucker_ne_zero hv) := by
      rw [← pluckerPoint_span_range hy h1, ← pluckerPoint_span_range hv h2]
      exact pluckerPoint_congr (hVy.trans hspanv.symm) h1 h2
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hpt
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact plucker_ne_zero hy (by simpa using hlam.symm)
    have hw' : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    have hpw : plucker 1 w (Set.powersetCard.ofSingleton k) = w 0 k := by
      rw [hw']
      exact plucker_one_ofSingleton (w 0) k
    have hvk := hpl (Set.powersetCard.omitOne hlk k)
    rw [Set.powersetCard.compl_omitOne, hpw] at hvk
    have hyk : plucker n y (Set.powersetCard.omitOne hlk k)
        = lam * plucker n v (Set.powersetCard.omitOne hlk k) := by
      rw [← hlam]
      rfl
    rw [hyk]
    rcases hvk with h | h <;> rw [h] <;>
      simp [hlam0, hc]
end Submodule
end
end

-- DiophantineApproximation.LinearFormValue
section
noncomputable section
open Finset Real Height
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
section FiniteSupport
variable {ι : Type*} [Finite ι]
theorem FinitePlace.hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : FinitePlace K ↦ ⨆ i, v (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : FinitePlace K ↦ ⨆ i, v (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0}, Function.mulSupport (fun v : FinitePlace K ↦ v (x i)) := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not,
      Set.mem_ofPred_eq] at hc
    have hall : ∀ i, v (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (hc i h)
    have h1 : v (x i₀) = 1 := hc i₀ hi₀
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ FinitePlace.hasFiniteMulSupport hi) hsub
theorem prod_le_finprod_of_one_le {α : Type*} {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  exact finprod_le_finprod h1
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)
theorem finprod_le_prod_of_le_one_outside {α : Type*} {f : α → ℝ} (s : Finset α)
    (hf0 : ∀ a, 0 ≤ f a) (hf : ∀ a ∉ s, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) :
    ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  have h1 : Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
    refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
    simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
    exact ha.1
  have h2 : (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
    rw [← finprod_mem_def, finprod_mem_coe_finset]
  rw [← h2]
  refine finprod_le_finprod hfin hf0 h1 fun a ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.mulIndicator_of_mem (by exact_mod_cast ha)]
  · rw [Set.mulIndicator_of_notMem (by exact_mod_cast ha)]
    exact hf a ha
end FiniteSupport
section LinearForm
variable {ρ : Type*} [Finite ρ] [Nonempty ρ]
omit [Nonempty ρ] in
private theorem inv_card_le_iSup_infinite (w : InfinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : ((#t : ℝ))⁻¹ ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have h1 : (1 : ℝ) ≤ ∑ p ∈ t, w (b p) := by
    calc (1 : ℝ) = w (∑ p ∈ t, b p) := by rw [ht, map_one]
      _ ≤ ∑ p ∈ t, w (b p) := w.1.sum_le _ _
  have h2 : ∑ p ∈ t, w (b p) ≤ (#t : ℝ) * ⨆ q, w (b q) := by
    calc ∑ p ∈ t, w (b p) ≤ ∑ _p ∈ t, ⨆ q, w (b q) := Finset.sum_le_sum fun p _ ↦ hb p
      _ = (#t : ℝ) * ⨆ q, w (b q) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : 0 < (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at ht
    · exact_mod_cast Finset.card_pos.mpr hne
  rw [inv_le_iff_one_le_mul₀ hcard]
  linarith
private theorem one_le_iSup_finite (w : FinitePlace K) {b : ρ → K} {t : Finset ρ}
    (ht : ∑ p ∈ t, b p = 1) : (1 : ℝ) ≤ ⨆ p, w (b p) := by
  have hb : ∀ p, w (b p) ≤ ⨆ q, w (b q) := fun p ↦ Finite.le_ciSup_of_le p le_rfl
  have key : w (∑ p ∈ t, b p) ≤ ⨆ q, w (b q) := by
    refine Finset.sum_induction b (fun y ↦ w y ≤ ⨆ q, w (b q))
      (fun a c ha hc ↦ (w.add_le a c).trans (max_le ha hc)) ?_ (fun p _ ↦ hb p)
    have : (0 : ℝ) ≤ ⨆ q, w (b q) := le_trans (w.1.nonneg _) (hb Classical.ofNonempty)
    simpa using this
  rw [ht, map_one] at key
  exact key
private theorem normalization {b : ρ → K} {t : Finset ρ} (hD : ∑ p ∈ t, b p ≠ 0) :
    (1 : ℝ) ≤ (#t : ℝ) ∧ ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 ∧
      (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 ∧
      Height.mulHeight ((∑ p ∈ t, b p)⁻¹ • b) = Height.mulHeight b ∧
      (∀ u : InfinitePlace K, ((#t : ℝ))⁻¹ ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p)) ∧
      (∀ u : InfinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p)) ∧
      ∀ u : FinitePlace K, (⨆ p, u (((∑ p ∈ t, b p)⁻¹ • b) p))
        = (u (∑ p ∈ t, b p))⁻¹ * ⨆ p, u (b p) := by
  have hb : b ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : ((∑ p ∈ t, b p)⁻¹ • b) ≠ 0 := smul_ne_zero (inv_ne_zero hD) hb
  have hsum : (∑ p ∈ t, ((∑ p ∈ t, b p)⁻¹ • b) p) = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hD
  have hcard : (1 : ℝ) ≤ (#t : ℝ) := by
    rcases Finset.eq_empty_or_nonempty t with rfl | hne
    · simp at hsum
    · exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨hcard, hz, hsum, Height.mulHeight_smul_eq_mulHeight b (inv_ne_zero hD),
    fun u ↦ inv_card_le_iSup_infinite u hsum, fun u ↦ one_le_iSup_finite u hsum,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
  · have hp : ∀ p, u (((∑ p ∈ t, b p)⁻¹ • b) p) = (u (∑ p ∈ t, b p))⁻¹ * u (b p) := fun p ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    simp only [hp]
    exact (Real.mul_iSup_of_nonneg (by positivity) _).symm
omit [Nonempty ρ] in
private theorem bound_of_local_lower {z : ρ → K} (hz : z ≠ 0) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hinf : ∀ u : InfinitePlace K, c ≤ ⨆ p, u (z p))
    (hfin : ∀ u : FinitePlace K, (1 : ℝ) ≤ ⨆ p, u (z p)) :
    (∀ w : InfinitePlace K,
        (⨆ p, w (z p)) ^ w.mult ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z) ∧
      ∀ w : FinitePlace K,
        (⨆ p, w (z p)) ≤ (c⁻¹) ^ Height.totalWeight K * Height.mulHeight z := by
  classical
  have hHeq : Height.mulHeight z
      = (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult) * ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) :=
    NumberField.mulHeight_eq hz
  have hfinC : Function.HasFiniteMulSupport (fun u : FinitePlace K ↦ ⨆ p, u (z p)) :=
    FinitePlace.hasFiniteMulSupport_iSup hz
  have hcpow : (0 : ℝ) < c ^ Height.totalWeight K := pow_pos hc0 _
  have hprodC : (1 : ℝ) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := one_le_finprod hfin
  have hsum : ∀ s : Finset (InfinitePlace K),
      c ^ (∑ u ∈ s, u.mult) ≤ ∏ u ∈ s, (⨆ p, u (z p)) ^ u.mult := by
    intro s
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod (fun u _ ↦ pow_nonneg hc0.le _)
      fun u _ ↦ pow_le_pow_left₀ hc0.le (hinf u) _
  have htw : Height.totalWeight K = ∑ u : InfinitePlace K, u.mult :=
    NumberField.totalWeight_eq_sum_mult K
  constructor
  · intro w
    have herase : ∑ u ∈ univ.erase w, u.mult ≤ Height.totalWeight K := by
      rw [htw]
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    have hsplit : (∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult)
        = (⨆ p, w (z p)) ^ w.mult * ∏ u ∈ univ.erase w, (⨆ p, u (z p)) ^ u.mult :=
      (Finset.mul_prod_erase _ _ (mem_univ w)).symm
    have hlow : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult
        ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      rw [hsplit]
      have h1 : c ^ Height.totalWeight K ≤ c ^ (∑ u ∈ univ.erase w, u.mult) :=
        pow_le_pow_of_le_one hc0.le hc1 herase
      have h2 := hsum (univ.erase w)
      have h3 : (0 : ℝ) ≤ (⨆ p, w (z p)) ^ w.mult :=
        pow_nonneg (le_trans hc0.le (hinf w)) _
      nlinarith [hcpow, h1.trans h2]
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ^ w.mult ≤ Height.mulHeight z := by
      rw [hHeq]
      have hnn := Finset.prod_nonneg
        (fun u (_ : u ∈ (univ : Finset (InfinitePlace K))) ↦
          pow_nonneg (le_trans hc0.le (hinf u)) u.mult)
      nlinarith [hlow, hprodC, hnn]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
  · intro w
    have hlow : c ^ Height.totalWeight K ≤ ∏ u : InfinitePlace K, (⨆ p, u (z p)) ^ u.mult := by
      have := hsum univ
      rwa [← htw] at this
    have hCw : (⨆ p, w (z p)) ≤ ∏ᶠ u : FinitePlace K, ⨆ p, u (z p) := by
      have := prod_le_finprod_of_one_le (f := fun u : FinitePlace K ↦ ⨆ p, u (z p)) {w} hfin hfinC
      simpa using this
    have hfinal : c ^ Height.totalWeight K * (⨆ p, w (z p)) ≤ Height.mulHeight z := by
      rw [hHeq]
      nlinarith [hlow, hCw, hcpow, le_trans zero_le_one (hfin w)]
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hcpow, mul_comm]
    exact hfinal
theorem InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero (w : InfinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ^ w.mult
      ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨key, -⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := by
    simpa using (InfinitePlace.pos_iff (w := w)).mpr hD
  have hk := key w
  rw [hscaleI w, hHeq, inv_inv, mul_pow] at hk
  calc (⨆ p, w (b p)) ^ w.mult
      = ((w (∑ p ∈ t, b p))⁻¹ ^ w.mult * (⨆ p, w (b p)) ^ w.mult)
          * w (∑ p ∈ t, b p) ^ w.mult := by
        rw [mul_comm _ ((⨆ p, w (b p)) ^ w.mult), mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hw.ne', one_pow, mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) ^ w.mult :=
        mul_le_mul_of_nonneg_right hk (pow_nonneg hw.le _)
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) ^ w.mult := rfl
theorem FinitePlace.iSup_le_of_sum_ne_zero (w : FinitePlace K) (b : ρ → K)
    (t : Finset ρ) (hD : ∑ p ∈ t, b p ≠ 0) :
    (⨆ p, w (b p)) ≤ (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := by
  obtain ⟨hcard, hz, hsum, hHeq, hinf, hfin, hscaleI, hscaleF⟩ := normalization hD
  obtain ⟨-, key⟩ := bound_of_local_lower hz (c := ((#t : ℝ))⁻¹)
    (by positivity) ((inv_le_one₀ (lt_of_lt_of_le zero_lt_one hcard)).mpr hcard) hinf hfin
  have hw : (0 : ℝ) < w (∑ p ∈ t, b p) := FinitePlace.pos_iff.mpr hD
  have hk := key w
  rw [hscaleF w, hHeq, inv_inv] at hk
  calc (⨆ p, w (b p))
      = ((w (∑ p ∈ t, b p))⁻¹ * ⨆ p, w (b p)) * w (∑ p ∈ t, b p) := by
        rw [mul_comm _ (⨆ p, w (b p)), mul_assoc, inv_mul_cancel₀ hw.ne', mul_one]
    _ ≤ ((#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b) * w (∑ p ∈ t, b p) :=
        mul_le_mul_of_nonneg_right hk hw.le
    _ = (#t : ℝ) ^ Height.totalWeight K * Height.mulHeight b * w (∑ p ∈ t, b p) := rfl
section DotProduct
variable {σ : Type*} [Fintype σ] [Nonempty σ]
omit [Nonempty σ] in
private theorem diagonal_data (a z : σ → K) (hD : ∑ s, a s * z s ≠ 0) :
    ∃ t : Finset (σ × σ), #t = Fintype.card σ ∧
      (∑ p ∈ t, (fun p : σ × σ ↦ a p.1 * z p.2) p) = ∑ s, a s * z s ∧
      Height.mulHeight (fun p : σ × σ ↦ a p.1 * z p.2)
        = Height.mulHeight a * Height.mulHeight z := by
  classical
  have ha : a ≠ 0 := fun h ↦ hD (by simp [h])
  have hz : z ≠ 0 := fun h ↦ hD (by simp [h])
  refine ⟨Finset.univ.image fun s ↦ (s, s), ?_, ?_, Height.mulHeight_fun_mul_eq ha hz⟩
  · rw [Finset.card_image_of_injective _ (fun s t h ↦ (Prod.mk.injEq .. ▸ h).1),
      Finset.card_univ]
  · rw [Finset.sum_image (fun s _ t _ h ↦ (Prod.mk.injEq .. ▸ h).1)]
theorem InfinitePlace.iSup_mul_iSup_pow_mult_le (w : InfinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s)) ^ w.mult
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) ^ w.mult := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := InfinitePlace.iSup_pow_mult_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key
theorem FinitePlace.iSup_mul_iSup_le (w : FinitePlace K) (a z : σ → K)
    (hD : ∑ s, a s * z s ≠ 0) :
    ((⨆ s, w (a s)) * ⨆ s, w (z s))
      ≤ (Fintype.card σ : ℝ) ^ Height.totalWeight K
        * (Height.mulHeight a * Height.mulHeight z) * w (∑ s, a s * z s) := by
  obtain ⟨t, hcard, hsum, hH⟩ := diagonal_data a z hD
  have key := FinitePlace.iSup_le_of_sum_ne_zero w
    (fun p : σ × σ ↦ a p.1 * z p.2) t (by rw [hsum]; exact hD)
  rwa [hsum, hcard, hH, Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg w a z] at key
end DotProduct
end LinearForm
end NumberField
section Examples
end Examples
end
end

-- DiophantineApproximation.ApproximationDomain
section
open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix Filter
  Topology
open scoped Pointwise
namespace LinearMap
variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
theorem toMatrix'_pi_apply [DecidableEq ι] (l : ι → Dual K (ι → K)) (i j : ι) :
    LinearMap.toMatrix' (LinearMap.pi l) i j = l i (Pi.single j 1) := by
  simp [LinearMap.toMatrix'_apply]
omit [Fintype ι] in
theorem det_pi_ne_zero [Finite ι] {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    LinearMap.det (LinearMap.pi l) ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set ψ : Dual K (ι → K) →ₗ[K] (ι → K) :=
    LinearMap.pi fun j ↦ Module.Dual.eval K (ι → K) (Pi.single j 1) with hψ
  have hψinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro ℓ hℓ
    refine LinearMap.pi_ext' fun j ↦ LinearMap.ext_ring ?_
    have := congrFun hℓ j
    simpa [hψ] using this
  have hrows : LinearIndependent K fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i := by
    have : (fun i ↦ (LinearMap.toMatrix' (LinearMap.pi l)) i) = ψ ∘ l := by
      funext i; funext j; simp [hψ]
    rw [this]
    exact hl.map' ψ hψinj
  rw [← LinearMap.det_toMatrix']
  exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_rows_iff_isUnit.1 hrows)
    |>.ne_zero
end LinearMap
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
def approxDomain (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Set (ι → K) :=
  {x | (∀ (v : InfinitePlace K) (i : ι), v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    (∀ v ∈ Sfin, ∀ i : ι, v (L v.1 i x) ≤ Q ^ c v.1 i) ∧
    ∀ v : FinitePlace K, v ∉ Sfin → ∀ j : ι, v (x j) ≤ 1}
variable [Fintype ι]
noncomputable def approxWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    ℝ :=
  ∑ v : InfinitePlace K, v.mult * ∑ i, c v.1 i + ∑ v ∈ Sfin, ∑ i, c v.1 i
end NumberField
end

-- DiophantineApproximation.ApproximationRank
section
open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Filter
open scoped Pointwise
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*}
def approxSpan (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule K (ι → K) :=
  Submodule.span K (approxDomain Sfin L c Q)
variable [Fintype ι]
section Minima
variable {B : Set (ι → mixedSpace K)} {i : ℕ}
end Minima
section Approximation
variable {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
end Approximation
section Tests
end Tests
end NumberField
end

-- DiophantineApproximation.SubspaceHeightBounds
section
noncomputable section
open Finset Module exteriorPower Matrix Real NumberField Height
namespace Finset
theorem exists_pos_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a ∈ s, κ ≤ f a := by
  classical
  refine ⟨∏ a ∈ s, min 1 (f a), Finset.prod_pos fun a ha ↦ lt_min zero_lt_one (hf a ha),
    fun a ha ↦ ?_⟩
  have h1 : ∏ b ∈ s.erase a, min 1 (f b) ≤ 1 :=
    Finset.prod_le_one (fun b hb ↦ le_min zero_le_one (hf b (Finset.mem_of_mem_erase hb)).le)
      fun b _ ↦ min_le_left _ _
  have h2 : (0 : ℝ) < min 1 (f a) := lt_min zero_lt_one (hf a ha)
  calc ∏ b ∈ s, min 1 (f b) = (∏ b ∈ s.erase a, min 1 (f b)) * min 1 (f a) :=
        (Finset.prod_erase_mul s _ ha).symm
    _ ≤ 1 * min 1 (f a) := mul_le_mul_of_nonneg_right h1 h2.le
    _ ≤ f a := by rw [one_mul]; exact min_le_right _ _
theorem exists_one_le_forall_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a ∈ s, f a ≤ C := by
  classical
  have hnn : (0 : ℝ) ≤ ∑ a ∈ s, |f a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg _
  refine ⟨1 + ∑ a ∈ s, |f a|, by linarith, fun a ha ↦ ?_⟩
  have h1 : |f a| ≤ ∑ b ∈ s, |f b| :=
    Finset.single_le_sum (f := fun b ↦ |f b|) (fun b _ ↦ abs_nonneg _) ha
  have := le_abs_self (f a)
  linarith
end Finset
namespace LinearMap
variable {K : Type*} [Field K] {ι : Type*} [Finite ι]
theorem exists_inverse_forms {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) :
    ∃ e : ι → Dual K (ι → K), ∀ (x : ι → K) (i : ι), e i (fun k ↦ l k x) = x i := by
  obtain ⟨u, hu⟩ : IsUnit (LinearMap.pi l : Module.End K (ι → K)) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hl))
  refine ⟨fun i ↦ (Pi.basisFun K ι).coord i ∘ₗ (↑u⁻¹ : Module.End K (ι → K)), fun x i ↦ ?_⟩
  have hx : (fun k ↦ l k x) = (u : Module.End K (ι → K)) x := by rw [hu]; rfl
  have h1 : (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x) = x := by
    calc (↑u⁻¹ : Module.End K (ι → K)) ((u : Module.End K (ι → K)) x)
        = ((↑u⁻¹ * ↑u : Module.End K (ι → K))) x := rfl
      _ = x := by rw [u.inv_mul]; rfl
  simp [hx, h1]
end LinearMap
namespace AbsoluteValue
variable {K : Type*} [Field K] {ρ : Type*} [Fintype ρ] [Nonempty ρ]
omit [Nonempty ρ] in
theorem apply_sum_mul_le (v : AbsoluteValue K ℝ) (a z : ρ → K) :
    v (∑ s, a s * z s) ≤ (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
  have hb : ∀ s, v (a s) * v (z s) ≤ (⨆ t, v (a t)) * ⨆ t, v (z t) := fun s ↦
    mul_le_mul (Finite.le_ciSup_of_le s le_rfl) (Finite.le_ciSup_of_le s le_rfl) (v.nonneg _)
      (le_trans (v.nonneg (a s)) (Finite.le_ciSup_of_le s le_rfl))
  calc v (∑ s, a s * z s) ≤ ∑ s, v (a s * z s) := v.sum_le _ _
    _ = ∑ s, v (a s) * v (z s) := by simp [map_mul]
    _ ≤ ∑ _s : ρ, (⨆ t, v (a t)) * ⨆ t, v (z t) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (Fintype.card ρ : ℝ) * ((⨆ s, v (a s)) * ⨆ s, v (z s)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end AbsoluteValue
theorem Module.Dual.apply_eq_sum {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f x = ∑ k, x k * f (Pi.single k 1) := by
  conv_lhs => rw [← (Pi.basisFun K ι).sum_repr x]
  simp [map_sum]
theorem NumberField.exists_one_le_forall_apply_le {K : Type*} [Field K] {ι : Type*} [Finite ι]
    [Nonempty ι] (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (x : ι → K) (b : ℝ), 0 ≤ b → (∀ k, v (l k x) ≤ b) →
      ∀ i, v (x i) ≤ B * b := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
  obtain ⟨B₀, hB₀, hB⟩ := Finset.exists_one_le_forall_le (univ : Finset (ι × ι))
    fun p ↦ v (e p.1 (Pi.single p.2 1))
  refine ⟨(Fintype.card ι : ℝ) * B₀, ?_, fun x b hb hx i ↦ ?_⟩
  · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
    nlinarith
  · have hxi : x i = ∑ k, (l k x) * e i (Pi.single k 1) := by
      rw [← Module.Dual.apply_eq_sum (e i) (fun k ↦ l k x), he x i]
    rw [hxi]
    refine (AbsoluteValue.apply_sum_mul_le v (fun k ↦ l k x) (fun k ↦ e i (Pi.single k 1))).trans ?_
    have h1 : (⨆ k, v (l k x)) ≤ b := Real.iSup_le hx hb
    have h2 : (⨆ k, v (e i (Pi.single k 1))) ≤ B₀ :=
      Real.iSup_le (fun k ↦ hB (i, k) (mem_univ _)) (le_trans zero_le_one hB₀)
    have h3 : (0 : ℝ) ≤ ⨆ k, v (l k x) :=
      le_trans (v.nonneg (l (Classical.ofNonempty) x)) (Finite.le_ciSup_of_le _ le_rfl)
    have h5 : (0 : ℝ) ≤ ⨆ k, v (e i (Pi.single k 1)) :=
      le_trans (v.nonneg (e i (Pi.single Classical.ofNonempty 1)))
        (Finite.le_ciSup_of_le _ le_rfl)
    have hkey : (⨆ s, v (l s x)) * (⨆ s, v (e i (Pi.single s 1))) ≤ b * B₀ :=
      mul_le_mul h1 h2 h5 hb
    have h4 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    calc (Fintype.card ι : ℝ) * ((⨆ s, v (l s x)) * ⨆ s, v (e i (Pi.single s 1)))
        ≤ (Fintype.card ι : ℝ) * (b * B₀) := by nlinarith
      _ = (Fintype.card ι : ℝ) * B₀ * b := by ring
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
  [Nonempty ι] {n : ℕ} {S₀ : Finset (FinitePlace K)}
  {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {c : AbsoluteValue K ℝ → ι → ℝ}
omit [NumberField K] in
theorem exists_one_le_forall_apply_plucker_le (v : AbsoluteValue K ℝ) {l : ι → Dual K (ι → K)}
    (hl : LinearIndependent K l) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (y : Fin n → ι → K) (b : ℝ), 0 ≤ b → (∀ j k, v (l k (y j)) ≤ b) →
      ∀ t : Set.powersetCard ι n, v (plucker n y t) ≤ A * b ^ n := by
  obtain ⟨B, hB1, hB⟩ := exists_one_le_forall_apply_le v hl
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  have h2 : (1 : ℝ) ≤ B ^ n := one_le_pow₀ hB1
  refine ⟨n.factorial * B ^ n, by nlinarith, fun y b hb hy t ↦ ?_⟩
  have hcoord : ∀ j i, v (y j i) ≤ B * b := fun j i ↦ hB (y j) b hb (fun k ↦ hy j k) i
  have key := apply_plucker_le v y (b := fun _ ↦ B * b) (fun i j ↦ hcoord j i) t
  rw [Finset.prod_const, Set.powersetCard.card_eq] at key
  calc v (plucker n y t) ≤ n.factorial * (B * b) ^ n := key
    _ = n.factorial * B ^ n * b ^ n := by rw [mul_pow]; ring
def cMax (c : AbsoluteValue K ℝ → ι → ℝ) (v : AbsoluteValue K ℝ) : ℝ := ⨆ i, c v i
theorem exists_one_le_forall_iSup_apply_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K,
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        (∀ (w : InfinitePlace K) (t : Set.powersetCard ι n),
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        (∀ w ∈ S₀, ∀ t : Set.powersetCard ι n,
            w (plucker n y t) ≤ A * Q ^ ((n : ℝ) * cMax c w.1)) ∧
        ∀ w : FinitePlace K, w ∉ S₀ → ∀ t : Set.powersetCard ι n, w (plucker n y t) ≤ 1 := by
  classical
  choose AI hAI1 hAI using fun w : InfinitePlace K ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1 (hLinf w)
  choose AF hAF1 hAF using fun w : {w : FinitePlace K // w ∈ S₀} ↦
    exists_one_le_forall_apply_plucker_le (n := n) w.1.1 (hLfin w.1 w.2)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le (univ : Finset (InfinitePlace K)) AI
  obtain ⟨A₂, hA₂, hA₂le⟩ :=
    Finset.exists_one_le_forall_le (univ : Finset {w : FinitePlace K // w ∈ S₀}) AF
  have hA : (1 : ℝ) ≤ A₁ * A₂ := by
    simpa using mul_le_mul hA₁ hA₂ zero_le_one (by linarith : (0 : ℝ) ≤ A₁)
  refine ⟨A₁ * A₂, hA, fun Q hQ y hy ↦ ⟨?_, ?_, ?_⟩⟩
  · intro w t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).1 w k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAI w y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AI w ≤ A₁ * A₂ :=
      le_trans (hA₁le w (mem_univ w)) (le_mul_of_one_le_right (by linarith) hA₂)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    have hb : ∀ j k, w (L w.1 k (y j)) ≤ Q ^ cMax c w.1 := fun j k ↦
      le_trans ((hy j).2.1 w hw k)
        (Real.rpow_le_rpow_of_exponent_le hQ (Finite.le_ciSup_of_le k le_rfl))
    have := hAF ⟨w, hw⟩ y (Q ^ cMax c w.1) (Real.rpow_nonneg (by linarith) _) hb t
    rw [← Real.rpow_natCast (Q ^ cMax c w.1) n, ← Real.rpow_mul (by linarith),
      mul_comm (cMax c w.1)] at this
    refine this.trans ?_
    have h0 : (0 : ℝ) ≤ Q ^ ((n : ℝ) * cMax c w.1) := Real.rpow_nonneg (by linarith) _
    have hle : AF ⟨w, hw⟩ ≤ A₁ * A₂ :=
      le_trans (hA₂le ⟨w, hw⟩ (mem_univ _)) (le_mul_of_one_le_left (by linarith) hA₁)
    exact mul_le_mul_of_nonneg_right hle h0
  · intro w hw t
    exact apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t
theorem prod_mul_rpow_pow {A Q : ℝ} (hQ : 0 < Q) {α : Type*} (s : Finset α) (f : α → ℝ)
    (m : α → ℕ) :
    ∏ a ∈ s, (A * Q ^ f a) ^ m a = A ^ (∑ a ∈ s, m a) * Q ^ (∑ a ∈ s, f a * m a) := by
  rw [Real.rpow_sum_of_pos hQ, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [mul_pow, ← Real.rpow_natCast (Q ^ f a) (m a), ← Real.rpow_mul hQ.le]
theorem exists_one_le_forall_mulHeight_plucker_le
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ y : Fin n → ι → K, LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
        Height.mulHeight (plucker n y)
          ≤ C * Q ^ ((n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
              + ∑ w ∈ S₀, cMax c w.1)) := by
  obtain ⟨A, hA1, hA⟩ := exists_one_le_forall_iSup_apply_plucker_le (c := c) hLinf hLfin
  have hA0 : (0 : ℝ) ≤ A := by linarith
  refine ⟨A ^ (Height.totalWeight K + #S₀), one_le_pow₀ hA1, fun Q hQ y hyli hy ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨hinf, hfin, hout⟩ := hA Q hQ y hy
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have hIsup : ∀ w : InfinitePlace K,
      (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) := fun w ↦
    Real.iSup_le (hinf w) (by positivity)
  have hFsup : ∀ w ∈ S₀, (⨆ t, w (plucker n y t)) ≤ A * Q ^ ((n : ℝ) * cMax c w.1) :=
    fun w hw ↦ Real.iSup_le (hfin w hw) (by positivity)
  have hOsup : ∀ w : FinitePlace K, w ∉ S₀ → (⨆ t, w (plucker n y t)) ≤ 1 :=
    fun w hw ↦ Real.iSup_le (hout w hw) zero_le_one
  rw [NumberField.mulHeight_eq hz]
  have h1 : (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_le_prod (fun w _ ↦ pow_nonneg (hnn w.1) _)
      fun w _ ↦ pow_le_pow_left₀ (hnn w.1) (hIsup w) _
  have h2 : (∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1) := by
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) hOsup
      (FinitePlace.hasFiniteMulSupport_iSup hz)) ?_
    exact Finset.prod_le_prod (fun w _ ↦ hnn w.1) fun w hw ↦ hFsup w hw
  have h3 : (0 : ℝ) ≤ ∏ᶠ w : FinitePlace K, ⨆ t, w (plucker n y t) :=
    finprod_nonneg fun w ↦ hnn w.1
  have h4 : (0 : ℝ) ≤ ∏ w : InfinitePlace K, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ w.mult :=
    Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _
  refine le_trans (mul_le_mul h1 h2 h3 h4) ?_
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (n : ℝ) * cMax c w.1)
      (fun w ↦ w.mult),
    show (∏ w ∈ S₀, A * Q ^ ((n : ℝ) * cMax c w.1))
        = ∏ w ∈ S₀, (A * Q ^ ((n : ℝ) * cMax c w.1)) ^ (fun _ : FinitePlace K ↦ 1) w from
      by simp,
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (n : ℝ) * cMax c w.1) (fun _ ↦ 1)]
  rw [mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine le_of_eq (congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_))
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring)
      (Finset.sum_congr rfl fun w _ ↦ by push_cast; ring)
omit [NumberField K] in
private theorem iSup_pos {ρ : Type*} [Finite ρ] {v : AbsoluteValue K ℝ} {a : ρ → K}
    (ha : a ≠ 0) : 0 < ⨆ t, v (a t) := by
  obtain ⟨t, ht⟩ := Function.ne_iff.mp ha
  exact lt_of_lt_of_le (v.pos ht) (Finite.le_ciSup_of_le t le_rfl)
theorem exists_pos_forall_mul_iSup_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ y : Fin n → ι → K,
      (∀ (w : InfinitePlace K) (s : Set.powersetCard ι n),
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t)) ^ w.mult
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult) ∧
      ∀ w ∈ S₀, ∀ s : Set.powersetCard ι n,
          plucker n (fun j i ↦ L w.1 i (y j)) s ≠ 0 →
          κ * (⨆ t, w (plucker n y t))
            ≤ Height.mulHeight (plucker n y)
                * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
  classical
  have hne : Nonempty (Set.powersetCard ι n) :=
    ⟨Set.powersetCard.omitOne hlk Classical.ofNonempty⟩
  set N : ℝ := (Fintype.card (Set.powersetCard ι n) : ℝ) ^ Height.totalWeight K with hNdef
  have hN0 : 0 < N := pow_pos (by exact_mod_cast Fintype.card_pos) _
  set κI : InfinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t)) ^ p.1.mult
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκIdef
  set κF : FinitePlace K × Set.powersetCard ι n → ℝ := fun p ↦
    (⨆ t, p.1 (wedgeFormCoeff (L p.1.1) n p.2 t))
      / (N * Height.mulHeight (wedgeFormCoeff (L p.1.1) n p.2)) with hκFdef
  have hposI : ∀ p : InfinitePlace K × Set.powersetCard ι n, 0 < κI p := fun p ↦
    div_pos (pow_pos (iSup_pos (wedgeCoeff_ne_zero (hLinf p.1) p.2)) _)
      (mul_pos hN0 (Height.mulHeight_pos _))
  have hposF : ∀ p ∈ S₀ ×ˢ (univ : Finset (Set.powersetCard ι n)), 0 < κF p := by
    intro p hp
    rw [Finset.mem_product] at hp
    exact div_pos (iSup_pos (wedgeCoeff_ne_zero (hLfin p.1 hp.1) p.2))
      (mul_pos hN0 (Height.mulHeight_pos _))
  obtain ⟨κ₁, hκ₁, hκ₁le⟩ := Finset.exists_pos_forall_le univ κI fun p _ ↦ hposI p
  obtain ⟨κ₂, hκ₂, hκ₂le⟩ := Finset.exists_pos_forall_le (S₀ ×ˢ univ) κF hposF
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun y ↦ ⟨fun w s hD ↦ ?_, fun w hw s hD ↦ ?_⟩⟩
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := InfinitePlace.iSup_mul_iSup_pow_mult_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [mul_pow, hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ (⨆ t, w (plucker n y t)) ^ w.mult :=
      pow_nonneg (Real.iSup_nonneg fun t ↦ w.1.nonneg _) _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t)) ^ w.mult
        ≤ ((⨆ t, w (a t)) ^ w.mult / (N * Height.mulHeight a))
            * (⨆ t, w (plucker n y t)) ^ w.mult :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_left _ _) (hκ₁le (w, s) (mem_univ _))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) ^ w.mult := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))
  · set a := wedgeFormCoeff (L w.1) n s with hadef
    have hDz : (∑ t, a t * plucker n y t) = plucker n (fun j i ↦ L w.1 i (y j)) s := by
      rw [plucker_pi_apply, wedgeForms_eq_sum]
    have key := FinitePlace.iSup_mul_iSup_le w a (plucker n y) (by rw [hDz]; exact hD)
    rw [hDz] at key
    have hHa : 0 < Height.mulHeight a := Height.mulHeight_pos _
    have hzn : (0 : ℝ) ≤ ⨆ t, w (plucker n y t) := Real.iSup_nonneg fun t ↦ w.1.nonneg _
    calc min κ₁ κ₂ * (⨆ t, w (plucker n y t))
        ≤ ((⨆ t, w (a t)) / (N * Height.mulHeight a)) * (⨆ t, w (plucker n y t)) :=
          mul_le_mul_of_nonneg_right
            (le_trans (min_le_right _ _)
              (hκ₂le (w, s) (Finset.mem_product.mpr ⟨hw, mem_univ _⟩))) hzn
      _ ≤ Height.mulHeight (plucker n y)
            * w (plucker n (fun j i ↦ L w.1 i (y j)) s) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hN0 hHa)]
          exact le_trans key (le_of_eq (by ring))
def weightAt (S₀ : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ)
    (k : AbsoluteValue K ℝ → ι) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * c v.1 (k v.1) + ∑ v ∈ S₀, c v.1 (k v.1)
omit [Nonempty ι] in
theorem prod_apply_plucker_pi_le (hlk : 1 + n = Fintype.card ι) {Q : ℝ} (hQ : 1 ≤ Q)
    {y : Fin n → ι → K} (hy : ∀ j, y j ∈ approxDomain S₀ L c Q)
    (k : AbsoluteValue K ℝ → ι) :
    (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
        * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1)))
      ≤ ((n.factorial : ℝ) ^ Height.totalWeight K)
          * Q ^ (approxWeight S₀ c - weightAt S₀ c k) := by
  classical
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hsum : ∀ (v : AbsoluteValue K ℝ) (i₀ : ι),
      ∑ i ∈ ((Set.powersetCard.omitOne hlk i₀ : Set.powersetCard ι n) : Finset ι), c v i
        = (∑ i, c v i) - c v i₀ := by
    intro v i₀
    rw [Set.powersetCard.coe_omitOne]
    have := Finset.sum_compl_add_sum ({i₀} : Finset ι) (fun i ↦ c v i)
    simp only [Finset.sum_singleton] at this
    linarith
  have hI : ∀ w : InfinitePlace K,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0]
    exact apply_plucker_pi_le w.1 (L w.1) y (fun i j ↦ (hy j).1 w i) _
  have hF : ∀ w ∈ S₀,
      w (plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)))
        ≤ (1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1)) := by
    intro w hw
    rw [← hsum w.1 (k w.1), Real.rpow_sum_of_pos hQ0, one_mul]
    exact apply_plucker_pi_le_of_isNonarchimedean (fun a b ↦ w.add_le a b) (L w.1) y
      (fun i ↦ Real.rpow_nonneg hQ0.le _) (fun i j ↦ (hy j).2.1 w hw i) _
  have h1 : (∏ w : InfinitePlace K, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          ((n.factorial : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ w.mult :=
    Finset.prod_le_prod (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j))
          (Set.powersetCard.omitOne hlk (k w.1))))
      ≤ ∏ w ∈ S₀,
          ((1 : ℝ) * Q ^ ((∑ i, c w.1 i) - c w.1 (k w.1))) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    exact Finset.prod_le_prod (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  refine le_trans (mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ ↦ w.1.nonneg _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)) (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ (∑ i, c w.1 i) - c w.1 (k w.1))
      (fun _ ↦ 1),
    one_pow, one_mul, mul_assoc, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K]
  · rw [approxWeight, weightAt]
    simp only [Nat.cast_one, mul_one]
    rw [show (∑ w : InfinitePlace K, ((∑ i, c w.1 i) - c w.1 (k w.1)) * (w.mult : ℝ))
          = (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, c w.1 i)
            - ∑ w : InfinitePlace K, (w.mult : ℝ) * c w.1 (k w.1) from by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by ring,
      show (∑ w ∈ S₀, ((∑ i, c w.1 i) - c w.1 (k w.1)))
          = (∑ w ∈ S₀, ∑ i, c w.1 i) - ∑ w ∈ S₀, c w.1 (k w.1) from
        Finset.sum_sub_distrib (fun w : FinitePlace K ↦ ∑ i, c w.1 i)
          (fun w : FinitePlace K ↦ c w.1 (k w.1))]
    ring
omit [Nonempty ι] in
theorem mulHeight_plucker_le_prod {Q : ℝ} {y : Fin n → ι → K} (hyli : LinearIndependent K y)
    (hy : ∀ j, y j ∈ approxDomain S₀ L c Q) :
    Height.mulHeight (plucker n y)
      ≤ (∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * ∏ w ∈ S₀, ⨆ t, w (plucker n y t) := by
  have hz : plucker n y ≠ 0 := plucker_ne_zero hyli
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  rw [NumberField.mulHeight_eq hz]
  refine mul_le_mul_of_nonneg_left ?_
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (hnn w.1) _)
  refine finprod_le_prod_of_le_one_outside S₀ (fun w ↦ hnn w.1) (fun w hw ↦ ?_)
    (FinitePlace.hasFiniteMulSupport_iSup hz)
  exact Real.iSup_le
    (fun t ↦ apply_plucker_le_one (fun a b ↦ w.add_le a b) (fun b i ↦ (hy b).2.2 w hw i) t)
    zero_le_one
theorem exists_pos_forall_prod_le (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {Q : ℝ} (y : Fin n → ι → K), LinearIndependent K y →
      (∀ j, y j ∈ approxDomain S₀ L c Q) →
      ∀ s : AbsoluteValue K ℝ → Set.powersetCard ι n,
        (∀ w : InfinitePlace K, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        (∀ w ∈ S₀, plucker n (fun j i ↦ L w.1 i (y j)) (s w.1) ≠ 0) →
        κ ^ (Fintype.card (InfinitePlace K) + #S₀) * Height.mulHeight (plucker n y)
          ≤ Height.mulHeight (plucker n y) ^ (Fintype.card (InfinitePlace K) + #S₀)
            * ((∏ w : InfinitePlace K,
                  w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
                * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
  obtain ⟨κ, hκ0, hκ⟩ := exists_pos_forall_mul_iSup_le hlk hLinf hLfin
  refine ⟨κ, hκ0, fun {Q} y hyli hy s hsI hsF ↦ ?_⟩
  obtain ⟨hI, hF⟩ := hκ y
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH0 : 0 < H := Height.mulHeight_pos _
  have hnn : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ⨆ t, v (plucker n y t) :=
    fun v ↦ Real.iSup_nonneg fun t ↦ v.nonneg _
  have h1 : (∏ w : InfinitePlace K, κ * (⨆ t, w (plucker n y t)) ^ w.mult)
      ≤ ∏ w : InfinitePlace K,
          H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult :=
    Finset.prod_le_prod (fun w _ ↦ mul_nonneg hκ0.le (pow_nonneg (hnn w.1) _))
      fun w _ ↦ hI w (s w.1) (hsI w)
  have h2 : (∏ w ∈ S₀, κ * ⨆ t, w (plucker n y t))
      ≤ ∏ w ∈ S₀, H * w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) :=
    Finset.prod_le_prod (fun w _ ↦ mul_nonneg hκ0.le (hnn w.1))
      fun w hw ↦ hF w hw (s w.1) (hsF w hw)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at h2
  have hmul := mul_le_mul h1 h2
    (mul_nonneg (pow_nonneg hκ0.le _) (Finset.prod_nonneg fun w _ ↦ hnn w.1))
    (mul_nonneg (pow_nonneg hH0.le _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (w.1.nonneg _) _))
  have hHle := mulHeight_plucker_le_prod (c := c) hyli hy
  calc κ ^ (Fintype.card (InfinitePlace K) + #S₀) * H
      ≤ κ ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
              * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) :=
        mul_le_mul_of_nonneg_left hHle (pow_nonneg hκ0.le _)
    _ = (κ ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K, (⨆ t, w (plucker n y t)) ^ w.mult)
          * (κ ^ #S₀ * ∏ w ∈ S₀, ⨆ t, w (plucker n y t)) := by rw [pow_add]; ring
    _ ≤ (H ^ Fintype.card (InfinitePlace K)
            * ∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
          * (H ^ #S₀ * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := hmul
    _ = H ^ (Fintype.card (InfinitePlace K) + #S₀)
          * ((∏ w : InfinitePlace K,
                w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1)) ^ w.mult)
              * ∏ w ∈ S₀, w (plucker n (fun j i ↦ L w.1 i (y j)) (s w.1))) := by
        rw [pow_add]; ring
end NumberField
end
end

-- DiophantineApproximation.ExceptionalSubspace
section
noncomputable section
open Finset Module exteriorPower Matrix Real NumberField Height
def Module.Dual.vec {K ι : Type*} [Field K] [DecidableEq ι]
    (f : Dual K (ι → K)) : ι → K := fun j ↦ f (Pi.single j 1)
theorem Module.Dual.vec_dotProduct {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (f : Dual K (ι → K)) (x : ι → K) : f.vec ⬝ᵥ x = f x := by
  rw [Module.Dual.apply_eq_sum f x, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
theorem exists_smul_eq_of_forall_dotProduct_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {ζ ζ' : ι → K} (hζ' : ζ' ≠ 0)
    (h : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 → ζ ⬝ᵥ x = 0) : ∃ μ : K, ζ = μ • ζ' := by
  classical
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hζ'
  rw [Pi.zero_apply] at hj
  refine ⟨ζ j / ζ' j, _root_.funext fun i ↦ ?_⟩
  have hx : ζ' ⬝ᵥ (ζ' j • Pi.single i 1 - ζ' i • Pi.single j (1 : K)) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single]
    ring
  have hy := h _ hx
  rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_single, dotProduct_single] at hy
  simp only [smul_eq_mul, mul_one] at hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination hy
theorem NumberField.exists_smul_apply_le_one {K : Type*} [Field K] [NumberField K]
    {ι : Type*} [Finite ι] (ζ : ι → K) :
    ∃ lam : K, lam ≠ 0 ∧ ∀ (w : FinitePlace K) (i : ι), w (lam * ζ i) ≤ 1 := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) ζ
  refine ⟨algebraMap (RingOfIntegers K) K (b : RingOfIntegers K), ?_, fun w i ↦ ?_⟩
  · simp [nonZeroDivisors.coe_ne_zero b]
  · obtain ⟨a, ha⟩ := hb i
    have : algebraMap (RingOfIntegers K) K (b : RingOfIntegers K) * ζ i
        = algebraMap (RingOfIntegers K) K a := by
      rw [ha, Algebra.smul_def]
    rw [this]
    exact FinitePlace.apply_le_one w a
namespace AbsoluteValue
variable {K ι : Type*} [Field K]
theorem apply_sum_le_of_le (v : AbsoluteValue K ℝ) (T : Finset ι) (f : ι → K) {b : ℝ}
    (hb : ∀ i ∈ T, v (f i) ≤ b) : v (∑ i ∈ T, f i) ≤ (#T : ℝ) * b := by
  calc v (∑ i ∈ T, f i) ≤ ∑ i ∈ T, v (f i) := v.sum_le _ _
    _ ≤ ∑ _i ∈ T, b := Finset.sum_le_sum hb
    _ = (#T : ℝ) * b := by rw [Finset.sum_const, nsmul_eq_mul]
theorem apply_sum_le_of_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (T : Finset ι) (f : ι → K) {b : ℝ} (hb0 : 0 ≤ b) (hb : ∀ i ∈ T, v (f i) ≤ b) :
    v (∑ i ∈ T, f i) ≤ b :=
  Finset.sum_induction f (fun t ↦ v t ≤ b) (fun p q hp hq ↦ (hv p q).trans (max_le hp hq))
    (by simpa using hb0) hb
end AbsoluteValue
namespace NumberField
variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {S₀ : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ}
omit [Fintype ι] in
theorem one_le_mul_rpow_weightAt {Q : ℝ} (hQ : 1 ≤ Q) {D : K} (hD : D ≠ 0) {A : ℝ} (hA : 1 ≤ A)
    {k : AbsoluteValue K ℝ → ι}
    (hI : ∀ w : InfinitePlace K, w D ≤ A * Q ^ c w.1 (k w.1))
    (hF : ∀ w ∈ S₀, w D ≤ A * Q ^ c w.1 (k w.1))
    (hO : ∀ w : FinitePlace K, w ∉ S₀ → w D ≤ 1) :
    (1 : ℝ) ≤ A ^ (Height.totalWeight K + #S₀) * Q ^ weightAt S₀ c k := by
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hpf := NumberField.prod_abs_eq_one hD
  have h1 : (∏ w : InfinitePlace K, w D ^ w.mult)
      ≤ ∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult :=
    Finset.prod_le_prod (fun w _ ↦ pow_nonneg (w.1.nonneg _) _)
      fun w _ ↦ pow_le_pow_left₀ (w.1.nonneg _) (hI w) _
  have h2 : (∏ᶠ w : FinitePlace K, w D)
      ≤ ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    simp only [pow_one]
    refine le_trans (finprod_le_prod_of_le_one_outside S₀ (fun w ↦ w.1.nonneg _) hO
      (FinitePlace.hasFiniteMulSupport hD)) ?_
    exact Finset.prod_le_prod (fun w _ ↦ w.1.nonneg _) fun w hw ↦ hF w hw
  have h3 : (1 : ℝ) ≤ (∏ w : InfinitePlace K, (A * Q ^ c w.1 (k w.1)) ^ w.mult)
      * ∏ w ∈ S₀, (A * Q ^ c w.1 (k w.1)) ^ (fun _ ↦ 1 : FinitePlace K → ℕ) w := by
    rw [← hpf]
    exact mul_le_mul h1 h2 (finprod_nonneg fun w ↦ w.1.nonneg _)
      (Finset.prod_nonneg fun w _ ↦ pow_nonneg (by positivity) _)
  refine le_trans h3 (le_of_eq ?_)
  rw [prod_mul_rpow_pow hQ0 univ (fun w : InfinitePlace K ↦ c w.1 (k w.1)) (fun w ↦ w.mult),
    prod_mul_rpow_pow hQ0 S₀ (fun w : FinitePlace K ↦ c w.1 (k w.1)) (fun _ ↦ 1),
    mul_mul_mul_comm, ← pow_add, ← Real.rpow_add hQ0]
  refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_)
  · rw [← NumberField.totalWeight_eq_sum_mult K, Finset.sum_const, smul_eq_mul, mul_one]
  · rw [weightAt]
    simp only [Nat.cast_one, mul_one]
    exact congrArg₂ _ (Finset.sum_congr rfl fun w _ ↦ by ring) rfl
variable {n : ℕ} [LinearOrder ι]
omit [NumberField K] in
theorem mem_span_vec_of_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hyli : LinearIndependent K y) (hyspan : Submodule.span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) {ζ : ι → K} (hker : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0)
    {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l) (T : Finset ι)
    (hT : ∀ i, i ∈ T ↔
      plucker n (fun j i' ↦ l i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0) :
    ζ ∈ Submodule.span K (Set.range fun i : {i : ι // i ∈ T} ↦ (l i.1).vec) := by
  classical
  have hinj : Function.Injective (LinearMap.pi l) := by
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hl
    exact fun x x' hx ↦ _root_.funext fun i ↦ by
      rw [← he x i, ← he x' i]
      exact congrArg (e i) hx
  have hy'li : LinearIndependent K (fun j i' ↦ l i' (y j)) := by
    have : (fun j ↦ (fun i' ↦ l i' (y j))) = (LinearMap.pi l) ∘ y := rfl
    rw [this]
    exact hyli.map' (LinearMap.pi l) (LinearMap.ker_eq_bot.mpr hinj)
  obtain ⟨d, hd0, hdker, hdsupp⟩ := Submodule.exists_normal hy'li rfl hlk
  set ζ' : ι → K := ∑ i, d i • (l i).vec with hζ'def
  have hζ'dot : ∀ x : ι → K, ζ' ⬝ᵥ x = d ⬝ᵥ (LinearMap.pi l x) := by
    intro x
    rw [hζ'def, _root_.sum_dotProduct, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
      rfl
  have hmapV : Submodule.span K (Set.range (fun j i' ↦ l i' (y j) : Fin n → ι → K))
      = Submodule.map (LinearMap.pi l) V := by
    rw [← hyspan, ← Submodule.span_image, ← Set.range_comp]
    rfl
  have hker' : ∀ x : ι → K, ζ' ⬝ᵥ x = 0 ↔ x ∈ V := by
    intro x
    rw [hζ'dot, ← hdker, hmapV]
    constructor
    · rintro ⟨z, hz, hzx⟩
      rwa [hinj hzx] at hz
    · exact fun hx ↦ ⟨x, hx, rfl⟩
  have hζ'0 : ζ' ≠ 0 := by
    intro h
    have hV : V = ⊤ := by
      refine eq_top_iff.mpr fun x _ ↦ (hker' x).mp ?_
      rw [h]
      simp
    have h1 : Module.finrank K V = n := by
      rw [← hyspan]
      exact (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
    rw [hV, finrank_top, finrank_fintype_fun_eq_card] at h1
    omega
  obtain ⟨μ, hμ⟩ := exists_smul_eq_of_forall_dotProduct_eq_zero hζ'0
    fun x hx ↦ (hker x).mp ((hker' x).mp hx)
  refine (Submodule.mem_span_range_iff_exists_fun K).mpr ⟨fun i ↦ μ * d i.1, ?_⟩
  rw [hμ, hζ'def, Finset.smul_sum]
  rw [Finset.sum_coe_sort T (fun i ↦ (μ * d i) • (l i).vec)]
  refine (Finset.sum_subset (Finset.subset_univ T) fun i _ hi ↦ ?_).trans
    (Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul])
  rw [(hdsupp i).mp (not_not.mp (fun hc ↦ hi ((hT i).mpr hc))), mul_zero, zero_smul]
variable [Nonempty ι] {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
def patternSpace (S₀ : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι)) :
    Submodule K (ι → K) :=
  (⨅ w : InfinitePlace K,
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.1 w} ↦ (L w.1 i.1).vec))
    ⊓ ⨅ w : {w : FinitePlace K // w ∈ S₀},
      Submodule.span K (Set.range fun i : {i : ι // i ∈ p.2 w} ↦ (L w.1.1 i.1).vec)
theorem exists_one_le_forall_apply_dotProduct_le
    (p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι))
    {ζ : ι → K} (hζ : ζ ∈ patternSpace S₀ L p) :
    ∃ A : ℝ, 1 ≤ A ∧
      (∀ (w : InfinitePlace K) (x : ι → K) (b : ℝ), 0 ≤ b →
        (∀ i ∈ p.1 w, w (L w.1 i x) ≤ b) → w (ζ ⬝ᵥ x) ≤ A * b) ∧
      ∀ (w : {w : FinitePlace K // w ∈ S₀}) (x : ι → K) (b : ℝ), 0 ≤ b →
        (∀ i ∈ p.2 w, w.1.1 (L w.1.1 i x) ≤ b) → w.1.1 (ζ ⬝ᵥ x) ≤ A * b := by
  classical
  choose βI hβI using fun w : InfinitePlace K ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (Submodule.mem_iInf _ |>.mp hζ.1 w)
  choose βF hβF using fun w : {w : FinitePlace K // w ∈ S₀} ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (Submodule.mem_iInf _ |>.mp hζ.2 w)
  obtain ⟨A₁, hA₁, hA₁le⟩ := Finset.exists_one_le_forall_le
    (univ : Finset ((w : InfinitePlace K) × {i : ι // i ∈ p.1 w}))
    fun q ↦ q.1 (βI q.1 q.2)
  obtain ⟨A₂, hA₂, hA₂le⟩ := Finset.exists_one_le_forall_le
    (univ : Finset ((w : {w : FinitePlace K // w ∈ S₀}) × {i : ι // i ∈ p.2 w}))
    fun q ↦ q.1.1.1 (βF q.1 q.2)
  have hdotI : ∀ (w : InfinitePlace K) (x : ι → K),
      ζ ⬝ᵥ x = ∑ i : {i : ι // i ∈ p.1 w}, βI w i * L w.1 i.1 x := by
    intro w x
    rw [← hβI w, _root_.sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
  have hdotF : ∀ (w : {w : FinitePlace K // w ∈ S₀}) (x : ι → K),
      ζ ⬝ᵥ x = ∑ i : {i : ι // i ∈ p.2 w}, βF w i * L w.1.1 i.1 x := by
    intro w x
    rw [← hβF w, _root_.sum_dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_dotProduct, smul_eq_mul, Module.Dual.vec_dotProduct]
  have hcard1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero
  have hA₁0 : (0 : ℝ) ≤ A₁ := by linarith
  have hA₂0 : (0 : ℝ) ≤ A₂ := by linarith
  have hprod : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * (A₁ * A₂) := by
    have h12 : (1 : ℝ) ≤ A₁ * A₂ := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ A₁ * A₂ := mul_le_mul hA₁ hA₂ zero_le_one hA₁0
    calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
      _ ≤ (Fintype.card ι : ℝ) * (A₁ * A₂) :=
        mul_le_mul hcard1 h12 zero_le_one (by linarith)
  refine ⟨(Fintype.card ι : ℝ) * (A₁ * A₂), hprod, fun w x b hb hx ↦ ?_, fun w x b hb hx ↦ ?_⟩
  · rw [hdotI w x]
    refine le_trans (AbsoluteValue.apply_sum_le_of_le w.1 _ _ (b := A₁ * b) fun i _ ↦ ?_) ?_
    · rw [map_mul]
      exact mul_le_mul (hA₁le ⟨w, i⟩ (mem_univ _)) (hx i.1 i.2) (w.1.nonneg _) hA₁0
    · have hcard : ((#(univ : Finset {i : ι // i ∈ p.1 w}) : ℝ)) ≤ (Fintype.card ι : ℝ) := by
        rw [Finset.card_univ, Fintype.card_coe]
        exact_mod_cast Finset.card_le_univ (p.1 w)
      have h3 : (#(univ : Finset {i : ι // i ∈ p.1 w}) : ℝ) * A₁
          ≤ (Fintype.card ι : ℝ) * (A₁ * A₂) :=
        le_trans (mul_le_mul_of_nonneg_right hcard hA₁0)
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hA₁0 hA₂) (Nat.cast_nonneg _))
      calc (#(univ : Finset {i : ι // i ∈ p.1 w}) : ℝ) * (A₁ * b)
          = ((#(univ : Finset {i : ι // i ∈ p.1 w}) : ℝ) * A₁) * b := by ring
        _ ≤ ((Fintype.card ι : ℝ) * (A₁ * A₂)) * b := mul_le_mul_of_nonneg_right h3 hb
  · rw [hdotF w x]
    refine le_trans (AbsoluteValue.apply_sum_le_of_le_of_isNonarchimedean
      (fun a b' ↦ w.1.add_le a b') _ _ (b := A₂ * b) (mul_nonneg hA₂0 hb) fun i _ ↦ ?_) ?_
    · rw [map_mul]
      exact mul_le_mul (hA₂le ⟨w, i⟩ (mem_univ _)) (hx i.1 i.2) (w.1.1.nonneg _) hA₂0
    · have h3 : A₂ ≤ (Fintype.card ι : ℝ) * (A₁ * A₂) := by
        calc A₂ = 1 * A₂ := (one_mul _).symm
          _ ≤ ((Fintype.card ι : ℝ) * A₁) * A₂ :=
            mul_le_mul_of_nonneg_right
              (le_trans hcard1 (le_mul_of_one_le_right (by linarith) hA₁)) hA₂0
          _ = (Fintype.card ι : ℝ) * (A₁ * A₂) := by ring
      exact mul_le_mul_of_nonneg_right h3 hb
theorem exists_finite_forall_mem_of_weightAt_lt {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ : ℝ), 𝒲.Finite ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
      ∀ y : Fin n → ι → K, LinearIndependent K y →
        (∀ j, y j ∈ approxDomain S₀ L c Q) →
        ∀ k : AbsoluteValue K ℝ → ι,
          (∀ (w : InfinitePlace K) (i : ι),
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          (∀ w ∈ S₀, ∀ i : ι,
             plucker n (fun j i' ↦ L w.1 i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 →
             c w.1 i ≤ c w.1 (k w.1)) →
          weightAt S₀ c k < -ε / 4 →
          Submodule.span K (Set.range y) ∈ 𝒲 := by
  classical
  have hchoice : ∀ p : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι),
      ∃ (ζ : ι → K) (A : ℝ), 1 ≤ A ∧
      ((∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0) →
        (ζ ≠ 0 ∧ (∀ (w : FinitePlace K) (i : ι), w (ζ i) ≤ 1) ∧
          (∀ (w : InfinitePlace K) (x : ι → K) (b : ℝ), 0 ≤ b →
             (∀ i ∈ p.1 w, w (L w.1 i x) ≤ b) → w (ζ ⬝ᵥ x) ≤ A * b) ∧
          ∀ (w : {w : FinitePlace K // w ∈ S₀}) (x : ι → K) (b : ℝ), 0 ≤ b →
             (∀ i ∈ p.2 w, w.1.1 (L w.1.1 i x) ≤ b) → w.1.1 (ζ ⬝ᵥ x) ≤ A * b)) := by
    intro p
    by_cases h : ∃ ξ ∈ patternSpace S₀ L p, ξ ≠ 0
    · obtain ⟨ξ, hξU, hξ0⟩ := h
      obtain ⟨lam, hlam0, hlam⟩ := NumberField.exists_smul_apply_le_one ξ
      have hζU : lam • ξ ∈ patternSpace S₀ L p := Submodule.smul_mem _ _ hξU
      obtain ⟨A, hA1, hAI, hAF⟩ := exists_one_le_forall_apply_dotProduct_le p hζU
      exact ⟨lam • ξ, A, hA1, fun _ ↦ ⟨smul_ne_zero hlam0 hξ0,
        fun w i ↦ by simpa [Pi.smul_apply, smul_eq_mul] using hlam w i, hAI, hAF⟩⟩
    · exact ⟨0, 1, le_rfl, fun hc ↦ absurd hc h⟩
  choose ζ A hA1 hdata using hchoice
  obtain ⟨A₀, hA₀1, hA₀⟩ := Finset.exists_one_le_forall_le univ A
  set m : ℕ := Height.totalWeight K + #S₀ with hm
  refine ⟨Set.range fun p ↦ LinearMap.ker (Module.piEquiv ι K K (ζ p)),
    4 * (m : ℝ) * Real.log A₀ + 1, Set.finite_range _, ?_⟩
  intro Q hQ hQlarge y hyli hy k hkI hkF hbad
  have hQ0 : (0 : ℝ) < Q := by linarith
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  set p₀ : (InfinitePlace K → Finset ι) × ({w : FinitePlace K // w ∈ S₀} → Finset ι) :=
    (fun w ↦ T w.1, fun w ↦ T w.1.1) with hp₀
  obtain ⟨ζQ, hζQ0, hζQker, -⟩ := Submodule.exists_normal hyli rfl hlk
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  have hζQU : ζQ ∈ patternSpace S₀ L p₀ := by
    refine ⟨Submodule.mem_iInf _ |>.mpr fun w ↦ ?_, Submodule.mem_iInf _ |>.mpr fun w ↦ ?_⟩
    · exact mem_span_vec_of_normal hyli rfl hlk hζQker (hLinf w) (T w.1) (hmemT w.1)
    · exact mem_span_vec_of_normal hyli rfl hlk hζQker (hLfin w.1 w.2) (T w.1.1) (hmemT w.1.1)
  obtain ⟨hζ0, hζint, hζI, hζF⟩ := hdata p₀ ⟨ζQ, hζQU, hζQ0⟩
  have hvanish : ∀ j, ζ p₀ ⬝ᵥ y j = 0 := by
    intro j
    by_contra hne
    have hI : ∀ w : InfinitePlace K, w (ζ p₀ ⬝ᵥ y j) ≤ A₀ * Q ^ c w.1 (k w.1) := by
      intro w
      refine le_trans (hζI w (y j) (Q ^ c w.1 (k w.1))
        (Real.rpow_nonneg hQ0.le _) fun i hi ↦ ?_) ?_
      · exact le_trans ((hy j).1 w i)
          (Real.rpow_le_rpow_of_exponent_le hQ (hkI w i ((hmemT w.1 i).mp hi)))
      · exact mul_le_mul_of_nonneg_right (hA₀ p₀ (mem_univ _)) (Real.rpow_nonneg hQ0.le _)
    have hF : ∀ w ∈ S₀, w (ζ p₀ ⬝ᵥ y j) ≤ A₀ * Q ^ c w.1 (k w.1) := by
      intro w hw
      refine le_trans (hζF ⟨w, hw⟩ (y j) (Q ^ c w.1 (k w.1))
        (Real.rpow_nonneg hQ0.le _) fun i hi ↦ ?_) ?_
      · exact le_trans ((hy j).2.1 w hw i)
          (Real.rpow_le_rpow_of_exponent_le hQ (hkF w hw i ((hmemT w.1 i).mp hi)))
      · exact mul_le_mul_of_nonneg_right (hA₀ p₀ (mem_univ _)) (Real.rpow_nonneg hQ0.le _)
    have hO : ∀ w : FinitePlace K, w ∉ S₀ → w (ζ p₀ ⬝ᵥ y j) ≤ 1 := by
      intro w hw
      rw [dotProduct]
      refine AbsoluteValue.apply_sum_le_of_le_of_isNonarchimedean (fun a b ↦ w.add_le a b)
        univ _ zero_le_one fun i _ ↦ ?_
      rw [map_mul]
      have hmul := mul_le_mul (hζint w i) ((hy j).2.2 w hw i) (w.1.nonneg _) zero_le_one
      rwa [one_mul] at hmul
    have hone := one_le_mul_rpow_weightAt (c := c) hQ hne hA₀1 hI hF hO
    have hstep : Q ^ weightAt S₀ c k ≤ Q ^ (-ε / 4) :=
      Real.rpow_le_rpow_of_exponent_le hQ hbad.le
    have hApos : (0 : ℝ) < (A₀ : ℝ) ^ m := pow_pos (by linarith) _
    have h2 : (1 : ℝ) ≤ A₀ ^ m * Q ^ (-ε / 4) :=
      le_trans hone (mul_le_mul_of_nonneg_left hstep hApos.le)
    have h3 : Q ^ (ε / 4) ≤ A₀ ^ m := by
      rw [show (-ε / 4 : ℝ) = -(ε / 4) by ring, Real.rpow_neg hQ0.le] at h2
      have hp : (0 : ℝ) < Q ^ (ε / 4) := Real.rpow_pos_of_pos hQ0 _
      have hmul := mul_le_mul_of_nonneg_right h2 hp.le
      rwa [one_mul, mul_assoc, inv_mul_cancel₀ hp.ne', mul_one] at hmul
    have h4 : (ε / 4) * Real.log Q ≤ (m : ℝ) * Real.log A₀ := by
      have := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (ε / 4)) h3
      rwa [Real.log_rpow hQ0, Real.log_pow] at this
    have hlogA : (0 : ℝ) ≤ Real.log A₀ := Real.log_nonneg hA₀1
    have h5 : (4 * (m : ℝ) * Real.log A₀ + 1) / ε ≤ Real.log Q := hQlarge
    rw [div_le_iff₀ hε] at h5
    nlinarith
  have hVrank : Module.finrank K (Submodule.span K (Set.range y)) = n :=
    (finrank_span_eq_card hyli).trans (Fintype.card_fin n)
  have hle : Submodule.span K (Set.range y) ≤ LinearMap.ker (Module.piEquiv ι K K (ζ p₀)) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    have := hvanish j
    rw [dotProduct_comm] at this
    simpa [dotProduct] using this
  have hlt : Module.finrank K (LinearMap.ker (Module.piEquiv ι K K (ζ p₀))) < Fintype.card ι := by
    have hne : Module.piEquiv ι K K (ζ p₀) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr hζ0
    have := Submodule.finrank_lt (K := K) (V := ι → K)
      (s := LinearMap.ker (Module.piEquiv ι K K (ζ p₀))) (by rwa [Ne, LinearMap.ker_eq_top])
    rwa [finrank_fintype_fun_eq_card] at this
  exact ⟨p₀, (Submodule.eq_of_le_of_finrank_le hle (by rw [hVrank]; omega)).symm⟩
omit [NumberField K] [Nonempty ι] in
theorem _root_.Set.powersetCard.omitOne_surjective {n : ℕ} (hlk : 1 + n = Fintype.card ι) :
    Function.Surjective (Set.powersetCard.omitOne (ι := ι) hlk) := fun s ↦
  ⟨Set.powersetCard.ofSingleton.symm (Set.powersetCard.compl hlk s), by
    rw [Set.powersetCard.omitOne, Equiv.apply_symm_apply, Equiv.symm_apply_apply]⟩
theorem exists_finite_forall_logHeight_approxSpan {n : ℕ} (hlk : 1 + n = Fintype.card ι)
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ S₀, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight S₀ c ≤ -ε / 2) :
    ∃ (𝒲 : Set (Submodule K (ι → K))) (C₄ C₅ C₆ : ℝ), 𝒲.Finite ∧
      ∀ Q : ℝ, 1 ≤ Q → C₄ / ε ≤ Real.log Q →
        Module.finrank K (approxSpan S₀ L c Q) = n →
          approxSpan S₀ L c Q ∈ 𝒲 ∨
            (ε * Real.log Q / (4 * (Fintype.card (InfinitePlace K) + #S₀ : ℕ))
                  - C₅ ≤ (approxSpan S₀ L c Q).logHeight ∧
              (approxSpan S₀ L c Q).logHeight
                ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
                    + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + C₆) := by
  classical
  obtain ⟨𝒲, C₄, h𝒲fin, hexc⟩ := exists_finite_forall_mem_of_weightAt_lt (c := c) hlk hLinf hLfin hε
  obtain ⟨C₆, hC₆1, hC₆⟩ := exists_one_le_forall_mulHeight_plucker_le (c := c) hLinf hLfin
  obtain ⟨κ, hκ0, hκ⟩ := exists_pos_forall_prod_le (c := c) hlk hLinf hLfin
  set NS : ℕ := Fintype.card (InfinitePlace K) + #S₀ with hNS
  have hNS1 : 1 ≤ NS := by
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    omega
  refine ⟨𝒲, C₄, |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial|, Real.log C₆, h𝒲fin, ?_⟩
  intro Q hQ hQlarge hrank
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain S₀ L c Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan S₀ L c Q := hyspan
  have hHeq : (approxSpan S₀ L c Q).logHeight = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  set H := Height.mulHeight (plucker n y) with hHdef
  have hH1 : 1 ≤ H := Height.one_le_mulHeight _
  have hH0 : (0 : ℝ) < H := by linarith
  have hupper : (approxSpan S₀ L c Q).logHeight
      ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax c w.1
          + ∑ w ∈ S₀, cMax c w.1) * Real.log Q + Real.log C₆ := by
    rw [hHeq]
    refine le_trans (Real.log_le_log hH0 (hC₆ Q hQ y hyli hymem)) (le_of_eq ?_)
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hQ0]
    ring
  set T : AbsoluteValue K ℝ → Finset ι := fun v ↦
    univ.filter fun i ↦ plucker n (fun j i' ↦ L v i' (y j))
      (Set.powersetCard.omitOne hlk i) ≠ 0 with hT
  have hmemT : ∀ (v : AbsoluteValue K ℝ) (i : ι), i ∈ T v ↔
      plucker n (fun j i' ↦ L v i' (y j)) (Set.powersetCard.omitOne hlk i) ≠ 0 := by
    intro v i
    rw [hT]
    simp
  have hTne : ∀ v : AbsoluteValue K ℝ, LinearIndependent K (L v) → (T v).Nonempty := by
    intro v hv
    obtain ⟨e, he⟩ := LinearMap.exists_inverse_forms hv
    have hinj : Function.Injective (LinearMap.pi (L v)) := fun x x' hx ↦
      _root_.funext fun i ↦ by rw [← he x i, ← he x' i]; exact congrArg (e i) hx
    have hy'li : LinearIndependent K (fun j i' ↦ L v i' (y j)) := by
      have hcomp : (fun j ↦ (fun i' ↦ L v i' (y j))) = (LinearMap.pi (L v)) ∘ y := rfl
      rw [hcomp]
      exact hyli.map' (LinearMap.pi (L v)) (LinearMap.ker_eq_bot.mpr hinj)
    obtain ⟨s, hs⟩ := Function.ne_iff.mp (plucker_ne_zero hy'li)
    obtain ⟨i, rfl⟩ := Set.powersetCard.omitOne_surjective hlk s
    exact ⟨i, (hmemT v i).mpr (by simpa using hs)⟩
  have hex : ∀ v : AbsoluteValue K ℝ, ∃ i : ι,
      ((T v).Nonempty → i ∈ T v) ∧ ∀ i' ∈ T v, c v i' ≤ c v i := by
    intro v
    by_cases h : (T v).Nonempty
    · obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (T v) (c v) h
      exact ⟨i, fun _ ↦ hi, hmax⟩
    · exact ⟨Classical.ofNonempty, fun hc ↦ absurd hc h, fun i' hi' ↦ absurd ⟨i', hi'⟩ h⟩
  choose k hkmem hkmax using hex
  rcases lt_or_ge (weightAt S₀ c k) (-ε / 4) with hbad | hgood
  · exact Or.inl (hVeq ▸ hexc Q hQ hQlarge y hyli hymem k
      (fun w i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi))
      (fun w _ i hi ↦ hkmax w.1 i ((hmemT w.1 i).mpr hi)) hbad)
  · refine Or.inr ⟨?_, hupper⟩
    have hsI : ∀ w : InfinitePlace K,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLinf w)))
    have hsF : ∀ w ∈ S₀,
        plucker n (fun j i ↦ L w.1 i (y j)) (Set.powersetCard.omitOne hlk (k w.1)) ≠ 0 :=
      fun w hw ↦ (hmemT w.1 (k w.1)).mp (hkmem w.1 (hTne w.1 (hLfin w hw)))
    have hlow := hκ y hyli hymem (fun v ↦ Set.powersetCard.omitOne hlk (k v)) hsI hsF
    have hup := prod_apply_plucker_pi_le (c := c) hlk hQ hymem k
    have hchain : κ ^ NS * H
        ≤ H ^ NS * ((n.factorial : ℝ) ^ Height.totalWeight K * Q ^ (-ε / 4)) := by
      refine le_trans hlow (mul_le_mul_of_nonneg_left (le_trans hup ?_) (pow_nonneg hH0.le _))
      refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hQ ?_) (by positivity)
      linarith
    have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hlog := Real.log_le_log (by positivity) hchain
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hQ0] at hlog
    have hLH : (0 : ℝ) ≤ Real.log H := Real.log_nonneg hH1
    have hLn : (0 : ℝ) ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfac
    have hNSr : (1 : ℝ) ≤ (NS : ℝ) := by exact_mod_cast hNS1
    set C₅ := |(NS : ℝ) * Real.log κ⁻¹
      + (Height.totalWeight K : ℝ) * Real.log n.factorial| with hC₅def
    have hC₅ : (NS : ℝ) * (-Real.log κ)
        + (Height.totalWeight K : ℝ) * Real.log n.factorial ≤ C₅ := by
      rw [hC₅def, ← Real.log_inv κ]
      exact le_abs_self _
    have hC₅0 : (0 : ℝ) ≤ C₅ := abs_nonneg _
    have hkey : (0 : ℝ) ≤ C₅ * ((NS : ℝ) - 1) := mul_nonneg hC₅0 (by linarith)
    rw [hHeq, div_sub' (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [hlog, hLH, hLn, hNSr, hC₅, hC₅0, hkey]
end NumberField
end
end

-- DiophantineApproximation.MvHasseDeriv
section
open Nat
noncomputable section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem choose_add_mul_choose (a b c : ℕ) :
    (a + b).choose b * (a + b + c).choose c
      = (b + c).choose b * (a + (b + c)).choose (b + c) := by
  have e1 : (a + b).choose b * a ! * b ! = (a + b)! :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have e2 : (a + b + c).choose c * (a + b)! * c ! = (a + b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial (a + b) c
  have e3 : (b + c).choose c * b ! * c ! = (b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial b c
  have e4 : (a + (b + c)).choose (b + c) * a ! * (b + c)! = (a + (b + c))! :=
    Nat.add_choose_mul_factorial_mul_factorial a (b + c)
  refine Nat.eq_of_mul_eq_mul_right (m := a ! * b ! * c !)
    (Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos) ?_
  calc (a + b).choose b * (a + b + c).choose c * (a ! * b ! * c !)
      = ((a + b).choose b * a ! * b !) * ((a + b + c).choose c * c !) := by ring
    _ = (a + b + c).choose c * (a + b)! * c ! := by rw [e1]; ring
    _ = (a + b + c)! := e2
    _ = (a + (b + c))! := by rw [add_assoc]
    _ = (a + (b + c)).choose (b + c) * a ! * (b + c)! := e4.symm
    _ = (a + (b + c)).choose (b + c) * a ! * ((b + c).choose c * b ! * c !) := by rw [e3]
    _ = (b + c).choose c * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by ring
    _ = (b + c).choose b * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by
        rw [Nat.choose_symm_add]
theorem prod_choose_eq_zero {μ m : σ →₀ ℕ} (h : ¬ μ ≤ m) :
    (μ.prod fun j k ↦ (m j).choose k) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega))
    (Nat.choose_eq_zero_of_lt hj)
def hasseDeriv (μ : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m ↦
    monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) : R)
theorem hasseDeriv_apply (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ P = ∑ m ∈ P.support,
      monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * P.coeff m) := by
  rw [hasseDeriv, Module.Basis.constr_apply]
  rw [show (basisMonomials σ R).repr P = AddMonoidAlgebra.coeff P from rfl, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_monomial, smul_eq_mul, mul_comm]
@[simp]
theorem hasseDeriv_monomial (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [hasseDeriv_apply]
    simp [support_monomial, ha, coeff_monomial]
theorem hasseDeriv_coeff (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (hasseDeriv μ P).coeff n
      = ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : R) * P.coeff (n + μ) := by
  classical
  rw [hasseDeriv_apply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n + μ)]
  · rw [if_pos (add_tsub_cancel_right n μ)]
    have h : (μ.prod fun j k ↦ ((n + μ) j).choose k) = μ.prod fun j k ↦ (n j + k).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    rw [h]
  · intro m _ hne
    by_cases h : m - μ = n
    · rw [if_pos h]
      have hle : ¬ μ ≤ m := fun hle ↦ hne (by rw [← h, tsub_add_cancel_of_le hle])
      rw [prod_choose_eq_zero hle]
      simp
    · rw [if_neg h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp
@[simp]
theorem hasseDeriv_zero : (hasseDeriv 0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = .id := by
  ext P n
  simp [hasseDeriv_coeff]
theorem hasseDeriv_zero_apply (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  rw [hasseDeriv_zero]; rfl
theorem prod_choose_comp (μ ν n : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (n j + k).choose k) * (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = (μ.prod fun j k ↦ (k + ν j).choose k) * ((μ + ν).prod fun j k ↦ (n j + k).choose k) := by
  classical
  set s : Finset σ := μ.support ∪ ν.support with hs
  have h1 : (μ.prod fun j k ↦ (n j + k).choose k) = ∏ j ∈ s, (n j + μ j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h2 : (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = ∏ j ∈ s, (n j + μ j + ν j).choose (ν j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
  have h3 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h4 : ((μ + ν).prod fun j k ↦ (n j + k).choose k)
      = ∏ j ∈ s, (n j + (μ j + ν j)).choose (μ j + ν j) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union subset_rfl subset_rfl)) _ (by simp)
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ choose_add_mul_choose (n j) (μ j) (ν j)
theorem hasseDeriv_comp (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P := by
  ext n
  rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, nsmul_eq_mul,
    ← add_assoc, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    prod_choose_comp μ ν n]
theorem hasseDeriv_comp_of_disjoint {μ ν : σ →₀ ℕ} (h : Disjoint μ.support ν.support)
    (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv (μ + ν) P := by
  rw [hasseDeriv_comp]
  have : (μ.prod fun j k ↦ (k + ν j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hν : ν j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp only [hν, add_zero, Nat.choose_self]
  rw [this, one_smul]
theorem hasseDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single j 1) P = pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, pderiv_monomial]
      rw [Finsupp.prod_single_index (by simp)]
      rw [Nat.choose_one_right, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
theorem degreeOf_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    (hasseDeriv μ P).degreeOf j ≤ P.degreeOf j - μ j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have := (degreeOf_le_iff).mp (le_refl (P.degreeOf j)) (m + μ) (mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at this
  omega
end MvPolynomial
end
end

-- DiophantineApproximation.MultiHomogeneous
section
open Finset
namespace MvPolynomial
variable {κ ι R : Type*} [CommRing R] [Fintype ι]
def IsMultiHomogeneous (d : κ → ℕ) (P : MvPolynomial (κ × ι) R) : Prop :=
  ∀ ⦃ν : κ × ι →₀ ℕ⦄, P.coeff ν ≠ 0 → ∀ h, ∑ i, ν (h, i) = d h
section Weight
variable [Finite κ] [DecidableEq κ]
def blockWeight (κ ι : Type*) [DecidableEq κ] : κ × ι → (κ → ℕ) := fun p ↦ Pi.single p.1 1
theorem weight_blockWeight (ν : κ × ι →₀ ℕ) (h : κ) :
    Finsupp.weight (blockWeight κ ι) ν h = ∑ i, ν (h, i) := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl (g := fun h' ↦ if h' = h then ∑ i, ν (h', i) else 0)
    (fun h' _ ↦ ?_), Finset.sum_ite_eq' Finset.univ h]
  · simp
  · by_cases hh : h' = h
    · subst hh
      simp [blockWeight]
    · simp [blockWeight, hh]
theorem isMultiHomogeneous_iff {d : κ → ℕ} {P : MvPolynomial (κ × ι) R} :
    IsMultiHomogeneous d P ↔ IsWeightedHomogeneous (blockWeight κ ι) P d := by
  constructor
  · intro hP ν hν
    funext h
    rw [weight_blockWeight]
    exact hP hν h
  · intro hP ν hν h
    rw [← weight_blockWeight ν h, hP hν]
end Weight
section Aeval
variable {σ M : Type*} [AddCommMonoid M] {w : σ → M}
theorem IsWeightedHomogeneous.finset_prod {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : α → M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) (m a)) :
    IsWeightedHomogeneous w (∏ a ∈ s, f a) (∑ a ∈ s, m a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_one (R := R) (σ := σ) w
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
theorem IsWeightedHomogeneous.finset_sum {α : Type*} {s : Finset α}
    {f : α → MvPolynomial σ R} {m : M}
    (h : ∀ a ∈ s, IsWeightedHomogeneous w (f a) m) :
    IsWeightedHomogeneous w (∑ a ∈ s, f a) m := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isWeightedHomogeneous_zero (R := R) (σ := σ) w m
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))
theorem IsWeightedHomogeneous.aeval {τ : Type*} {w' : τ → M} {g : σ → MvPolynomial τ R}
    (hg : ∀ s, IsWeightedHomogeneous w' (g s) (w s)) {P : MvPolynomial σ R} {m : M}
    (hP : IsWeightedHomogeneous w P m) :
    IsWeightedHomogeneous w' (MvPolynomial.aeval g P) m := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine IsWeightedHomogeneous.finset_sum fun ν hν ↦ ?_
  rw [aeval_monomial]
  have hprod : IsWeightedHomogeneous w' (ν.prod fun s k ↦ g s ^ k) m := by
    rw [Finsupp.prod]
    have := IsWeightedHomogeneous.finset_prod (w := w') (s := ν.support)
      (f := fun s ↦ g s ^ ν s) (m := fun s ↦ ν s • w s)
      (fun s _ ↦ (hg s).pow (ν s))
    have hw : ∑ a ∈ ν.support, ν a • w a = Finsupp.weight w ν := by
      rw [Finsupp.weight_apply, Finsupp.sum]
    rwa [hw, hP (mem_support_iff.mp hν)] at this
  simpa using hprod.C_mul _
end Aeval
section BlockSubst
noncomputable def blockSubst (A : Matrix ι ι R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R :=
  aeval fun p : κ × ι ↦ ∑ i, C (A p.2 i) * X (p.1, i)
@[simp]
theorem blockSubst_X (A : Matrix ι ι R) (h : κ) (j : ι) :
    blockSubst A (X (h, j)) = ∑ i, C (A j i) * X ((h, i) : κ × ι) := by
  simp [blockSubst]
theorem blockSubst_comp (A B : Matrix ι ι R) (P : MvPolynomial (κ × ι) R) :
    blockSubst A (blockSubst B P) = blockSubst (B * A) P := by
  have : (blockSubst A).comp (blockSubst B)
      = (blockSubst (B * A) : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, blockSubst_X (B * A) h j]
    calc ∑ i, blockSubst A (C (B j i) * X ((h, i) : κ × ι))
        = ∑ i, ∑ l, C (B j i * A i l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_mul, MvPolynomial.algHom_C, blockSubst_X, Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp only [MvPolynomial.algebraMap_eq, map_mul]; ring
      _ = ∑ l, ∑ i, C (B j i * A i l) * X ((h, l) : κ × ι) := Finset.sum_comm
      _ = ∑ l, C ((B * A) j l) * X ((h, l) : κ × ι) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, ← Finset.sum_mul, ← map_sum]
  exact congrArg (fun f ↦ f P) this
variable [DecidableEq ι]
theorem blockSubst_one (P : MvPolynomial (κ × ι) R) :
    blockSubst (1 : Matrix ι ι R) P = P := by
  have : (blockSubst (1 : Matrix ι ι R)
      : MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ι) R) = AlgHom.id R _ := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [blockSubst_X, AlgHom.id_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  exact congrArg (fun f ↦ f P) this
theorem blockSubst_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1)
    (P : MvPolynomial (κ × ι) R) : blockSubst A (blockSubst M P) = P := by
  rw [blockSubst_comp, hMA, blockSubst_one]
omit [DecidableEq ι] in
variable [Finite κ] [DecidableEq κ] in
omit [DecidableEq κ] in
theorem IsMultiHomogeneous.blockSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (A : Matrix ι ι R) :
    IsMultiHomogeneous d (MvPolynomial.blockSubst A P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, j⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun i _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ι)
      (X ((h, i) : κ × ι) : MvPolynomial (κ × ι) R) (blockWeight κ ι (h, i)) :=
    isWeightedHomogeneous_X R (blockWeight κ ι) (h, i)
  simpa [blockWeight] using hX.C_mul (A j i)
end BlockSubst
section ChainRule
theorem pderiv_blockSubst (A : Matrix ι ι R) (h₀ : κ) (k : ι) (Q : MvPolynomial (κ × ι) R) :
    pderiv ((h₀, k) : κ × ι) (blockSubst A Q)
      = ∑ j, A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) Q) := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      simp only [map_add, hp, hq, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_add]
  | mul_X p s hp =>
      obtain ⟨h₁, j₁⟩ := s
      have hbX : blockSubst A (X ((h₁, j₁) : κ × ι)) = ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι) :=
        blockSubst_X A h₁ j₁
      have hd : pderiv ((h₀, k) : κ × ι) (∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
          = if h₁ = h₀ then C (A j₁ k) else 0 := by
        rw [map_sum]
        by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single k]
          · simp
          · intro i _ hik
            rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hik]), mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · rw [if_neg hh, Finset.sum_eq_zero]
          intro i _
          rw [pderiv_C_mul, pderiv_X_of_ne (by simp [hh]), mul_zero]
      rw [map_mul, pderiv_mul, hp, hbX, hd]
      have hrhs : ∀ j : ι,
          A j k • blockSubst A (pderiv ((h₀, j) : κ × ι) (p * X ((h₁, j₁) : κ × ι)))
          = A j k • (blockSubst A (pderiv ((h₀, j) : κ × ι) p)
              * ∑ i, C (A j₁ i) * X ((h₁, i) : κ × ι))
            + A j k • (blockSubst A p * (if (h₁, j₁) = ((h₀, j) : κ × ι) then 1 else 0)) := by
        intro j
        rw [pderiv_mul, map_add, map_mul, map_mul, hbX, smul_add]
        congr 2
        classical
        rw [pderiv_X]
        by_cases hij : (h₁, j₁) = ((h₀, j) : κ × ι) <;> simp [hij]
      rw [Finset.sum_congr rfl fun j _ ↦ hrhs j, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ smul_mul_assoc _ _ _
      · by_cases hh : h₁ = h₀
        · subst hh
          rw [Finset.sum_eq_single j₁]
          · simp [MvPolynomial.smul_eq_C_mul, mul_comm]
          · intro j _ hj
            simp [Ne.symm hj]
          · intro hj; exact absurd (Finset.mem_univ j₁) hj
        · rw [if_neg hh, mul_zero, Finset.sum_eq_zero]
          intro j _
          simp [hh]
end ChainRule
section Vanishing
variable [DecidableEq κ]
theorem sum_single_block (h₀ : κ) (j : ι) (h : κ) :
    ∑ i, (Finsupp.single ((h₀, j) : κ × ι) 1) (h, i) = if h = h₀ then 1 else 0 := by
  by_cases hh : h = h₀
  · subst hh
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Ne.symm hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · rw [if_neg hh, Finset.sum_eq_zero]
    intro i _
    have hne : ((h₀, j) : κ × ι) ≠ (h, i) := fun hc ↦ hh (congrArg Prod.fst hc).symm
    simp [hne]
variable {K : Type*} [Field K] [CharZero K] [DecidableEq ι] [Fintype κ]
omit [DecidableEq κ] in
theorem coeff_blockSubst_hasseDeriv_eq_zero {A M : Matrix ι ι K} (hAM : A * M = 1) :
    ∀ (N : ℕ) (I : κ × ι →₀ ℕ), ∑ t, I t = N →
      ∀ (Q : MvPolynomial (κ × ι) K) (J : κ × ι →₀ ℕ),
        (∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) → Q.coeff (J + I') = 0) →
        (blockSubst M (hasseDeriv I (blockSubst A Q))).coeff J = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro I hIN Q J hQ
    rcases eq_or_ne I 0 with rfl | hI0
    · rw [hasseDeriv_zero_apply, blockSubst_blockSubst hAM]
      simpa using hQ 0 (fun h ↦ rfl)
    · obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr hI0
      obtain ⟨h₀, k⟩ := s
      set I'' : κ × ι →₀ ℕ := I - Finsupp.single ((h₀, k) : κ × ι) 1 with hI''def
      have hIs : 1 ≤ I (h₀, k) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hs)
      have hIeq : I'' + Finsupp.single ((h₀, k) : κ × ι) 1 = I := by
        ext t
        rcases eq_or_ne t ((h₀, k) : κ × ι) with rfl | ht
        · simp only [hI''def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hI''def, Ne.symm ht]
      have hblk : ∀ h : κ, ∑ i, I (h, i) = ∑ i, I'' (h, i) + (if h = h₀ then 1 else 0) := by
        intro h
        rw [← hIeq]
        simp only [Finsupp.add_apply]
        rw [Finset.sum_add_distrib, sum_single_block]
      have hsingle : ∑ t : κ × ι, (Finsupp.single ((h₀, k) : κ × ι) 1) t = 1 := by
        rw [Finset.sum_eq_single ((h₀, k) : κ × ι)]
        · simp
        · intro t _ ht
          simp [Ne.symm ht]
        · intro ht; exact absurd (Finset.mem_univ ((h₀, k) : κ × ι)) ht
      have hdeg : ∑ t, I'' t < N := by
        have hsum := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ t, f t) hIeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at hsum
        omega
      set c : ℕ := I''.prod fun j k' ↦ (k' + (Finsupp.single ((h₀, k) : κ × ι) 1) j).choose k'
        with hcdef
      have hc : 0 < c := by
        rw [hcdef, Finsupp.prod]
        exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_add_right _ _)
      have hcomp : hasseDeriv I'' (hasseDeriv (Finsupp.single ((h₀, k) : κ × ι) 1)
          (blockSubst A Q)) = (c : ℕ) • hasseDeriv I (blockSubst A Q) := by
        rw [hasseDeriv_comp, hIeq]
      have hzero : (blockSubst M (hasseDeriv I'' (hasseDeriv (Finsupp.single
          ((h₀, k) : κ × ι) 1) (blockSubst A Q)))).coeff J = 0 := by
        rw [hasseDeriv_single_one, pderiv_blockSubst]
        rw [map_sum, map_sum, coeff_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, map_smul, coeff_smul, smul_eq_mul]
        have hzz := ih (∑ t, I'' t) hdeg I'' rfl (pderiv ((h₀, j) : κ × ι) Q) J ?_
        · rw [hzz, mul_zero]
        · intro I''' hI'''
          rw [← hasseDeriv_single_one, hasseDeriv_coeff]
          have : Q.coeff (J + I''' + Finsupp.single ((h₀, j) : κ × ι) 1) = 0 := by
            rw [add_assoc]
            refine hQ _ fun h ↦ ?_
            simp only [Finsupp.add_apply]
            rw [Finset.sum_add_distrib, sum_single_block, hI''' h, hblk h]
          rw [this, mul_zero]
      rw [hcomp, map_nsmul, coeff_smul, nsmul_eq_mul] at hzero
      have hcK : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
      exact (mul_eq_zero.mp hzero).resolve_left hcK
end Vanishing
section Monomials
theorem IsMultiHomogeneous.coeff_hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {I ν : κ × ι →₀ ℕ} (hν : (hasseDeriv I P).coeff ν ≠ 0) (h : κ) :
    ∑ i, ν (h, i) + ∑ i, I (h, i) = d h := by
  rw [hasseDeriv_coeff] at hν
  have hc : P.coeff (ν + I) ≠ 0 := fun hc ↦ hν (by rw [hc, mul_zero])
  rw [← hP hc h, ← Finset.sum_add_distrib]
  rfl
theorem IsMultiHomogeneous.hasseDeriv {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) :
    IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) (hasseDeriv I P) := by
  intro ν hν h
  have h1 := hP.coeff_hasseDeriv hν h
  change ∑ i, ν (h, i) = d h - ∑ i, I (h, i)
  omega
section TotalDegree
variable [Fintype κ]
theorem IsMultiHomogeneous.sum_eq {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) {ν : κ × ι →₀ ℕ} (hν : P.coeff ν ≠ 0) :
    ∑ t, ν t = ∑ h, d h := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun h _ ↦ hP hν h
end TotalDegree
variable [DecidableEq ι] [Fintype κ] [DecidableEq κ]
noncomputable def blockSplit : (κ × ι →₀ ℕ) ≃ (κ → ι →₀ ℕ) :=
  Finsupp.equivFunOnFinite.trans <| (Equiv.curry κ ι ℕ).trans <|
    Equiv.piCongrRight fun _ ↦ Finsupp.equivFunOnFinite.symm
omit [DecidableEq ι] [DecidableEq κ] in
@[simp]
theorem blockSplit_apply (ν : κ × ι →₀ ℕ) (h : κ) (i : ι) : blockSplit ν h i = ν (h, i) := rfl
noncomputable def multiMons (d : κ → ℕ) : Finset (κ × ι →₀ ℕ) :=
  (Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)).map
    (blockSplit (κ := κ) (ι := ι)).symm.toEmbedding
@[simp]
theorem mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ ∀ h, ∑ i, ν (h, i) = d h := by
  rw [multiMons, Finset.mem_map_equiv]
  simp only [Fintype.mem_piFinset, Finset.mem_finsuppAntidiag, Equiv.symm_symm]
  have hsum : ∀ (μ : κ × ι →₀ ℕ) (h : κ),
      (Finset.univ : Finset ι).sum ⇑(blockSplit μ h) = ∑ i, μ (h, i) :=
    fun μ h ↦ Finset.sum_congr rfl fun i _ ↦ blockSplit_apply μ h i
  constructor
  · intro hν h
    rw [← hsum ν h]
    exact (hν h).1
  · intro hν h
    exact ⟨by rw [hsum ν h]; exact hν h, Finset.subset_univ _⟩
theorem card_multiMons (d : κ → ℕ) :
    #(multiMons (ι := ι) d)
      = #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) :=
  Finset.card_map _
theorem mem_multiMons_iff_blockSplit_mem {d : κ → ℕ} {ν : κ × ι →₀ ℕ} :
    ν ∈ multiMons d ↔ blockSplit ν
      ∈ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) := by
  rw [multiMons, Finset.mem_map_equiv, Equiv.symm_symm]
theorem le_of_mem_multiMons {d : κ → ℕ} {ν : κ × ι →₀ ℕ} (hν : ν ∈ multiMons d) (t : κ × ι) :
    ν t ≤ d t.1 := by
  obtain ⟨h, i⟩ := t
  rw [← mem_multiMons.mp hν h]
  exact Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
theorem multiMons_nonempty [Nonempty ι] (d : κ → ℕ) : (multiMons (ι := ι) d).Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨blockSplit.symm fun h ↦ Finsupp.single i₀ (d h), mem_multiMons.mpr fun h ↦ ?_⟩
  have hval : ∀ i, (blockSplit.symm fun h ↦ Finsupp.single i₀ (d h) : κ × ι →₀ ℕ) (h, i)
      = Finsupp.single i₀ (d h) i := by
    intro i
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_congr rfl fun i _ ↦ hval i, Finset.sum_eq_single i₀]
  · exact Finsupp.single_eq_same
  · exact fun i _ hi ↦ Finsupp.single_eq_of_ne hi
  · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
theorem card_multiMons_le (d : κ → ℕ) :
    #(multiMons (ι := ι) d) ≤ ∏ _t : κ × ι, (d _t.1 + 1) := by
  classical
  have hcard : ∏ t : κ × ι, (d t.1 + 1)
      = #(Fintype.piFinset fun t : κ × ι ↦ Finset.range (d t.1 + 1)) := by
    rw [Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun t _ ↦ (Finset.card_range _).symm
  rw [hcard]
  refine Finset.card_le_card_of_injOn (fun ν ↦ (⇑ν : κ × ι → ℕ)) (fun ν hν ↦ ?_)
    (fun a _ b _ hab ↦ DFunLike.coe_injective hab)
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  exact fun t ↦ Finset.mem_range.mpr
    (Nat.lt_succ_of_le (le_of_mem_multiMons (Finset.mem_coe.mp hν) t))
end Monomials
section OfMulti
variable {K : Type*} [Field K] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {d : κ → ℕ}
noncomputable def ofMulti (d : κ → ℕ) :
    ((multiMons (ι := ι) d) → K) →ₗ[K] MvPolynomial (κ × ι) K :=
  ∑ ν : (multiMons (ι := ι) d), (monomial (ν : κ × ι →₀ ℕ)).comp (LinearMap.proj ν)
theorem ofMulti_apply (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = ∑ ν : (multiMons (ι := ι) d), monomial (ν : κ × ι →₀ ℕ) (x ν) := by
  simp [ofMulti, LinearMap.sum_apply]
@[simp]
theorem coeff_ofMulti (x : (multiMons (ι := ι) d) → K) (ν : (multiMons (ι := ι) d)) :
    (ofMulti d x).coeff (ν : κ × ι →₀ ℕ) = x ν := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single ν ?_ (by simp)]
  · simp [coeff_monomial]
  · intro μ _ hμ
    rw [coeff_monomial]
    exact if_neg fun h ↦ absurd (Subtype.ext h) hμ
theorem coeff_ofMulti_of_notMem (x : (multiMons (ι := ι) d) → K) {ν : κ × ι →₀ ℕ}
    (hν : ν ∉ multiMons (ι := ι) d) : (ofMulti d x).coeff ν = 0 := by
  rw [ofMulti_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  have hne : (μ : κ × ι →₀ ℕ) ≠ ν := fun h ↦ hν (h ▸ μ.2)
  simp [coeff_monomial, hne]
theorem isMultiHomogeneous_ofMulti (x : (multiMons (ι := ι) d) → K) :
    IsMultiHomogeneous d (ofMulti d x) := by
  intro ν hν h
  by_contra hc
  exact hν (coeff_ofMulti_of_notMem x (fun hm ↦ hc (mem_multiMons.mp hm h)))
theorem coeff_blockSubst_ofMulti (M : Matrix ι ι K) (x : (multiMons (ι := ι) d) → K)
    (N : κ × ι →₀ ℕ) :
    (blockSubst M (ofMulti d x)).coeff N
      = ∑ ν : (multiMons (ι := ι) d),
          x ν * (blockSubst M (monomial (ν : κ × ι →₀ ℕ) (1 : K))).coeff N := by
  rw [ofMulti_apply, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [show (monomial (ν : κ × ι →₀ ℕ) (x ν) : MvPolynomial (κ × ι) K)
      = C (x ν) * monomial (ν : κ × ι →₀ ℕ) 1 by rw [C_mul_monomial, mul_one],
    map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, coeff_C_mul]
theorem ofMulti_eq_zero_iff (x : (multiMons (ι := ι) d) → K) :
    ofMulti d x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext ν
    rw [← coeff_ofMulti x ν, h]
    simp
  · rintro rfl
    simp
end OfMulti
end MvPolynomial
end

-- DiophantineApproximation.MvHasseDerivTaylor
section
open Nat
noncomputable section
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R]
theorem choose_pascal_aux {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a + b).choose b = (a - 1 + b).choose b + (a + (b - 1)).choose (b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show a + 1 + (b + 1) = a + b + 1 + 1 by ring, Nat.choose_succ_succ,
    show a + (b + 1) = a + b + 1 by ring, show a + 1 + b = a + b + 1 by ring]
  exact add_comm _ _
theorem sub_single_apply_of_ne (n : σ →₀ ℕ) {j i : σ} (h : i ≠ j) :
    (n - (Finsupp.single j 1 : σ →₀ ℕ)) i = n i := by
  rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne h, Nat.sub_zero]
theorem add_sub_single_left {n μ : σ →₀ ℕ} {j : σ} (h : n j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n - (Finsupp.single j 1 : σ →₀ ℕ) + μ := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega
theorem add_sub_single_right {n μ : σ →₀ ℕ} {j : σ} (h : μ j ≠ 0) :
    n + μ - (Finsupp.single j 1 : σ →₀ ℕ) = n + (μ - (Finsupp.single j 1 : σ →₀ ℕ)) := by
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same]
    omega
  · have h1 : (Finsupp.single j 1 : σ →₀ ℕ) i = 0 := Finsupp.single_eq_of_ne hij
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, h1]
    omega
theorem prod_choose_sub_single_left {μ n : σ →₀ ℕ} {j : σ} (hm : μ j = 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k :=
  Finsupp.prod_congr fun i hi ↦ by
    have hij : i ≠ j := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hi) hm
    rw [sub_single_apply_of_ne n hij]
theorem prod_choose_sub_single_right {μ n : σ →₀ ℕ} {j : σ} (hn : n j = 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
    show (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) from
      (Finset.mul_prod_erase _ _ hjs).symm,
    ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same, hn]
  congr 1
  · rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, Nat.choose_self]
  · exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]
theorem prod_choose_pascal {μ n : σ →₀ ℕ} {j : σ} (hn : n j ≠ 0) (hμ : μ j ≠ 0) :
    (μ.prod fun i k ↦ (n i + k).choose k)
      = (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        + ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k) := by
  classical
  have hjs : j ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
  have hA : (μ.prod fun i k ↦ (n i + k).choose k)
      = (n j + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) :=
    (Finset.mul_prod_erase _ _ hjs).symm
  have hB : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
      = (n j - 1 + μ j).choose (μ j) * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    have h0 : (μ.prod fun i k ↦ ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + k).choose k)
        = ((n - (Finsupp.single j 1 : σ →₀ ℕ)) j + μ j).choose (μ j)
          * ∏ i ∈ μ.support.erase j,
              ((n - (Finsupp.single j 1 : σ →₀ ℕ)) i + μ i).choose (μ i) :=
      (Finset.mul_prod_erase _ _ hjs).symm
    rw [h0, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne n (Finset.ne_of_mem_erase hi)]
  have hsub : (μ - (Finsupp.single j 1 : σ →₀ ℕ)).support ⊆ μ.support := by
    intro i hi
    rw [Finsupp.mem_support_iff] at hi ⊢
    rw [Finsupp.tsub_apply] at hi
    omega
  have hC : ((μ - (Finsupp.single j 1 : σ →₀ ℕ)).prod fun i k ↦ (n i + k).choose k)
      = (n j + (μ j - 1)).choose (μ j - 1)
        * ∏ i ∈ μ.support.erase j, (n i + μ i).choose (μ i) := by
    rw [Finsupp.prod_of_support_subset _ hsub _ (by simp),
      ← Finset.mul_prod_erase _ _ hjs, Finsupp.tsub_apply, Finsupp.single_eq_same]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [sub_single_apply_of_ne μ (Finset.ne_of_mem_erase hi)]
  rw [hA, hB, hC, ← add_mul, choose_pascal_aux hn hμ]
theorem coeff_add_apply (p q : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (p + q).coeff n = p.coeff n + q.coeff n := by simp
theorem hasseDeriv_mul_X (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    hasseDeriv μ (P * X j)
      = hasseDeriv μ P * X j
        + if μ j = 0 then 0 else hasseDeriv (μ - (Finsupp.single j 1 : σ →₀ ℕ)) P := by
  classical
  by_cases hm : μ j = 0
  · rw [if_pos hm, add_zero]
    ext n
    rw [hasseDeriv_coeff, coeff_mul_X', coeff_mul_X']
    by_cases hn : n j = 0
    · have h1 : j ∉ (n + μ).support := by
        simp [Finsupp.mem_support_iff, Finsupp.add_apply, hn, hm]
      rw [if_neg h1, if_neg (by simpa using hn), mul_zero]
    · have h1 : j ∈ (n + μ).support := by
        rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
      rw [if_pos h1, if_pos (by simpa using hn), hasseDeriv_coeff,
        add_sub_single_left hn, prod_choose_sub_single_left (n := n) hm]
  · rw [if_neg hm]
    ext n
    have h1 : j ∈ (n + μ).support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply]; omega
    rw [coeff_add_apply, hasseDeriv_coeff, coeff_mul_X', coeff_mul_X', if_pos h1]
    by_cases hn : n j = 0
    · rw [if_neg (by simpa using hn), zero_add, hasseDeriv_coeff,
        add_sub_single_right hm, prod_choose_sub_single_right hn hm]
    · rw [if_pos (by simpa using hn), hasseDeriv_coeff, hasseDeriv_coeff,
        prod_choose_pascal hn hm, Nat.cast_add, add_mul]
      congr 1
      · rw [add_sub_single_left hn]
      · rw [add_sub_single_right hm]
theorem coeff_taylor (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R)).coeff μ
      = hasseDeriv μ P := by
  classical
  induction P using MvPolynomial.induction_on generalizing μ with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        coeff_C, ← monomial_zero', hasseDeriv_monomial]
      by_cases h : μ = 0
      · subst h; simp
      · rw [if_neg (fun hz ↦ h hz.symm),
          prod_choose_eq_zero (m := 0) (by simpa using h),
          Nat.cast_zero, zero_mul, monomial_zero]
  | add p q hp hq => rw [map_add, coeff_add_apply, hp, hq, map_add]
  | mul_X p j hp =>
      rw [map_mul, aeval_X, mul_add, coeff_add_apply, mul_comm (aeval _ p) (C (X j)),
        coeff_C_mul, coeff_mul_X', hp, hasseDeriv_mul_X, mul_comm (X j) (hasseDeriv μ p)]
      congr 1
      by_cases h : μ j = 0
      · rw [if_neg (by simpa using h), if_pos h]
      · rw [if_pos (Finsupp.mem_support_iff.mpr h), if_neg h, hp]
end MvPolynomial
end
end

-- DiophantineApproximation.WeightedOrder
section
noncomputable section
open scoped ENNReal
namespace Finsupp
theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))
end Finsupp
namespace MvPolynomial
variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}
def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)
theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)
theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)
theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩
@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]
theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, if_neg ha, Finset.inf_singleton]
theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)
theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b :=
        add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]
theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, if_pos hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, if_pos hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [if_pos e1, if_pos e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg
end MvPolynomial
end
end

-- DiophantineApproximation.PolynomialIndex
section
noncomputable section
open scoped ENNReal
namespace MvPolynomial
variable {σ R : Type*} [CommRing R]
def taylorAt (α : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ X j + C (α j)
@[simp]
theorem taylorAt_X (α : σ → R) (j : σ) : taylorAt α (X j) = X j + C (α j) :=
  aeval_X _ _
theorem taylorAt_C (α : σ → R) (a : R) : taylorAt α (C a) = C a :=
  aeval_C _ _
theorem map_eval_aeval (α : σ → R) (P : MvPolynomial σ R) :
    map (eval α) (aeval (fun j ↦ C (X j) + X j) P : MvPolynomial σ (MvPolynomial σ R))
      = taylorAt α P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
      rw [aeval_C, show algebraMap R (MvPolynomial σ (MvPolynomial σ R)) a = C (C a) from rfl,
        map_C, eval_C, taylorAt_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p j hp =>
      simp only [map_mul, aeval_X, taylorAt_X, map_add, map_C, eval_X, map_X, hp]
      ring
theorem coeff_taylorAt (α : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (taylorAt α P).coeff μ = eval α (hasseDeriv μ P) := by
  rw [← map_eval_aeval, coeff_map, coeff_taylor]
variable (d : σ → ℝ)
def index (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  ⨅ (μ : σ →₀ ℕ) (_ : eval α (hasseDeriv μ P) ≠ 0), ENNReal.ofReal (μ.sum fun j k ↦ k / d j)
theorem index_le {α : σ → R} {P : MvPolynomial σ R} {μ : σ →₀ ℕ}
    (h : eval α (hasseDeriv μ P) ≠ 0) :
    index d α P ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j) :=
  iInf_le_of_le μ (iInf_le _ h)
theorem le_index {α : σ → R} {P : MvPolynomial σ R} {c : ℝ≥0∞}
    (h : ∀ μ : σ →₀ ℕ, eval α (hasseDeriv μ P) ≠ 0 →
      c ≤ ENNReal.ofReal (μ.sum fun j k ↦ k / d j)) : c ≤ index d α P :=
  le_iInf fun μ ↦ le_iInf fun hμ ↦ h μ hμ
end MvPolynomial
namespace Finsupp
theorem weight_ofReal_inv {σ : Type*} (d : σ → ℝ) (hd : ∀ j, 0 ≤ d j) (μ : σ →₀ ℕ) :
    Finsupp.weight (fun j ↦ ENNReal.ofReal (d j)⁻¹) μ
      = ENNReal.ofReal (μ.sum fun j k ↦ k / d j) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    ENNReal.ofReal_sum_of_nonneg fun j _ ↦ div_nonneg (Nat.cast_nonneg _) (hd j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]
end Finsupp
namespace MvPolynomial
variable {σ R : Type*} [CommRing R] (d : σ → ℝ)
theorem index_eq_weightedOrder (hd : ∀ j, 0 ≤ d j) (α : σ → R) (P : MvPolynomial σ R) :
    index d α P = weightedOrder (fun j ↦ ENNReal.ofReal (d j)⁻¹) (taylorAt α P) := by
  refine le_antisymm (le_weightedOrder fun μ hμ ↦ ?_) (le_index d fun μ hμ ↦ ?_)
  · rw [Finsupp.weight_ofReal_inv d hd]
    exact index_le d (by rwa [coeff_taylorAt] at hμ)
  · rw [← Finsupp.weight_ofReal_inv d hd]
    exact weightedOrder_le_of_coeff_ne_zero (by rwa [coeff_taylorAt])
end MvPolynomial
end
end

-- DiophantineApproximation.FormIndex
section
noncomputable section
open Finset
open scoped ENNReal
namespace MvPolynomial
theorem prod_X_pow_eq_monomial_finset_sum {σ α R : Type*} [CommSemiring R] (s : Finset α)
    (f : α → σ) (j : α → ℕ) :
    ∏ a ∈ s, (X (f a) : MvPolynomial σ R) ^ j a
      = monomial (∑ a ∈ s, Finsupp.single (f a) (j a)) 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq_monomial,
        monomial_mul, one_mul]
def orderIdeal (R : Type*) [CommRing R] {σ : Type*} (w : σ → ℝ≥0∞) (c : ℝ≥0∞) :
    Ideal (MvPolynomial σ R) where
  carrier := {Q | c ≤ weightedOrder w Q}
  add_mem' := fun {P Q} hP hQ ↦
    le_trans (le_min (hP : c ≤ weightedOrder w P) (hQ : c ≤ weightedOrder w Q))
      (le_weightedOrder_add w P Q)
  zero_mem' := by simp
  smul_mem' := fun a {Q} hQ ↦ by
    have h1 : c ≤ weightedOrder w (a * Q) :=
      le_trans (hQ : c ≤ weightedOrder w Q) (le_trans le_add_self (add_le_weightedOrder_mul w a Q))
    simpa [smul_eq_mul] using h1
@[simp]
theorem mem_orderIdeal {R : Type*} [CommRing R] {σ : Type*} {w : σ → ℝ≥0∞} {c : ℝ≥0∞}
    {Q : MvPolynomial σ R} : Q ∈ orderIdeal R w c ↔ c ≤ weightedOrder w Q := Iff.rfl
variable {K : Type*} [Field K] {κ ι : Type*}
section MonExp
variable [Fintype κ]
theorem prod_X_pow_blockDiag (i₀ : κ → ι) (j : κ → ℕ) :
    ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h
      = monomial (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h)) 1 :=
  prod_X_pow_eq_monomial_finset_sum _ _ _
variable [DecidableEq ι]
theorem blockDiag_exp_apply (i₀ : κ → ι) (j : κ → ℕ) (h : κ) (i : ι) :
    (∑ h', Finsupp.single ((h', i₀ h') : κ × ι) (j h')) (h, i) = if i = i₀ h then j h else 0 := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem h (Finset.mem_univ h)
      (fun h' _ hne ↦ by simp [Prod.mk.injEq, hne]),
    Finsupp.single_apply]
  by_cases hi : i = i₀ h
  · subst hi; simp
  · simp [Prod.mk.injEq, hi, Ne.symm hi]
end MonExp
section Weight
variable [Fintype κ] [DecidableEq ι]
def formWeight (i₀ : κ → ι) (d : κ → ℝ) : κ × ι → ℝ≥0∞ :=
  fun p ↦ if p.2 = i₀ p.1 then ENNReal.ofReal (d p.1)⁻¹ else 0
variable [Finite ι]
theorem weight_formWeight {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (ν : κ × ι →₀ ℕ) :
    Finsupp.weight (formWeight i₀ d) ν
      = ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h)]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.sum_eq_single_of_mem (i₀ h) (Finset.mem_univ _)
      (fun i _ hi ↦ by simp [formWeight, hi])]
  simp only [formWeight, ite_true]
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    div_eq_mul_inv]
theorem weight_blockDiag_exp {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (j : κ → ℕ) :
    Finsupp.weight (formWeight i₀ d) (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (j h))
      = ENNReal.ofReal (∑ h, (j h : ℝ) / d h) := by
  rw [weight_formWeight hd]
  refine congrArg _ (Finset.sum_congr rfl fun h _ ↦ ?_)
  rw [blockDiag_exp_apply]
  simp
end Weight
section Ideals
variable [Fintype κ] [DecidableEq ι]
def monIdeal (t : ℝ) (d : κ → ℝ) (i₀ : κ → ι) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧
    p = ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ j h}
variable [Finite ι]
theorem mem_monIdeal_iff {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (i₀ : κ → ι) (t : ℝ)
    (Q : MvPolynomial (κ × ι) K) :
    Q ∈ monIdeal t d i₀ ↔ ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) Q := by
  classical
  constructor
  · intro hQ
    refine (Ideal.span_le.mpr ?_ : monIdeal t d i₀ ≤ orderIdeal K (formWeight i₀ d) _) hQ
    rintro p ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, mem_orderIdeal, prod_X_pow_blockDiag,
      weightedOrder_monomial (one_ne_zero), weight_blockDiag_exp hd]
    exact ENNReal.ofReal_le_ofReal hj
  · intro hQ
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun ν hν ↦ ?_
    have hle : (∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) ≤ ν := by
      intro p
      obtain ⟨h, i⟩ := p
      rw [blockDiag_exp_apply]
      by_cases hi : i = i₀ h
      · subst hi; simp
      · simp [hi]
    have hsplit : monomial ν (Q.coeff ν)
        = monomial (ν - ∑ h, Finsupp.single ((h, i₀ h) : κ × ι) (ν (h, i₀ h))) (Q.coeff ν)
          * ∏ h, (X (h, i₀ h) : MvPolynomial (κ × ι) K) ^ ν (h, i₀ h) := by
      rw [prod_X_pow_blockDiag, monomial_mul, mul_one, tsub_add_cancel_of_le hle]
    rw [hsplit]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨fun h ↦ ν (h, i₀ h), ?_, rfl⟩)
    have hw := le_trans hQ (weightedOrder_le_of_coeff_ne_zero
      (w := formWeight i₀ d) (mem_support_iff.mp hν))
    rw [weight_formWeight hd] at hw
    exact (ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun h _ ↦ div_nonneg (Nat.cast_nonneg _) (hd h))).mp hw
end Ideals
section Subst
variable [Fintype ι] [DecidableEq ι]
def blockForm (M : κ → ι → K) (h : κ) : MvPolynomial (κ × ι) K :=
  ∑ i, C (M h i) * X (h, i)
variable (i₀ : κ → ι) (M : κ → ι → K)
def substForm : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then blockForm M p.1 else X p
def substFormInv : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial (κ × ι) K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then
      C (M p.1 (i₀ p.1))⁻¹ *
        (X p - ∑ i ∈ univ.erase (i₀ p.1), C (M p.1 i) * X ((p.1, i) : κ × ι))
    else X p
@[simp]
theorem substForm_X_self (h : κ) : substForm i₀ M (X (h, i₀ h)) = blockForm M h := by
  simp [substForm]
theorem substForm_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substForm i₀ M (X (h, i)) = X (h, i) := by
  simp [substForm, hi]
@[simp]
theorem substFormInv_X_self (h : κ) :
    substFormInv i₀ M (X (h, i₀ h))
      = C (M h (i₀ h))⁻¹ *
        (X (h, i₀ h) - ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
  simp [substFormInv]
theorem substFormInv_X_of_ne {h : κ} {i : ι} (hi : i ≠ i₀ h) :
    substFormInv i₀ M (X (h, i)) = X (h, i) := by
  simp [substFormInv, hi]
variable {i₀ M}
theorem substForm_substFormInv (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substForm i₀ M (substFormInv i₀ M P) = P := by
  have key : (substForm i₀ M).comp (substFormInv i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substFormInv_X_self, map_mul, MvPolynomial.algHom_C, map_sub,
        substForm_X_self, map_sum, AlgHom.id_apply]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substForm i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substForm_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [MvPolynomial.algebraMap_eq, hrest, blockForm,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h)), add_sub_cancel_left,
        ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hM h), map_one, one_mul]
    · rw [AlgHom.comp_apply, substFormInv_X_of_ne i₀ M hi, substForm_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key
theorem substFormInv_substForm (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    substFormInv i₀ M (substForm i₀ M P) = P := by
  have key : (substFormInv i₀ M).comp (substForm i₀ M)
      = AlgHom.id K (MvPolynomial (κ × ι) K) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rcases eq_or_ne i (i₀ h) with rfl | hi
    · rw [AlgHom.comp_apply, substForm_X_self, blockForm, map_sum, AlgHom.id_apply,
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (i₀ h))]
      have hrest : ∑ i ∈ univ.erase (i₀ h), substFormInv i₀ M (C (M h i) * X ((h, i) : κ × ι))
          = ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          substFormInv_X_of_ne i₀ M (Finset.mem_erase.mp hi).1]
      rw [hrest, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        substFormInv_X_self, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ (hM h), map_one, one_mul]
      ring
    · rw [AlgHom.comp_apply, substForm_X_of_ne i₀ M hi, substFormInv_X_of_ne i₀ M hi,
        AlgHom.id_apply]
  exact congrArg (fun f ↦ f P) key
theorem substFormInv_injective (hM : ∀ h, M h (i₀ h) ≠ 0) :
    Function.Injective (substFormInv i₀ M) :=
  Function.LeftInverse.injective (substForm_substFormInv hM)
variable [Fintype κ] in
def formIdeal (t : ℝ) (d : κ → ℝ) (M : κ → ι → K) : Ideal (MvPolynomial (κ × ι) K) :=
  Ideal.span {p | ∃ j : κ → ℕ, t ≤ ∑ h, (j h : ℝ) / d h ∧ p = ∏ h, blockForm M h ^ j h}
end Subst
section Index
variable [Fintype ι] [DecidableEq ι] [Fintype κ]
omit [Fintype κ] in
theorem substFormInv_blockForm {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (h : κ) :
    substFormInv i₀ M (blockForm M h) = X (h, i₀ h) := by
  have := substFormInv_substForm hM (X ((h, i₀ h) : κ × ι))
  rwa [substForm_X_self] at this
theorem mem_formIdeal_iff {i₀ : κ → ι} {M : κ → ι → K} (hM : ∀ h, M h (i₀ h) ≠ 0) (t : ℝ)
    (d : κ → ℝ) (P : MvPolynomial (κ × ι) K) :
    P ∈ formIdeal t d M ↔ substFormInv i₀ M P ∈ monIdeal t d i₀ := by
  have hfwd : formIdeal t d M ≤ Ideal.comap (substFormInv i₀ M).toRingHom (monIdeal t d i₀) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substFormInv_blockForm hM]
  have hbwd : monIdeal t d i₀ ≤ Ideal.comap (substForm i₀ M).toRingHom (formIdeal t d M) := by
    refine Ideal.span_le.mpr ?_
    rintro p ⟨j, hj, rfl⟩
    refine Ideal.mem_comap.mpr (Ideal.subset_span ⟨j, hj, ?_⟩)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [map_pow, substForm_X_self]
  refine ⟨fun hP ↦ hfwd hP, fun hP ↦ ?_⟩
  have := hbwd hP
  rwa [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    substForm_substFormInv hM] at this
def formIndex (d : κ → ℝ) (M : κ → ι → K) (P : MvPolynomial (κ × ι) K) : ℝ≥0∞ :=
  ⨆ t : ℝ, ⨆ _ : P ∈ formIdeal t d M, ENNReal.ofReal t
theorem formIndex_eq_weightedOrder {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d M P = weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := by
  have hmem : ∀ t : ℝ, P ∈ formIdeal t d M ↔
      ENNReal.ofReal t ≤ weightedOrder (formWeight i₀ d) (substFormInv i₀ M P) := fun t ↦ by
    rw [mem_formIdeal_iff hM, mem_monIdeal_iff hd]
  refine le_antisymm (iSup_le fun t ↦ iSup_le fun ht ↦ (hmem t).mp ht) (le_of_forall_lt ?_)
  intro c hc
  obtain ⟨c', hcc', hc'ω⟩ := exists_between hc
  have hc'top : c' ≠ ⊤ := ne_top_of_lt hc'ω
  have hc'eq : ENNReal.ofReal c'.toReal = c' := ENNReal.ofReal_toReal hc'top
  refine lt_of_lt_of_le hcc' ?_
  rw [← hc'eq]
  exact le_iSup_of_le c'.toReal
    (le_iSup_of_le ((hmem c'.toReal).mpr (by rw [hc'eq]; exact hc'ω.le)) le_rfl)
end Index
section MultiHom
variable [Fintype ι] [DecidableEq ι] [Finite κ] [DecidableEq κ]
omit [DecidableEq ι] in
theorem isMultiHomogeneous_aeval {d : κ → ℕ} {g : κ × ι → MvPolynomial (κ × ι) K}
    (hg : ∀ p, IsWeightedHomogeneous (blockWeight κ ι) (g p) (blockWeight κ ι p))
    {P : MvPolynomial (κ × ι) K} (hP : IsMultiHomogeneous d P) :
    IsMultiHomogeneous d (aeval g P) := by
  rw [isMultiHomogeneous_iff] at hP ⊢
  exact IsWeightedHomogeneous.aeval hg hP
omit [DecidableEq κ] in
theorem IsMultiHomogeneous.substFormInv {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (i₀ : κ → ι) (M : κ → ι → K) :
    IsMultiHomogeneous d (MvPolynomial.substFormInv i₀ M P) := by
  classical
  refine isMultiHomogeneous_aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  by_cases hi : i = i₀ h
  · have hsum : IsWeightedHomogeneous (blockWeight κ ι)
        (∑ i' ∈ univ.erase (i₀ h), C (M h i') * X ((h, i') : κ × ι))
        (blockWeight κ ι ((h, i) : κ × ι)) := by
      refine IsWeightedHomogeneous.sum _ _ _ fun i' _ ↦ ?_
      have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i') : κ × ι)
      simpa [blockWeight] using hX.C_mul (M h i')
    have hX := isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
    have hsub := (hX.sub hsum).C_mul (M h (i₀ h))⁻¹
    simpa [hi] using hsub
  · simpa [hi] using isWeightedHomogeneous_X K (blockWeight κ ι) ((h, i) : κ × ι)
end MultiHom
section Valuation
variable [Fintype ι] [DecidableEq ι] [Fintype κ] {d : κ → ℝ} {M : κ → ι → K}
omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem exists_forall_apply_ne_zero (hM : ∀ h, M h ≠ 0) : ∃ i₀ : κ → ι, ∀ h, M h (i₀ h) ≠ 0 := by
  have hex : ∀ h, ∃ i, M h i ≠ 0 := fun h ↦ Function.ne_iff.mp (hM h)
  choose i₀ hi₀ using hex
  exact ⟨i₀, hi₀⟩
omit [Fintype ι] [Fintype κ] in
theorem formWeight_ne_top (i₀ : κ → ι) (dd : κ → ℝ) (p : κ × ι) : formWeight i₀ dd p ≠ ⊤ := by
  simp only [formWeight]
  split <;> simp
omit [DecidableEq ι] in
theorem formIndex_smul {a : κ → K} (ha : ∀ h, a h ≠ 0) (P : MvPolynomial (κ × ι) K) :
    formIndex d (fun h i ↦ a h * M h i) P = formIndex d M P := by
  have hform : ∀ h, blockForm (fun h i ↦ a h * M h i) h = C (a h) * blockForm M h := by
    intro h
    rw [blockForm, blockForm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
  have hexp : ∀ j : κ → ℕ, ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h
      = C (∏ h, a h ^ j h) * ∏ h, blockForm M h ^ j h := by
    intro j
    rw [map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun h _ ↦ by rw [hform, mul_pow, map_pow]
  have hideal : ∀ t : ℝ, formIdeal t d (fun h i ↦ a h * M h i) = formIdeal t d M := by
    intro t
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
    · rintro p ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, hexp j]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
    · rintro p ⟨j, hj, rfl⟩
      have hane : (∏ h, a h ^ j h) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun h _ ↦ pow_ne_zero _ (ha h)
      have hback : ∏ h, blockForm M h ^ j h
          = C (∏ h, a h ^ j h)⁻¹ * ∏ h, blockForm (fun h i ↦ a h * M h i) h ^ j h := by
        rw [hexp j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hane, map_one, one_mul]
      rw [SetLike.mem_coe, hback]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, hj, rfl⟩)
  simp only [formIndex, hideal]
end Valuation
end MvPolynomial
end
end

-- DiophantineApproximation.PolynomialGrid
section
open Finset
noncomputable section
namespace Polynomial
theorem exists_eval_hasseDeriv_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {F : R[X]} (hF : F ≠ 0) {e B : ℕ} (hB : 0 < B) (hdeg : F.natDegree ≤ e) :
    ∃ z : ℤ, z.natAbs ≤ B ∧ ∃ i : ℕ, B * i ≤ e ∧ (hasseDeriv i F).eval (z : R) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hMB : B * (e / B) ≤ e := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self e B
  have hdvd : ∀ z : ℤ, z.natAbs ≤ B → (X - C ((z : R))) ^ (e / B + 1) ∣ F := by
    intro z hz
    have h0 : (X : R[X]) ^ (e / B + 1) ∣ taylor (z : R) F := by
      rw [X_pow_dvd_iff]
      intro d hd
      rw [taylor_coeff]
      exact hcon z hz d (le_trans (Nat.mul_le_mul_left B (by omega)) hMB)
    obtain ⟨q, hq⟩ := h0
    refine ⟨taylor (-(z : R)) q, ?_⟩
    have hinv : taylor (-(z : R)) (taylor (z : R) F) = F := by
      rw [taylor_taylor, neg_add_cancel, taylor_zero]
    calc F = taylor (-(z : R)) (taylor (z : R) F) := hinv.symm
      _ = taylorAlgHom (-(z : R)) ((X : R[X]) ^ (e / B + 1) * q) := by rw [hq]; rfl
      _ = (X - C (z : R)) ^ (e / B + 1) * taylor (-(z : R)) q := by
          rw [map_mul, map_pow]
          have hx : (taylorAlgHom (-(z : R))) X = X - C (z : R) := by
            rw [show (taylorAlgHom (-(z : R))) X = taylor (-(z : R)) X from rfl, taylor_X, map_neg,
              ← sub_eq_add_neg]
          rw [hx]
          rfl
  have hmul : ∀ z : ℤ, z.natAbs ≤ B → e / B + 1 ≤ rootMultiplicity ((z : R)) F :=
    fun z hz ↦ (le_rootMultiplicity_iff hF).mpr (hdvd z hz)
  set Z : Finset R := (Finset.Icc (-(B : ℤ)) (B : ℤ)).image (fun z : ℤ ↦ (z : R)) with hZ
  have hcard : #Z = 2 * B + 1 := by
    rw [hZ, Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
    omega
  have hcount : ∀ z ∈ Z, e / B + 1 ≤ F.roots.count z := by
    intro z hzZ
    rw [hZ, Finset.mem_image] at hzZ
    obtain ⟨w, hw, rfl⟩ := hzZ
    rw [Finset.mem_Icc] at hw
    rw [count_roots]
    exact hmul w (by omega)
  have hsub : Z ⊆ F.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset, ← Multiset.count_pos]
    exact lt_of_lt_of_le (Nat.succ_pos _) (hcount z hz)
  have h1 : ∑ z ∈ Z, F.roots.count z ≤ Multiset.card F.roots := by
    rw [← Multiset.toFinset_sum_count_eq F.roots]
    exact Finset.sum_le_sum_of_subset hsub
  have h2 : #Z * (e / B + 1) ≤ ∑ z ∈ Z, F.roots.count z := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum fun z hz ↦ by simpa using hcount z hz
  have h3 : Multiset.card F.roots ≤ e := le_trans (card_roots' F) hdeg
  have h4 : e < B * (e / B + 1) := by
    have h5 := Nat.div_add_mod e B
    have h6 := Nat.mod_lt e hB
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h7 : B * (e / B + 1) ≤ #Z * (e / B + 1) := by
    rw [hcard]
    exact Nat.mul_le_mul_right _ (by omega)
  omega
end Polynomial
namespace MvPolynomial
variable {σ R : Type*} [CommRing R] [DecidableEq σ]
theorem prod_update_eq (n : σ →₀ ℕ) (g : σ → R) (a : σ) (t : R) :
    (n.prod fun j k ↦ (Function.update g a t) j ^ k)
      = t ^ n a * ∏ j ∈ n.support.erase a, g j ^ n j := by
  classical
  rw [Finsupp.prod]
  by_cases ha : a ∈ n.support
  · rw [← Finset.mul_prod_erase _ _ ha, Function.update_self]
    exact congrArg _ (Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  · rw [Finset.erase_eq_of_notMem ha, Finsupp.notMem_support_iff.mp ha, pow_zero, one_mul]
    exact Finset.prod_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (by rintro rfl; exact ha hj)]
theorem erase_support_sub_single (m : σ →₀ ℕ) (a : σ) (i : ℕ) :
    (m - Finsupp.single a i).support.erase a = m.support.erase a := by
  ext j
  simp only [Finset.mem_erase, Finsupp.mem_support_iff, Finsupp.tsub_apply, ne_eq,
    and_congr_right_iff]
  intro hj
  rw [Finsupp.single_eq_of_ne hj, Nat.sub_zero]
noncomputable def toPolynomial (a : σ) (u : σ → R) : MvPolynomial σ R →ₐ[R] Polynomial R :=
  aeval (Function.update (fun j ↦ Polynomial.C (u j)) a Polynomial.X)
theorem toPolynomial_monomial (a : σ) (u : σ → R) (m : σ →₀ ℕ) (b : R) :
    toPolynomial a u (monomial m b)
      = Polynomial.C (b * ∏ j ∈ m.support.erase a, u j ^ m j) * Polynomial.X ^ m a := by
  rw [toPolynomial, aeval_monomial, prod_update_eq]
  simp only [map_mul, map_prod, map_pow, Polynomial.algebraMap_eq]
  ring
theorem natDegree_toPolynomial_le (a : σ) (u : σ → R) (P : MvPolynomial σ R) :
    (toPolynomial a u P).natDegree ≤ P.degreeOf a := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial]
  exact le_trans (Polynomial.natDegree_monomial_le _) (degreeOf_le_iff.mp (le_refl _) m hm)
theorem eval_hasseDeriv_toPolynomial (a : σ) (u : σ → R) (t : R) (i : ℕ)
    (P : MvPolynomial σ R) :
    (Polynomial.hasseDeriv i (toPolynomial a u P)).eval t
      = eval (Function.update u a t) (hasseDeriv (Finsupp.single a i) P) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m b =>
      rw [toPolynomial_monomial, Polynomial.C_mul_X_pow_eq_monomial,
        Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, hasseDeriv_monomial,
        Finsupp.prod_single_index (by simp), eval_monomial, prod_update_eq,
        Finsupp.tsub_apply, Finsupp.single_eq_same, erase_support_sub_single]
      have hj : ∀ j ∈ m.support.erase a, u j ^ (m - Finsupp.single a i) j = u j ^ m j := by
        intro j hj
        rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), Nat.sub_zero]
      rw [Finset.prod_congr rfl hj]
      ring
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, Polynomial.eval_add, hp, hq]
theorem exists_eval_hasseDeriv_ne_zero {k : Type*} [Field k] [CharZero k] {σ : Type*}
    [Finite σ] {f : MvPolynomial σ k} (hf : f ≠ 0) {e : σ → ℕ}
    (he : ∀ j, f.degreeOf j ≤ e j) {B : ℕ} (hB : 0 < B) :
    ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ, (∀ j, B * i j ≤ e j) ∧
      eval (fun j ↦ ((z j : k))) (hasseDeriv i f) ≠ 0 := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Infinite k := CharZero.infinite k
  obtain ⟨w, hw⟩ : ∃ w : σ → k, eval w f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  have key : ∀ s : Finset σ, ∃ z : σ → ℤ, (∀ j, (z j).natAbs ≤ B) ∧ ∃ i : σ →₀ ℕ,
      (∀ j, B * i j ≤ e j) ∧ (∀ j, j ∉ s → i j = 0) ∧
      eval (fun j ↦ if j ∈ s then ((z j : k)) else w j) (hasseDeriv i f) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        refine ⟨fun _ ↦ 0, fun j ↦ by simp, 0, fun j ↦ by simp, fun j _ ↦ rfl, ?_⟩
        simpa [hasseDeriv_zero_apply] using hw
    | insert a s ha ih =>
        obtain ⟨z, hz, i, hi, hisupp, hne⟩ := ih
        set u : σ → k := fun j ↦ if j ∈ s then ((z j : k)) else w j with hu
        set g : MvPolynomial σ k := hasseDeriv i f with hg
        have hF0 : toPolynomial a u g ≠ 0 := by
          intro hc
          refine hne ?_
          have := eval_hasseDeriv_toPolynomial a u (u a) 0 g
          rw [hc] at this
          simp only [map_zero, Polynomial.eval_zero, Finsupp.single_zero,
            hasseDeriv_zero_apply] at this
          rw [Function.update_eq_self] at this
          exact this.symm
        have hdeg : (toPolynomial a u g).natDegree ≤ e a :=
          le_trans (natDegree_toPolynomial_le a u g)
            (le_trans (le_trans (degreeOf_hasseDeriv_le i f a) (Nat.sub_le _ _)) (he a))
        obtain ⟨za, hza, ia, hia, hval⟩ :=
          Polynomial.exists_eval_hasseDeriv_ne_zero hF0 hB hdeg
        rw [eval_hasseDeriv_toPolynomial] at hval
        refine ⟨Function.update z a za, ?_, Finsupp.single a ia + i, ?_, ?_, ?_⟩
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rwa [Function.update_self]
          · rw [Function.update_of_ne hj]; exact hz j
        · intro j
          rcases eq_or_ne j a with rfl | hj
          · rw [Finsupp.add_apply, Finsupp.single_eq_same, hisupp j ha, Nat.add_zero]
            exact hia
          · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj, Nat.zero_add]
            exact hi j
        · intro j hj
          rw [Finset.mem_insert] at hj
          push Not at hj
          rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hj.1, Nat.zero_add]
          exact hisupp j hj.2
        · have hdisj : Disjoint (Finsupp.single a ia).support i.support := by
            refine Finset.disjoint_left.mpr fun j hj1 hj2 ↦ ?_
            have hja : j = a := by simpa using Finsupp.support_single_subset hj1
            subst hja
            exact Finsupp.mem_support_iff.mp hj2 (hisupp j ha)
          rw [← hasseDeriv_comp_of_disjoint hdisj]
          have hpt : (fun j ↦ if j ∈ insert a s then ((Function.update z a za j : k)) else w j)
              = Function.update u a ((za : k)) := by
            funext j
            rcases eq_or_ne j a with rfl | hj
            · rw [Function.update_self, Function.update_self,
                if_pos (Finset.mem_insert_self _ _)]
            · rw [Function.update_of_ne hj, Function.update_of_ne hj, hu]
              simp only [Finset.mem_insert, hj, false_or]
          rw [hpt]
          exact hval
  obtain ⟨z, hz, i, hi, _, hne⟩ := key Finset.univ
  exact ⟨z, hz, i, hi, by simpa using hne⟩
end MvPolynomial
section Acceptance
end Acceptance
end
end

-- DiophantineApproximation.SmallPoint
section
open Finset
noncomputable section
namespace MvPolynomial
section Shift
variable {σ R : Type*} [CommRing R]
def shift (c : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ C (c j) + X j
@[simp]
theorem shift_X (c : σ → R) (j : σ) : shift c (X j) = C (c j) + X j := by simp [shift]
theorem coeff_shift (c : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (shift c P).coeff μ = eval c (hasseDeriv μ P) := by
  have hmap : (MvPolynomial.map (eval c)).comp
      ((aeval (fun j ↦ C (X j) + X j) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R)) :
        MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R))
      = (shift c : MvPolynomial σ R →+* MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [shift]
    · simp [shift]
  have h := congrArg (fun f ↦ (f P).coeff μ) hmap
  simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, RingHom.coe_coe] at h
  rw [← h, coeff_taylor]
end Shift
section Homogeneous
variable {κ ι R : Type*} [CommRing R] [Fintype ι]
theorem isMultiHomogeneous_monomial (μ : κ × ι →₀ ℕ) (c : R) :
    IsMultiHomogeneous (fun h ↦ ∑ i, μ (h, i)) (monomial μ c) := by
  classical
  intro ν hν h
  rcases eq_or_ne μ ν with rfl | hne
  · rfl
  · rw [coeff_monomial, if_neg hne] at hν
    exact absurd rfl hν
theorem IsMultiHomogeneous.degreeOf_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) : P.degreeOf (h, i) ≤ d h := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [← hP (mem_support_iff.mp hm) h]
  exact Finset.single_le_sum (f := fun i ↦ m (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
end Homogeneous
section LinSubst
variable {κ ι ρ R : Type*} [CommRing R] [Fintype ι] [Fintype ρ]
def linSubst (y : κ → ρ → ι → R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ρ) R :=
  aeval fun p : κ × ι ↦ ∑ l, C (y p.1 l p.2) * X (p.1, l)
omit [Fintype ι] in
@[simp]
theorem linSubst_X (y : κ → ρ → ι → R) (h : κ) (i : ι) :
    linSubst y (X (h, i)) = ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
  simp [linSubst]
omit [Fintype ι] in
theorem eval_linSubst (y : κ → ρ → ι → R) (u : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    eval u (linSubst y P) = eval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) P := by
  have h : ((aeval u : MvPolynomial (κ × ρ) R →ₐ[R] R).comp (linSubst y))
      = aeval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, aeval_C, aeval_X, mul_comm]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2
omit [Fintype ι] in
theorem shift_linSubst (y : κ → ρ → ι → R) (z : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    shift z (linSubst y P)
      = linSubst y (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) P) := by
  have h : (shift z).comp (linSubst y)
      = (linSubst y).comp (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hL : shift z (linSubst y (X ((h, i) : κ × ι)))
        = ∑ l, (C (y h l i) * C (z (h, l)) + C (y h l i) * X ((h, l) : κ × ρ)) := by
      rw [linSubst_X, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, shift_X, mul_add]
    have hR : linSubst y
          (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) (X ((h, i) : κ × ι)))
        = (∑ l, C (y h l i) * C (z (h, l))) + ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
      rw [shift_X, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, linSubst_X]
      refine congrArg (fun q ↦ q + ∑ l, C (y h l i) * X ((h, l) : κ × ρ)) ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_comm]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL, hR, Finset.sum_add_distrib]
  exact congrArg (fun f ↦ f P) h
variable [Finite κ]
theorem IsMultiHomogeneous.linSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → R) :
    IsMultiHomogeneous d (MvPolynomial.linSubst y P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun l _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ρ)
      (X ((h, l) : κ × ρ) : MvPolynomial (κ × ρ) R) (blockWeight κ ρ (h, l)) :=
    isWeightedHomogeneous_X R (blockWeight κ ρ) (h, l)
  simpa [blockWeight] using hX.C_mul (y h l i)
theorem exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (y : κ → ρ → ι → R)
    (Q : MvPolynomial (κ × ι) R) {J : κ × ρ →₀ ℕ} (hJ : (linSubst y Q).coeff J ≠ 0) :
    ∃ μ : κ × ι →₀ ℕ, Q.coeff μ ≠ 0 ∧ ∀ h, ∑ l, J (h, l) = ∑ i, μ (h, i) := by
  classical
  have hsum : (linSubst y Q).coeff J
      = ∑ μ ∈ Q.support, (linSubst y (monomial μ (Q.coeff μ))).coeff J := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
  rw [hsum] at hJ
  obtain ⟨μ, hμsupp, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact ⟨μ, mem_support_iff.mp hμsupp,
    fun h ↦ ((isMultiHomogeneous_monomial μ (Q.coeff μ)).linSubst y) hμ h⟩
end LinSubst
section SmallPoint
variable {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ]
  [Finite κ]
theorem exists_eval_hasseDeriv_add_ne_zero {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) (I : κ × ι →₀ ℕ)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 := by
  classical
  have hRmh : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i))
      (linSubst y (hasseDeriv I P)) := (hP.hasseDeriv I).linSubst y
  have hdeg : ∀ p : κ × ρ, (linSubst y (hasseDeriv I P)).degreeOf p ≤ d p.1 := by
    intro p
    obtain ⟨h, l⟩ := p
    exact le_trans (hRmh.degreeOf_le h l) (Nat.sub_le _ _)
  obtain ⟨Z, hZ, J, hJ, hval⟩ := exists_eval_hasseDeriv_ne_zero hne hdeg hB
  have h1 : (shift (fun p ↦ ((Z p : k))) (linSubst y (hasseDeriv I P))).coeff J ≠ 0 := by
    rw [coeff_shift]
    exact hval
  rw [shift_linSubst] at h1
  obtain ⟨μ, hμ, hdegs⟩ := exists_coeff_ne_zero_of_coeff_linSubst_ne_zero y _ h1
  rw [coeff_shift, hasseDeriv_comp] at hμ
  refine ⟨fun h l ↦ Z (h, l), fun h l ↦ hZ (h, l), μ, fun h ↦ ?_, ?_⟩
  · calc B * ∑ i, μ (h, i) = B * ∑ l, J (h, l) := by rw [hdegs h]
      _ = ∑ l, B * J (h, l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l : ρ, d h := Finset.sum_le_sum fun l _ ↦ hJ (h, l)
      _ = Fintype.card ρ * d h := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [add_comm I μ]
    refine right_ne_zero_of_mul (a := ((μ.prod fun j m ↦ (m + I j).choose m : ℕ) : k)) ?_
    rw [← nsmul_eq_mul, ← map_nsmul]
    exact hμ
variable [Fintype κ]
theorem exists_eval_hasseDeriv_ne_zero_of_sum_div_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) {η : ℝ} (hη : 0 < η) (I : κ × ι →₀ ℕ)
    (hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) :
    ∃ z : κ → ρ → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ 2 * Fintype.card ρ / η + 1) ∧
      ∃ I' : κ × ι →₀ ℕ, I ≤ I' ∧
        ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η ∧
        eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv I' P) ≠ 0 := by
  classical
  set B : ℕ := max ⌈2 * (Fintype.card ρ : ℝ) / η⌉₊ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ρ : ℝ) / η := by positivity
  have hBge : 2 * (Fintype.card ρ : ℝ) / η ≤ B := by
    rw [hBdef, Nat.cast_max]
    exact le_max_of_le_left (Nat.le_ceil _)
  have hBle : (B : ℝ) ≤ 2 * Fintype.card ρ / η + 1 := by
    rw [hBdef, Nat.cast_max]
    exact max_le (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
  obtain ⟨z, hz, I₀, hI₀, hval⟩ := exists_eval_hasseDeriv_add_ne_zero hP y I hne hB
  have hcardρ : (Fintype.card ρ : ℝ) ≤ η / 2 * B := by
    rw [div_le_iff₀ hη] at hBge
    linarith
  have hterm : ∀ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ η / 2 := by
    intro h
    have hcast : (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := by
      have h0 : ((B * ∑ i, I₀ (h, i) : ℕ) : ℝ) ≤ ((Fintype.card ρ * d h : ℕ) : ℝ) := by
        exact_mod_cast hI₀ h
      push_cast at h0
      exact h0
    rcases Nat.eq_zero_or_pos (d h) with hd | hd
    · rw [hd, Nat.cast_zero, div_zero]
      linarith
    · have hdR : (0 : ℝ) < d h := by exact_mod_cast hd
      rw [div_le_iff₀ hdR]
      refine le_of_mul_le_mul_left ?_ hBR
      calc (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := hcast
        _ ≤ (η / 2 * B) * (d h : ℝ) := mul_le_mul_of_nonneg_right hcardρ (le_of_lt hdR)
        _ = B * (η / 2 * (d h : ℝ)) := by ring
  have hI₀sum : ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2 := by
    calc ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ ∑ _h : κ, η / 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = Fintype.card κ * η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsplit : ∑ h, (∑ i, (((I + I₀) (h, i) : ℕ) : ℝ)) / (d h : ℝ)
      = (∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ))
        + ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun q ↦ q / (d h : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.add_apply]; push_cast; ring)
  refine ⟨z, fun h l ↦ le_trans (by exact_mod_cast hz h l) hBle, I + I₀, le_self_add, ?_, hval⟩
  rw [hsplit]
  linarith
end SmallPoint
section Acceptance
end Acceptance
end MvPolynomial
end
end

-- DiophantineApproximation.FormIndexSubspace
section
noncomputable section
open Finset
open scoped ENNReal
namespace MvPolynomial
section ZeroCoords
variable {σ K : Type*} [Field K] {s : σ → Prop} [DecidablePred s]
def zeroCoords (s : σ → Prop) [DecidablePred s] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j ↦ if s j then 0 else X j
theorem zeroCoords_monomial_of_forall {ν : σ →₀ ℕ} (hν : ∀ j, s j → ν j = 0) (a : K) :
    zeroCoords s (monomial ν a) = monomial ν a := by
  rw [zeroCoords, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
  refine congrArg (fun q ↦ C a * q) (Finsupp.prod_congr fun j hj ↦ ?_)
  have hsj : ¬ s j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (hν j h)
  simp only [hsj, ite_false]
theorem zeroCoords_monomial_of_exists {ν : σ →₀ ℕ} {j : σ} (hj : s j) (hν : ν j ≠ 0) (a : K) :
    zeroCoords s (monomial ν a) = 0 := by
  rw [zeroCoords, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν) ?_
  simp only [hj, ite_true]
  exact zero_pow hν
theorem coeff_zeroCoords (P : MvPolynomial σ K) {μ : σ →₀ ℕ} (hμ : ∀ j, s j → μ j = 0) :
    (zeroCoords s P).coeff μ = P.coeff μ := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single μ]
  · by_cases hm : μ ∈ P.support
    · rw [zeroCoords_monomial_of_forall hμ, coeff_monomial, if_pos rfl]
    · rw [notMem_support_iff.mp hm]
      simp
  · intro ν _ hne
    by_cases hall : ∀ j, s j → ν j = 0
    · rw [zeroCoords_monomial_of_forall hall, coeff_monomial, if_neg hne]
    · push Not at hall
      obtain ⟨j, hj, hjν⟩ := hall
      rw [zeroCoords_monomial_of_exists hj hjν]
      simp
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp
theorem eval_zeroCoords (u : σ → K) (P : MvPolynomial σ K) :
    eval u (zeroCoords s P) = eval (fun j ↦ if s j then 0 else u j) P := by
  have key : ((aeval u : MvPolynomial σ K →ₐ[K] K).comp (zeroCoords s))
      = aeval (fun j ↦ if s j then (0 : K) else u j) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, zeroCoords, aeval_X, aeval_X]
    by_cases h : s j <;> simp [h]
  have h2 := congrArg (fun f ↦ f P) key
  simpa [aeval_eq_eval] using h2
variable [Infinite K]
omit [DecidablePred s] in
theorem exists_eval_ne_zero_of_coeff_ne_zero {P : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (hμ : ∀ j, s j → μ j = 0) (hcoeff : P.coeff μ ≠ 0) :
    ∃ w : σ → K, (∀ j, s j → w j = 0) ∧ eval w P ≠ 0 := by
  classical
  have hne : zeroCoords s P ≠ 0 := fun h ↦ hcoeff (by rw [← coeff_zeroCoords P hμ, h]; simp)
  have : ∃ u : σ → K, eval u (zeroCoords s P) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun u ↦ by rw [hc u, map_zero])
  obtain ⟨u, hu⟩ := this
  refine ⟨fun j ↦ if s j then 0 else u j, fun j hj ↦ by simp only [hj, ite_true], ?_⟩
  rwa [eval_zeroCoords] at hu
end ZeroCoords
section FormCoord
variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
def formCoordInv (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l i : ι) : K :=
  if i = i₀ h then (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l))
  else if l = i then 1 else 0
omit [Fintype ι] in
theorem formCoordInv_of_eq (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) :
    formCoordInv i₀ M h l (i₀ h) = (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l)) := by
  simp [formCoordInv]
omit [Fintype ι] in
theorem formCoordInv_of_ne (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) {i : ι}
    (hi : i ≠ i₀ h) : formCoordInv i₀ M h l i = if l = i then 1 else 0 := by
  simp [formCoordInv, hi]
theorem substFormInv_eq_linSubst (i₀ : κ → ι) (M : κ → ι → K) :
    substFormInv i₀ M = linSubst (formCoordInv i₀ M) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  obtain ⟨h, i⟩ := p
  rw [linSubst_X]
  rcases eq_or_ne i (i₀ h) with rfl | hi
  · rw [substFormInv_X_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
    have hsum : ∑ l ∈ univ.erase (i₀ h), C (formCoordInv i₀ M h l (i₀ h)) * X ((h, l) : κ × ι)
        = -(C (M h (i₀ h))⁻¹ * ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ h := (Finset.mem_erase.mp hl).1
      rw [formCoordInv_of_eq]
      simp only [hl', ite_false, C_mul, C_neg]
      ring
    rw [hsum, formCoordInv_of_eq, if_pos (rfl : i₀ h = i₀ h), mul_one]
    ring
  · rw [substFormInv_X_of_ne i₀ M hi, Finset.sum_eq_single i]
    · rw [formCoordInv_of_ne i₀ M h i hi, if_pos (rfl : i = i), C_1, one_mul]
    · intro l _ hl
      rw [formCoordInv_of_ne i₀ M h l hi, if_neg hl, C_0, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ i) hc
end FormCoord
section Bridge
variable {K κ ι ρ : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype ρ]
omit [DecidableEq ι] in
theorem exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    {y : κ → ρ → ι → K}
    (hy : ∀ (h : κ) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (y h)))
    {P : MvPolynomial (κ × ι) K} (hP : P ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : formIndex d M P ≤ ENNReal.ofReal t) :
    ∃ I : κ × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ t ∧
      linSubst y (hasseDeriv I P) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  set Q := substFormInv i₀ M P with hQdef
  have hQ0 : Q ≠ 0 := fun h ↦ hP (substFormInv_injective hi₀ (by rw [hQdef] at h; rw [h, map_zero]))
  obtain ⟨ν, hν, hweq⟩ := exists_coeff_ne_zero_weightedOrder_eq (formWeight i₀ d) hQ0
  have hνt : ∑ h, (ν (h, i₀ h) : ℝ) / d h ≤ t := by
    have h1 : ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) ≤ ENNReal.ofReal t := by
      rw [← weight_formWeight hd i₀ ν, ← hweq, ← formIndex_eq_weightedOrder hd hi₀ P]
      exact ht
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h1
  set J : κ × ι →₀ ℕ := ν.filter (fun p ↦ p.2 = i₀ p.1) with hJdef
  have hJapply : ∀ p : κ × ι, J p = if p.2 = i₀ p.1 then ν p else 0 := fun p ↦ by
    rw [hJdef, Finsupp.filter_apply]
  have hJle : J ≤ ν := by
    rw [Finsupp.le_def]
    intro p
    rw [hJapply p]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hJsum : ∀ h : κ, ∑ i, J (h, i) = ν (h, i₀ h) := fun h ↦ by
    rw [Finset.sum_eq_single (i₀ h)]
    · rw [hJapply, if_pos (rfl : i₀ h = i₀ h)]
    · intro i _ hi
      rw [hJapply, if_neg hi]
    · intro hc
      exact absurd (Finset.mem_univ (i₀ h)) hc
  have hsub0 : ∀ p : κ × ι, p.2 = i₀ p.1 → (ν - J) p = 0 := fun p hp ↦ by
    rw [Finsupp.tsub_apply, hJapply p, if_pos hp, Nat.sub_self]
  have hcoeff : (hasseDeriv J Q).coeff (ν - J) ≠ 0 := by
    rw [hasseDeriv_coeff, tsub_add_cancel_of_le hJle]
    have hone : (J.prod fun j k ↦ ((ν - J) j + k).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : J j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjp : j.2 = i₀ j.1 := by
        by_contra hc
        exact hjne (by rw [hJapply j, if_neg hc])
      rw [hsub0 j hjp, Nat.zero_add, Nat.choose_self]
    rw [hone, Nat.cast_one, one_mul]
    exact hν
  obtain ⟨w', hw'0, hw'⟩ :=
    exists_eval_ne_zero_of_coeff_ne_zero (s := fun p : κ × ι ↦ p.2 = i₀ p.1)
      (P := hasseDeriv J Q) hsub0 hcoeff
  have hshift : (shift w' Q).coeff J ≠ 0 := by rw [coeff_shift]; exact hw'
  set pt : κ × ι → K := fun p ↦ ∑ l, w' (p.1, l) * formCoordInv i₀ M p.1 l p.2 with hptdef
  have hsl : shift w' Q = linSubst (formCoordInv i₀ M) (shift pt P) := by
    rw [hQdef, substFormInv_eq_linSubst, shift_linSubst]
  obtain ⟨I, hI, hIdeg⟩ :=
    exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (formCoordInv i₀ M) (shift pt P)
      (by rw [← hsl]; exact hshift)
  refine ⟨I, ?_, ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hνt
    congr 1
    rw [← Nat.cast_sum, ← hIdeg h, hJsum h]
  · have hev : eval pt (hasseDeriv I P) ≠ 0 := by rw [← coeff_shift]; exact hI
    have hker : ∀ h : κ, ∑ i, M h i * pt (h, i) = 0 := by
      intro h
      have h1 : eval pt (blockForm M h) = eval w' (substFormInv i₀ M (blockForm M h)) := by
        rw [substFormInv_eq_linSubst, eval_linSubst]
      rw [substFormInv_blockForm hi₀] at h1
      have h2 : eval pt (blockForm M h) = ∑ i, M h i * pt (h, i) := by
        rw [blockForm, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_C, eval_X]
      rw [h2] at h1
      rw [h1, eval_X, hw'0 (h, i₀ h) rfl]
    have hmem : ∀ h : κ, ∃ u : ρ → K, ∀ i, ∑ l, u l * y h l i = pt (h, i) := by
      intro h
      obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp
        (hy h (fun i ↦ pt (h, i)) (hker h))
      refine ⟨u, fun i ↦ ?_⟩
      have := congrFun hu i
      simpa using this
    choose u hu using hmem
    intro hzero
    have h3 := eval_linSubst y (fun p : κ × ρ ↦ u p.1 p.2) (hasseDeriv I P)
    rw [hzero, map_zero] at h3
    exact hev (by simpa [hu] using h3.symm)
end Bridge
end MvPolynomial
end
end

-- DiophantineApproximation.FormSpecialization
section
noncomputable section
open Finset
open scoped ENNReal
namespace MvPolynomial
section EvalZeroAt
variable {σ R : Type*} [CommRing R] [DecidableEq σ]
def evalZeroAt (t : σ) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun s ↦ if s = t then 0 else X s
theorem coeff_evalZeroAt (t : σ) (P : MvPolynomial σ R) (ν : σ →₀ ℕ) :
    (evalZeroAt t P).coeff ν = if ν t = 0 then P.coeff ν else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial μ a =>
      by_cases hμ : μ t = 0
      · have hprod : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k)
            = μ.prod fun s k ↦ X s ^ k :=
          Finset.prod_congr rfl fun s hs ↦ by
            have hst : s ≠ t := fun hc ↦ (Finsupp.mem_support_iff.mp hs) (hc ▸ hμ)
            simp [hst]
        have hev : evalZeroAt t (monomial μ a) = monomial μ a := by
          rw [evalZeroAt, aeval_monomial, hprod, MvPolynomial.algebraMap_eq, ← monomial_eq]
        rw [hev]
        split_ifs with hν
        · rfl
        · have hne : μ ≠ ν := fun hc ↦ hν (hc ▸ hμ)
          simp [MvPolynomial.coeff_monomial, hne]
      · have hts : t ∈ μ.support := Finsupp.mem_support_iff.mpr hμ
        have hev : evalZeroAt t (monomial μ a) = 0 := by
          rw [evalZeroAt, aeval_monomial]
          have hz : (μ.prod fun s k ↦ (if s = t then (0 : MvPolynomial σ R) else X s) ^ k) = 0 := by
            rw [Finsupp.prod, ← Finset.prod_erase_mul _ _ hts]
            simp [hμ]
          rw [hz, mul_zero]
        rw [hev]
        split_ifs with hν
        · have hne : μ ≠ ν := fun hc ↦ hμ (hc ▸ hν)
          simp [MvPolynomial.coeff_monomial, hne]
        · simp
  | add p q hp hq =>
      have hsum : ((evalZeroAt t p + evalZeroAt t q).coeff ν)
          = (evalZeroAt t p).coeff ν + (evalZeroAt t q).coeff ν := by simp
      have hpq : ((p + q).coeff ν) = p.coeff ν + q.coeff ν := by simp
      rw [map_add, hsum, hp, hq, hpq]
      split_ifs <;> simp
theorem coeff_evalZeroAt_ne_zero {t : σ} {P : MvPolynomial σ R} {ν : σ →₀ ℕ}
    (h : (evalZeroAt t P).coeff ν ≠ 0) : ν t = 0 ∧ P.coeff ν ≠ 0 := by
  rw [coeff_evalZeroAt] at h
  by_cases hν : ν t = 0
  · exact ⟨hν, by rwa [if_pos hν] at h⟩
  · exact absurd (if_neg hν) h
theorem weightedOrder_le_weightedOrder_evalZeroAt (w : σ → ℝ≥0∞) (t : σ)
    (P : MvPolynomial σ R) :
    weightedOrder w P ≤ weightedOrder w (evalZeroAt t P) :=
  le_weightedOrder fun _ hν ↦
    weightedOrder_le_of_coeff_ne_zero (coeff_evalZeroAt_ne_zero hν).2
end EvalZeroAt
section Commute
variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
omit [Fintype ι] [DecidableEq ι] in
@[simp]
theorem evalZeroAt_X_self {σ R : Type*} [CommRing R] [DecidableEq σ] (t : σ) :
    evalZeroAt t (X t : MvPolynomial σ R) = 0 := by simp [evalZeroAt]
omit [Fintype ι] [DecidableEq ι] in
theorem evalZeroAt_X_of_ne {σ R : Type*} [CommRing R] [DecidableEq σ] {s t : σ} (h : s ≠ t) :
    evalZeroAt t (X s : MvPolynomial σ R) = X s := by simp [evalZeroAt, h]
def zeroAt (t : κ × ι) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) = t then 0 else M h i
omit [Fintype ι] in
theorem zeroAt_apply_of_ne {t : κ × ι} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ≠ t) : zeroAt t M h i = M h i := by simp [zeroAt, hc]
theorem evalZeroAt_substFormInv {i₀ : κ → ι} (M : κ → ι → K) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    (P : MvPolynomial (κ × ι) K) :
    evalZeroAt t (substFormInv i₀ M P) = substFormInv i₀ (zeroAt t M) (evalZeroAt t P) := by
  have key : (evalZeroAt t).comp (substFormInv i₀ M)
      = (substFormInv i₀ (zeroAt t M)).comp (evalZeroAt t) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hne : ((h, i₀ h) : κ × ι) ≠ t := fun hc ↦ ht (by rw [← hc])
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i' ∈ univ.erase (i₀ h), evalZeroAt t (C (M h i') * X ((h, i') : κ × ι))
          = ∑ i' ∈ univ.erase (i₀ h), C (zeroAt t M h i') * X ((h, i') : κ × ι) := by
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        by_cases hc : ((h, i') : κ × ι) = t
        · rw [hc, evalZeroAt_X_self, mul_zero, zeroAt]
          simp [← hc]
        · rw [evalZeroAt_X_of_ne hc, zeroAt_apply_of_ne M hc]
      rw [evalZeroAt_X_of_ne hne, substFormInv_X_self, substFormInv_X_self,
        zeroAt_apply_of_ne M hne, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, evalZeroAt_X_of_ne hne, map_sum, hsum]
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases hc : ((h, i) : κ × ι) = t
      · rw [hc, evalZeroAt_X_self, map_zero]
      · rw [evalZeroAt_X_of_ne hc, substFormInv_X_of_ne i₀ _ hi]
  exact congrArg (fun f ↦ f P) key
end Commute
section Elim
variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
theorem exists_layer {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} {M : κ → ι → K}
    (hM : ∀ h, M h (i₀ h) ≠ 0) {t : κ × ι} (ht : t.2 ≠ i₀ t.1)
    {r : κ → ℕ} {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous r P) :
    ∃ (e : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K), (∀ s, s ≠ t → e s = 0) ∧ Q ≠ 0 ∧
      (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e)) ∧
      (∀ ν ∈ Q.support, ν t = 0) ∧
      (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
      formIndex d M P ≤ formIndex d (zeroAt t M) Q := by
  classical
  obtain ⟨t₁, t₂⟩ := t
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (support_eq_empty.mp hc)
  have hSne : (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).Nonempty := hsupp.image _
  set k := (P.support.image fun ν ↦ ν ((t₁, t₂) : κ × ι)).min' hSne with hkdef
  have hkle : ∀ ν ∈ P.support, k ≤ ν ((t₁, t₂) : κ × ι) := fun ν hν ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hν)
  obtain ⟨ν₀, hν₀, hν₀t⟩ : ∃ ν₀ ∈ P.support, ν₀ ((t₁, t₂) : κ × ι) = k :=
    Finset.mem_image.mp (Finset.min'_mem _ hSne)
  set e : κ × ι →₀ ℕ := Finsupp.single ((t₁, t₂) : κ × ι) k with hedef
  have hezero : ∀ s, s ≠ ((t₁, t₂) : κ × ι) → e s = 0 := fun s hs ↦ by
    rw [hedef, Finsupp.single_apply, if_neg (Ne.symm hs)]
  have hele : ∀ ν ∈ P.support, e ≤ ν := by
    intro ν hν s
    rcases eq_or_ne s ((t₁, t₂) : κ × ι) with rfl | hs
    · rw [hedef, Finsupp.single_eq_same]
      exact hkle ν hν
    · rw [hezero s hs]
      exact Nat.zero_le _
  have hmod : modMonomial P e = 0 := by
    ext ν
    by_cases hle : e ≤ ν
    · rw [coeff_modMonomial_of_le _ hle]
      simp
    · rw [coeff_modMonomial_of_not_le _ hle]
      have hns : ν ∉ P.support := fun hc ↦ hle (hele ν hc)
      simp [notMem_support_iff.mp hns]
  have hPR : monomial e 1 * divMonomial P e = P := by
    have h := divMonomial_add_modMonomial P e
    rwa [hmod, add_zero] at h
  set R := divMonomial P e with hRdef
  have hcoeffR : ∀ ν, R.coeff ν = P.coeff (ν + e) := fun ν ↦ by
    rw [hRdef, coeff_divMonomial, add_comm]
  set Q := evalZeroAt ((t₁, t₂) : κ × ι) R with hQdef
  have hcoeffQ : ∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + e) := by
    intro ν hν
    rw [hQdef, coeff_evalZeroAt, if_pos (coeff_evalZeroAt_ne_zero (by rwa [← hQdef])).1,
      hcoeffR]
  have hsuppQ : ∀ ν ∈ Q.support, ν ((t₁, t₂) : κ × ι) = 0 := fun ν hν ↦
    (coeff_evalZeroAt_ne_zero (by rw [← hQdef]; exact mem_support_iff.mp hν)).1
  have hQ0 : Q ≠ 0 := by
    have hle0 : e ≤ ν₀ := hele ν₀ hν₀
    refine fun hc ↦ (mem_support_iff.mp hν₀) ?_
    have hcq : Q.coeff (ν₀ - e) = 0 := by rw [hc]; simp
    rw [hQdef, coeff_evalZeroAt] at hcq
    have hz : (ν₀ - e) ((t₁, t₂) : κ × ι) = 0 := by
      have : e ((t₁, t₂) : κ × ι) = k := by rw [hedef, Finsupp.single_eq_same]
      simp [Finsupp.tsub_apply, this, hν₀t]
    rw [if_pos hz, hcoeffR, tsub_add_cancel_of_le hle0] at hcq
    exact hcq
  refine ⟨e, Q, hezero, hQ0, hcoeffQ, hsuppQ,
    ⟨fun h ↦ r h - ∑ i, e (h, i), fun h ↦ Nat.sub_le _ _, ?_⟩, ?_⟩
  · intro ν hν h
    have hPc : P.coeff (ν + e) ≠ 0 := by rw [← hcoeffQ ν hν]; exact hν
    have hr := hP hPc h
    have hsplit : ∑ i, (ν + e) (h, i) = (∑ i, ν (h, i)) + ∑ i, e (h, i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    change ∑ i, ν (h, i) = r h - ∑ i, e (h, i)
    omega
  · have hne : ((t₁, i₀ t₁) : κ × ι) ≠ (t₁, t₂) := fun hc ↦ ht (congrArg Prod.snd hc).symm
    have hM' : ∀ h, zeroAt ((t₁, t₂) : κ × ι) M h (i₀ h) ≠ 0 := by
      intro h
      rw [zeroAt_apply_of_ne M (fun hc ↦ ht (by rw [← hc]))]
      exact hM h
    have hw : formWeight i₀ d ((t₁, t₂) : κ × ι) = 0 := by simp [formWeight, ht]
    have hXt : substFormInv i₀ M (X ((t₁, t₂) : κ × ι)) = X (t₁, t₂) :=
      substFormInv_X_of_ne i₀ M ht
    have hmone : substFormInv i₀ M (monomial e 1) = monomial e 1 := by
      rw [hedef, ← X_pow_eq_monomial, map_pow, hXt]
    have hsubP : substFormInv i₀ M P = monomial e 1 * substFormInv i₀ M R := by
      rw [← hPR, map_mul, hmone]
    have hweight : Finsupp.weight (formWeight i₀ d) e = 0 := by
      rw [hedef, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), hw, smul_zero]
    rw [formIndex_eq_weightedOrder hd hM, formIndex_eq_weightedOrder hd hM', hsubP,
      weightedOrder_mul (formWeight_ne_top i₀ d), weightedOrder_monomial one_ne_zero, hweight,
      zero_add, hQdef, ← evalZeroAt_substFormInv M ht]
    exact weightedOrder_le_weightedOrder_evalZeroAt _ _ _
end Elim
section ElimSet
variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
def zeroOut (T : Finset (κ × ι)) (M : κ → ι → K) : κ → ι → K :=
  fun h i ↦ if (h, i) ∈ T then 0 else M h i
omit [Fintype ι] [Fintype κ] in
@[simp]
theorem zeroOut_empty (M : κ → ι → K) : zeroOut ∅ M = M := by
  funext h i
  simp [zeroOut]
omit [Fintype ι] [Fintype κ] in
theorem zeroOut_zeroAt (t : κ × ι) (T : Finset (κ × ι)) (M : κ → ι → K) :
    zeroOut T (zeroAt t M) = zeroOut (insert t T) M := by
  funext h i
  simp only [zeroOut, zeroAt, Finset.mem_insert]
  split_ifs <;> tauto
omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_mem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∈ T) : zeroOut T M h i = 0 := by simp [zeroOut, hc]
omit [Fintype ι] [Fintype κ] in
theorem zeroOut_apply_of_notMem {T : Finset (κ × ι)} (M : κ → ι → K) {h : κ} {i : ι}
    (hc : ((h, i) : κ × ι) ∉ T) : zeroOut T M h i = M h i := by simp [zeroOut, hc]
theorem exists_elimination {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {i₀ : κ → ι} (T : Finset (κ × ι)) :
    (∀ t ∈ T, t.2 ≠ i₀ t.1) → ∀ (M : κ → ι → K), (∀ h, M h (i₀ h) ≠ 0) →
      ∀ (r : κ → ℕ) (P : MvPolynomial (κ × ι) K), P ≠ 0 → IsMultiHomogeneous r P →
      ∃ (k : κ × ι →₀ ℕ) (Q : MvPolynomial (κ × ι) K),
        (∀ s, s ∉ T → k s = 0) ∧ Q ≠ 0 ∧
        (∀ ν, Q.coeff ν ≠ 0 → Q.coeff ν = P.coeff (ν + k)) ∧
        (∀ t ∈ T, ∀ ν ∈ Q.support, ν t = 0) ∧
        (∃ r' : κ → ℕ, (∀ h, r' h ≤ r h) ∧ IsMultiHomogeneous r' Q) ∧
        formIndex d M P ≤ formIndex d (zeroOut T M) Q := by
  classical
  induction T using Finset.induction with
  | empty =>
      intro _ M _ r P hP0 hP
      refine ⟨0, P, fun s _ ↦ rfl, hP0, fun ν _ ↦ by simp, fun t ht ↦ absurd ht (by simp),
        ⟨r, fun _ ↦ le_rfl, hP⟩, ?_⟩
      rw [zeroOut_empty]
  | insert t T htT ih =>
      intro hT M hM r P hP0 hP
      have htne : t.2 ≠ i₀ t.1 := hT t (Finset.mem_insert_self t T)
      obtain ⟨e, P₁, hezero, hP₁0, hP₁coeff, hP₁supp, ⟨r₁, hr₁, hP₁⟩, hP₁idx⟩ :=
        exists_layer hd hM htne hP0 hP
      have hM₁ : ∀ h, zeroAt t M h (i₀ h) ≠ 0 := by
        intro h
        rw [zeroAt_apply_of_ne M (fun hc ↦ htne (by rw [← hc]))]
        exact hM h
      obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r₂, hr₂, hQ⟩, hQidx⟩ :=
        ih (fun t' ht' ↦ hT t' (Finset.mem_insert_of_mem ht')) (zeroAt t M) hM₁ r₁ P₁ hP₁0 hP₁
      have hkt : k t = 0 := hkzero t htT
      have hQt : ∀ ν, Q.coeff ν ≠ 0 → ν t = 0 := by
        intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        have h2 := hP₁supp (ν + k) (mem_support_iff.mpr h1)
        simpa [hkt] using h2
      refine ⟨k + e, Q, ?_, hQ0, ?_, ?_, ⟨r₂, fun h ↦ (hr₂ h).trans (hr₁ h), hQ⟩, ?_⟩
      · intro s hs
        rw [Finset.mem_insert] at hs
        push Not at hs
        simp [hkzero s hs.2, hezero s hs.1]
      · intro ν hν
        have h1 : P₁.coeff (ν + k) ≠ 0 := by rw [← hQcoeff ν hν]; exact hν
        rw [hQcoeff ν hν, hP₁coeff (ν + k) h1, add_assoc]
      · intro t' ht' ν hν
        rw [Finset.mem_insert] at ht'
        rcases ht' with rfl | ht'
        · exact hQt ν (mem_support_iff.mp hν)
        · exact hQsupp t' ht' ν hν
      · rw [← zeroOut_zeroAt]
        exact le_trans hP₁idx hQidx
end ElimSet
theorem sum_single_apply {α : Type*} [Fintype α] (c : α → ℕ) (a : α) :
    (∑ b, Finsupp.single b (c b)) a = c a := by
  classical
  rw [Finset.sum_apply',
    Finset.sum_eq_single_of_mem (f := fun b ↦ (Finsupp.single b (c b) : α →₀ ℕ) a) a
      (Finset.mem_univ a) (fun b _ hb ↦ by simp [hb])]
  exact Finsupp.single_eq_same
theorem monomial_eq_prod_X_pow {σ K : Type*} [Field K] [Fintype σ] (ν : σ →₀ ℕ) (a : K) :
    monomial ν a = C a * ∏ p : σ, X p ^ ν p := by
  classical
  rw [monomial_eq, Finsupp.prod]
  refine congrArg _ (Finset.prod_subset (Finset.subset_univ _) fun p _ hp ↦ ?_)
  rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
section DeHom
variable {K : Type*} [Field K] {κ ι : Type*} [DecidableEq ι]
def deHom (i₀ i₁ : κ → ι) : MvPolynomial (κ × ι) K →ₐ[K] MvPolynomial κ K :=
  aeval fun p : κ × ι ↦ if p.2 = i₀ p.1 then X p.1 else if p.2 = i₁ p.1 then 1 else 0
variable (i₀ i₁ : κ → ι)
@[simp]
theorem deHom_X_i₀ (h : κ) : deHom i₀ i₁ (X ((h, i₀ h) : κ × ι)) = (X h : MvPolynomial κ K) := by
  simp [deHom]
theorem deHom_X_i₁ {h : κ} (hne : i₁ h ≠ i₀ h) :
    deHom i₀ i₁ (X ((h, i₁ h) : κ × ι)) = (1 : MvPolynomial κ K) := by
  simp [deHom, hne]
theorem deHom_X_other {h : κ} {i : ι} (h0 : i ≠ i₀ h) (h1 : i ≠ i₁ h) :
    deHom i₀ i₁ (X ((h, i) : κ × ι)) = (0 : MvPolynomial κ K) := by
  simp [deHom, h0, h1]
variable [Finite ι] [Fintype κ]
omit [DecidableEq ι] in
def blockProj (ν : κ × ι →₀ ℕ) : κ →₀ ℕ :=
  ∑ h, Finsupp.single h (ν (h, i₀ h))
omit [DecidableEq ι] [Finite ι] in
theorem blockProj_apply (ν : κ × ι →₀ ℕ) (h : κ) : blockProj i₀ ν h = ν (h, i₀ h) :=
  sum_single_apply _ h
theorem deHom_monomial (hne : ∀ h, i₁ h ≠ i₀ h) {ν : κ × ι →₀ ℕ}
    (hdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ν (h, i) = 0) (a : K) :
    deHom i₀ i₁ (monomial ν a) = monomial (blockProj i₀ ν) a := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hblock : ∀ h : κ, ∏ i, deHom i₀ i₁ (X ((h, i) : κ × ι)) ^ ν (h, i)
      = (X h : MvPolynomial κ K) ^ ν (h, i₀ h) := by
    intro h
    rw [Finset.prod_eq_single_of_mem (i₀ h) (Finset.mem_univ _) (fun i _ hi ↦ ?_), deHom_X_i₀]
    by_cases h1 : i = i₁ h
    · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), one_pow]
    · rw [deHom_X_other i₀ i₁ hi h1, hdrop h i hi h1, pow_zero]
  rw [monomial_eq_prod_X_pow, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_prod, Fintype.prod_prod_type]
  simp only [map_pow]
  rw [Finset.prod_congr rfl fun h _ ↦ hblock h, blockProj, prod_X_pow_eq_monomial_finset_sum,
    C_mul_monomial, mul_one]
end DeHom
section Compare
variable {K : Type*} [Field K] {κ ι : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (i₀ i₁ : κ → ι) {M : κ → ι → K}
omit [Fintype ι] [Fintype κ] in
theorem evalZeroAt_eq_self_iff {t : κ × ι} {P : MvPolynomial (κ × ι) K} :
    evalZeroAt t P = P ↔ ∀ ν ∈ P.support, ν t = 0 := by
  constructor
  · intro h ν hν
    rw [← h] at hν
    exact (coeff_evalZeroAt_ne_zero (mem_support_iff.mp hν)).1
  · intro h
    ext ν
    rw [coeff_evalZeroAt]
    split_ifs with hν
    · rfl
    · exact (notMem_support_iff.mp fun hc ↦ hν (h ν hc)).symm
omit [Fintype κ] [DecidableEq κ] in
theorem deHom_substFormInv (hne : ∀ h, i₁ h ≠ i₀ h) (hM1 : ∀ h, M h (i₀ h) = 1)
    (P : MvPolynomial (κ × ι) K) :
    deHom i₀ i₁ (substFormInv i₀ M P)
      = taylorAt (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ P) := by
  have key : (deHom i₀ i₁).comp (substFormInv i₀ M)
      = (taylorAt (fun h ↦ -(M h (i₁ h)))).comp (deHom i₀ i₁) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    simp only [AlgHom.comp_apply]
    by_cases hi : i = i₀ h
    · subst hi
      have hsum : ∑ i ∈ univ.erase (i₀ h), deHom i₀ i₁ (C (M h i) * X ((h, i) : κ × ι))
          = C (M h (i₁ h)) := by
        rw [Finset.sum_eq_single_of_mem (i₁ h)
          (Finset.mem_erase.mpr ⟨hne h, Finset.mem_univ _⟩) (fun i hi hi1 ↦ ?_)]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_i₁ i₀ i₁ (hne h), mul_one]
        · rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
            deHom_X_other i₀ i₁ (Finset.mem_erase.mp hi).1 hi1, mul_zero]
      rw [substFormInv_X_self, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
        map_sub, deHom_X_i₀, map_sum, hsum, hM1 h, inv_one, map_one, one_mul,
        taylorAt_X]
      rw [map_neg]
      ring
    · rw [substFormInv_X_of_ne i₀ M hi]
      by_cases h1 : i = i₁ h
      · rw [h1, deHom_X_i₁ i₀ i₁ (hne h), map_one]
      · rw [deHom_X_other i₀ i₁ hi h1, map_zero]
  exact congrArg (fun f ↦ f P) key
omit [Fintype ι] [Fintype κ] in
theorem zeroAt_eq_self {t : κ × ι} (M : κ → ι → K) (ht : M t.1 t.2 = 0) : zeroAt t M = M := by
  obtain ⟨t₁, t₂⟩ := t
  funext h i
  simp only [zeroAt]
  split_ifs with hc
  · have h1 : h = t₁ := congrArg Prod.fst hc
    have h2 : i = t₂ := congrArg Prod.snd hc
    subst h1
    subst h2
    exact ht.symm
  · rfl
omit [DecidableEq κ] in
theorem deHom_coeff_correspondence (hne : ∀ h, i₁ h ≠ i₀ h) {r : κ → ℕ}
    {S : MvPolynomial (κ × ι) K} (hS : IsMultiHomogeneous r S)
    (hSdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ S.support, ν (h, i) = 0) :
    (∀ ν ∈ S.support, (deHom i₀ i₁ S).coeff (blockProj i₀ ν) = S.coeff ν) ∧
      ∀ l : κ →₀ ℕ, (deHom i₀ i₁ S).coeff l ≠ 0 → ∃ ν ∈ S.support, blockProj i₀ ν = l := by
  classical
  have hdeHom : deHom i₀ i₁ S
      = ∑ ν ∈ S.support, monomial (blockProj i₀ ν) (S.coeff ν) := by
    conv_lhs => rw [S.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν hν ↦
      deHom_monomial i₀ i₁ hne (fun h i hi0 hi1 ↦ hSdrop h i hi0 hi1 ν hν) _
  have hpair : ∀ ν ∈ S.support, ∀ h, ν (h, i₀ h) + ν (h, i₁ h) = r h := by
    intro ν hν h
    rw [← hS (mem_support_iff.mp hν) h,
      ← Finset.sum_subset (Finset.subset_univ ({i₀ h, i₁ h} : Finset ι))
        (fun i _ hi ↦ hSdrop h i (fun hc ↦ hi (by simp [hc])) (fun hc ↦ hi (by simp [hc])) ν hν),
      Finset.sum_pair (Ne.symm (hne h))]
  have hinj : ∀ ν ∈ S.support, ∀ ν' ∈ S.support, blockProj i₀ ν = blockProj i₀ ν' → ν = ν' := by
    intro ν hν ν' hν' hbp
    ext p
    obtain ⟨h, i⟩ := p
    have h0 : ν (h, i₀ h) = ν' (h, i₀ h) := by
      rw [← blockProj_apply i₀ ν h, ← blockProj_apply i₀ ν' h, hbp]
    by_cases hi0 : i = i₀ h
    · rw [hi0]; exact h0
    · by_cases hi1 : i = i₁ h
      · have e1 := hpair ν hν h
        have e2 := hpair ν' hν' h
        rw [hi1]
        omega
      · rw [hSdrop h i hi0 hi1 ν hν, hSdrop h i hi0 hi1 ν' hν']
  refine ⟨fun ν hν ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hdeHom, coeff_sum, Finset.sum_eq_single_of_mem ν hν (fun ν' hν' hne' ↦ ?_)]
    · simp [coeff_monomial]
    · rw [coeff_monomial]
      exact if_neg (fun hc ↦ hne' (hinj ν' hν' ν hν hc))
  · by_contra hc
    push Not at hc
    rw [hdeHom, coeff_sum] at hl
    exact hl (Finset.sum_eq_zero fun ν hν ↦ by
      rw [coeff_monomial]
      exact if_neg (hc ν hν))
omit [DecidableEq κ] in
theorem formIndex_eq_index_deHom {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) (hne : ∀ h, i₁ h ≠ i₀ h)
    (hM1 : ∀ h, M h (i₀ h) = 1) (hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → M h i = 0)
    {r : κ → ℕ} {Q : MvPolynomial (κ × ι) K} (hQ : IsMultiHomogeneous r Q)
    (hQdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → ∀ ν ∈ Q.support, ν (h, i) = 0) :
    formIndex d M Q = index d (fun h ↦ -(M h (i₁ h))) (deHom i₀ i₁ Q) := by
  classical
  have hM0 : ∀ h, M h (i₀ h) ≠ 0 := fun h ↦ by rw [hM1 h]; exact one_ne_zero
  have hRdrop : ∀ (h : κ) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ (substFormInv i₀ M Q).support, ν (h, i) = 0 := by
    intro h i hi0 hi1
    have hQt : evalZeroAt ((h, i) : κ × ι) Q = Q :=
      evalZeroAt_eq_self_iff.mpr (fun ν hν ↦ hQdrop h i hi0 hi1 ν hν)
    have hcomm := evalZeroAt_substFormInv (t := ((h, i) : κ × ι)) M hi0 Q
    rw [hQt, zeroAt_eq_self M (hMdrop h i hi0 hi1)] at hcomm
    exact evalZeroAt_eq_self_iff.mp hcomm
  obtain ⟨hcoeff, hsurj⟩ :=
    deHom_coeff_correspondence i₀ i₁ hne (hQ.substFormInv i₀ M) hRdrop
  have hwt : ∀ ν : κ × ι →₀ ℕ,
      Finsupp.weight (fun h ↦ ENNReal.ofReal (d h)⁻¹) (blockProj i₀ ν)
        = Finsupp.weight (formWeight i₀ d) ν := by
    intro ν
    rw [weight_formWeight hd, Finsupp.weight_ofReal_inv d hd,
      Finsupp.sum_fintype _ _ (by simp)]
    exact congrArg _ (Finset.sum_congr rfl fun h _ ↦ by rw [blockProj_apply])
  have hord : weightedOrder (formWeight i₀ d) (substFormInv i₀ M Q)
      = weightedOrder (fun h ↦ ENNReal.ofReal (d h)⁻¹)
          (deHom i₀ i₁ (substFormInv i₀ M Q)) := by
    refine le_antisymm (le_weightedOrder fun l hl ↦ ?_) (le_weightedOrder fun ν hν ↦ ?_)
    · obtain ⟨ν, hν, rfl⟩ := hsurj l hl
      rw [hwt]
      exact weightedOrder_le_of_coeff_ne_zero (mem_support_iff.mp hν)
    · rw [← hwt ν]
      exact weightedOrder_le_of_coeff_ne_zero
        (by rw [hcoeff ν (mem_support_iff.mpr hν)]; exact hν)
  rw [formIndex_eq_weightedOrder hd hM0, index_eq_weightedOrder d hd,
    ← deHom_substFormInv i₀ i₁ hne hM1]
  exact hord
end Compare
end MvPolynomial
end
end

-- ArithmeticHeights.Polynomial
section
namespace Finsupp
open Height
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α : Type*}
omit [AdmissibleAbsValues K] in
lemma bddAbove_range_apply (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun i : α ↦ v (x i)) := by
  classical
  refine (Set.Finite.subset (Finset.finite_toSet
    (insert 0 (x.support.image fun a ↦ v (x a)))) ?_).bddAbove
  rintro _ ⟨i, rfl⟩
  rcases eq_or_ne (x i) 0 with h | h
  · simp [h]
  · exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))
omit [AdmissibleAbsValues K] in
lemma iSup_apply_eq_iSup_support (x : α →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ i : α, v (x i)) = ⨆ i : x.support, v (x i.val) := by
  refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (bddAbove_range_apply x v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases eq_or_ne (x i) 0 with h | h
  · simp only [h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · exact Finite.le_ciSup_of_le (⟨i, Finsupp.mem_support_iff.mpr h⟩ : x.support) le_rfl
theorem mulHeight_coe_eq (x : α →₀ K) : Height.mulHeight ⇑x = x.mulHeight := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : IsEmpty ((0 : α →₀ K).support : Type _) := by
      simp only [Finsupp.support_zero]; infer_instance
    rw [Finsupp.coe_zero, Height.mulHeight_zero, Finsupp.mulHeight]
    exact (Height.mulHeight_eq_one_of_subsingleton _).symm
  have hx' : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hxs : (fun i : x.support ↦ x i.val) ≠ 0 := by
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
    exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩
  rw [Height.mulHeight_eq hx', Finsupp.mulHeight, Height.mulHeight_eq hxs]
  congr 1
  · congr 2
    ext1 v
    exact iSup_apply_eq_iSup_support x v
  · exact finprod_congr fun v ↦ iSup_apply_eq_iSup_support x v.val
theorem logHeight_eq (x : α →₀ K) : x.logHeight = Real.log x.mulHeight :=
  congrArg Real.log (mulHeight_coe_eq x)
theorem mulHeight_eq_mulHeight_comp {ι : Type*} [Finite ι] (x : α →₀ K) (f : ι → α)
    (hf : Function.Injective f) (hx : ∀ a ∈ x.support, a ∈ Set.range f) :
    x.mulHeight = Height.mulHeight fun i ↦ x (f i) := by
  have hbij : Function.Bijective
      (fun i : Function.support (fun i ↦ x (f i)) ↦
        (⟨f i.val, Finsupp.mem_support_iff.mpr i.prop⟩ : x.support)) := by
    refine ⟨fun i j h ↦ Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hx a ha
    exact ⟨⟨i, Finsupp.mem_support_iff.mp ha⟩, rfl⟩
  rw [Height.mulHeight_eq_mulHeight_restrict_support fun i ↦ x (f i), Finsupp.mulHeight,
    ← Height.mulHeight_comp_equiv (Equiv.ofBijective _ hbij)]
  rfl
theorem mulHeight_eq_mulHeight_subtype {s : Finset α} (x : α →₀ K) (hx : x.support ⊆ s) :
    x.mulHeight = Height.mulHeight fun i : s ↦ x i.val :=
  x.mulHeight_eq_mulHeight_comp Subtype.val Subtype.val_injective fun _ ha ↦ ⟨⟨_, hx ha⟩, rfl⟩
@[simp]
theorem mulHeight_zero : (0 : α →₀ K).mulHeight = 1 := by
  rw [← mulHeight_coe_eq, Finsupp.coe_zero, Height.mulHeight_zero]
theorem one_le_mulHeight (x : α →₀ K) : 1 ≤ x.mulHeight :=
  Height.one_le_mulHeight _
theorem mulHeight_pos (x : α →₀ K) : 0 < x.mulHeight :=
  Height.mulHeight_pos _
theorem logHeight_nonneg (x : α →₀ K) : 0 ≤ x.logHeight :=
  (logHeight_eq x).symm ▸ Real.log_nonneg x.one_le_mulHeight
end Finsupp
namespace Polynomial
open Height
section General
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
noncomputable def mulHeight (p : K[X]) : ℝ := Finsupp.mulHeight p.toFinsupp.coeff
noncomputable def logHeight (p : K[X]) : ℝ := Real.log p.mulHeight
theorem logHeight_eq_log_mulHeight (p : K[X]) : p.logHeight = Real.log p.mulHeight := rfl
theorem one_le_mulHeight (p : K[X]) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _
theorem mulHeight_pos (p : K[X]) : 0 < p.mulHeight := Finsupp.mulHeight_pos _
theorem logHeight_nonneg (p : K[X]) : 0 ≤ p.logHeight := Real.log_nonneg p.one_le_mulHeight
@[simp]
theorem mulHeight_zero : (0 : K[X]).mulHeight = 1 := Finsupp.mulHeight_zero
@[simp]
theorem mulHeight_monomial (n : ℕ) (a : K) : (monomial n a).mulHeight = 1 := by
  have hcov : ∀ m ∈ (monomial n a : K[X]).support, m ∈ Set.range fun _ : Fin 1 ↦ n :=
    fun m hm ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset n a hm)).symm⟩
  rw [Polynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp (monomial n a : K[X]).toFinsupp.coeff _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _
@[simp]
theorem mulHeight_C (a : K) : (C a).mulHeight = 1 := by
  rw [← monomial_zero_left, mulHeight_monomial]
@[simp]
theorem mulHeight_one : (1 : K[X]).mulHeight = 1 := by rw [← C_1, mulHeight_C]
end General
section NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end NumberField
end Polynomial
namespace MvPolynomial
open Height
section General
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}
noncomputable def mulHeight (p : MvPolynomial σ K) : ℝ := Finsupp.mulHeight (AddMonoidAlgebra.coeff p)
noncomputable def logHeight (p : MvPolynomial σ K) : ℝ := Real.log p.mulHeight
theorem logHeight_eq_log_mulHeight (p : MvPolynomial σ K) :
    p.logHeight = Real.log p.mulHeight := rfl
theorem one_le_mulHeight (p : MvPolynomial σ K) : 1 ≤ p.mulHeight := Finsupp.one_le_mulHeight _
theorem mulHeight_pos (p : MvPolynomial σ K) : 0 < p.mulHeight := Finsupp.mulHeight_pos _
theorem logHeight_nonneg (p : MvPolynomial σ K) : 0 ≤ p.logHeight :=
  Real.log_nonneg p.one_le_mulHeight
@[simp]
theorem mulHeight_zero : (0 : MvPolynomial σ K).mulHeight = 1 := Finsupp.mulHeight_zero
@[simp]
theorem mulHeight_monomial (m : σ →₀ ℕ) (a : K) : (monomial m a).mulHeight = 1 := by
  have hcov : ∀ s ∈ (monomial m a : MvPolynomial σ K).support,
      s ∈ Set.range fun _ : Fin 1 ↦ m :=
    fun s hs ↦ ⟨0, (Finset.mem_singleton.mp (support_monomial_subset hs)).symm⟩
  rw [MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_comp _ _ (fun i j _ ↦ Subsingleton.elim i j) hcov]
  exact Height.mulHeight_eq_one_of_subsingleton _
@[simp]
theorem mulHeight_C (a : K) : (C a : MvPolynomial σ K).mulHeight = 1 := by
  rw [← monomial_zero', mulHeight_monomial]
@[simp]
theorem mulHeight_one : (1 : MvPolynomial σ K).mulHeight = 1 := by rw [← C_1, mulHeight_C]
end General
section NumberField
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {σ : Type*}
end NumberField
end MvPolynomial
section Examples
open Height Polynomial
end Examples
end

-- ArithmeticHeights.GaussLemma
section
namespace Finsupp
open Height AdmissibleAbsValues
variable {K : Type*} [Field K] {α β γ : Type*}
lemma exists_min_eq_iSup_apply {δ : Type*} [LinearOrder δ] (f : α → δ) {x : α →₀ K} (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) :
    ∃ i, v (x i) = (⨆ m : α, v (x m)) ∧ ∀ a, f a < f i → v (x a) < ⨆ m : α, v (x m) := by
  classical
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hpos : 0 < ⨆ m : α, v (x m) :=
    lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hi₁))
      (le_ciSup (bddAbove_range_apply x v) i₁)
  have hne : Nonempty x.support := ⟨⟨i₁, hi₁⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : x.support, v (x i.val) = ⨆ i : x.support, v (x i.val) :=
    exists_eq_ciSup_of_finite
  have hSne : (x.support.filter fun m ↦ v (x m) = ⨆ m : α, v (x m)).Nonempty :=
    ⟨i₀.val, by simp [i₀.prop, hi₀, iSup_apply_eq_iSup_support x]⟩
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image _ f hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le (le_ciSup (bddAbove_range_apply x v) a) with h | h
  · refine absurd (hmin a (Finset.mem_filter.mpr ⟨?_, h⟩)) ha.not_ge
    refine Finsupp.mem_support_iff.mpr fun hc ↦ ?_
    rw [hc, map_zero] at h
    exact hpos.ne h
  · exact h
variable [AdmissibleAbsValues K]
end Finsupp
namespace Polynomial
open Height AdmissibleAbsValues
section LocalFactor
variable {K : Type*} [Field K]
theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = p.gaussNorm v 1 := by
  rw [← Polynomial.gaussNorm_coe_powerSeries v p zero_le_one, PowerSeries.gaussNorm_eq]
  simp
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : K[X]} (hp : p ≠ 0) :
    0 < ⨆ n : ℕ, v (p.coeff n) := by
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp
  exact lt_of_lt_of_le (v.pos (Polynomial.mem_support_iff.mp hn))
    (le_ciSup (Finsupp.bddAbove_range_apply p.toFinsupp.coeff v) n)
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n)) = (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) := by
  simp only [iSup_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul hv one_pos p q
end LocalFactor
section Heights
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
omit [AdmissibleAbsValues K] in
private lemma coeff_ne_zero {p : K[X]} (hp : p ≠ 0) : p.toFinsupp.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (Polynomial.support_nonempty.mpr hp)
end Heights
end Polynomial
namespace MvPolynomial
open Height AdmissibleAbsValues
section LocalFactor
variable {K : Type*} [Field K] {σ : Type*}
private lemma coeff_ne_zero {p : MvPolynomial σ K} (hp : p ≠ 0) :
    (AddMonoidAlgebra.coeff p) ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (MvPolynomial.support_nonempty.mpr hp)
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    0 < ⨆ m : σ →₀ ℕ, v (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (coeff_ne_zero hp)
  exact lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hm))
    (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v) m)
private lemma iSup_coeff_mul_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v
  have hbq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff q) v
  have hnp : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (p.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnq : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (q.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [MvPolynomial.coeff_mul]
  refine hv.apply_sum_le.trans (Real.iSup_le ?_ (by positivity))
  rintro ⟨⟨a, b⟩, hab⟩
  rw [map_mul]
  exact mul_le_mul (le_ciSup hbp a) (le_ciSup hbq b) (v.nonneg _) hnp
private lemma le_iSup_coeff_mul [LinearOrder σ] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (⨆ m : σ →₀ ℕ, v (p.coeff m)) * (⨆ m : σ →₀ ℕ, v (q.coeff m))
      ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff p) v
  have hbq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff q) v
  have hbpq := Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff (p * q)) v
  obtain ⟨i, hi, hilt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hp) v
  obtain ⟨j, hj, hjlt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (coeff_ne_zero hq) v
  change v (p.coeff i) = ⨆ m : σ →₀ ℕ, v (p.coeff m) at hi
  change v (q.coeff j) = ⨆ m : σ →₀ ℕ, v (q.coeff m) at hj
  have key : v ((p * q).coeff (i + j)) = v (p.coeff i * q.coeff j) := by
    rw [MvPolynomial.coeff_mul]
    refine hv.apply_sum_eq_of_lt (l := fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      (fun a ↦ (v.map_neg a).symm) (k := (i, j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hane : a ≠ i := by
      rintro rfl
      exact hne (by simp [add_left_cancel hsum])
    rw [map_mul, map_mul, hi, hj]
    rcases lt_or_gt_of_ne (fun h ↦ hane (toLex.injective h)) with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbq b) (v.nonneg _))
        (mul_lt_mul_of_pos_right (hilt a h) (iSup_coeff_pos hq))
    · have hb : toLex b < toLex j := by
        have heq : toLex a + toLex b = toLex i + toLex j := by
          rw [← toLex_add, ← toLex_add, hsum]
        by_contra hcon
        exact absurd heq (ne_of_gt (add_lt_add_of_lt_of_le h (not_lt.mp hcon)))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_ciSup hbp a) (v.nonneg _))
        (mul_lt_mul_of_pos_left (hjlt b hb) (iSup_coeff_pos hp))
  calc (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)
      = v ((p * q).coeff (i + j)) := by rw [key, map_mul, hi, hj]
    _ ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := le_ciSup hbpq _
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact le_antisymm (iSup_coeff_mul_le hv p q) (le_iSup_coeff_mul hv hp hq)
end LocalFactor
section Heights
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}
end Heights
end MvPolynomial
section Examples
open Height Polynomial
end Examples
end

-- ArithmeticHeights.Gelfond
section
namespace Nat
end Nat
namespace Finsupp
open Finset
variable {K : Type*} [Field K]
private lemma sum_antidiagonal_le {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    [HasAntidiagonal α] (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  classical
  calc v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ ∑ a ∈ antidiagonal m, v (x a.1 * y a.2) := v.sum_le _ _
    _ = ∑ a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support), v (x a.1 * y a.2) :=
        (Finset.sum_filter_of_ne fun a _ ha ↦ by
          refine Finsupp.mem_support_iff.mpr fun hc ↦ ha ?_
          rw [hc, zero_mul, map_zero]).symm
    _ ≤ ∑ _a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support),
          (⨆ i : α, v (x i)) * ⨆ i : α, v (y i) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [map_mul]
        exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
          (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
            (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        · exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a ha b hb hab ↦ Prod.ext hab (by
              have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
              have hb' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
              rw [← hab] at hb'
              exact add_left_cancel (ha'.trans hb'.symm)))
end Finsupp
namespace Polynomial
open Height AdmissibleAbsValues Finset
section LocalFactor
variable {K : Type*} [Field K]
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  have hnn : (0 : ℝ) ≤ (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v p.toFinsupp.coeff q.toFinsupp.coeff n
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ n : ℕ, v (p.coeff n))]
    exact Finsupp.sum_antidiagonal_le v q.toFinsupp.coeff p.toFinsupp.coeff n
end LocalFactor
section Complex
end Complex
section Heights
variable {K : Type*} [Field K] [AdmissibleAbsValues K]
end Heights
section NumberField
variable {K : Type*} [Field K] [NumberField K]
end NumberField
end Polynomial
namespace MvPolynomial
open Height AdmissibleAbsValues Finset
section LocalFactor
variable {K : Type*} [Field K] {σ : Type*}
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.sum_antidiagonal_le v (AddMonoidAlgebra.coeff p) (AddMonoidAlgebra.coeff q) m
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ m : σ →₀ ℕ, v (p.coeff m))]
    exact Finsupp.sum_antidiagonal_le v (AddMonoidAlgebra.coeff q) (AddMonoidAlgebra.coeff p) m
end LocalFactor
section Heights
variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}
end Heights
end MvPolynomial
section Examples
open Height Polynomial
end Examples
end

-- DiophantineApproximation.BoxMonomial
section
open Finsupp
noncomputable section
namespace MvPolynomial
section Monomials
variable {σ : Type*} [Fintype σ] {d : σ → ℕ}
def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)
theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (congrArg (fun v : σ →₀ ℕ ↦ v j) h)
theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  rfl
theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)
end Monomials
section OfBox
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K] {d : σ → ℕ}
end OfBox
section Row
variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]
end Row
section Height
variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}
theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha
end Height
section Absolute
variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [NumberField K] {d : σ → ℕ}
end Absolute
section Acceptance
end Acceptance
end MvPolynomial
end
end

-- DiophantineApproximation.MvHasseDerivHeight
section
open Nat
noncomputable section
namespace AbsoluteValue
variable {K : Type*} [Field K]
theorem apply_natCast_le (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      calc v ((n : K) + 1) ≤ v (n : K) + v 1 := v.add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [v.map_one]; linarith
end AbsoluteValue
namespace MvPolynomial
variable {σ K : Type*} [Field K]
theorem prod_choose_le_two_pow (μ m : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (m j).choose k) ≤ 2 ^ (m.sum fun _ k ↦ k) := by
  classical
  calc (μ.prod fun j k ↦ (m j).choose k) ≤ ∏ j ∈ μ.support, 2 ^ m j :=
        Finset.prod_le_prod' fun j _ ↦ Nat.choose_le_two_pow (m j) (μ j)
    _ = 2 ^ ∑ j ∈ μ.support, m j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ ∑ j ∈ μ.support ∪ m.support, m j :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    _ = 2 ^ (m.sum fun _ k ↦ k) := by
        rw [Finsupp.sum]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj).symm
theorem sum_le_totalDegree_of_coeff_ne_zero {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (h : P.coeff m ≠ 0) : (m.sum fun _ k ↦ k) ≤ P.totalDegree :=
  le_totalDegree (mem_support_iff.mpr h)
theorem iSup_coeff_hasseDeriv_le (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [hasseDeriv_coeff, map_mul]
  rcases eq_or_ne (P.coeff (n + μ)) 0 with h | h
  · rw [h, map_zero, mul_zero]
    positivity
  · have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 2 ^ P.totalDegree := by
      refine (v.apply_natCast_le _).trans ?_
      have h1 : (μ.prod fun j k ↦ (n j + k).choose k) ≤ 2 ^ ((n + μ).sum fun _ k ↦ k) := by
        refine le_trans (le_of_eq ?_) (prod_choose_le_two_pow μ (n + μ))
        exact Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
      have h2 : ((n + μ).sum fun _ k ↦ k) ≤ P.totalDegree := sum_le_totalDegree_of_coeff_ne_zero h
      calc ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : ℝ)
          ≤ ((2 ^ ((n + μ).sum fun _ k ↦ k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ P.totalDegree : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
        _ = 2 ^ P.totalDegree := by push_cast; ring
    exact mul_le_mul hc (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) (n + μ))
      (v.nonneg _) (by positivity)
theorem iSup_coeff_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) hnn
  rw [hasseDeriv_coeff, map_mul]
  have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 1 :=
    hv.apply_natCast_le_one
  calc v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) * v (P.coeff (n + μ))
      ≤ 1 * v (P.coeff (n + μ)) := by gcongr
    _ = v (P.coeff (n + μ)) := one_mul _
    _ ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
        le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) (n + μ)
end MvPolynomial
end
end

-- DiophantineApproximation.PolynomialDeterminantHeight
section
open Finset Height AdmissibleAbsValues
namespace MvPolynomial
section Support
variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]
end Support
section Local
variable {K : Type*} [Field K] {σ ι : Type*} {v : AbsoluteValue K ℝ}
theorem bddAbove_range_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) :
    BddAbove (Set.range fun ν ↦ v (P.coeff ν)) :=
  Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v
theorem le_iSup_coeff (P : MvPolynomial σ K) (v : AbsoluteValue K ℝ) (ν : σ →₀ ℕ) :
    v (P.coeff ν) ≤ ⨆ ρ, v (P.coeff ρ) :=
  le_ciSup (bddAbove_range_coeff P v) ν
theorem iSup_coeff_one (v : AbsoluteValue K ℝ) :
    (⨆ ν : σ →₀ ℕ, v ((1 : MvPolynomial σ K).coeff ν)) = 1 := by
  classical
  have h0 : v ((1 : MvPolynomial σ K).coeff 0) = 1 := by
    rw [MvPolynomial.coeff_one, if_pos rfl, map_one]
  refine le_antisymm (Real.iSup_le (fun ν ↦ ?_) zero_le_one) (le_of_eq_of_le h0.symm
    (le_iSup_coeff _ v 0))
  rcases eq_or_ne ν 0 with rfl | h
  · exact le_of_eq h0
  · rw [MvPolynomial.coeff_one, if_neg (Ne.symm h), map_zero]
    exact zero_le_one
theorem iSup_coeff_sum_le (s : Finset ι) (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ #s * C := by
  refine Real.iSup_le (fun ν ↦ ?_) (by positivity)
  rw [coeff_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ a ∈ s, v ((f a).coeff ν) ≤ ∑ _a ∈ s, C :=
        Finset.sum_le_sum fun a ha ↦ le_trans (le_iSup_coeff _ v ν) (hf a ha)
    _ = #s * C := by rw [Finset.sum_const, nsmul_eq_mul]
theorem iSup_coeff_sum_le_of_isNonarchimedean (hv : IsNonarchimedean v) (s : Finset ι)
    (f : ι → MvPolynomial σ K) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ a ∈ s, (⨆ ν, v ((f a).coeff ν)) ≤ C) :
    (⨆ ν, v ((∑ a ∈ s, f a).coeff ν)) ≤ C := by
  refine Real.iSup_le (fun ν ↦ ?_) hC
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hC
  rw [coeff_sum]
  obtain ⟨b, hb, hble⟩ := hv.finset_image_add_of_nonempty (g := fun a ↦ (f a).coeff ν) hs
  exact le_trans hble (le_trans (le_iSup_coeff _ v ν) (hf b hb))
end Local
section Det
variable {K : Type*} [Field K] {σ : Type*} {v : AbsoluteValue K ℝ} {n : ℕ}
variable [AdmissibleAbsValues K]
end Det
end MvPolynomial
end

-- DiophantineApproximation.GeneralizedRothLemma
section
noncomputable section
open Finset Height AdmissibleAbsValues
open scoped ENNReal
namespace Height
variable {K : Type} [Field K] [AdmissibleAbsValues K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem mulHeight_le_prod_mulHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0) :
    mulHeight b ≤ ∏ i ∈ univ.erase i₀, mulHeight₁ (b i / b i₀) := by
  classical
  have hci₀ : b i₀ / b i₀ = 1 := div_self hb
  have hbc : mulHeight (fun i ↦ b i / b i₀) = mulHeight b := by
    have hsmul : (fun i ↦ b i / b i₀) = (b i₀)⁻¹ • b := by
      funext i
      simp [div_eq_inv_mul, mul_comm]
    rw [hsmul, mulHeight_smul_eq_mulHeight b (inv_ne_zero hb)]
  have hx : ∀ a : {i : ι // i ∈ univ.erase i₀},
      (![b a.val / b i₀, 1] : Fin 2 → K) ≠ 0 := by
    intro a hc0
    have h1 := congrFun hc0 1
    simp at h1
  have htab := mulHeight_fun_prod_eq (x := fun a : {i : ι // i ∈ univ.erase i₀} ↦
    (![b a.val / b i₀, 1] : Fin 2 → K)) hx
  have hcomp : (fun i ↦ b i / b i₀)
      = (fun I : {i : ι // i ∈ univ.erase i₀} → Fin 2 ↦
          ∏ a, (![b a.val / b i₀, 1] : Fin 2 → K) (I a)) ∘
        (fun i ↦ fun a : {i : ι // i ∈ univ.erase i₀} ↦ if a.val = i then 0 else 1) := by
    funext i
    simp only [Function.comp_apply]
    by_cases hi : i = i₀
    · rw [hi, hci₀]
      refine (Finset.prod_eq_one fun a _ ↦ ?_).symm
      have hane : a.val ≠ i₀ := (Finset.mem_erase.mp a.prop).1
      simp [hane]
    · have hmem : i ∈ univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
      rw [Finset.prod_eq_single_of_mem (⟨i, hmem⟩ : {i : ι // i ∈ univ.erase i₀})
        (Finset.mem_univ _) (fun a _ ha ↦ ?_)]
      · simp
      · have hav : a.val ≠ i := fun hc2 ↦ ha (Subtype.ext hc2)
        simp [hav]
  rw [← hbc, hcomp]
  refine le_trans (mulHeight_comp_le _ _) ?_
  rw [htab, ← Finset.prod_coe_sort (univ.erase i₀) (fun i ↦ mulHeight₁ (b i / b i₀))]
  exact le_of_eq (Finset.prod_congr rfl fun a _ ↦ (mulHeight₁_eq_mulHeight _).symm)
theorem exists_logHeight_le_mul_logHeight₁_div (b : ι → K) (i₀ : ι) (hb : b i₀ ≠ 0)
    (hne : (univ.erase i₀).Nonempty) :
    ∃ i₁, i₁ ≠ i₀ ∧
      logHeight b ≤ (#(univ.erase i₀) : ℝ) * logHeight₁ (b i₁ / b i₀) := by
  classical
  obtain ⟨i₁, hi₁, hmax⟩ :=
    Finset.exists_max_image (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀)) hne
  refine ⟨i₁, (Finset.mem_erase.mp hi₁).1, ?_⟩
  have h1 : logHeight b ≤ ∑ i ∈ univ.erase i₀, logHeight₁ (b i / b i₀) := by
    simp only [logHeight_eq_log_mulHeight, logHeight₁_eq_log_mulHeight₁]
    rw [← Real.log_prod (fun i (_ : i ∈ univ.erase i₀) ↦ (mulHeight₁_pos (b i / b i₀)).ne')]
    exact Real.log_le_log (mulHeight_pos b) (mulHeight_le_prod_mulHeight₁_div b i₀ hb)
  refine h1.trans ?_
  have h2 := Finset.sum_le_card_nsmul (univ.erase i₀) (fun i ↦ logHeight₁ (b i / b i₀))
    (logHeight₁ (b i₁ / b i₀)) hmax
  rwa [nsmul_eq_mul] at h2
end Height
namespace MvPolynomial
variable {K : Type} [Field K] [AdmissibleAbsValues K]
theorem mulHeight_le_of_coeff_subfamily {σ τ : Type} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.mulHeight ≤ Q.mulHeight := by
  classical
  choose f hf hval using h
  rw [MvPolynomial.mulHeight, MvPolynomial.mulHeight,
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) (le_of_eq rfl),
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff Q) (le_of_eq rfl)]
  have key := Height.mulHeight_comp_le
      (fun ν : {ν // ν ∈ P.support} ↦ (⟨f ν.val ν.prop, hf ν.val ν.prop⟩ :
        {μ // μ ∈ Q.support}))
      (fun μ : {μ // μ ∈ Q.support} ↦ Q.coeff μ.val)
  refine le_trans (le_of_eq ?_) key
  exact congrArg Height.mulHeight (_root_.funext fun ν ↦ hval ν.val ν.prop)
theorem logHeight_le_of_coeff_subfamily {σ τ : Type} {P : MvPolynomial σ K}
    {Q : MvPolynomial τ K} (h : ∀ ν ∈ P.support, ∃ μ ∈ Q.support, P.coeff ν = Q.coeff μ) :
    P.logHeight ≤ Q.logHeight :=
  Real.log_le_log (Finsupp.mulHeight_pos _) (mulHeight_le_of_coeff_subfamily h)
section Main
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
variable [hrth : Fact OMA.R_mo_11212_R2_H1_R1.H2]
include hrth
omit [DecidableEq ι] in
theorem formIndex_le_of_degree_ratio {n m : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {d : Fin (m + 1) → ℕ} (hd1 : ∀ h, 1 ≤ d h)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1 / 2)
    (hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc)
    {r : Fin (m + 1) → ℕ} {P : MvPolynomial (Fin (m + 1) × ι) K} (hP0 : P ≠ 0)
    (hP : IsMultiHomogeneous r P) (hrd : ∀ h, r h ≤ d h)
    {M : Fin (m + 1) → ι → K} (hM : ∀ h, M h ≠ 0)
    (hheight : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
      ≤ d h * Height.logHeight (M h)) :
    formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (2 * ((m : ℝ) + 1) * σ ^ ((1 / 2 : ℝ) ^ m)) := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  obtain ⟨N, hNeq, hN1, hNH⟩ : ∃ N : Fin (m + 1) → ι → K,
      formIndex (fun h ↦ (d h : ℝ)) N P = formIndex (fun h ↦ (d h : ℝ)) M P ∧
        (∀ h, N h (i₀ h) = 1) ∧ (∀ h, Height.logHeight (N h) = Height.logHeight (M h)) :=
    ⟨fun h i ↦ (M h (i₀ h))⁻¹ * M h i, formIndex_smul (fun h ↦ inv_ne_zero (hi₀ h)) P,
      fun h ↦ inv_mul_cancel₀ (hi₀ h),
      fun h ↦ Height.logHeight_smul_eq_logHeight (M h) (inv_ne_zero (hi₀ h))⟩
  have hN0 : ∀ h, N h (i₀ h) ≠ 0 := fun h ↦ by rw [hN1 h]; exact one_ne_zero
  have hchoice : ∀ h, ∃ i₁, i₁ ≠ i₀ h ∧
      Height.logHeight (N h) ≤ (n : ℝ) * Height.logHeight₁ (N h i₁) := by
    intro h
    have hcarde : #(univ.erase (i₀ h)) = n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      omega
    have hnee : (univ.erase (i₀ h)).Nonempty := by
      rw [← Finset.card_pos, hcarde]
      omega
    obtain ⟨i₁, hi₁ne, hi₁le⟩ :=
      Height.exists_logHeight_le_mul_logHeight₁_div (N h) (i₀ h) (hN0 h) hnee
    exact ⟨i₁, hi₁ne, by rwa [hcarde, hN1 h, div_one] at hi₁le⟩
  choose i₁ hi₁ne hi₁le using hchoice
  obtain ⟨T, hTmem⟩ : ∃ T : Finset (Fin (m + 1) × ι),
      ∀ t : Fin (m + 1) × ι, t ∈ T ↔ (t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1) :=
    ⟨univ.filter (fun t ↦ t.2 ≠ i₀ t.1 ∧ t.2 ≠ i₁ t.1), fun t ↦ by simp⟩
  obtain ⟨k, Q, hkzero, hQ0, hQcoeff, hQsupp, ⟨r', hr', hQhom⟩, hidx⟩ :=
    exists_elimination (d := fun h ↦ (d h : ℝ)) (fun _ ↦ Nat.cast_nonneg _) (i₀ := i₀) T
      (fun t htT ↦ ((hTmem t).mp htT).1) N hN0 r P hP0 hP
  have hM1 : ∀ h, zeroOut T N h (i₀ h) = 1 := fun h ↦ by
    rw [zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).1 rfl), hN1 h]
  have hMi₁ : ∀ h, zeroOut T N h (i₁ h) = N h (i₁ h) := fun h ↦
    zeroOut_apply_of_notMem N (fun hc ↦ ((hTmem _).mp hc).2 rfl)
  have hMdrop : ∀ h i, i ≠ i₀ h → i ≠ i₁ h → zeroOut T N h i = 0 := fun h i h0 h1 ↦
    zeroOut_apply_of_mem N ((hTmem _).mpr ⟨h0, h1⟩)
  have hQdrop : ∀ (h : Fin (m + 1)) (i : ι), i ≠ i₀ h → i ≠ i₁ h →
      ∀ ν ∈ Q.support, ν (h, i) = 0 :=
    fun h i h0 h1 ν hν ↦ hQsupp (h, i) ((hTmem _).mpr ⟨h0, h1⟩) ν hν
  have heq := formIndex_eq_index_deHom i₀ i₁ (d := fun h ↦ (d h : ℝ))
    (fun _ ↦ Nat.cast_nonneg _) hi₁ne hM1 hMdrop hQhom hQdrop
  obtain ⟨hcorr, hsurj⟩ := deHom_coeff_correspondence i₀ i₁ hi₁ne hQhom hQdrop
  have hQ'0 : deHom i₀ i₁ Q ≠ 0 := by
    obtain ⟨ν₀, hν₀⟩ : Q.support.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hQ0 (support_eq_empty.mp hc)
    intro hc
    refine (mem_support_iff.mp hν₀) ?_
    rw [← hcorr ν₀ hν₀, hc]
    simp
  have hQ'deg : ∀ h, (deHom i₀ i₁ Q).degreeOf h ≤ d h := by
    intro h
    rw [degreeOf_le_iff]
    intro l hl
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    rw [blockProj_apply]
    calc ν (h, i₀ h) ≤ ∑ i, ν (h, i) :=
          Finset.single_le_sum (f := fun i ↦ ν (h, i)) (fun _ _ ↦ Nat.zero_le _) (mem_univ _)
      _ = r' h := hQhom (mem_support_iff.mp hν) h
      _ ≤ r h := hr' h
      _ ≤ d h := hrd h
  have hlh : (deHom i₀ i₁ Q).logHeight ≤ P.logHeight := by
    refine logHeight_le_of_coeff_subfamily fun l hl ↦ ?_
    obtain ⟨ν, hν, rfl⟩ := hsurj l (mem_support_iff.mp hl)
    refine ⟨ν + k, ?_, ?_⟩
    · rw [mem_support_iff, ← hQcoeff ν (mem_support_iff.mp hν)]
      exact mem_support_iff.mp hν
    · rw [hcorr ν hν, hQcoeff ν (mem_support_iff.mp hν)]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrothheight : ∀ h, (deHom i₀ i₁ Q).logHeight + 4 * (m + 1) * d 0 * totalWeight K
      ≤ σ * (d h * Height.logHeight₁ (-(zeroOut T N h (i₁ h)))) := by
    intro h
    rw [hMi₁ h, Height.logHeight₁_neg]
    have hstep : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)
        ≤ (d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      refine le_trans (hheight h) ?_
      rw [← hNH h]
      exact mul_le_mul_of_nonneg_left (hi₁le h) (Nat.cast_nonneg _)
    have hA : P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
        ≤ σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
      have hfac : (0 : ℝ) < σ / (n : ℝ) := div_pos hσ0 hnpos
      have h3 := mul_le_mul_of_nonneg_left hstep hfac.le
      calc P.logHeight + 4 * (m + 1) * d 0 * totalWeight K
          = (σ / (n : ℝ)) * ((n : ℝ) * σ⁻¹ *
              (P.logHeight + 4 * (m + 1) * d 0 * totalWeight K)) := by
            field_simp
        _ ≤ (σ / (n : ℝ)) * ((d h : ℝ) * ((n : ℝ) * Height.logHeight₁ (N h (i₁ h)))) := h3
        _ = σ * ((d h : ℝ) * Height.logHeight₁ (N h (i₁ h))) := by
            field_simp
    linarith
  have hg : OMA.R_mo_11212_R2_H1_R1.H2 := hrth.out
  have hroth := hg K m d hd1 σ hσ0 hσ1 hratio _ hQ'0 hQ'deg
    (fun h ↦ -(zeroOut T N h (i₁ h))) (by simp_rw [Finsupp.logHeight_eq]; exact hrothheight)
  change (⨅ (μ : Fin (m+1) →₀ ℕ) (_ : (taylorAt (fun h ↦ -(zeroOut T N h (i₁ h))) _).coeff μ ≠ 0), _) ≤ _ at hroth
  simp_rw [coeff_taylorAt] at hroth
  rw [← hNeq]
  exact le_trans hidx (le_trans (le_of_eq heq) hroth)
end Main
section Acceptance
end Acceptance
end MvPolynomial
end
end

-- DiophantineApproximation.LogComparison
section
theorem Real.exists_le_and_mul_log_add_lt {B E c D₁ : ℝ} (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ D : ℝ, D₁ ≤ D ∧ 0 < D ∧ B * Real.log (D + 2) + E < c * D := by
  set t : ℝ := 4 * B / c + 1 with htdef
  have ht0 : (0 : ℝ) < t := by positivity
  have hBt : B / t ≤ c / 4 := by
    rw [div_le_div_iff₀ ht0 (by norm_num), htdef]
    field_simp
    nlinarith
  set D : ℝ := max (max D₁ 1) ((c / 2 + B * Real.log t + E + 1) * 4 / (3 * c)) with hDdef
  have hD1 : D₁ ≤ D := le_trans (le_max_left _ _) (le_max_left _ _)
  have hD0 : (1 : ℝ) ≤ D := le_trans (le_max_right _ _) (le_max_left _ _)
  have hDbig : (c / 2 + B * Real.log t + E + 1) * 4 / (3 * c) ≤ D := le_max_right _ _
  refine ⟨D, hD1, by linarith, ?_⟩
  have hlog : Real.log (D + 2) ≤ (D + 2) / t + Real.log t - 1 := by
    have h := Real.log_le_sub_one_of_pos (x := (D + 2) / t) (by positivity)
    rw [Real.log_div (by linarith) ht0.ne'] at h
    linarith
  have hstep : B * Real.log (D + 2) ≤ (c / 4) * (D + 2) + B * Real.log t := by
    calc B * Real.log (D + 2) ≤ B * ((D + 2) / t + Real.log t - 1) := by
          exact mul_le_mul_of_nonneg_left hlog hB
      _ = (B / t) * (D + 2) + B * Real.log t - B := by field_simp
      _ ≤ (c / 4) * (D + 2) + B * Real.log t - B := by
          have : (B / t) * (D + 2) ≤ (c / 4) * (D + 2) :=
            mul_le_mul_of_nonneg_right hBt (by linarith)
          linarith
      _ ≤ (c / 4) * (D + 2) + B * Real.log t := by linarith
  have hfin : (c / 2 + B * Real.log t + E + 1) ≤ (3 * c / 4) * D := by
    rw [div_le_iff₀ (by positivity)] at hDbig
    nlinarith
  nlinarith
end

-- DiophantineApproximation.FundamentalInequality
section
open Height
namespace NumberField
section Finprod
variable {α : Type*}
end Finprod
variable {K : Type*} [Field K] [NumberField K]
theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])
variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
section OnePlace
variable {F : Type*} [Field F] [NumberField F]
variable [Algebra K F]
end OnePlace
end NumberField
end

-- DiophantineApproximation.GlobalBound
section
open Height
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
theorem FinitePlace.hasFiniteMulSupport_max_one' (x : K) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero, max_eq_right zero_le_one]
    exact Function.hasFiniteMulSupport_one
  · exact FinitePlace.hasFiniteMulSupport_max_one hx
theorem one_le_of_forall_apply_le
    {y : K} (hy : y ≠ 0) {γ : Type*} [Finite γ] {x : γ → K} (hx : x ≠ 0)
    {ι : Type*} [Fintype ι] (β : ι → K) (e : ι → ℕ)
    {C : ℝ} (hC : 1 ≤ C)
    {Sinf : Finset (InfinitePlace K)} {Sfin : Finset (FinitePlace K)}
    {s : InfinitePlace K → ℝ} {t : FinitePlace K → ℝ}
    (hs0 : ∀ v, 0 ≤ s v)
    (hs1 : ∀ v ∉ Sinf, s v = 1) (ht1 : ∀ v ∉ Sfin, t v = 1)
    (hinf : ∀ v : InfinitePlace K,
      v y ≤ C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v)
    (hfin : ∀ v : FinitePlace K,
      v y ≤ (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v) :
    1 ≤ C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
      * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
  have hsup : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hmax : ∀ (v : AbsoluteValue K ℝ) (i : ι), (0 : ℝ) ≤ max (v (β i)) 1 :=
    fun v i ↦ le_trans zero_le_one (le_max_right _ _)
  have hprodmax : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) ≤ ∏ i, max (v (β i)) 1 ^ e i :=
    fun v ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hmax v i) _
  have hInf : (∏ v : InfinitePlace K, v y ^ v.mult)
      ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
        * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
        * ∏ v ∈ Sinf, s v ^ v.mult := by
    calc (∏ v : InfinitePlace K, v y ^ v.mult)
        ≤ ∏ v : InfinitePlace K,
            (C * (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * s v) ^ v.mult :=
          Finset.prod_le_prod (fun v _ ↦ pow_nonneg (v.1.nonneg _) _)
            fun v _ ↦ pow_le_pow_left₀ (v.1.nonneg _) (hinf v) _
      _ = (∏ _v : InfinitePlace K, C ^ _v.mult)
            * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult)
            * ∏ v : InfinitePlace K, s v ^ v.mult := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ v ∈ Sinf, s v ^ v.mult := by
          congr 1
          · congr 1
            · congr 1
              · rw [Finset.prod_pow_eq_pow_sum, ← totalWeight_eq_sum_mult]
            · calc ∏ v : InfinitePlace K, (∏ i, max (v (β i)) 1 ^ e i) ^ v.mult
                  = ∏ v : InfinitePlace K, ∏ i, (max (v (β i)) 1 ^ v.mult) ^ e i := by
                    refine Finset.prod_congr rfl fun v _ ↦ ?_
                    rw [← Finset.prod_pow]
                    exact Finset.prod_congr rfl fun i _ ↦ by
                      rw [← pow_mul, ← pow_mul, Nat.mul_comm]
                _ = ∏ i, ∏ v : InfinitePlace K, (max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_comm
                _ = ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
                    Finset.prod_congr rfl fun i _ ↦ Finset.prod_pow _ _ _
          · exact (Finset.prod_subset (Finset.subset_univ Sinf)
              fun v _ hv ↦ by rw [hs1 v hv, one_pow]).symm
  have hfsup : Function.HasFiniteMulSupport fun v : FinitePlace K ↦ ⨆ i, v (x i) :=
    FinitePlace.hasFiniteMulSupport_iSup hx
  have hfmax : ∀ i, Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v (β i)) 1 ^ e i :=
    fun i ↦ Set.Finite.subset (FinitePlace.hasFiniteMulSupport_max_one' (β i)) fun v hv ↦ by
      simp only [Function.mem_mulSupport] at hv ⊢
      exact fun h ↦ hv (by rw [h, one_pow])
  have hfprod : Function.HasFiniteMulSupport
      fun v : FinitePlace K ↦ ∏ i, max (v (β i)) 1 ^ e i :=
    Set.Finite.subset ((Finset.univ : Finset ι).finite_toSet.biUnion fun i _ ↦ hfmax i)
      (Finset.mulSupport_prod Finset.univ _)
  have hmulsupp : ∀ {f g : FinitePlace K → ℝ}, Function.HasFiniteMulSupport f →
      Function.HasFiniteMulSupport g → Function.HasFiniteMulSupport fun v ↦ f v * g v :=
    fun {f g} hf hg ↦ Set.Finite.subset (Set.Finite.union hf hg) (Function.mulSupport_mul f g)
  have hft : Function.HasFiniteMulSupport t :=
    Set.Finite.subset Sfin.finite_toSet fun v hv ↦ by
      by_contra hmem
      exact hv (ht1 v hmem)
  have hFin : (∏ᶠ v : FinitePlace K, v y)
      ≤ (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
        * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
        * ∏ v ∈ Sfin, t v := by
    calc (∏ᶠ v : FinitePlace K, v y)
        ≤ ∏ᶠ v : FinitePlace K, (⨆ i, v (x i)) * (∏ i, max (v (β i)) 1 ^ e i) * t v :=
          finprod_le_finprod (FinitePlace.hasFiniteMulSupport hy) (fun v ↦ v.1.nonneg _)
            (hmulsupp (hmulsupp hfsup hfprod) hft) hfin
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ᶠ v : FinitePlace K, ∏ i, max (v (β i)) 1 ^ e i)
            * ∏ᶠ v : FinitePlace K, t v := by
          rw [finprod_mul_distrib (hmulsupp hfsup hfprod) hft,
            finprod_mul_distrib hfsup hfprod]
      _ = (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
            * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
            * ∏ v ∈ Sfin, t v := by
          congr 1
          · congr 1
            rw [finprod_prod_comm _ _ fun i _ ↦ hfmax i]
            exact Finset.prod_congr rfl fun i _ ↦
              (finprod_pow (FinitePlace.hasFiniteMulSupport_max_one' (β i)) (e i)).symm
          · exact finprod_eq_prod_of_mulSupport_subset t fun v hv ↦ by
              by_contra hmem
              exact hv (ht1 v hmem)
  have hInf0 : (0 : ℝ) ≤ C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
      * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
      * ∏ v ∈ Sinf, s v ^ v.mult := by
    have h1 : (0 : ℝ) ≤ C ^ totalWeight K := pow_nonneg (le_trans zero_le_one hC) _
    have h2 : (0 : ℝ) ≤ ∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hsup v.1) _
    have h3 : (0 : ℝ) ≤ ∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i :=
      Finset.prod_nonneg fun i _ ↦ pow_nonneg
        (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hmax v.1 i) _) _
    have h4 : (0 : ℝ) ≤ ∏ v ∈ Sinf, s v ^ v.mult :=
      Finset.prod_nonneg fun v _ ↦ pow_nonneg (hs0 v) _
    positivity
  calc (1 : ℝ) = (∏ v : InfinitePlace K, v y ^ v.mult) * ∏ᶠ v : FinitePlace K, v y :=
        (prod_abs_eq_one hy).symm
    _ ≤ (C ^ totalWeight K * (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
          * (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
          * ∏ v ∈ Sinf, s v ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
          * (∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i)
          * ∏ v ∈ Sfin, t v) :=
        mul_le_mul hInf hFin (finprod_nonneg fun v ↦ v.1.nonneg _) hInf0
    _ = C ^ totalWeight K * mulHeight x * (∏ i, mulHeight₁ (β i) ^ e i)
          * ((∏ v ∈ Sinf, s v ^ v.mult) * ∏ v ∈ Sfin, t v) := by
        have hxsplit : (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult)
            * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) = mulHeight x := (mulHeight_eq hx).symm
        have hβsplit : (∏ i, (∏ v : InfinitePlace K, max (v (β i)) 1 ^ v.mult) ^ e i)
            * ∏ i, (∏ᶠ v : FinitePlace K, max (v (β i)) 1) ^ e i
              = ∏ i, mulHeight₁ (β i) ^ e i := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by rw [mulHeight₁_eq, mul_pow]
        rw [← hxsplit, ← hβsplit]
        ring
end NumberField
end

-- DiophantineApproximation.MvPolynomialEvalBound
section
open Finset
namespace MvPolynomial
variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]
theorem card_support_le {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    #P.support ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP hν
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  calc #P.support ≤ #(Finset.image (boxMonomial d) (Finset.univ : Finset (∀ j, Fin (d j + 1)))) :=
        Finset.card_le_card hsub
    _ ≤ #(Finset.univ : Finset (∀ j, Fin (d j + 1))) := Finset.card_image_le
    _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]
theorem iSup_coeff_boxMonomial (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) :
    (⨆ I : (∀ j, Fin (d j + 1)), v (P.coeff (boxMonomial d I))) = ⨆ ν, v (P.coeff ν) := by
  refine le_antisymm (Real.iSup_le (fun I ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)) ?_
  refine Real.iSup_le (fun ν ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  rcases eq_or_ne (P.coeff ν) 0 with h | h
  · rw [h, AbsoluteValue.map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP (mem_support_iff.mpr h)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      fun I : (∀ j, Fin (d j + 1)) ↦ v (P.coeff (boxMonomial d I)))) I
section Taylor
variable {F : Type*} [Field F]
end Taylor
end MvPolynomial
end

-- DiophantineApproximation.MonomialDeviation
section
open Finset Real
namespace Nat
theorem sum_range_choose_mul_choose (k : ℕ) : ∀ r M : ℕ,
    ∑ a ∈ Finset.range (M + 1), a.choose k * (M - a).choose r = (M + 1).choose (k + r + 1) := by
  intro r
  induction r with
  | zero =>
      intro M
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [← Nat.sum_Icc_choose M k]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha ha'
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc] at ha'
        exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
      intro M
      induction M with
      | zero => simp [Nat.choose_eq_zero_of_lt]
      | succ M ihM =>
          rw [Finset.sum_range_succ]
          have h0 : (M + 1 - (M + 1)).choose (r + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, mul_zero, Nat.add_zero]
          have key : ∀ a ∈ Finset.range (M + 1),
              a.choose k * (M + 1 - a).choose (r + 1)
                = a.choose k * (M - a).choose r + a.choose k * (M - a).choose (r + 1) := by
            intro a ha
            simp only [Finset.mem_range] at ha
            have : M + 1 - a = (M - a) + 1 := by omega
            rw [this, Nat.choose_succ_succ, Nat.mul_add]
          rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih M, ihM,
            show k + (r + 1) + 1 = (k + r + 1) + 1 by ring,
            Nat.choose_succ_succ (M + 1) (k + r + 1)]
end Nat
namespace Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem card_fiber_finsuppAntidiag (i₀ : ι) {N a : ℕ} (ha : a ≤ N) :
    #{f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      = #(Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)) := by
  have hmem : ∀ f : ι →₀ ℕ, f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      ↔ (∑ x, f x = N ∧ f i₀ = a) := by
    intro f
    simp [Finset.mem_finsuppAntidiag]
  have hmem' : ∀ g : ι →₀ ℕ, g ∈ Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)
      ↔ (∑ x ∈ Finset.univ.erase i₀, g x = N - a ∧ g.support ⊆ Finset.univ.erase i₀) := by
    intro g; simp [Finset.mem_finsuppAntidiag]
  refine Finset.card_nbij' (fun f ↦ Finsupp.erase i₀ f) (fun g ↦ Finsupp.update g i₀ a)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_coe, hmem] at hf
    rw [Finset.mem_coe, hmem']
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.erase i₀ f) x
          = ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
      rw [this]
      have := Finset.add_sum_erase Finset.univ (f ·) (Finset.mem_univ i₀)
      omega
    · rw [Finsupp.support_erase] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · rw [Finset.mem_coe, hmem'] at hg
    rw [Finset.mem_coe, hmem]
    refine ⟨?_, by simp⟩
    change ∑ x, (Finsupp.update g i₀ a) x = N
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (Finsupp.update g i₀ a) x)
      (Finset.mem_univ i₀)
    have h2 : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.update g i₀ a) x
        = ∑ x ∈ Finset.univ.erase i₀, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [show ((Finsupp.update g i₀ a) i₀) = a from by simp] at h1
    rw [h2, hg.1] at h1
    omega
  · rw [Finset.mem_coe, hmem] at hf
    ext x
    by_cases hx : x = i₀
    · subst hx; simp [hf.2]
    · simp [hx]
  · rw [Finset.mem_coe, hmem'] at hg
    ext x
    by_cases hx : x = i₀
    · subst hx
      have : g x = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ (Finset.mem_erase.mp (hg.2 h)).1 rfl)
      simp [this]
    · simp [hx]
theorem sum_choose_apply_finsuppAntidiag {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (N k : ℕ) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀).choose k
      = (N + n).choose (n + k) := by
  have herase : #(Finset.univ.erase i₀ : Finset ι) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    omega
  have hmaps : ∀ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
      f i₀ ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    have : f i₀ ≤ ∑ x, f x := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : ∑ x, f x = N := hf.1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ a ∈ Finset.range (N + 1),
      (∑ f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a},
        (f i₀).choose k) = a.choose k * (N + n - 1 - a).choose (n - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, smul_eq_mul, card_fiber_finsuppAntidiag i₀ (by omega), mul_comm]
    congr 1
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, herase]
    have h1 : n + (N - a) - 1 = N + n - 1 - a := by omega
    rw [h1, ← Nat.choose_symm (show N - a ≤ N + n - 1 - a by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hstep]
  have hext : ∑ a ∈ Finset.range (N + 1), a.choose k * (N + n - 1 - a).choose (n - 1)
      = ∑ a ∈ Finset.range (N + n - 1 + 1), a.choose k * (N + n - 1 - a).choose (n - 1) := by
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + n - 1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub (fun a ha ha' ↦ ?_)
    rw [Finset.mem_range] at ha ha'
    have : (N + n - 1 - a).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, Nat.mul_zero]
  rw [hext, Nat.sum_range_choose_mul_choose k (n - 1) (N + n - 1)]
  congr 1 <;> omega
theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  have h2 : (0 : ℝ) < 1 + t + t ^ 2 / 2 := by positivity
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t), Real.exp_pos t, sq_nonneg t, sq_nonneg (t ^ 2)]
theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega
variable {n : ℕ}
theorem sum_exp_le (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))
          + lam ^ 2 / (2 * N * (n + 1))) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  set C : ℝ := ((N + n).choose n : ℝ) with hCdef
  set S1 : ℝ := ((N + n).choose (n + 1) : ℝ) with hS1def
  set S2 : ℝ := ((N + n).choose (n + 2) : ℝ) with hS2def
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hcardC : (#A : ℝ) = C := by rw [hCdef, hC]
  have hsum : ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2)
      = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := by
    have hs1 : ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) = S1 := by
      rw [← Nat.cast_sum, h1]
    have hs2 : ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = 2 * S2 + S1 := by
      have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
        rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      calc ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = ((∑ f ∈ A, (f i₀) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * S2 + S1 := by rw [this]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardC]
    rw [show ∑ f ∈ A, lam * (f i₀ : ℝ) / N = lam / N * ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hs1]
    have hq : ∑ f ∈ A, (lam * (f i₀ : ℝ) / N) ^ 2 / 2
        = lam ^ 2 / (2 * N ^ 2) * ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [hq, hs2]
  have hS1eq : S1 = C * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hn1)]; exact e1
  have h3 : S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) = C * N * ((N : ℝ) - 1) := by
    rw [hS1eq] at e2
    field_simp at e2 ⊢
    linarith
  have key : C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1)
      ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := by
    rw [← sub_nonneg, hS1eq]
    have expand : C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))))
        - (C - lam / N * (C * N / ((n : ℝ) + 1))
          + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + C * N / ((n : ℝ) + 1)))
        = lam ^ 2 * (C * N ^ 2 - S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
            / (N ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      field_simp
      ring
    rw [expand, h3]
    have : C * (N : ℝ) ^ 2 - C * N * ((N : ℝ) - 1) = C * N := by ring
    rw [this]
    positivity
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2) :=
        Finset.sum_le_sum fun f _ ↦ exp_neg_le_quadratic (by positivity)
    _ = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := hsum
    _ ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := key
    _ ≤ C * Real.exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))) := by
        gcongr
        linarith [Real.add_one_le_exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))]
    _ = _ := by rw [hcardC]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
theorem card_le_of_subset_deviation (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {θ lam : ℝ} (hlam : 0 ≤ lam)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
  set A : κ → Finset (ι →₀ ℕ) :=
    fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) with hAdef
  set P := Fintype.piFinset A with hPdef
  set g : (κ → ι →₀ ℕ) → ℝ := fun J ↦ Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) with hgdef
  have hsplit : ∀ J : κ → ι →₀ ℕ,
      g J = Real.exp (lam * θ) * ∏ h, Real.exp (-(lam * (J h i₀ : ℝ) / d h)) := by
    intro J
    rw [← Real.exp_sum, ← Real.exp_add]
    change Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) = _
    congr 1
    have hneg : ∑ x, -(lam * (J x i₀ : ℝ) / d x) = -(lam * ∑ h, (J h i₀ : ℝ) / d h) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hneg]
    ring
  have step1 : (#E : ℝ) ≤ ∑ J ∈ P, g J := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun J _ _ ↦ (Real.exp_pos _).le))
    have hcast : (#E : ℝ) = ∑ _J ∈ E, (1 : ℝ) := by simp
    rw [hcast]
    exact Finset.sum_le_sum fun J hJ ↦ Real.one_le_exp (mul_nonneg hlam (by linarith [hEθ J hJ]))
  have step2 : ∑ J ∈ P, g J
      = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := by
    rw [Finset.prod_univ_sum A (fun h j ↦ Real.exp (-(lam * (j i₀ : ℝ) / d h))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsplit J
  have step3 : ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1)))) := by
    refine Finset.prod_le_prod (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      (fun h _ ↦ ?_)
    exact sum_exp_le hn hcard i₀ (hd h) hlam
  have hinv : ∀ h : κ, lam ^ 2 / (2 * (d h : ℝ) * ((n : ℝ) + 1))
      = lam ^ 2 / (2 * ((n : ℝ) + 1)) * ((d h : ℝ))⁻¹ := by
    intro h
    rw [show (2 * (d h : ℝ) * ((n : ℝ) + 1)) = 2 * ((n : ℝ) + 1) * (d h : ℝ) from by ring,
      ← div_div, div_eq_mul_inv]
  have hexp : ∑ _h : κ, (-(lam / ((n : ℝ) + 1))
        + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      + ∑ h : κ, lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1))
      = -(Fintype.card κ * (lam / ((n : ℝ) + 1)))
        + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
        + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_congr rfl
      (fun h _ ↦ hinv h), ← Finset.mul_sum]
    ring
  have step4 : ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
        + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1))))
      = (#P : ℝ) * Real.exp (-(Fintype.card κ * (lam / ((n : ℝ) + 1)))
        + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
        + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hPdef, Fintype.card_piFinset]
    push_cast
    rw [← hexp, Finset.sum_add_distrib]
  calc (#E : ℝ) ≤ ∑ J ∈ P, g J := step1
    _ = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := step2
    _ ≤ Real.exp (lam * θ) * ∏ h : κ, ((#(A h) : ℝ) * Real.exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * (d h) * ((n : ℝ) + 1)))) := by
        exact mul_le_mul_of_nonneg_left step3 (Real.exp_pos _).le
    _ = Real.exp (lam * θ) * ((#P : ℝ) * Real.exp (-(Fintype.card κ * (lam / ((n : ℝ) + 1)))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹)) := by rw [step4]
    _ = (#P : ℝ) * Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
        rw [← mul_assoc, mul_comm (Real.exp (lam * θ)) ((#P : ℝ)), mul_assoc, ← Real.exp_add]
        congr 2
        ring
theorem card_le_of_subset_eta (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
          + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
            * ∑ h, ((d h : ℝ))⁻¹) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hθ : (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)
        * (Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η)
      - Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1))
      + Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2
          / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4) := by
    field_simp
    ring
  refine (card_le_of_subset_deviation hn hcard i₀ d hd
    (show (0:ℝ) ≤ η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 by positivity) E hE hEθ).trans_eq ?_
  rw [hθ]
end Finset
end

-- DiophantineApproximation.SubspaceAuxiliary
section
open Finset Height AdmissibleAbsValues Real
namespace Height
variable {K : Type} [Field K] [AdmissibleAbsValues K] {ι ρ : Type} [Finite ι] [Finite ρ]
theorem hasFiniteMulSupport_iSup {x : ι → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i₀⟩
  have hsub : Function.mulSupport (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i))
      ⊆ ⋃ i ∈ {i : ι | x i ≠ 0},
        (fun v : nonarchAbsVal (K := K) ↦ v.val (x i)) ⁻¹' {y | y ≠ 1} := by
    intro v hv
    by_contra hc
    refine hv ?_
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists] at hc
    have hall : ∀ i, v.val (x i) ≤ 1 := by
      intro i
      rcases eq_or_ne (x i) 0 with h | h
      · rw [h, map_zero]; exact zero_le_one
      · exact le_of_eq (not_not.mp (fun hne ↦ hc i h hne))
    have h1 : v.val (x i₀) = 1 := not_not.mp (fun hne ↦ hc i₀ hi₀ hne)
    refine le_antisymm (Real.iSup_le hall zero_le_one) ?_
    rw [← h1]
    exact Finite.le_ciSup_of_le i₀ le_rfl
  exact Set.Finite.subset
    (Set.Finite.biUnion (Set.toFinite _) fun i hi ↦ AdmissibleAbsValues.hasFiniteMulSupport hi)
    hsub
theorem mulHeight_le_pow_mul_mul_pow {τ : Type} [Finite τ] {x : ι → K} {z : τ → K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hz : z ≠ 0) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ i, v (x i)) ≤ C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i, v (x i)) ≤ (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hyD : (1 : ℝ) ≤ mulHeight y ^ D := one_le_pow₀ (one_le_mulHeight y)
  have hz1 : (1 : ℝ) ≤ mulHeight z := one_le_mulHeight z
  rcases eq_or_ne x 0 with rfl | hx
  · rw [mulHeight_zero]
    calc (1 : ℝ) = 1 * (1 * 1) := by ring
      _ ≤ C ^ totalWeight K * (mulHeight z * mulHeight y ^ D) := by gcongr
  rw [mulHeight_eq hx, mulHeight_eq hy, mulHeight_eq hz, mul_pow]
  set az : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ t, v (z t) with hazdef
  set ay : Multiset ℝ := archAbsVal.map fun v : AbsoluteValue K ℝ ↦ ⨆ r, v (y r) with haydef
  have hnnz : (0 : ℝ) ≤ az.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnny : (0 : ℝ) ≤ ay.prod := by
    refine Multiset.prod_nonneg fun a ha ↦ ?_
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  have harch' : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
      ≤ C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
            C * ((⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D)).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ t, v (z t)) * (⨆ r, v (y r)) ^ D).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (az.prod * (archAbsVal.map fun v : AbsoluteValue K ℝ ↦
                (⨆ r, v (y r)) ^ D).prod) := by
          rw [Multiset.map_const', Multiset.prod_replicate, Multiset.prod_map_mul, hazdef]
          rfl
      _ = C ^ totalWeight K * (az.prod * ay.prod ^ D) := by
          rw [haydef, ← Multiset.prod_map_pow]
  have hnon' : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
        * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D := by
    have hfy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ r, v.val (y r)) := hasFiniteMulSupport_iSup hy
    have hfz : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ t, v.val (z t)) := hasFiniteMulSupport_iSup hz
    have hfx : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i)) := hasFiniteMulSupport_iSup hx
    have hfyD : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset hfy fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun hc ↦ hv (by rw [hc, one_pow])
    have hfzy : Function.HasFiniteMulSupport
        (fun v : nonarchAbsVal (K := K) ↦ (⨆ t, v.val (z t)) * (⨆ r, v.val (y r)) ^ D) :=
      Set.Finite.subset (Set.Finite.union hfz hfyD) (Function.mulSupport_mul _ _)
    rw [finprod_pow hfy D, ← finprod_mul_distrib hfz hfyD]
    exact finprod_le_finprod hfx (fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _)
      hfzy fun v ↦ hnon v.val v.prop
  have hnn1 : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfz : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  have hnnfy : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ (C ^ totalWeight K * (az.prod * ay.prod ^ D))
          * ((∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
            * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D) := by
        refine mul_le_mul harch' hnon' hnn1 ?_
        have : (0 : ℝ) ≤ C ^ totalWeight K := by positivity
        positivity
    _ = C ^ totalWeight K * ((az.prod * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ t, v.val (z t))
          * (ay.prod ^ D * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ r, v.val (y r)) ^ D)) := by ring
theorem mulHeight_le_pow_mul_pow {x : ι → K} {y : ρ → K} {C : ℝ} {D : ℕ}
    (hC : 1 ≤ C) (hy : y ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ C * (⨆ r, v (y r)) ^ D)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i, v (x i)) ≤ (⨆ r, v (y r)) ^ D) :
    mulHeight x ≤ C ^ totalWeight K * mulHeight y ^ D := by
  have hone : ∀ v : AbsoluteValue K ℝ, (⨆ _ : Unit, v ((1 : Unit → K) ())) = 1 := by
    intro v
    rw [ciSup_unique]
    simp
  have hz : (1 : Unit → K) ≠ 0 := by
    intro hc
    exact one_ne_zero (congrFun hc ())
  have := mulHeight_le_pow_mul_mul_pow (x := x) (z := (1 : Unit → K)) (y := y) hC hz hy
    (fun v hv ↦ by rw [hone v, one_mul]; exact harch v hv)
    (fun v hv ↦ by rw [hone v, one_mul]; exact hnon v hv)
  rwa [mulHeight_one, one_mul] at this
end Height
namespace MvPolynomial
variable {K : Type} [Field K] {κ ι : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem card_support_blockSubst_X_le (A : Matrix ι ι K) (h : κ) (j : ι) :
    #(blockSubst A (X ((h, j) : κ × ι))).support ≤ Fintype.card ι := by
  classical
  have hsub : (blockSubst A (X ((h, j) : κ × ι))).support
      ⊆ Finset.univ.image fun l : ι ↦ Finsupp.single ((h, l) : κ × ι) 1 := by
    rw [blockSubst_X]
    refine (MvPolynomial.support_sum).trans (Finset.biUnion_subset.mpr fun l _ ↦ ?_)
    rw [C_mul_X_eq_monomial]
    refine (MvPolynomial.support_monomial_subset).trans ?_
    simp only [Finset.singleton_subset_iff, Finset.mem_image]
    exact ⟨l, Finset.mem_univ l, rfl⟩
  exact (Finset.card_le_card hsub).trans
    (Finset.card_image_le.trans (le_of_eq Finset.card_univ))
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem coeff_blockSubst_X_apply (A : Matrix ι ι K) (h : κ) (j : ι) (m : κ × ι →₀ ℕ) :
    (blockSubst A (X ((h, j) : κ × ι))).coeff m
      = ∑ l, A j l * ((X ((h, l) : κ × ι) : MvPolynomial (κ × ι) K)).coeff m := by
  rw [blockSubst_X, MvPolynomial.coeff_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [coeff_C_mul]
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K) (h : κ) (j : ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h, j) : κ × ι))).coeff m))
      ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := by
  classical
  have hbd : ∀ p : ι × ι, v (A p.1 p.2) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := fun p ↦
    le_sup_of_le_left
      (le_ciSup (f := fun q : ι × ι ↦ v (A q.1 q.2)) (Finite.bddAbove_range _) p)
  refine Real.iSup_le (fun m ↦ ?_) (le_sup_of_le_right zero_le_one)
  rw [coeff_blockSubst_X_apply]
  by_cases hm : ∃ l : ι, m = Finsupp.single ((h, l) : κ × ι) 1
  · obtain ⟨l₀, rfl⟩ := hm
    rw [Finset.sum_eq_single l₀]
    · simp only [coeff_X, ↓reduceIte, mul_one]
      exact hbd (j, l₀)
    · intro l _ hl
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ Finsupp.single ((h, l₀) : κ × ι) 1 := by
        intro hc
        exact hl (Prod.ext_iff.mp
          (Finsupp.single_left_injective (b := (1 : ℕ)) one_ne_zero hc)).2
      rw [coeff_X, if_neg hne, mul_zero]
    · intro hl; exact absurd (Finset.mem_univ l₀) hl
  · rw [Finset.sum_eq_zero, map_zero]
    · exact le_sup_of_le_right zero_le_one
    · intro l _
      have hne : Finsupp.single ((h, l) : κ × ι) 1 ≠ m := fun hc ↦ hm ⟨l, hc.symm⟩
      rw [coeff_X, if_neg hne, mul_zero]
omit [DecidableEq ι] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_monomial_le_of (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    {c : ℝ} (hc : 1 ≤ c)
    (hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
        ≤ c * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m))) :
    ∀ (N : ℕ) (ν : κ × ι →₀ ℕ), ∑ t, ν t = N →
      (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
        ≤ (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N := by
  have hB : (1 : ℝ) ≤ (⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1 := le_sup_right
  intro N
  induction N with
  | zero =>
      intro ν hν
      have hν0 : ν = 0 := by
        ext t
        have := Finset.sum_eq_zero_iff.mp hν t (Finset.mem_univ t)
        simpa using this
      subst hν0
      rw [show (monomial (0 : κ × ι →₀ ℕ) (1 : K)) = 1 by simp, map_one, iSup_coeff_one, pow_zero]
  | succ N ih =>
      intro ν hν
      have hν0 : ν ≠ 0 := by
        rintro rfl
        simp at hν
      obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hν0
      obtain ⟨h₀, j₀⟩ := t
      set ν' : κ × ι →₀ ℕ := ν - Finsupp.single ((h₀, j₀) : κ × ι) 1 with hν'def
      have hνs : 1 ≤ ν (h₀, j₀) := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp ht)
      have hνeq : ν' + Finsupp.single ((h₀, j₀) : κ × ι) 1 = ν := by
        ext u
        rcases eq_or_ne u ((h₀, j₀) : κ × ι) with rfl | hu
        · simp only [hν'def, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [hν'def, Ne.symm hu]
      have hsingle : ∑ u : κ × ι, (Finsupp.single ((h₀, j₀) : κ × ι) 1) u = 1 := by
        rw [Finset.sum_eq_single ((h₀, j₀) : κ × ι)]
        · simp
        · intro u _ hu
          simp [Ne.symm hu]
        · intro hu; exact absurd (Finset.mem_univ ((h₀, j₀) : κ × ι)) hu
      have hν'sum : ∑ u, ν' u = N := by
        have := congrArg (fun f : κ × ι →₀ ℕ ↦ ∑ u, f u) hνeq
        simp only [Finsupp.add_apply, Finset.sum_add_distrib, hsingle] at this
        omega
      have hfac : blockSubst A (monomial ν (1 : K))
          = blockSubst A (monomial ν' (1 : K)) * blockSubst A (X ((h₀, j₀) : κ × ι)) := by
        rw [← map_mul, ← hνeq, monomial_add_single, pow_one]
      have hX := iSup_coeff_blockSubst_X_le v A h₀ j₀
      have hnnX : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m) :=
        Real.iSup_nonneg fun _ ↦ v.nonneg _
      calc (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
          ≤ c * ((⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν' (1 : K))).coeff m))
              * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X ((h₀, j₀) : κ × ι))).coeff m)) := by
            rw [hfac]; exact hmul _ _
        _ ≤ c * ((c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ N
              * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) := by
            gcongr
            exact ih ν' hν'sum
        _ = (c * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ (N + 1) := by ring
omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blockSubst_eq_sum (M : Matrix ι ι K) (R : MvPolynomial (κ × ι) K) :
    blockSubst M R
      = ∑ ν ∈ R.support, C (R.coeff ν) * blockSubst M (monomial ν (1 : K)) := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have h1 : blockSubst M (monomial ν (R.coeff ν))
      = blockSubst M (C (R.coeff ν) * monomial ν (1 : K)) := by
    rw [C_mul_monomial, mul_one]
  rw [h1, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem iSup_coeff_C_mul_le (v : AbsoluteValue K ℝ) (a : K) (Q : MvPolynomial (κ × ι) K) :
    (⨆ m : κ × ι →₀ ℕ, v ((C a * Q).coeff m)) ≤ v a * ⨆ m : κ × ι →₀ ℕ, v (Q.coeff m) := by
  refine Real.iSup_le (fun m ↦ ?_)
    (mul_nonneg (v.nonneg a) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rw [coeff_C_mul, map_mul]
  exact mul_le_mul_of_nonneg_left
    (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff Q) v) m) (v.nonneg a)
omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem iSup_coeff_mul_blockSubst_X_le (v : AbsoluteValue K ℝ) (A : Matrix ι ι K)
    (p : MvPolynomial (κ × ι) K) (t : κ × ι) :
    (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst A (X t)).coeff m))
      ≤ (Fintype.card ι : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
          * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst A (X t)).coeff m)) := by
  obtain ⟨h, j⟩ := t
  refine (iSup_coeff_mul_le_card_support v p _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  exact_mod_cast (min_le_right _ _).trans (card_support_blockSubst_X_le A h j)
omit [DecidableEq ι] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_monomial_le [Nonempty ι] (v : AbsoluteValue K ℝ)
    (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1)) ^ D := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  exact iSup_coeff_blockSubst_monomial_le_of v A hcard
    (iSup_coeff_mul_blockSubst_X_le (κ := κ) v A) D ν hν
omit [DecidableEq ι] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) {ν : κ × ι →₀ ℕ} {D : ℕ} (hν : ∑ t, ν t = D) :
    (⨆ J : κ × ι →₀ ℕ, v ((blockSubst A (monomial ν (1 : K))).coeff J))
      ≤ ((⨆ p : ι × ι, v (A p.1 p.2)) ⊔ 1) ^ D := by
  have h := iSup_coeff_blockSubst_monomial_le_of v A le_rfl
    (fun p t ↦ by rw [one_mul, MvPolynomial.iSup_coeff_mul hv]) D ν hν
  rwa [one_mul] at h
omit [DecidableEq ι] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_le [Nonempty ι] (v : AbsoluteValue K ℝ) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (#R.support : ℝ) * ((⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D) := by
  have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hB : (1 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) := by
    nlinarith
  have hmul := iSup_coeff_mul_blockSubst_X_le (κ := κ) v M
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff R) v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    exact (iSup_coeff_blockSubst_monomial_le_of v M hcard hmul (∑ t, ν t) ν rfl).trans
      (pow_le_pow_right₀ hB (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono
omit [DecidableEq ι] [DecidableEq κ] in
theorem iSup_coeff_blockSubst_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (M : Matrix ι ι K)
    {R : MvPolynomial (κ × ι) K} {D : ℕ} (hR : ∀ ν ∈ R.support, ∑ t, ν t ≤ D) :
    (⨆ m : κ × ι →₀ ℕ, v ((blockSubst M R).coeff m))
      ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
  have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_sup_right
  have hmul : ∀ (p : MvPolynomial (κ × ι) K) (t : κ × ι),
      (⨆ m : κ × ι →₀ ℕ, v ((p * blockSubst M (X t)).coeff m))
        ≤ 1 * ((⨆ m : κ × ι →₀ ℕ, v (p.coeff m))
            * ⨆ m : κ × ι →₀ ℕ, v ((blockSubst M (X t)).coeff m)) := by
    intro p t
    rw [one_mul, MvPolynomial.iSup_coeff_mul hv]
  have hmono : ∀ ν ∈ R.support,
      (⨆ m : κ × ι →₀ ℕ, v ((C (R.coeff ν) * blockSubst M (monomial ν (1 : K))).coeff m))
        ≤ (⨆ m : κ × ι →₀ ℕ, v (R.coeff m)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ D := by
    intro ν hν
    refine (iSup_coeff_C_mul_le v _ _).trans ?_
    refine mul_le_mul (le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff R) v) ν) ?_
      (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    have hmon := iSup_coeff_blockSubst_monomial_le_of v M le_rfl hmul (∑ t, ν t) ν rfl
    rw [one_mul] at hmon
    exact hmon.trans (pow_le_pow_right₀ hB1 (hR ν hν))
  rw [blockSubst_eq_sum]
  exact iSup_coeff_sum_le_of_isNonarchimedean hv R.support _
    (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg (by linarith) D)) hmono
section Heights
variable [AdmissibleAbsValues K] {ρ : Type} [Finite ρ]
omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem mulHeight_le_pow_mul_mul_pow {σ : Type} {P Q : MvPolynomial σ K} {y : ρ → K}
    {C : ℝ} {D : ℕ} (hC : 1 ≤ C) (hQ : Q ≠ 0) (hy : y ≠ 0)
    (harch : ∀ w ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D))
    (hnon : ∀ w ∈ nonarchAbsVal (K := K), (⨆ m : σ →₀ ℕ, w (P.coeff m))
      ≤ (⨆ m : σ →₀ ℕ, w (Q.coeff m)) * (⨆ r, w (y r)) ^ D) :
    P.mulHeight ≤ C ^ Height.totalWeight K * (Q.mulHeight * Height.mulHeight y ^ D) := by
  have hPeq : P.mulHeight
      = Height.mulHeight fun i : P.support ↦ P.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) (le_of_eq rfl)
  have hQeq : Q.mulHeight
      = Height.mulHeight fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ) :=
    Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff Q) (le_of_eq rfl)
  have hQ0 : (fun i : Q.support ↦ Q.coeff (i : σ →₀ ℕ)) ≠ 0 := by
    obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr
      (show (AddMonoidAlgebra.coeff Q) ≠ 0 from fun hc ↦ hQ (MvPolynomial.ext _ _ fun m ↦ by
        rw [show Q.coeff m = (AddMonoidAlgebra.coeff Q : (σ →₀ ℕ) →₀ K) m from rfl, hc]; simp))
    exact Function.ne_iff.mpr ⟨⟨m, hm⟩, Finsupp.mem_support_iff.mp hm⟩
  have hPs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (P.coeff m))
      = ⨆ i : P.support, w (P.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support (AddMonoidAlgebra.coeff P) w
  have hQs : ∀ w : AbsoluteValue K ℝ, (⨆ m : σ →₀ ℕ, w (Q.coeff m))
      = ⨆ i : Q.support, w (Q.coeff (i : σ →₀ ℕ)) :=
    fun w ↦ Finsupp.iSup_apply_eq_iSup_support (AddMonoidAlgebra.coeff Q) w
  rw [hPeq, hQeq]
  refine Height.mulHeight_le_pow_mul_mul_pow hC hQ0 hy (fun w hw ↦ ?_) fun w hw ↦ ?_
  · rw [← hPs w, ← hQs w]
    exact harch w hw
  · rw [← hPs w, ← hQs w]
    exact hnon w hw
omit [DecidableEq ι] [DecidableEq κ] in
theorem mulHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).mulHeight
      ≤ ((#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K
        * (P.mulHeight * Height.mulHeight y ^ D) := by
  have hmaps : ∀ ν ∈ (hasseDeriv I P).support, ν + I ∈ P.support := by
    intro ν hν
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    intro hc
    rw [hasseDeriv_coeff, hc, mul_zero] at hν
    exact hν rfl
  have hsupp : #(hasseDeriv I P).support ≤ #P.support :=
    Finset.card_le_card_of_injOn (· + I)
      (fun ν hν ↦ Finset.mem_coe.mpr (hmaps ν (Finset.mem_coe.mp hν)))
      fun a _ b _ h ↦ add_right_cancel h
  have hdeg : ∀ ν ∈ (hasseDeriv I P).support, ∑ t, ν t ≤ D := by
    intro ν hν
    have h := hP _ (hmaps ν hν)
    have hle : ∑ t, ν t ≤ ∑ t, (ν + I) t :=
      Finset.sum_le_sum fun t _ ↦ by simp
    omega
  have htot : P.totalDegree ≤ D := by
    rw [MvPolynomial.totalDegree]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [show (m.sum fun _ k ↦ k) = ∑ t, m t from Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact hP m hm
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ one_le_two
  have hs1 : (1 : ℝ) ≤ (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hsuppR : (#(hasseDeriv I P).support : ℝ) ≤ (#P.support : ℝ) := by exact_mod_cast hsupp
  have hA : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D := by nlinarith
  have hC : (1 : ℝ) ≤ (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D := by nlinarith
  refine mulHeight_le_pow_mul_mul_pow hC hP0 hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hQ : (⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
        ≤ (2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) :=
      (iSup_coeff_hasseDeriv_le w I P).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two htot) hPn)
    have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D
        ≤ (Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy w) D) (by positivity)
    calc (⨆ m : κ × ι →₀ ℕ, w ((blockSubst M (hasseDeriv I P)).coeff m))
        ≤ (#(hasseDeriv I P).support : ℝ)
            * ((⨆ m : κ × ι →₀ ℕ, w ((hasseDeriv I P).coeff m))
              * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1)) ^ D) :=
          iSup_coeff_blockSubst_le w M hdeg
      _ ≤ (#P.support : ℝ) * (((2 : ℝ) ^ D * ⨆ m : κ × ι →₀ ℕ, w (P.coeff m))
            * ((Fintype.card ι : ℝ) ^ D * (⨆ r, w (y r)) ^ D)) :=
          mul_le_mul hsuppR (mul_le_mul hQ hpow
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)
              (mul_nonneg (by positivity) hPn))
            (mul_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _)
              (pow_nonneg (mul_nonneg (by linarith) (by linarith)) D)) (by linarith)
      _ = (#P.support : ℝ) * 2 ^ D * (Fintype.card ι : ℝ) ^ D
            * ((⨆ m : κ × ι →₀ ℕ, w (P.coeff m)) * (⨆ r, w (y r)) ^ D) := by ring
  · have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 := le_sup_right
    have hPn : (0 : ℝ) ≤ ⨆ m : κ × ι →₀ ℕ, w (P.coeff m) := Real.iSup_nonneg fun _ ↦ w.nonneg _
    have hnv := isNonarchimedean w hw
    refine (iSup_coeff_blockSubst_le_of_isNonarchimedean hnv M hdeg).trans ?_
    exact mul_le_mul (iSup_coeff_hasseDeriv_le_of_isNonarchimedean hnv I P)
      (pow_le_pow_left₀ (by linarith) (hMy w) D) (pow_nonneg (by linarith) D) hPn
omit [DecidableEq ι] [DecidableEq κ] in
theorem logHeight_blockSubst_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι K) (I : κ × ι →₀ ℕ)
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ w : AbsoluteValue K ℝ, (⨆ p : ι × ι, w (M p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r))
    {P : MvPolynomial (κ × ι) K} {D : ℕ} (hP0 : P ≠ 0)
    (hP : ∀ ν ∈ P.support, ∑ t, ν t ≤ D) :
    (blockSubst M (hasseDeriv I P)).logHeight
      ≤ (Height.totalWeight K : ℝ) * (Real.log (#P.support)
          + (D : ℝ) * Real.log 2 + (D : ℝ) * Real.log (Fintype.card ι))
        + P.logHeight + (D : ℝ) * Real.log (Height.mulHeight y) := by
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hcι0 : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy0 : (0 : ℝ) < Height.mulHeight y :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight y)
  have hPh0 : (0 : ℝ) < P.mulHeight := MvPolynomial.mulHeight_pos P
  rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.logHeight_eq_log_mulHeight]
  refine le_trans (Real.log_le_log (MvPolynomial.mulHeight_pos _)
    (mulHeight_blockSubst_hasseDeriv_le M I hy hMy hP0 hP)) (le_of_eq ?_)
  rw [Real.log_mul (ne_of_gt (pow_pos (mul_pos (mul_pos hsp0 (by positivity))
        (pow_pos hcι0 D)) _)) (ne_of_gt (mul_pos hPh0 (pow_pos hHy0 D))),
    Real.log_pow,
    Real.log_mul (ne_of_gt (mul_pos hsp0 (by positivity))) (ne_of_gt (pow_pos hcι0 D)),
    Real.log_mul (ne_of_gt hsp0) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_mul (ne_of_gt hPh0) (ne_of_gt (pow_pos hHy0 D)), Real.log_pow]
  ring
omit [DecidableEq ι] [DecidableEq κ] in
theorem mulHeight_matrix_blockSubst_monomial_le [Nonempty ι] {α β : Type} [Finite α] [Finite β]
    (Mat : α → Matrix ι ι K) (N : α → (κ × ι →₀ ℕ)) (c : β → (κ × ι →₀ ℕ)) {D : ℕ}
    (hc : ∀ b, ∑ t, c b t = D) {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (a : α) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat a p.1 p.2)) ⊔ 1 ≤ ⨆ r, w (y r)) :
    Height.mulHeight (fun q : α × β ↦
        (blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
      ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
  have hc1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcD : (1 : ℝ) ≤ (Fintype.card ι : ℝ) ^ D := one_le_pow₀ hc1
  have hentry : ∀ (w : AbsoluteValue K ℝ) (q : α × β),
      w ((blockSubst (Mat q.1) (monomial (c q.2) (1 : K))).coeff (N q.1))
        ≤ ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1)) ^ D := by
    intro w q
    exact (le_ciSup (Finsupp.bddAbove_range_apply
      (AddMonoidAlgebra.coeff (blockSubst (Mat q.1) (monomial (c q.2) (1 : K)))) w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le w (Mat q.1) (hc q.2))
  refine Height.mulHeight_le_pow_mul_pow hcD hy (fun w _ ↦ ?_) fun w hw ↦ ?_
  · refine Real.iSup_le (fun q ↦ (hentry w q).trans ?_)
      (mul_nonneg (by positivity) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D))
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (hMy q.1 w) D) (by positivity)
  · refine Real.iSup_le (fun q ↦ ?_) (pow_nonneg (Real.iSup_nonneg fun _ ↦ w.nonneg _) D)
    have hB1 : (1 : ℝ) ≤ (⨆ p : ι × ι, w (Mat q.1 p.1 p.2)) ⊔ 1 := le_sup_right
    refine le_trans ((le_ciSup (Finsupp.bddAbove_range_apply
      (AddMonoidAlgebra.coeff (blockSubst (Mat q.1) (monomial (c q.2) (1 : K)))) w) (N q.1)).trans
        (iSup_coeff_blockSubst_monomial_le_of_isNonarchimedean (isNonarchimedean w hw)
          (Mat q.1) (hc q.2))) ?_
    exact pow_le_pow_left₀ (by linarith) (hMy q.1 w) D
end Heights
section Dictionary
variable [AdmissibleAbsValues K] {d : κ → ℕ}
theorem mulHeight_eq_mulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    P.mulHeight
      = Height.mulHeight fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ) :=
  Finsupp.mulHeight_eq_mulHeight_subtype (AddMonoidAlgebra.coeff P) fun _ hν ↦
    mem_multiMons.mpr fun h ↦ hP (Finsupp.mem_support_iff.mp hν) h
omit [AdmissibleAbsValues K] in
theorem log_card_multiMons_le (d : κ → ℕ) :
    Real.log (#(multiMons (ι := ι) d)) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
  have hprod : Real.log (∏ t : κ × ι, ((d t.1 : ℝ) + 1))
      ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    rw [Real.log_prod (fun t _ ↦ by positivity)]
    have hterm : ∀ t : κ × ι, Real.log ((d t.1 : ℝ) + 1) ≤ (d t.1 : ℝ) := fun t ↦ by
      have := Real.log_le_sub_one_of_pos (show (0:ℝ) < (d t.1 : ℝ) + 1 by positivity)
      linarith
    refine (Finset.sum_le_sum fun t _ ↦ hterm t).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Finset.sum_const, Finset.card_univ]
  have hcast : ((∏ t : κ × ι, (d t.1 + 1) : ℕ) : ℝ) = ∏ t : κ × ι, ((d t.1 : ℝ) + 1) := by
    push_cast
    rfl
  rcases Nat.eq_zero_or_pos (#(multiMons (ι := ι) d)) with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]
    refine le_trans ?_ hprod
    rw [← hcast]
    exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
  · refine le_trans (Real.log_le_log (by exact_mod_cast hpos) ?_) hprod
    rw [← hcast]
    exact_mod_cast card_multiMons_le d
end Dictionary
section Absolute
variable [NumberField K] {d : κ → ℕ}
theorem absMulHeight_coeff_multiMons {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) :
    NumberField.absMulHeight (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_multiMons hP]
end Absolute
section Siegel
variable [NumberField K] {ρ : Type} [Finite ρ] {d : κ → ℕ}
variable [hbv : Fact OMA.R_mo_11212_R2_H1_R1.H1]
include hbv
theorem exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero [Nonempty ι]
    {Row : Type} [Fintype Row] (Mat : Row → Matrix ι ι K) (Nrow : Row → (κ × ι →₀ ℕ))
    {y : ρ → K} (hy : y ≠ 0)
    (hMy : ∀ (r : Row) (w : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, w (Mat r p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s))
    (hrow : 2 * (Fintype.card Row : ℝ) ≤ #(multiMons (ι := ι) d)) :
    ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
      (∀ r : Row, (blockSubst (Mat r) P).coeff (Nrow r) = 0) ∧
      P.logHeight ≤ 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)) * ∑ h, (d h : ℝ) := by
  classical
  let _ : LinearOrder (multiMons (ι := ι) d) := linearOrderOfSTO WellOrderingRel
  set D : ℕ := ∑ h, d h with hDdef
  set MM : ℕ := Fintype.card (multiMons (ι := ι) d) with hMMdef
  have hMMcard : MM = #(multiMons (ι := ι) d) := Fintype.card_coe _
  have hMMpos : 0 < MM := by
    rw [hMMcard]
    exact Finset.card_pos.mpr (multiMons_nonempty d)
  have hcols : ∀ b : (multiMons (ι := ι) d), ∑ t, (b : κ × ι →₀ ℕ) t = D := by
    intro b
    rw [hDdef, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun h _ ↦ mem_multiMons.mp b.2 h
  obtain ⟨Nr, e⟩ : Σ' Nr : ℕ, Fin Nr ≃ Row := ⟨_, (Fintype.equivFin _).symm⟩
  have hNr : Nr = Fintype.card Row := by simpa using Fintype.card_congr e
  set Acond : Matrix (Fin Nr) (multiMons (ι := ι) d) K :=
    (fun i c ↦ (blockSubst (Mat (e i)) (monomial (c : κ × ι →₀ ℕ) (1 : K))).coeff (Nrow (e i)))
    with hAcond
  have hrankNr : Acond.rank ≤ Nr := by simpa using Acond.rank_le_card_height
  have hrankR : (Acond.rank : ℝ) ≤ (Fintype.card Row : ℝ) := by
    rw [← hNr]; exact_mod_cast hrankNr
  have hMM0 : (0 : ℝ) < (MM : ℝ) := by exact_mod_cast hMMpos
  have hMM2 : 2 * (Acond.rank : ℝ) ≤ (MM : ℝ) := by
    rw [hMMcard]; linarith
  have hfeas : Acond.rank < Fintype.card (multiMons (ι := ι) d) := by
    have h : (Acond.rank : ℝ) < (MM : ℝ) := by linarith
    exact_mod_cast h
  have hsieg : OMA.R_mo_11212_R2_H1_R1.H1 := hbv.out
  obtain ⟨x, hx0, hxker, -, hxle⟩ := hsieg K _ _ Acond hfeas
  rw [← NumberField.absMulHeight_eq] at hxle
  set P : MvPolynomial (κ × ι) K := ofMulti d x with hPdef
  have hPmulti : IsMultiHomogeneous d P := isMultiHomogeneous_ofMulti x
  refine ⟨P, fun hc ↦ hx0 ((ofMulti_eq_zero_iff x).mp hc), hPmulti, fun r ↦ ?_, ?_⟩
  · have hsum : ∑ c : (multiMons (ι := ι) d), Acond (e.symm r) c * x c = 0 := by
      rw [← Matrix.mulVec_apply_eq_sum, hxker]
      rfl
    rw [hPdef, coeff_blockSubst_ofMulti, ← hsum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hAcond]
    simp only [Equiv.apply_symm_apply]
    ring
  ·
    set dK : ℝ := (Module.finrank ℚ K : ℝ) with hdKdef
    have hdK0 : (0 : ℝ) < dK := by
      rw [hdKdef]; exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
    have hdisc1 : (1 : ℝ) ≤ |(NumberField.discr K : ℝ)| := by
      have h : (1 : ℤ) ≤ |NumberField.discr K| :=
        Int.one_le_abs (NumberField.discr_ne_zero (K := K))
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
        _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
        _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
    have hdisc0 : (0 : ℝ) < |(NumberField.discr K : ℝ)| := by linarith
    have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
    have hHA1 : (1 : ℝ) ≤ Acond.mulHeight := Height.one_le_mulHeight _
    have hAle : Acond.mulHeight
        ≤ ((Fintype.card ι : ℝ) ^ D) ^ Height.totalWeight K * Height.mulHeight y ^ D := by
      have heq : Acond.mulHeight
          = Height.mulHeight (fun q : Fin Nr × (multiMons (ι := ι) d) ↦
              (blockSubst (Mat (e q.1)) (monomial (q.2 : κ × ι →₀ ℕ) (1 : K))).coeff
                (Nrow (e q.1))) := rfl
      rw [heq]
      exact mulHeight_matrix_blockSubst_monomial_le (β := (multiMons (ι := ι) d))
        (fun i ↦ Mat (e i)) (fun i ↦ Nrow (e i))
        (fun c ↦ (c : κ × ι →₀ ℕ)) hcols hy fun i w ↦ hMy (e i) w
    have hlogA : Real.log Acond.mulHeight
        ≤ Height.totalWeight K * ((D : ℝ) * Real.log (Fintype.card ι))
          + (D : ℝ) * Real.log (Height.mulHeight y) := by
      refine (Real.log_le_log (by linarith) hAle).trans ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow]
    have hxeq : (fun ν : (multiMons (ι := ι) d) ↦ P.coeff (ν : κ × ι →₀ ℕ)) = x :=
      _root_.funext fun ν ↦ coeff_ofMulti x ν
    have habs : NumberField.absMulHeight x = P.mulHeight ^ (dK)⁻¹ := by
      rw [← hxeq, hdKdef]
      exact absMulHeight_coeff_multiMons hPmulti
    have hB1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹ := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (MM : ℝ) := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hMMpos)
      have h2 : (1 : ℝ) ≤ Acond.mulHeight ^ (dK)⁻¹ := by
        have h := Real.rpow_le_rpow_of_exponent_le hHA1
          (show (0 : ℝ) ≤ (dK)⁻¹ by positivity)
        rwa [Real.rpow_zero] at h
      nlinarith
    have hexp : (Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have hpow : (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹)
          ^ ((Acond.rank : ℝ) / ((MM : ℝ) - Acond.rank))
        ≤ Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹ := by
      have h := Real.rpow_le_rpow_of_exponent_le hB1 hexp
      rwa [Real.rpow_one] at h
    have hfinal : P.mulHeight ^ (dK)⁻¹
        ≤ |(NumberField.discr K : ℝ)| ^ (2 * dK : ℝ)⁻¹
          * (Real.sqrt (MM : ℝ) * Acond.mulHeight ^ (dK)⁻¹) := by
      rw [← habs]
      refine hxle.trans ?_
      rw [hMMdef]
      exact mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg _) _)
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (MvPolynomial.mulHeight_pos P) _) hfinal
    rw [Real.log_rpow (MvPolynomial.mulHeight_pos P),
      Real.log_mul (Real.rpow_pos_of_pos hdisc0 _).ne' (by positivity),
      Real.log_rpow hdisc0, Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt (le_of_lt hMM0), Real.log_rpow (by linarith)] at hlog
    have hlogMM : Real.log (MM : ℝ) ≤ (Fintype.card ι : ℝ) * (D : ℝ) := by
      have h : Real.log ((#(multiMons (ι := ι) d) : ℕ) : ℝ)
          ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := log_card_multiMons_le d
      rw [hMMcard, hDdef]
      push_cast
      exact h
    have hDsum : (D : ℝ) = ∑ h, (d h : ℝ) := by rw [hDdef]; push_cast; ring
    rw [MvPolynomial.logHeight_eq_log_mulHeight, ← hDsum]
    have hlogMM0 : (0 : ℝ) ≤ Real.log (MM : ℝ) := Real.log_nonneg (by exact_mod_cast hMMpos)
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hdK0)
    rw [← mul_assoc, mul_inv_cancel₀ hdK0.ne', one_mul] at hmul
    have hexpand : dK * ((2 * dK : ℝ)⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + (Real.log (MM : ℝ) / 2 + (dK)⁻¹ * Real.log Acond.mulHeight))
        = 2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
          + (dK / 2 * Real.log (MM : ℝ) + Real.log Acond.mulHeight) := by
      field_simp
    rw [hexpand] at hmul
    have h1 : dK / 2 * Real.log (MM : ℝ) ≤ dK / 2 * ((Fintype.card ι : ℝ) * (D : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogMM (by positivity)
    nlinarith [hmul, hlogA, h1]
end Siegel
section Counting
theorem card_le_of_subset_multiMons {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {d : κ → ℕ} (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ × ι →₀ ℕ)) (hE : E ⊆ multiMons d)
    (hEθ : ∀ N ∈ E, ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ) ≤ #(multiMons (ι := ι) d) *
      Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
        + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
          * ∑ h, ((d h : ℝ))⁻¹) := by
  have hval : ∀ (J : κ → ι →₀ ℕ) (h : κ),
      (blockSplit.symm J : κ × ι →₀ ℕ) (h, i₀) = J h i₀ := by
    intro J h
    rw [← blockSplit_apply, Equiv.apply_symm_apply]
  rw [show #E = #(E.map (blockSplit (κ := κ) (ι := ι)).toEmbedding) from (Finset.card_map _).symm,
    card_multiMons]
  refine Finset.card_le_of_subset_eta hn hcard i₀ d hd hη _ (fun J hJ ↦ ?_) fun J hJ ↦ ?_
  · rw [Finset.mem_map_equiv] at hJ
    have h := mem_multiMons_iff_blockSplit_mem.mp (hE hJ)
    rwa [Equiv.apply_symm_apply] at h
  · rw [Finset.mem_map_equiv] at hJ
    have h := hEθ _ hJ
    rwa [Finset.sum_congr rfl fun t _ ↦ by rw [hval J t]] at h
omit [DecidableEq κ] in
theorem exists_forall_sum_inv_le {c θ : ℝ} (hc : 0 ≤ c) (hθ : 0 < θ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) → c * ∑ h, ((d h : ℝ))⁻¹ ≤ θ := by
  refine ⟨⌈c * Fintype.card κ / θ⌉₊ + 1, Nat.le_add_left 1 _, fun d hd ↦ ?_⟩
  have hD₀0 : (0 : ℝ) < ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_pos _
  have hinv : ∑ h, ((d h : ℝ))⁻¹
      ≤ (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
    calc ∑ h, ((d h : ℝ))⁻¹
        ≤ ∑ _h : κ, (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ :=
          Finset.sum_le_sum fun h _ ↦ inv_anti₀ hD₀0 (by exact_mod_cast hd h)
      _ = (Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hceil : c * Fintype.card κ / θ ≤ ((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.le_ceil (c * Fintype.card κ / θ)]
  rw [div_le_iff₀ hθ] at hceil
  calc c * ∑ h, ((d h : ℝ))⁻¹
      ≤ c * ((Fintype.card κ : ℝ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hinv hc
    _ = (c * Fintype.card κ) * (((⌈c * Fintype.card κ / θ⌉₊ + 1 : ℕ) : ℝ))⁻¹ := by ring
    _ ≤ θ := by
        rw [mul_inv_le_iff₀ hD₀0]
        linarith
end Counting
section Milestone
variable [NumberField K]
variable [hbv : Fact OMA.R_mo_11212_R2_H1_R1.H1]
include hbv
omit [DecidableEq κ] in
theorem exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
    [Nonempty ι] [Nonempty κ] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {S : Type} [Fintype S] [Nonempty S] (A : S → Matrix ι ι K) (hA : ∀ v, IsUnit (A v).det)
    {η : ℝ} (hη : 0 < η)
    (hm : 4 * Real.log (2 * ((n : ℝ) + 1) * Fintype.card S)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ) :
    ∃ C₂ C₃ : ℝ, ∃ D₀ : ℕ, ∀ d : κ → ℕ, (∀ h, D₀ ≤ d h) →
      ∃ P : MvPolynomial (κ × ι) K, P ≠ 0 ∧ IsMultiHomogeneous d P ∧
        P.logHeight ≤ C₂ * ∑ h, (d h : ℝ) ∧
        (∀ (v : S) (I : κ × ι →₀ ℕ),
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).logHeight ≤ C₃ * ∑ h, (d h : ℝ)) ∧
        ∀ (v : S) (I J : κ × ι →₀ ℕ),
          ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
          (∃ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
                ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η ∨
              Fintype.card κ / ((n : ℝ) + 1) + 2 * (n : ℝ) * Fintype.card κ * η
                ≤ ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) →
          (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
  classical
  obtain ⟨y, hy0, hMy⟩ : ∃ y : (S × ι × ι) ⊕ Unit → K, y ≠ 0 ∧
      ∀ (v : S) (w : AbsoluteValue K ℝ),
        (⨆ p : ι × ι, w (((A v)⁻¹) p.1 p.2)) ⊔ 1 ≤ ⨆ s, w (y s) := by
    refine ⟨Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1),
      fun hc ↦ one_ne_zero (congrFun hc (Sum.inr ())), fun v w ↦ ?_⟩
    set z : (S × ι × ι) ⊕ Unit → K :=
      Sum.elim (fun p : S × ι × ι ↦ ((A p.1)⁻¹) p.2.1 p.2.2) (fun _ : Unit ↦ 1) with hz
    have hb : ∀ s, w (z s) ≤ ⨆ s', w (z s') :=
      fun s ↦ le_ciSup (f := fun s' ↦ w (z s')) (Finite.bddAbove_range _) s
    have hone : w (z (Sum.inr ())) = 1 := by rw [hz]; simp
    have hval : ∀ p : ι × ι, w (z (Sum.inl (v, p))) = w (((A v)⁻¹) p.1 p.2) := by
      intro p
      rw [hz]
      simp
    have h1 : (1 : ℝ) ≤ ⨆ s', w (z s') := by
      rw [← hone]
      exact hb (Sum.inr ())
    refine sup_le (Real.iSup_le (fun p ↦ ?_) (by linarith)) h1
    rw [← hval p]
    exact hb (Sum.inl (v, p))
  have hcι1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hHy1 : (1 : ℝ) ≤ Height.mulHeight y := Height.one_le_mulHeight y
  have hdisc0 : (0 : ℝ) ≤ Real.log |(NumberField.discr K : ℝ)| := by
    refine Real.log_nonneg ?_
    have h : (1 : ℤ) ≤ |NumberField.discr K| :=
      Int.one_le_abs (NumberField.discr_ne_zero (K := K))
    calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
      _ ≤ ((|NumberField.discr K| : ℤ) : ℝ) := by exact_mod_cast h
      _ = |(NumberField.discr K : ℝ)| := by push_cast; rfl
  obtain ⟨D₀, hD₀1, hD₀⟩ := exists_forall_sum_inv_le (κ := κ)
    (c := (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1)))
    (θ := ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4
      - Real.log (2 * ((n : ℝ) + 1) * Fintype.card S))
    (by positivity) (by linarith)
  refine ⟨2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y)),
    Height.totalWeight K * ((Fintype.card ι : ℝ) + Real.log 2 + Real.log (Fintype.card ι))
      + (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
        + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
            + Height.totalWeight K * Real.log (Fintype.card ι)
            + Real.log (Height.mulHeight y)))
      + Real.log (Height.mulHeight y), D₀, fun d hd ↦ ?_⟩
  have hd1 : ∀ h, 1 ≤ d h := fun h ↦ le_trans hD₀1 (hd h)
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd1 h
  have hDcast : ((∑ h, d h : ℕ) : ℝ) = ∑ h, (d h : ℝ) := by push_cast; ring
  have hD1 : (1 : ℝ) ≤ ∑ h, (d h : ℝ) := by
    obtain ⟨h₀⟩ := ‹Nonempty κ›
    calc (1 : ℝ) ≤ (d h₀ : ℝ) := by exact_mod_cast hd1 h₀
      _ ≤ ∑ h, (d h : ℝ) := Finset.single_le_sum (fun h _ ↦ (hdpos h).le) (Finset.mem_univ h₀)
  obtain ⟨Bad, hBad⟩ : ∃ Bad : ι → Finset (κ × ι →₀ ℕ), ∀ (i₀ : ι) (N : κ × ι →₀ ℕ),
      N ∈ Bad i₀ ↔ (N ∈ multiMons d ∧ ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :=
    ⟨fun i₀ ↦ {N ∈ multiMons d | ∑ h, (N (h, i₀) : ℝ) / (d h : ℝ)
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η}, fun i₀ N ↦ Finset.mem_filter⟩
  have hcS0 : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have hcιn : (Fintype.card ι : ℝ) = (n : ℝ) + 1 := by rw [hcard]; push_cast; ring
  have hbad : ∀ i₀ : ι, (#(Bad i₀) : ℝ)
      ≤ #(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ := by
    intro i₀
    refine (card_le_of_subset_multiMons hn hcard i₀ hd1 hη.le _
      (fun N hN ↦ ((hBad i₀ N).mp hN).1) (fun N hN ↦ ((hBad i₀ N).mp hN).2)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hexp : -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
        + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
          * ∑ h, ((d h : ℝ))⁻¹
        ≤ -Real.log (2 * ((n : ℝ) + 1) * Fintype.card S) := by
      linarith [hD₀ d hd]
    calc Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
            + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
              * ∑ h, ((d h : ℝ))⁻¹)
        ≤ Real.exp (-Real.log (2 * ((n : ℝ) + 1) * Fintype.card S)) := Real.exp_le_exp.mpr hexp
      _ = (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]
  have hcount : 2 * (Fintype.card (Σ p : S × ι, ↥(Bad p.2)) : ℝ)
      ≤ #(multiMons (ι := ι) d) := by
    have hcardsig : (Fintype.card (Σ p : S × ι, ↥(Bad p.2)) : ℝ)
        = ∑ p : S × ι, (#(Bad p.2) : ℝ) := by
      rw [Fintype.card_sigma]
      push_cast
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Fintype.card_coe]
    have hle : ∑ p : S × ι, (#(Bad p.2) : ℝ)
        ≤ (Fintype.card S : ℝ) * ((n : ℝ) + 1)
          * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹) := by
      calc ∑ p : S × ι, (#(Bad p.2) : ℝ)
          ≤ ∑ _p : S × ι,
              (#(multiMons (ι := ι) d) : ℝ) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹ :=
            Finset.sum_le_sum fun p _ ↦ hbad p.2
        _ = (Fintype.card S : ℝ) * ((n : ℝ) + 1)
              * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, ← hcιn]
            push_cast
            ring
    rw [hcardsig]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heq : 2 * ((Fintype.card S : ℝ) * ((n : ℝ) + 1)
        * (#(multiMons (ι := ι) d) * (2 * ((n : ℝ) + 1) * Fintype.card S)⁻¹))
        = (#(multiMons (ι := ι) d) : ℝ) := by field_simp
    linarith [mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 2)]
  obtain ⟨P, hP0, hPmulti, hPcond, hPht⟩ :=
    exists_ne_zero_isMultiHomogeneous_coeff_blockSubst_eq_zero (d := d)
      (Row := Σ p : S × ι, ↥(Bad p.2))
      (fun r ↦ (A r.1.1)⁻¹) (fun r ↦ (r.2 : κ × ι →₀ ℕ)) hy0 (fun r w ↦ hMy r.1.1 w) hcount
  have hPsub : P.support ⊆ multiMons d := fun ν hν ↦
    mem_multiMons.mpr fun h ↦ hPmulti (MvPolynomial.mem_support_iff.mp hν) h
  have hPsupp : ∀ ν ∈ P.support, ∑ t, ν t ≤ ∑ h, d h := fun ν hν ↦
    le_of_eq (hPmulti.sum_eq (MvPolynomial.mem_support_iff.mp hν))
  have hsp0 : (0 : ℝ) < (#P.support : ℝ) := by
    have h : 0 < #P.support := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
      fun hc ↦ hP0 (MvPolynomial.support_eq_empty.mp hc))
    exact_mod_cast h
  have hlogsp : Real.log (#P.support : ℝ) ≤ (Fintype.card ι : ℝ) * ∑ h, (d h : ℝ) := by
    have hcardle : ((#P.support : ℕ) : ℝ) ≤ ((#(multiMons (ι := ι) d) : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hPsub
    exact le_trans (Real.log_le_log hsp0 hcardle) (log_card_multiMons_le d)
  have hheight : P.logHeight ≤ (2⁻¹ * Real.log |(NumberField.discr K : ℝ)|
      + ((Module.finrank ℚ K : ℝ) / 2 * Fintype.card ι
          + Height.totalWeight K * Real.log (Fintype.card ι)
          + Real.log (Height.mulHeight y))) * ∑ h, (d h : ℝ) := by
    nlinarith [hPht, hdisc0, hD1]
  have hlow : ∀ (v : S) (I J : κ × ι →₀ ℕ) (i₀ : ι),
      ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η →
      ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ)
        ≤ Fintype.card κ / ((n : ℝ) + 1) - 2 * Fintype.card κ * η →
      (blockSubst (A v)⁻¹ (hasseDeriv I P)).coeff J = 0 := by
    intro v I J i₀ hI hJ
    have hQ : blockSubst (A v) (blockSubst ((A v)⁻¹) P) = P :=
      blockSubst_blockSubst (Matrix.nonsing_inv_mul _ (hA v)) P
    have hcond : ∀ I' : κ × ι →₀ ℕ, (∀ h, ∑ i, I' (h, i) = ∑ i, I (h, i)) →
        (blockSubst ((A v)⁻¹) P).coeff (J + I') = 0 := by
      intro I' hI'
      by_cases hmem : J + I' ∈ multiMons d
      · refine hPcond ⟨(v, i₀), ⟨J + I', (hBad i₀ (J + I')).mpr ⟨hmem, ?_⟩⟩⟩
        have hsplit : ∀ h : κ, ((J + I') (h, i₀) : ℝ) / (d h : ℝ)
            = (J (h, i₀) : ℝ) / (d h : ℝ) + (I' (h, i₀) : ℝ) / (d h : ℝ) := by
          intro h
          rw [Finsupp.add_apply]
          push_cast
          ring
        have hI'le : ∀ h : κ, (I' (h, i₀) : ℝ) / (d h : ℝ)
            ≤ (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          refine div_le_div_of_nonneg_right ?_ (hdpos h).le
          have h1 : (I' (h, i₀) : ℝ) ≤ ∑ i, (I' (h, i) : ℝ) :=
            Finset.single_le_sum (f := fun i ↦ (I' (h, i) : ℝ))
              (fun i _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
          have h2 : ∑ i, (I' (h, i) : ℝ) = ∑ i, (I (h, i) : ℝ) := by
            have h5 : ((∑ i, I' (h, i) : ℕ) : ℝ) = ((∑ i, I (h, i) : ℕ) : ℝ) := by
              exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) (hI' h)
            push_cast at h5
            exact h5
          linarith
        have h3 : ∑ h, (I' (h, i₀) : ℝ) / (d h : ℝ) ≤ Fintype.card κ * η :=
          le_trans (Finset.sum_le_sum fun h _ ↦ hI'le h) hI
        rw [Finset.sum_congr rfl fun h _ ↦ hsplit h, Finset.sum_add_distrib]
        linarith
      · by_contra hne
        exact hmem (mem_multiMons.mpr fun h ↦ (hPmulti.blockSubst ((A v)⁻¹)) hne h)
    have h := coeff_blockSubst_hasseDeriv_eq_zero (A := A v) (M := (A v)⁻¹)
      (Matrix.mul_nonsing_inv _ (hA v)) (∑ t, I t) I rfl (blockSubst ((A v)⁻¹) P) J hcond
    rwa [hQ] at h
  refine ⟨P, hP0, hPmulti, hheight, fun v I ↦ ?_, fun v I J hI hJ ↦ ?_⟩
  ·
    have hb := logHeight_blockSubst_hasseDeriv_le ((A v)⁻¹) I hy0 (hMy v) hP0
      (D := ∑ h, d h) hPsupp
    rw [hDcast] at hb
    have htw0 : (0 : ℝ) ≤ (Height.totalWeight K : ℝ) := Nat.cast_nonneg _
    linarith [hb, hheight, mul_le_mul_of_nonneg_left hlogsp htw0]
  ·
    obtain ⟨i₀, hi₀ | hi₀⟩ := hJ
    · exact hlow v I J i₀ hI hi₀
    · by_contra hne
      have hHne : hasseDeriv I P ≠ 0 := by
        intro hc
        rw [hc, map_zero] at hne
        exact hne (by simp)
      obtain ⟨ν₀, hν₀⟩ := Finset.nonempty_iff_ne_empty.mpr
        (fun hc ↦ hHne (MvPolynomial.support_eq_empty.mp hc))
      have hIle : ∀ h, ∑ i, I (h, i) ≤ d h := by
        intro h
        have := hPmulti.coeff_hasseDeriv (MvPolynomial.mem_support_iff.mp hν₀) h
        omega
      have hJdeg : ∀ h, ∑ i, (J (h, i) : ℝ) = (d h : ℝ) - ∑ i, (I (h, i) : ℝ) := by
        intro h
        have h1 : ∑ i, J (h, i) = d h - ∑ i, I (h, i) :=
          (hPmulti.hasseDeriv I).blockSubst ((A v)⁻¹) hne h
        have h4 : ((∑ i, J (h, i) : ℕ) : ℝ) = ((d h - ∑ i, I (h, i) : ℕ) : ℝ) := by
          exact_mod_cast congrArg (fun k : ℕ ↦ (k : ℝ)) h1
        rw [Nat.cast_sub (hIle h)] at h4
        push_cast at h4 ⊢
        linarith
      have hsumJ : ∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (Fintype.card κ : ℝ) - ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
        rw [Finset.sum_comm]
        have hterm : ∀ h : κ, ∑ i, (J (h, i) : ℝ) / (d h : ℝ)
            = 1 - (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) := by
          intro h
          rw [← Finset.sum_div, hJdeg h, sub_div, div_self (hdpos h).ne']
        rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
      have hI0 : 0 ≤ ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) :=
        Finset.sum_nonneg fun h _ ↦ div_nonneg (Finset.sum_nonneg fun i _ ↦ Nat.cast_nonneg _)
          (hdpos h).le
      have hcarde : #(Finset.univ.erase i₀) = n := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
        omega
      have hne0 : (Finset.univ.erase i₀).Nonempty := by
        rw [← Finset.card_pos, hcarde]
        omega
      have hsplit : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          = (∑ i, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)) - ∑ h, (J (h, i₀) : ℝ) / (d h : ℝ) := by
        rw [eq_sub_iff_add_eq, Finset.sum_erase_add _ _ (Finset.mem_univ i₀)]
      have hbound : ∑ i ∈ Finset.univ.erase i₀, ∑ h, (J (h, i) : ℝ) / (d h : ℝ)
          ≤ ∑ _i ∈ Finset.univ.erase i₀,
            ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η) := by
        rw [Finset.sum_const, hcarde, nsmul_eq_mul, hsplit, hsumJ]
        have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hexp : (n : ℝ) * ((Fintype.card κ : ℝ) / ((n : ℝ) + 1) - 2 * Fintype.card κ * η)
            = (Fintype.card κ : ℝ) - (Fintype.card κ : ℝ) / ((n : ℝ) + 1)
              - 2 * (n : ℝ) * Fintype.card κ * η := by
          field_simp
          ring
        rw [hexp]
        linarith
      obtain ⟨i₁, hi₁, hle⟩ := Finset.exists_le_of_sum_le hne0 hbound
      exact hne (hlow v I J i₁ hI hle)
end Milestone
section Acceptance
end Acceptance
end MvPolynomial
end

-- DiophantineApproximation.SubspaceValueBound
section
open Finset
noncomputable section
namespace MvPolynomial
section Support
variable {σ K : Type} [Fintype σ] [Field K]
theorem apply_eval_le_of_forall_support (v : AbsoluteValue K ℝ) {P : MvPolynomial σ K}
    (x : σ → K) {G N : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) (hN : (#P.support : ℝ) ≤ N) :
    v (eval x P) ≤ N * (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rw [eval_eq', mul_assoc]
  calc v (∑ ν ∈ P.support, P.coeff ν * ∏ j, x j ^ ν j)
      ≤ ∑ ν ∈ P.support, v (P.coeff ν * ∏ j, x j ^ ν j) := v.sum_le _ _
    _ ≤ ∑ _ν ∈ P.support, (⨆ μ, v (P.coeff μ)) * G := by
        refine Finset.sum_le_sum fun ν hν ↦ ?_
        rw [map_mul, map_prod]
        simp only [map_pow]
        exact mul_le_mul (hiSup ν) (hsupp ν hν)
          (Finset.prod_nonneg fun j _ ↦ by positivity)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ = (#P.support : ℝ) * ((⨆ μ, v (P.coeff μ)) * G) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ N * ((⨆ μ, v (P.coeff μ)) * G) := mul_le_mul_of_nonneg_right hN hnn
theorem apply_eval_le_of_forall_support_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {P : MvPolynomial σ K} (x : σ → K) {G : ℝ} (hG : 0 ≤ G)
    (hsupp : ∀ ν ∈ P.support, ∏ j, v (x j) ^ ν j ≤ G) :
    v (eval x P) ≤ (⨆ ν, v (P.coeff ν)) * G := by
  have hiSup : ∀ ν : σ →₀ ℕ, v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    fun ν ↦ le_ciSup (Finsupp.bddAbove_range_apply (AddMonoidAlgebra.coeff P) v) ν
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * G :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) hG
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero, AbsoluteValue.map_zero]
    exact hnn
  rw [eval_eq']
  obtain ⟨ν, hν, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun ν ↦ P.coeff ν * ∏ j, x j ^ ν j)
      (support_nonempty.mpr hP0)
  refine le_trans hle ?_
  rw [map_mul, map_prod]
  simp only [map_pow]
  exact mul_le_mul (hiSup ν) (hsupp ν hν) (Finset.prod_nonneg fun j _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)
end Support
section Eval
variable {κ ι R : Type} [CommRing R] [Fintype ι]
theorem eval_blockSubst (A : Matrix ι ι R) (x : κ × ι → R) (P : MvPolynomial (κ × ι) R) :
    eval x (blockSubst A P) = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) P := by
  have h : ((aeval x : MvPolynomial (κ × ι) R →ₐ[R] R).comp (blockSubst A))
      = aeval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, j⟩ := p
    rw [AlgHom.comp_apply, blockSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, aeval_C, aeval_X]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2
variable [DecidableEq ι]
theorem eval_eq_eval_blockSubst {A M : Matrix ι ι R} (hMA : M * A = 1) (x : κ × ι → R)
    (P : MvPolynomial (κ × ι) R) :
    eval x P = eval (fun p : κ × ι ↦ ∑ i, A p.2 i * x (p.1, i)) (blockSubst M P) := by
  conv_lhs => rw [← blockSubst_blockSubst hMA P]
  rw [eval_blockSubst]
end Eval
section Pattern
variable {K κ ι : Type} [Field K] [Fintype κ] [Fintype ι]
theorem abs_sum_mul_sub_le {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h) {J : κ → ℕ} (hJ : ∀ h, J h ≤ d h) (a : ℝ) :
    a * ∑ h, (J h : ℝ) * q h
      ≤ a * (D * ∑ h, (J h : ℝ) / (d h : ℝ)) + |a| * ∑ h, q h := by
  have hdpos : ∀ h, (0 : ℝ) < (d h : ℝ) := fun h ↦ by exact_mod_cast hd h
  have hratio0 : ∀ h, (0 : ℝ) ≤ (J h : ℝ) / (d h : ℝ) := fun h ↦
    div_nonneg (Nat.cast_nonneg _) (hdpos h).le
  have hratio1 : ∀ h, (J h : ℝ) / (d h : ℝ) ≤ 1 := fun h ↦
    (div_le_one (hdpos h)).mpr (by exact_mod_cast hJ h)
  have hsplit : ∀ h, ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h) = (J h : ℝ) * q h := fun h ↦ by
    have hr : ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        = (J h : ℝ) * q h * ((d h : ℝ) / (d h : ℝ)) := by ring
    rw [hr, div_self (hdpos h).ne', mul_one]
  have hlow : D * ∑ h, (J h : ℝ) / (d h : ℝ) ≤ ∑ h, (J h : ℝ) * q h := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hdq h) (hratio0 h)
  have hhigh : ∑ h, (J h : ℝ) * q h ≤ D * ∑ h, (J h : ℝ) / (d h : ℝ) + ∑ h, q h := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    rw [← hsplit h]
    calc ((J h : ℝ) / (d h : ℝ)) * ((d h : ℝ) * q h)
        ≤ ((J h : ℝ) / (d h : ℝ)) * (D + q h) :=
          mul_le_mul_of_nonneg_left (hdq' h) (hratio0 h)
      _ = D * ((J h : ℝ) / (d h : ℝ)) + ((J h : ℝ) / (d h : ℝ)) * q h := by ring
      _ ≤ D * ((J h : ℝ) / (d h : ℝ)) + q h := by
          nlinarith [mul_le_mul_of_nonneg_right (hratio1 h) (hq h).le]
  have hqsum : (0 : ℝ) ≤ ∑ h, q h := Finset.sum_nonneg fun h _ ↦ (hq h).le
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha]
    nlinarith [mul_le_mul_of_nonneg_left hhigh ha]
  · rw [abs_of_neg ha]
    nlinarith [mul_le_mul_of_nonpos_left hlow ha.le]
theorem prod_pow_apply_le (v : AbsoluteValue K ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {d : κ → ℕ} (hd : ∀ h, 0 < d h)
    {D : ℝ} (hD : 0 ≤ D) (hdq : ∀ h, D ≤ (d h : ℝ) * q h)
    (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    {w : κ × ι → K} (hw : ∀ p : κ × ι, v (w p) ≤ Z * Real.exp (c p.2 * q p.1))
    {J : κ × ι →₀ ℕ} (hJ : ∀ h, ∑ j, J (h, j) ≤ d h)
    {Δ mean : ℝ} (hJc : ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    ∏ p, v (w p) ^ J p
      ≤ Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
          + (∑ h, q h) * ∑ j, |c j|) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  have h1 : ∏ p, v (w p) ^ J p ≤ ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p :=
    Finset.prod_le_prod (fun p _ ↦ pow_nonneg (v.nonneg _) _)
      (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hw p) _)
  have h2 : ∏ p : κ × ι, (Z * Real.exp (c p.2 * q p.1)) ^ J p
      = Z ^ (∑ p : κ × ι, J p) * Real.exp (∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)) := by
    rw [Finset.prod_congr rfl (fun p (_ : p ∈ (univ : Finset (κ × ι))) ↦ mul_pow Z _ (J p)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.exp_sum]
    refine congrArg (fun r ↦ Z ^ (∑ p : κ × ι, J p) * r) (Finset.prod_congr rfl fun p _ ↦ ?_)
    rw [← Real.exp_nat_mul]
    ring_nf
  have h3 : ∑ p : κ × ι, (J p) ≤ ∑ h, d h := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦ hJ h
  have h5 : ∑ p : κ × ι, c p.2 * q p.1 * (J p : ℝ)
      = ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ ↦ by ring
  have hterm : ∀ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h := fun j ↦
    abs_sum_mul_sub_le hq hd hdq hdq' (J := fun h ↦ J (h, j))
      (fun h ↦ le_trans (Finset.single_le_sum (f := fun j' ↦ J (h, j'))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)) (hJ h)) (c j)
  have hmean : ∀ j, c j * (∑ h, (J (h, j) : ℝ) / (d h : ℝ)) ≤ c j * mean + |c j| * Δ := by
    intro j
    have hd1 : c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean) ≤ |c j| * Δ := by
      calc c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean)
          ≤ |c j * ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean)| := le_abs_self _
        _ = |c j| * |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| := abs_mul _ _
        _ ≤ |c j| * Δ := mul_le_mul_of_nonneg_left (hJc j) (abs_nonneg _)
    nlinarith [hd1]
  have h6 : ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
      ≤ D * (mean * ∑ j, c j + Δ * ∑ j, |c j|) + (∑ h, q h) * ∑ j, |c j| := by
    calc ∑ j, c j * ∑ h, (J (h, j) : ℝ) * q h
        ≤ ∑ j, (c j * (D * ∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + |c j| * ∑ h, q h) :=
          Finset.sum_le_sum fun j _ ↦ hterm j
      _ = D * ∑ j, c j * (∑ h, (J (h, j) : ℝ) / (d h : ℝ)) + (∑ h, q h) * ∑ j, |c j| := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ D * ∑ j, (c j * mean + |c j| * Δ) + (∑ h, q h) * ∑ j, |c j| := by
          have hsum := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) ↦ hmean j) hD
          linarith
      _ = D * (mean * ∑ j, c j + Δ * ∑ j, |c j|) + (∑ h, q h) * ∑ j, |c j| := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          ring
  refine le_trans h1 (le_trans (le_of_eq h2) ?_)
  refine mul_le_mul (pow_le_pow_right₀ hZ h3) ?_ (Real.exp_nonneg _)
    (pow_nonneg hZ0.le _)
  rw [Real.exp_le_exp, h5]
  exact h6
end Pattern
section Expansion
variable {K κ ι : Type} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Nonempty ι]
omit [DecidableEq κ] in
theorem apply_eval_le_expansion (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {Δ mean : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h)
    {N : ℝ} (hN : (#(blockSubst M T).support : ℝ) ≤ N) :
    v (eval X T)
      ≤ N * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ (∑ h, d h)))
        * (Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
            + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set G : ℝ := Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
      + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ G := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain := apply_eval_le_of_forall_support v (P := blockSubst M T) w hG0 hsupp hN
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_trans (by positivity) hN))
    hG0
  exact iSup_coeff_blockSubst_le v M hTsupp
omit [DecidableEq κ] [Nonempty ι] in
theorem apply_eval_le_expansion_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K} (hMA : M * A = 1)
    {T : MvPolynomial (κ × ι) K} {X : κ × ι → K}
    {Z : ℝ} (hZ : 1 ≤ Z) {c : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Z * Real.exp (c j * q h))
    {Δ mean : ℝ}
    (hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h)
    (hJc : ∀ J ∈ (blockSubst M T).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ)
    (hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ ∑ h, d h) :
    v (eval X T)
      ≤ (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ (∑ h, d h)
        * (Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
            + (∑ h, q h) * ∑ j, |c j|)) := by
  have hZ0 : (0 : ℝ) < Z := lt_of_lt_of_le zero_lt_one hZ
  set w : κ × ι → K := fun p ↦ ∑ i, A p.2 i * X (p.1, i) with hwdef
  set G : ℝ := Z ^ (∑ h, d h) * Real.exp (D * (mean * ∑ j, c j + Δ * ∑ j, |c j|)
      + (∑ h, q h) * ∑ j, |c j|) with hGdef
  have hG0 : 0 ≤ G := by
    rw [hGdef]
    positivity
  have hsupp : ∀ J ∈ (blockSubst M T).support, ∏ p, v (w p) ^ J p ≤ G := by
    intro J hJ
    exact prod_pow_apply_le v hZ hq hd hD hdq hdq' (fun p ↦ hX p.1 p.2) (hJdeg J hJ) (hJc J hJ)
  have hmain :=
    apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := blockSubst M T) w hG0 hsupp
  rw [eval_eq_eval_blockSubst hMA X T]
  refine le_trans hmain ?_
  exact mul_le_mul_of_nonneg_right (iSup_coeff_blockSubst_le_of_isNonarchimedean hv M hTsupp) hG0
end Expansion
section Place
variable {K : Type} [Field K] {κ ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] [Nonempty ι]
omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in
theorem IsMultiHomogeneous.totalDegree_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : P.totalDegree ≤ ∑ h, d h := by
  refine Finset.sup_le fun ν hν ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  exact le_of_eq (Finset.sum_congr rfl fun h _ ↦ hP (mem_support_iff.mp hν) h)
omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] in
theorem IsMultiHomogeneous.card_support_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) : #P.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
  MvPolynomial.card_support_le fun p ↦ hP.degreeOf_le p.1 p.2
variable {ρ : Type} [Fintype ρ] [Nonempty ρ]
omit [DecidableEq κ] in
theorem apply_eval_hasseDeriv_le_place (v : AbsoluteValue K ℝ) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * q h))
    {Δ mean : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    v (eval X (hasseDeriv I P))
      ≤ ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
        * (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  set Nbox : ℝ := ∏ p : κ × ι, ((d p.1 : ℝ) + 1) with hNbox
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hcardι : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hNbox0 : (1 : ℝ) ≤ Nbox := by
    rw [hNbox]
    refine Finset.one_le_prod fun p _ ↦ ?_
    have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
    linarith
  have hnat : ∀ Pq : MvPolynomial (κ × ι) K,
      IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) Pq → (#Pq.support : ℝ) ≤ Nbox := by
    intro Pq hPq
    have h0 : #Pq.support ≤ ∏ p : κ × ι, (d p.1 + 1) :=
      le_trans hPq.card_support_le (Finset.prod_le_prod' fun p _ ↦ by omega)
    have h1 : (#Pq.support : ℝ) ≤ ((∏ p : κ × ι, (d p.1 + 1) : ℕ) : ℝ) := by exact_mod_cast h0
    refine le_trans h1 (le_of_eq ?_)
    rw [hNbox, Nat.cast_prod]
    exact Finset.prod_congr rfl fun p _ ↦ by push_cast; ring
  have hN : (#(blockSubst M T).support : ℝ) ≤ Nbox := hnat _ (hT.blockSubst M)
  have hNT : (#T.support : ℝ) ≤ Nbox := hnat _ hT
  have hcardρ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hZ : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) * Pb := by nlinarith
  have hmain := apply_eval_le_expansion v hMA hZ hq hd hD hdq hdq' hX hJdeg hJc hTsupp hN
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ 2 ^ Dsum * S := by
    refine le_trans (iSup_coeff_hasseDeriv_le v I P) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hP.totalDegree_le) hS0
  have hcard0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := by positivity
  have hc1 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) :=
    mul_nonneg hcard0 hW0
  have hpow : ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    pow_le_pow_left₀ hc1 (mul_le_mul_of_nonneg_left hW hcard0) _
  have hbc : (⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum
      ≤ (2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum :=
    mul_le_mul hSupT hpow (pow_nonneg hc1 _) (by positivity)
  have habc : (#T.support : ℝ)
        * ((⨆ ν, v (T.coeff ν))
          * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum)
      ≤ Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum) :=
    mul_le_mul hNT hbc
      (mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (pow_nonneg hc1 _))
      (le_trans zero_le_one hNbox0)
  have hstep : Nbox * ((#T.support : ℝ) * ((⨆ ν, v (T.coeff ν))
        * ((Fintype.card ι : ℝ) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1)) ^ Dsum))
      * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain)
      ≤ Nbox * (Nbox * ((2 ^ Dsum * S) * ((Fintype.card ι : ℝ) * Pb) ^ Dsum))
        * (((Fintype.card ρ : ℝ) * Pb) ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left habc ?_) ?_
    · linarith
    · positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [mul_pow ((Fintype.card ι : ℝ)) Pb, mul_pow ((Fintype.card ρ : ℝ)) Pb,
    mul_pow (2 * (Fintype.card ι : ℝ)) ((Fintype.card ρ : ℝ)),
    mul_pow (2 : ℝ) ((Fintype.card ι : ℝ)), Nat.two_mul, pow_add]
  ring
omit [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in
theorem apply_eval_hasseDeriv_le_place_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {A M : Matrix ι ι K}
    (hMA : M * A = 1) {d : κ → ℕ} (hd : ∀ h, 0 < d h) {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hW : (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 ≤ Pb)
    {cc : ι → ℝ} {q : κ → ℝ} (hq : ∀ h, 0 < q h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * q h) (hdq' : ∀ h, ((d h : ℝ)) * q h ≤ D + q h)
    (hX : ∀ (h : κ) (j : ι), v (∑ i, A j i * X (h, i)) ≤ Pb * Real.exp (cc j * q h))
    {Δ mean : ℝ}
    (hJc : ∀ J ∈ (blockSubst M (hasseDeriv I P)).support, ∀ j,
      |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    v (eval X (hasseDeriv I P))
      ≤ (⨆ ν, v (P.coeff ν))
        * (Pb ^ (2 * ∑ h, d h)
          * Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hJdeg : ∀ J ∈ (blockSubst M T).support, ∀ h, ∑ j, J (h, j) ≤ d h := by
    intro J hJ h
    exact le_trans (le_of_eq ((hT.blockSubst M) (mem_support_iff.mp hJ) h)) (hTle h)
  have hmain := apply_eval_le_expansion_of_isNonarchimedean hv hMA hPb hq hd hD hdq hdq' hX
    hJdeg hJc hTsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  set gain : ℝ := Real.exp (D * (mean * ∑ j, cc j + Δ * ∑ j, |cc j|) + (∑ h, q h) * ∑ j, |cc j|)
    with hgain
  have hgain0 : 0 ≤ gain := Real.exp_nonneg _
  have hW0 : (0 : ℝ) ≤ (⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1 := le_trans zero_le_one le_sup_right
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  have hpow : ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum ≤ Pb ^ Dsum :=
    pow_le_pow_left₀ hW0 hW _
  have hstep : (⨆ ν, v (T.coeff ν)) * ((⨆ p : ι × ι, v (M p.1 p.2)) ⊔ 1) ^ Dsum
      * (Pb ^ Dsum * gain) ≤ S * Pb ^ Dsum * (Pb ^ Dsum * gain) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul hSupT hpow (pow_nonneg hW0 _) hS0) ?_
    positivity
  refine le_trans hstep (le_of_eq ?_)
  rw [Nat.two_mul, pow_add]
  ring
omit [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty ρ] in
theorem apply_eval_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) {d : κ → ℕ} {P : MvPolynomial (κ × ι) K}
    (hP : IsMultiHomogeneous d P) (I : κ × ι →₀ ℕ) {X : κ × ι → K}
    {Pb : ℝ} (hPb : 1 ≤ Pb) (hXle : ∀ p, v (X p) ≤ Pb) :
    v (eval X (hasseDeriv I P)) ≤ (⨆ ν, v (P.coeff ν)) * Pb ^ (2 * ∑ h, d h) := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set T := hasseDeriv I P with hTdef
  have hPb0 : (0 : ℝ) < Pb := lt_of_lt_of_le zero_lt_one hPb
  have hT : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i)) T := hP.hasseDeriv I
  have hTle : ∀ h, d h - ∑ i, I (h, i) ≤ d h := fun h ↦ Nat.sub_le _ _
  have hTsupp : ∀ ν ∈ T.support, ∑ t, ν t ≤ Dsum := by
    intro ν hν
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦
      le_trans (le_of_eq (hT (mem_support_iff.mp hν) h)) (hTle h)
  have hsupp : ∀ ν ∈ T.support, ∏ p, v (X p) ^ ν p ≤ Pb ^ Dsum := by
    intro ν hν
    calc ∏ p, v (X p) ^ ν p ≤ ∏ p : κ × ι, Pb ^ ν p :=
          Finset.prod_le_prod (fun p _ ↦ pow_nonneg (v.nonneg _) _)
            (fun p _ ↦ pow_le_pow_left₀ (v.nonneg _) (hXle p) _)
      _ = Pb ^ (∑ p : κ × ι, ν p) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ Pb ^ Dsum := pow_le_pow_right₀ hPb (hTsupp ν hν)
  have hmain := apply_eval_le_of_forall_support_of_isNonarchimedean hv (P := T) X
    (pow_nonneg hPb0.le _) hsupp
  refine le_trans hmain ?_
  set S : ℝ := ⨆ ν, v (P.coeff ν) with hS
  have hS0 : 0 ≤ S := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hSupT : (⨆ ν, v (T.coeff ν)) ≤ S := iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv I P
  calc (⨆ ν, v (T.coeff ν)) * Pb ^ Dsum ≤ S * Pb ^ Dsum :=
        mul_le_mul_of_nonneg_right hSupT (pow_nonneg hPb0.le _)
    _ ≤ S * Pb ^ (2 * Dsum) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hPb (by omega)) hS0
end Place
end MvPolynomial
end
end

-- DiophantineApproximation.SubspaceKeyInequality
section
open Finset Module
noncomputable section
namespace Height
variable {K : Type} [Field K]
theorem one_le_prod_max_one' {Θ : Type} (v : AbsoluteValue K ℝ) (β : Θ → K)
    (s : Finset Θ) : (1 : ℝ) ≤ ∏ θ' ∈ s, max (v (β θ')) 1 := by
  calc (1 : ℝ) = ∏ _θ' ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ θ' ∈ s, max (v (β θ')) 1 :=
        Finset.prod_le_prod (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)
theorem le_prod_max_one {Θ : Type} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) (θ : Θ) :
    max (v (β θ)) 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ θ)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _))
    (one_le_prod_max_one' v β _)
theorem apply_le_prod_max_one {Θ : Type} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K)
    (θ : Θ) : v (β θ) ≤ ∏ θ', max (v (β θ')) 1 :=
  le_trans (le_max_left _ _) (le_prod_max_one v β θ)
theorem one_le_prod_max_one {Θ : Type} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) :
    (1 : ℝ) ≤ ∏ θ', max (v (β θ')) 1 :=
  one_le_prod_max_one' v β _
theorem iSup_sup_one_le_prod_max_one {Θ σ : Type} [Fintype Θ]
    (v : AbsoluteValue K ℝ) (β : Θ → K) (g : σ → Θ) (x : σ → K) (hx : ∀ s, x s = β (g s)) :
    (⨆ s, v (x s)) ⊔ 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  refine sup_le (Real.iSup_le (fun s ↦ ?_) (le_trans zero_le_one (one_le_prod_max_one v β)))
    (one_le_prod_max_one v β)
  rw [hx s]
  exact apply_le_prod_max_one v β (g s)
end Height
namespace AbsoluteValue
variable {K : Type} [Field K] {ι : Type}
theorem apply_dual_sum_smul_le {ρ : Type} [Fintype ρ] (v : AbsoluteValue K ℝ)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ (Fintype.card ρ : ℝ) * (Zb * G) := by
  rw [map_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ r, v (l (z r • y r)) ≤ ∑ _r : ρ, Zb * G := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, map_mul]
        exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb
    _ = (Fintype.card ρ : ℝ) * (Zb * G) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
theorem apply_dual_sum_smul_le_of_isNonarchimedean {ρ : Type} [Fintype ρ]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hG : 0 ≤ G) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ Zb * G := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero, AbsoluteValue.map_zero]
    exact mul_nonneg hZb hG
  rw [map_sum]
  obtain ⟨r, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun r ↦ l (z r • y r)) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb
end AbsoluteValue
namespace NumberField
variable {K : Type} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
def formMatrix (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ) :
    Matrix ι ι K := LinearMap.toMatrix' (LinearMap.pi (L v))
theorem formMatrix_apply (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ)
    (j i : ι) : formMatrix L v j i = L v j (Pi.single i 1) :=
  LinearMap.toMatrix'_pi_apply _ _ _
theorem sum_formMatrix_mul (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) (j : ι) (x : ι → K) :
    ∑ i, formMatrix L v j i * x i = L v j x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → K) := by
    funext i'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, formMatrix_apply, mul_comm]
theorem isUnit_det_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    IsUnit (formMatrix L v).det := by
  rw [formMatrix, LinearMap.det_toMatrix']
  exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hL)
theorem inv_mul_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    (formMatrix L v)⁻¹ * formMatrix L v = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_formMatrix hL)
variable [NumberField K]
def approxAbsWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |c v.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i|
omit [DecidableEq ι] in
theorem approxAbsWeight_nonneg (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) : 0 ≤ approxAbsWeight Sfin c := by
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun v _ ↦ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _
def sPlace (Sfin : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥Sfin → AbsoluteValue K ℝ :=
  Sum.elim (fun w ↦ w.1) fun w ↦ (w : FinitePlace K).1
def refFamily (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (Sfin : Finset (FinitePlace K))
    (B : ℕ) :
    ((InfinitePlace K ⊕ ↥Sfin) × ι × ι) ⊕ ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)) → K :=
  Sum.elim (fun t ↦ (formMatrix L (sPlace Sfin t.1))⁻¹ t.2.1 t.2.2) fun k ↦ ((k : ℤ) : K)
section Point
variable {ρ : Type} [Fintype ρ]
omit [Fintype ι] [DecidableEq ι] [NumberField K] in
theorem funext_point (z : ρ → ℤ) (y : ρ → ι → K) :
    (fun i ↦ ∑ l, (z l : K) * y l i) = ∑ l, (z l : K) • y l := by
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ rfl
omit [NumberField K] in
theorem apply_form_point_le (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  rw [mul_assoc]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le v (L v j) y (fun l ↦ ((z l : K)))
    (le_trans zero_le_one hPb) hzPb fun l ↦ hyQ l j) ?_
  rw [hexp]
omit [NumberField K] in
theorem apply_form_point_le_of_isNonarchimedean (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le_of_isNonarchimedean hv (L v j) y
    (fun l ↦ ((z l : K))) (le_trans zero_le_one hPb) (Real.rpow_nonneg hQ.le _) hzPb
    fun l ↦ hyQ l j) ?_
  rw [hexp]
omit [Fintype ι] [DecidableEq ι] [NumberField K] in
theorem apply_point_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb) (hyv : ∀ (l : ρ) (i : ι), v (y l i) ≤ 1) (i : ι) :
    v (∑ l, (z l : K) * y l i) ≤ Pb := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, AbsoluteValue.map_zero]
    exact le_trans zero_le_one hPb
  obtain ⟨l, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun l ↦ (z l : K) * y l i) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_mul]
  calc v ((z l : K)) * v (y l i) ≤ Pb * 1 :=
        mul_le_mul (hzPb l) (hyv l i) (v.nonneg _) (le_trans zero_le_one hPb)
    _ = Pb := mul_one Pb
end Point
section KeyInequality
open MvPolynomial Height
variable {κ ρ : Type} [Fintype κ] [Fintype ρ] [Nonempty ρ] [Nonempty ι]
theorem subspace_key_inequality
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    {Δ mean : ℝ}
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set X : κ × ι → K := fun p ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2 with hXdef
  set dd : κ × ι → ℕ := fun p ↦ d p.1 with hdd
  have hdeg : ∀ p, P.degreeOf p ≤ dd p := fun p ↦ hP.degreeOf_le p.1 p.2
  set xc : (∀ p : κ × ι, Fin (dd p + 1)) → K := fun bx ↦ P.coeff (boxMonomial dd bx) with hxcdef
  set β := refFamily L Sfin B with hβdef
  set Pb : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ θ, max (v (β θ)) 1 with hPbdef
  set q : κ → ℝ := fun h ↦ Real.log (Q h) with hqdef
  set gain : AbsoluteValue K ℝ → ℝ := fun v ↦
    Real.exp (D * (mean * ∑ j, cf v j + Δ * ∑ j, |cf v j|) + (∑ h, q h) * ∑ j, |cf v j|)
    with hgaindef
  set C : ℝ := (∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
      * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ Dsum with hCdef
  have hq : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ h)
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ lt_trans zero_lt_one (hQ h)
  have hPb1 : ∀ v, (1 : ℝ) ≤ Pb v := fun v ↦ one_le_prod_max_one v β
  have hC1 : (1 : ℝ) ≤ C := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · refine one_le_pow₀ (Finset.one_le_prod fun p _ ↦ ?_)
      have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · refine one_le_pow₀ ?_
      have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
      nlinarith
  have hzmem : ∀ (h : κ) (l : ρ) (v : AbsoluteValue K ℝ), v ((z h l : K)) ≤ Pb v := by
    intro h l v
    have hmem : z h l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      rw [Finset.mem_Icc]
      have := hz h l
      omega
    exact apply_le_prod_max_one v β (Sum.inr ⟨z h l, hmem⟩)
  have hWmem : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (v : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, v ((formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2)) ⊔ 1 ≤ Pb v := by
    intro a v
    exact iSup_sup_one_le_prod_max_one v β (fun p : ι × ι ↦ Sum.inl (a, p.1, p.2))
      (fun p ↦ (formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2) fun p ↦ rfl
  have hiSup : ∀ v : AbsoluteValue K ℝ, (⨆ bx, v (xc bx)) = ⨆ ν, v (P.coeff ν) :=
    fun v ↦ iSup_coeff_boxMonomial v hdeg
  have hxc0 : xc ≠ 0 := by
    obtain ⟨ν, hν⟩ := support_nonempty.mpr hP0
    obtain ⟨bx, hbx⟩ := mem_range_boxMonomial_of_mem_support hdeg hν
    refine Function.ne_iff.mpr ⟨bx, ?_⟩
    change P.coeff (boxMonomial dd bx) ≠ (0 : K)
    rw [hbx]
    exact mem_support_iff.mp hν
  have hJc : ∀ (a : InfinitePlace K ⊕ ↥Sfin),
      ∀ J ∈ (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).support,
        ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ :=
    fun a J hJ ↦ hpat a J (mem_support_iff.mp hJ)
  set t : FinitePlace K → ℝ := fun v ↦ if v ∈ Sfin then gain v.1 else 1 with htdef
  have hprodpow : ∀ v : AbsoluteValue K ℝ,
      (∏ θ, max (v (β θ)) 1 ^ (2 * Dsum)) = Pb v ^ (2 * Dsum) := fun v ↦ by
    rw [hPbdef, ← Finset.prod_pow]
  have hinf : ∀ w : InfinitePlace K,
      w (eval X (hasseDeriv I P))
        ≤ C * (⨆ bx, w.1 (xc bx)) * (∏ θ, max (w.1 (β θ)) 1 ^ (2 * Dsum)) * gain w.1 := by
    intro w
    have hMA : ((formMatrix L w.1)⁻¹) * formMatrix L w.1 = 1 := inv_mul_formMatrix (hLinf w)
    have hXb : ∀ (h : κ) (j : ι), w.1 (∑ i, formMatrix L w.1 j i * X (h, i))
        ≤ (Fintype.card ρ : ℝ) * Pb w.1 * Real.exp (cf w.1 j * q h) :=
      fun h j ↦ apply_form_point_le L w.1 (hQ0 h) (hPb1 w.1) (fun l ↦ hzmem h l w.1)
        (fun l j' ↦ (hy h l).1 w j') j
    have hbound := apply_eval_hasseDeriv_le_place (ρ := ρ) w.1 hMA hd hP I (hPb1 w.1)
      (hWmem (Sum.inl w) w.1) hq hD hdq hdq' hXb (hJc (Sum.inl w))
    rw [hprodpow, hiSup w.1, mul_assoc]
    exact hbound
  have hfin : ∀ v : FinitePlace K,
      v (eval X (hasseDeriv I P))
        ≤ (⨆ bx, v.1 (xc bx)) * (∏ θ, max (v.1 (β θ)) 1 ^ (2 * Dsum)) * t v := by
    intro v
    have hna : IsNonarchimedean (v.1 : K → ℝ) := fun a b ↦ v.add_le a b
    by_cases hv : v ∈ Sfin
    · have hMA : ((formMatrix L v.1)⁻¹) * formMatrix L v.1 = 1 :=
        inv_mul_formMatrix (hLfin v hv)
      have hXb : ∀ (h : κ) (j : ι), v.1 (∑ i, formMatrix L v.1 j i * X (h, i))
          ≤ Pb v.1 * Real.exp (cf v.1 j * q h) :=
        fun h j ↦ apply_form_point_le_of_isNonarchimedean L hna (hQ0 h) (hPb1 v.1)
          (fun l ↦ hzmem h l v.1) (fun l j' ↦ (hy h l).2.1 v hv j') j
      have hbound := apply_eval_hasseDeriv_le_place_of_isNonarchimedean hna hMA hd hP I
        (hPb1 v.1) (hWmem (Sum.inr ⟨v, hv⟩) v.1) hq hD hdq hdq' hXb (hJc (Sum.inr ⟨v, hv⟩))
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [hprodpow, hiSup v.1, htv, mul_assoc]
      exact hbound
    · have hXle : ∀ p : κ × ι, v.1 (X p) ≤ Pb v.1 := fun p ↦
        apply_point_le_of_isNonarchimedean hna (hPb1 v.1) (fun l ↦ hzmem p.1 l v.1)
          (fun l i ↦ (hy p.1 l).2.2 v hv i) p.2
      have hbound := apply_eval_hasseDeriv_le_of_isNonarchimedean hna hP I
        (hPb1 v.1) hXle
      have htv : t v = 1 := by rw [htdef]; simp only [hv, ite_false]
      rw [hprodpow, hiSup v.1, htv, mul_one]
      exact hbound
  have hmain := one_le_of_forall_apply_le (Sinf := (Finset.univ : Finset (InfinitePlace K)))
    (Sfin := Sfin) hne hxc0 β (fun _ ↦ 2 * Dsum) hC1 (s := fun w : InfinitePlace K ↦ gain w.1)
    (t := t) (fun w ↦ Real.exp_nonneg _) (fun w hw ↦ absurd (Finset.mem_univ w) hw)
    (fun v hv ↦ by rw [htdef]; simp only [hv, ite_false]) hinf hfin
  have hgpos : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) < gain v := fun v ↦ by
    rw [hgaindef]; exact Real.exp_pos _
  have htpos : ∀ v ∈ Sfin, (0 : ℝ) < t v := fun v hv ↦ by
    rw [htdef]; simp only [hv, ite_true]; exact hgpos v.1
  have hpos1 : (0 : ℝ) < C ^ Height.totalWeight K := by positivity
  have hpos2 : (0 : ℝ) < Height.mulHeight xc :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight xc)
  have hpos3 : (0 : ℝ) < ∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum) :=
    Finset.prod_pos fun θ _ ↦
      pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _
  have hpos4 : (0 : ℝ) < (∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v :=
    mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _)
      (Finset.prod_pos fun v hv ↦ htpos v hv)
  have hlog := Real.log_nonneg hmain
  rw [Real.log_mul (by positivity) hpos4.ne', Real.log_mul (by positivity) hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne'] at hlog
  have hL1 : Real.log (C ^ Height.totalWeight K) = (Height.totalWeight K : ℝ) * Real.log C :=
    Real.log_pow _ _
  have hL2 : Real.log (Height.mulHeight xc) = P.logHeight := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_mulHeight_coeff_box P
      hdeg]
  have hL3 : Real.log (∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum))
      = 2 * (Dsum : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (β θ)) := by
    rw [Real.log_prod fun θ _ ↦
      (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _).ne']
    have hterm : ∀ θ, Real.log (Height.mulHeight₁ (β θ) ^ (2 * Dsum))
        = 2 * (Dsum : ℝ) * Real.log (Height.mulHeight₁ (β θ)) := by
      intro θ
      rw [Real.log_pow]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun θ _ ↦ hterm θ, ← Finset.mul_sum]
  have e1 : ∀ v : AbsoluteValue K ℝ, Real.log (gain v)
      = D * mean * (∑ j, cf v j) + (D * Δ + ∑ h, q h) * ∑ j, |cf v j| := by
    intro v
    simp only [hgaindef, Real.log_exp]
    ring
  have hL4 : Real.log ((∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v)
      = D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
        + (∑ h, q h) * approxAbsWeight Sfin cf := by
    rw [Real.log_mul (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _).ne'
        (Finset.prod_pos fun v hv ↦ htpos v hv).ne',
      Real.log_prod fun w _ ↦ (pow_pos (hgpos w.1) _).ne',
      Real.log_prod fun v hv ↦ (htpos v hv).ne']
    have e2 : ∑ w : InfinitePlace K, Real.log (gain w.1 ^ w.mult)
        = D * mean * (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, cf w.1 j)
          + (D * Δ + ∑ h, q h) * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, |cf w.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.log_pow, e1]
      ring
    have e3 : ∑ v ∈ Sfin, Real.log (t v)
        = D * mean * (∑ v ∈ Sfin, ∑ j, cf v.1 j)
          + (D * Δ + ∑ h, q h) * ∑ v ∈ Sfin, ∑ j, |cf v.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [htv, e1]
    rw [e2, e3, approxWeight, approxAbsWeight]
    ring
  rw [hL1, hL2, hL3, hL4] at hlog
  linarith
end KeyInequality
end NumberField
end
end

-- DiophantineApproximation.PenultimateMinimum
section
open Finset Module
noncomputable section
namespace NumberField.PenultimateMinimum
theorem le_mul_of_le_mul_div_add_one {ε Scard Qlow D q dh Mh K₁ C₅ C₅' L : ℝ}
    (hε : 0 < ε) (hS : 0 < Scard) (hQlow : 0 < Qlow) (hD : 0 < D) (hq : 0 < q)
    (hQq : Qlow ≤ q) (hMh : 0 ≤ Mh) (hC₅ : C₅ ≤ C₅') (hC₅0 : 0 ≤ C₅')
    (hQbig : 8 * Scard * (K₁ + C₅') / ε ≤ Qlow) (hDbig : 8 * Scard * K₁ / ε ≤ D)
    (hlow : ε * q / (4 * Scard) - C₅ ≤ Mh) (hdh : D / q ≤ dh)
    (hL : L ≤ K₁ * (D / Qlow + 1)) :
    L ≤ dh * Mh := by
  have hεne : ε ≠ 0 := hε.ne'
  have hSne : Scard ≠ 0 := hS.ne'
  have hQne : Qlow ≠ 0 := hQlow.ne'
  have hqne : q ≠ 0 := hq.ne'
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD hQlow).le
  have hDq0 : (0 : ℝ) ≤ D / q := (div_pos hD hq).le
  have h8S : (0 : ℝ) < 8 * Scard := by linarith
  set G : ℝ := ε / (8 * Scard) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8S
  have hKQ : K₁ + C₅' ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQbig hG0.le
    have he : G * (8 * Scard * (K₁ + C₅') / ε) = K₁ + C₅' := by rw [hGdef]; field_simp
    rwa [he] at h
  have hKD : K₁ ≤ G * D := by
    have h := mul_le_mul_of_nonneg_left hDbig hG0.le
    have he : G * (8 * Scard * K₁ / ε) = K₁ := by rw [hGdef]; field_simp
    rwa [he] at h
  have hprod : (K₁ + C₅') * (D / Qlow) ≤ G * D := by
    have h1 : (K₁ + C₅') * (D / Qlow) ≤ G * Qlow * (D / Qlow) :=
      mul_le_mul_of_nonneg_right hKQ hr0
    have h2 : G * Qlow * (D / Qlow) = G * D := by field_simp
    rwa [h2] at h1
  have heq : D / q * (ε * q / (4 * Scard) - C₅) = 2 * (G * D) - D / q * C₅ := by
    rw [hGdef]; field_simp; ring
  have hCb : D / q * C₅ ≤ C₅' * (D / Qlow) := by
    have h1 : D / q * C₅ ≤ D / q * C₅' := mul_le_mul_of_nonneg_left hC₅ hDq0
    have h2 : D / q ≤ D / Qlow := div_le_div_of_nonneg_left hD.le hQlow hQq
    have h3 : D / q * C₅' ≤ D / Qlow * C₅' := mul_le_mul_of_nonneg_right h2 hC₅0
    calc D / q * C₅ ≤ D / q * C₅' := h1
      _ ≤ D / Qlow * C₅' := h3
      _ = C₅' * (D / Qlow) := by ring
  have hstep2 : D / q * (ε * q / (4 * Scard) - C₅) ≤ D / q * Mh :=
    mul_le_mul_of_nonneg_left hlow hDq0
  have hstep1 : D / q * Mh ≤ dh * Mh := mul_le_mul_of_nonneg_right hdh hMh
  linarith only [hL, hprod, hKD, heq, hCb, hstep2, hstep1]
theorem not_of_key_inequality {tw n₁ m₁ Ca Cb C₂ Hb bl Ls Dsum D Qlow rr lg ε Qsum AW mixed
    Ph : ℝ}
    (htw0 : 0 ≤ tw) (hn₁ : 0 < n₁) (hm₁ : 0 < m₁) (hCb0 : 0 ≤ Cb)
    (hDsum0 : 0 ≤ Dsum) (hD0 : 0 < D) (hε : 0 < ε) (hrr0 : 0 ≤ rr) (hrr : rr * Qlow = D)
    (hCa : Ca = 2 * tw * n₁) (hCble : tw * bl + C₂ + 2 * Hb ≤ Cb)
    (hLsle : Ls ≤ m₁ * lg) (hDsumle : Dsum ≤ m₁ * (rr + 1)) (hPh : Ph ≤ C₂ * Dsum)
    (hQlowCb : 8 * n₁ * Cb / ε ≤ Qlow) (hmix : mixed ≤ -(m₁ * ε / (4 * n₁)))
    (hkey : 0 ≤ 2 * tw * n₁ * Ls + tw * Dsum * bl + Ph + 2 * Dsum * Hb + D * mixed + Qsum * AW)
    (hDlog : Ca * lg + (Cb + Qsum * AW / m₁) < ε / (8 * n₁) * D) :
    False := by
  subst hCa
  have hεne : ε ≠ 0 := hε.ne'
  have hn₁ne : n₁ ≠ 0 := hn₁.ne'
  have hm₁ne : m₁ ≠ 0 := hm₁.ne'
  have h8n : (0 : ℝ) < 8 * n₁ := by linarith
  set G : ℝ := ε / (8 * n₁) with hGdef
  have hG0 : 0 < G := by rw [hGdef]; exact div_pos hε h8n
  have h1 : 2 * tw * n₁ * Ls ≤ 2 * tw * n₁ * (m₁ * lg) :=
    mul_le_mul_of_nonneg_left hLsle (by positivity)
  have h2 : tw * Dsum * bl + Ph + 2 * Dsum * Hb ≤ Dsum * Cb := by
    have hA : Dsum * (tw * bl + C₂ + 2 * Hb) ≤ Dsum * Cb :=
      mul_le_mul_of_nonneg_left hCble hDsum0
    linarith only [hA, hPh]
  have h3 : Dsum * Cb ≤ m₁ * (rr + 1) * Cb := mul_le_mul_of_nonneg_right hDsumle hCb0
  have h4 : D * mixed ≤ D * -(m₁ * ε / (4 * n₁)) := mul_le_mul_of_nonneg_left hmix hD0.le
  have hCbG : Cb ≤ G * Qlow := by
    have h := mul_le_mul_of_nonneg_left hQlowCb hG0.le
    have he : G * (8 * n₁ * Cb / ε) = Cb := by rw [hGdef]; field_simp
    rwa [he] at h
  have h5 : Cb * rr ≤ G * D := by
    have h := mul_le_mul_of_nonneg_right hCbG hrr0
    rwa [show G * Qlow * rr = G * D by rw [← hrr]; ring] at h
  have h6 : m₁ * (Cb * rr) ≤ m₁ * (G * D) := mul_le_mul_of_nonneg_left h5 hm₁.le
  have h7 := mul_lt_mul_of_pos_left hDlog hm₁
  have he7 : m₁ * (2 * tw * n₁ * lg + (Cb + Qsum * AW / m₁))
      = 2 * tw * n₁ * (m₁ * lg) + m₁ * Cb + Qsum * AW := by field_simp; ring
  rw [he7] at h7
  have he8 : m₁ * (G * D) = m₁ * (ε / (8 * n₁) * D) := by rw [hGdef]
  have hmixeq : D * -(m₁ * ε / (4 * n₁)) = -(2 * (m₁ * (G * D))) := by
    rw [hGdef]; field_simp; ring
  rw [hmixeq] at h4
  rw [← he8] at h7
  linarith only [hkey, h1, h2, h3, h4, h6, h7]
theorem two_mul_mul_le_div {ε AW η n : ℝ} (hε : 0 < ε) (hAW : 0 ≤ AW) (hn : 0 ≤ n)
    (hη0 : 0 < η) (hle : η ≤ ε / (8 * (n + 1) ^ 2 * (AW + 1))) :
    2 * n * η * AW ≤ ε / (4 * (n + 1)) := by
  have hn1 : (0 : ℝ) < n + 1 := by linarith
  have hA1 : (0 : ℝ) < AW + 1 := by linarith
  have hn1ne : n + 1 ≠ 0 := hn1.ne'
  have hA1ne : AW + 1 ≠ 0 := hA1.ne'
  have hηAW : (0 : ℝ) ≤ η * AW := mul_nonneg hη0.le hAW
  have hs1 : 2 * n * η * AW ≤ 2 * (n + 1) * (η * AW) := by
    have h := mul_le_mul_of_nonneg_right (show (2 : ℝ) * n ≤ 2 * (n + 1) by linarith) hηAW
    linarith only [h]
  have hs2 : 2 * (n + 1) * (η * AW)
      ≤ 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hAW) (by linarith)
  have heq : 2 * (n + 1) * (ε / (8 * (n + 1) ^ 2 * (AW + 1)) * AW)
      = ε / (4 * (n + 1)) * (AW / (AW + 1)) := by field_simp; ring
  have h3 : AW / (AW + 1) ≤ 1 := by rw [div_le_one hA1]; linarith
  have h4 : (0 : ℝ) ≤ ε / (4 * (n + 1)) := by positivity
  have h5 : ε / (4 * (n + 1)) * (AW / (AW + 1)) ≤ ε / (4 * (n + 1)) * 1 :=
    mul_le_mul_of_nonneg_left h3 h4
  linarith only [hs1, hs2, heq, h5]
theorem ceil_div_le_mul_ceil_div {σ D a b : ℝ} (hσ0 : 0 < σ) (hD : 0 < D)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * σ⁻¹ * a ≤ b) (hDa : 2 * a ≤ σ * D) :
    ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := by
  have hσne : σ ≠ 0 := hσ0.ne'
  have hane : a ≠ 0 := ha.ne'
  have hqsσ : 2 * a ≤ σ * b := by
    have h0 := mul_le_mul_of_nonneg_left hab hσ0.le
    rwa [show σ * (2 * σ⁻¹ * a) = 2 * a by field_simp] at h0
  have hqc2 : (0 : ℝ) < 2 * a := by linarith
  have hdiv : D / b ≤ σ * D / (2 * a) := by
    rw [div_le_div_iff₀ hb hqc2]
    have h := mul_le_mul_of_nonneg_left hqsσ hD.le
    linarith only [h]
  have h1 : ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := (Nat.ceil_lt_add_one (div_pos hD hb).le).le
  have h2 : D / a ≤ ((⌈D / a⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h3 : (1 : ℝ) ≤ σ * D / (2 * a) := by rw [le_div_iff₀ hqc2]; linarith
  calc ((⌈D / b⌉₊ : ℕ) : ℝ) ≤ D / b + 1 := h1
    _ ≤ σ * D / (2 * a) + σ * D / (2 * a) := by linarith
    _ = σ * (D / a) := by field_simp; ring
    _ ≤ σ * ((⌈D / a⌉₊ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hσ0.le
theorem log_box_eq {ι ρ : Type} [Fintype ι] [Fintype ρ] {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (hcardρ : Fintype.card ρ = n) {m : ℕ} (d : Fin (m + 1) → ℕ) :
    Real.log ((∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ^ 2
        * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      = 2 * (((n : ℝ) + 1) * ∑ h, Real.log ((d h : ℝ) + 1))
        + (∑ h, (d h : ℝ)) * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) := by
  have hne : ∀ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1) ≠ 0 := fun p ↦ by positivity
  have hprodne : (∏ p : Fin (m + 1) × ι, ((d p.1 : ℝ) + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ ↦ hne p
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hbaseeq : (2 * (Fintype.card ι : ℝ) * (Fintype.card ρ : ℝ))
      = 2 * ((n : ℝ) + 1) * (n : ℝ) := by
    rw [hcard, hcardρ]; push_cast; ring
  have hbasepos : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (n : ℝ) :=
    mul_pos (by linarith) (by linarith)
  rw [hbaseeq, Real.log_mul (pow_ne_zero 2 hprodne) (pow_ne_zero _ hbasepos.ne'), Real.log_pow,
    Real.log_pow, Real.log_prod (fun p _ ↦ hne p), Fintype.sum_prod_type]
  have hinner : ∀ h : Fin (m + 1), ∑ _i : ι, Real.log ((d h : ℝ) + 1)
      = ((n : ℝ) + 1) * Real.log ((d h : ℝ) + 1) := by
    intro h
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun h _ ↦ hinner h, ← Finset.mul_sum]
  push_cast
  ring
end NumberField.PenultimateMinimum
namespace Submodule
variable {K : Type} [Field K] {ι : Type}
theorem exists_basis_subset [Finite ι] {V : Submodule K (ι → K)} {s : Set (ι → K)}
    (hs : Submodule.span K s = V) {n : ℕ} (hn : Module.finrank K V = n) :
    ∃ y : Fin n → ι → K, LinearIndependent K y ∧
      Submodule.span K (Set.range y) = V ∧ ∀ l, y l ∈ s := by
  classical
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent K s
  have hfin : t.Finite := hli.finite
  have : Fintype t := hfin.fintype
  have hspanV : Submodule.span K t = V := by rw [hspan, hs]
  have hcard : Fintype.card t = n := by
    rw [← hn, ← hspanV, finrank_span_set_eq_card hli]
    exact (Set.toFinset_card t).symm
  obtain ⟨e⟩ : Nonempty (t ≃ Fin n) := ⟨Fintype.equivFinOfCardEq hcard⟩
  refine ⟨fun l ↦ (e.symm l : ι → K), hli.comp e.symm e.symm.injective, ?_, ?_⟩
  · rw [← hspanV]
    congr 1
    ext x
    constructor
    · rintro ⟨l, rfl⟩
      exact (e.symm l).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  · intro l
    exact hts (e.symm l).2
variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Height.AdmissibleAbsValues K]
omit [DecidableEq ι] in
theorem logHeight_eq_logHeight_of_forall_dotProduct {V : Submodule K (ι → K)} {ζ : ι → K}
    (hζ : ζ ≠ 0) (hV : ∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) :
    V.logHeight = Height.logHeight ζ := by
  classical
  set A : Matrix Unit ι K := fun _ ↦ ζ with hA
  have hker : LinearMap.ker A.mulVecLin = V := by
    ext x
    rw [LinearMap.mem_ker, hV x]
    constructor
    · intro h
      exact congrFun h ()
    · intro h
      funext u
      exact h
  have hrow : Submodule.span K (Set.range A.row) = Submodule.span K {ζ} := by
    congr 1
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact rfl
    · intro hx
      exact ⟨(), hx.symm ▸ rfl⟩
  have := Matrix.logHeight_ker_mulVecLin (K := K) A
  rw [hker, hrow, Submodule.logHeight_span_singleton hζ] at this
  exact this
end Submodule
namespace NumberField
open MvPolynomial Height exteriorPower PenultimateMinimum
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] [Nonempty ι]
omit [DecidableEq ι] in
theorem logHeight_approxSpan_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)} {cf : AbsoluteValue K ℝ → ι → ℝ} {n : ℕ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1)) :
    ∃ C₆ : ℝ, ∀ Q : ℝ, 1 ≤ Q → Module.finrank K (approxSpan Sfin L cf Q) = n →
      (approxSpan Sfin L cf Q).logHeight
        ≤ (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
            + ∑ w ∈ Sfin, cMax cf w.1) * Real.log Q + C₆ := by
  obtain ⟨C, hC1, hC⟩ := exists_one_le_forall_mulHeight_plucker_le (c := cf) (n := n) hLinf hLfin
  refine ⟨Real.log C, fun Q hQ hrank ↦ ?_⟩
  have hQ0 : (0 : ℝ) < Q := by linarith
  obtain ⟨y, hymem, hyli, hyspan⟩ :=
    Submodule.exists_linearIndependent_fin (s := approxDomain Sfin L cf Q) (n := n) hrank
  have hVeq : Submodule.span K (Set.range y) = approxSpan Sfin L cf Q := hyspan
  have hHeq : (approxSpan Sfin L cf Q).logHeight
      = Real.log (Height.mulHeight (plucker n y)) := by
    rw [← hVeq, Submodule.logHeight_eq_log_mulHeight, Submodule.mulHeight_span_range hyli]
  have hH1 : 1 ≤ Height.mulHeight (plucker n y) := Height.one_le_mulHeight _
  rw [hHeq]
  refine le_trans (Real.log_le_log (by linarith) (hC Q hQ y hyli hymem)) (le_of_eq ?_)
  rw [Real.log_mul (by linarith : C ≠ 0) (Real.rpow_pos_of_pos hQ0 _).ne', Real.log_rpow hQ0]
  ring
variable [hbv : Fact OMA.R_mo_11212_R2_H1_R1.H1] [hrth : Fact OMA.R_mo_11212_R2_H1_R1.H2]
include hbv hrth
omit [DecidableEq ι] in
theorem exists_forall_not_chain {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) (C₅ : ℝ) :
    ∃ (m : ℕ) (σ Qlow : ℝ), 0 < σ ∧
      ∀ Q : Fin (m + 1) → ℝ, (∀ h, 1 < Q h) → (∀ h, Qlow ≤ Real.log (Q h)) →
        (∀ h : Fin m, 2 * σ⁻¹ * Real.log (Q h.castSucc) ≤ Real.log (Q h.succ)) →
        (∀ h, Module.finrank K (approxSpan Sfin L cf (Q h)) = n) →
        (∀ h, ε * Real.log (Q h)
              / (4 * ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ)) - C₅
            ≤ (approxSpan Sfin L cf (Q h)).logHeight) → False := by
  classical
  set AW : ℝ := approxAbsWeight Sfin cf with hAWdef
  have hAW0 : 0 ≤ AW := approxAbsWeight_nonneg Sfin cf
  set A : (InfinitePlace K ⊕ ↥Sfin) → Matrix ι ι K :=
    fun a ↦ formMatrix L (sPlace Sfin a) with hAdef
  have hA : ∀ a, IsUnit (A a).det := by
    rintro (w | w)
    · exact isUnit_det_formMatrix (hLinf w)
    · exact isUnit_det_formMatrix (hLfin w w.2)
  set η : ℝ := min 1 (ε / (8 * ((n : ℝ) + 1) ^ 2 * (AW + 1))) with hηdef
  have hη0 : 0 < η := by
    refine lt_min zero_lt_one (div_pos hε ?_)
    positivity
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηW : 2 * (n : ℝ) * η * AW ≤ ε / (4 * ((n : ℝ) + 1)) :=
    two_mul_mul_le_div hε hAW0 (Nat.cast_nonneg n) hη0 (min_le_right _ _)
  set Scard : ℝ := ((Fintype.card (InfinitePlace K) + Sfin.card : ℕ) : ℝ) with hScard
  set cardS : ℝ := ((Fintype.card (InfinitePlace K ⊕ ↥Sfin) : ℕ) : ℝ) with hcardS
  have hpos : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, 4 * Real.log (2 * ((n : ℝ) + 1) * cardS)
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * ((m : ℝ) + 1) := by
    obtain ⟨m, hmm⟩ := exists_nat_gt
      ((4 * Real.log (2 * ((n : ℝ) + 1) * cardS)) / (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hpos] at hmm
    linarith only [hmm, hpos]
  set σ : ℝ := (η / 4) ^ (2 ^ m) with hσdef
  have hη40 : (0 : ℝ) < η / 4 := by linarith
  have hσ0 : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 / 2 := by
    have h1 : σ ≤ (η / 4) ^ 1 :=
      pow_le_pow_of_le_one hη40.le (by linarith) Nat.one_le_two_pow
    rw [pow_one] at h1
    linarith
  have hσrpow : σ ^ ((1 / 2 : ℝ) ^ m) = η / 4 := by
    rw [hσdef, ← Real.rpow_natCast (η / 4) (2 ^ m), ← Real.rpow_mul hη40.le]
    have hmul : ((2 ^ m : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [hmul, Real.rpow_one]
  have hmκ : 4 * Real.log (2 * ((n : ℝ) + 1) * (Fintype.card (InfinitePlace K ⊕ ↥Sfin) : ℕ))
      < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * (Fintype.card (Fin (m + 1)) : ℕ) := by
    rw [Fintype.card_fin]
    push_cast
    exact hm
  obtain ⟨C₂, C₃, D₀, haux⟩ :=
    MvPolynomial.exists_ne_zero_isMultiHomogeneous_forall_coeff_blockSubst_hasseDeriv_eq_zero
      (κ := Fin (m + 1)) hn hcard A hA hη0 hmκ
  set tw : ℝ := (Height.totalWeight K : ℝ) with htwdef
  set B : ℕ := ⌈2 * (n : ℝ) / η + 1⌉₊ with hBdef
  set Hβ : ℝ := ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ)) with hHβdef
  set Ca : ℝ := 2 * tw * ((n : ℝ) + 1) with hCadef
  set Cb : ℝ :=
    max (tw * Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)) + max C₂ 0 + 2 * Hβ) 0 with hCbdef
  set K₁ : ℝ := (n : ℝ) * σ⁻¹ * ((m : ℝ) + 1) * (max C₂ 0 + 4 * tw) with hK1def
  set Qlow : ℝ :=
    max 1 (max (8 * ((n : ℝ) + 1) * Cb / ε) (8 * Scard * (K₁ + max C₅ 0) / ε)) with hQlowdef
  refine ⟨m, σ, Qlow, hσ0, ?_⟩
  intro Q hQ1 hQlowh hgrow hrank hhgt
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  set q : Fin (m + 1) → ℝ := fun h ↦ Real.log (Q h) with hqdef
  have hq0 : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ1 h)
  have hQlow1 : (1 : ℝ) ≤ Qlow := le_max_left _ _
  set Qsum : ℝ := ∑ h, q h with hQsumdef
  have hqQsum : ∀ h, q h ≤ Qsum :=
    fun h ↦ Finset.single_le_sum (fun h' _ ↦ (hq0 h').le) (Finset.mem_univ h)
  have hbasis : ∀ h, ∃ yb : Fin n → ι → K, LinearIndependent K yb ∧
      Submodule.span K (Set.range yb) = approxSpan Sfin L cf (Q h) ∧
      ∀ l, yb l ∈ approxDomain Sfin L cf (Q h) :=
    fun h ↦ Submodule.exists_basis_subset rfl (hrank h)
  choose yb hyb_li hyb_span hyb_mem using hbasis
  have hnormal : ∀ h, ∃ ζ : ι → K, ζ ≠ 0 ∧
      ∀ x, x ∈ approxSpan Sfin L cf (Q h) ↔ ζ ⬝ᵥ x = 0 := by
    intro h
    obtain ⟨ζ, hζ0, hζV, -⟩ := Submodule.exists_normal (hyb_li h) (hyb_span h) hlk
    exact ⟨ζ, hζ0, hζV⟩
  choose M hM0 hMV using hnormal
  have hMh : ∀ h, Height.logHeight (M h) = (approxSpan Sfin L cf (Q h)).logHeight :=
    fun h ↦ (Submodule.logHeight_eq_logHeight_of_forall_dotProduct (hM0 h) (hMV h)).symm
  set D₁ : ℝ := max (max ((D₀ : ℝ) * Qsum) (2 * Qsum / σ)) (8 * Scard * K₁ / ε) with hD1def
  have htw0 : (0 : ℝ) ≤ tw := Nat.cast_nonneg _
  have hCa0 : (0 : ℝ) ≤ Ca := by positivity
  have hεc : (0 : ℝ) < ε / (8 * ((n : ℝ) + 1)) := by positivity
  obtain ⟨D, hDD₁, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := Ca) (E := Cb + Qsum * AW / ((m : ℝ) + 1)) (D₁ := D₁) hCa0 hεc
  set d : Fin (m + 1) → ℕ := fun h ↦ ⌈D / q h⌉₊ with hddef
  have hdq : ∀ h, D ≤ (d h : ℝ) * q h := by
    intro h
    have h1 : D / q h ≤ (d h : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ (hq0 h)] at h1
  have hdq' : ∀ h, (d h : ℝ) * q h ≤ D + q h := by
    intro h
    have hqne : q h ≠ 0 := (hq0 h).ne'
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : ((d h : ℝ)) * q h ≤ (D / q h + 1) * q h :=
      mul_le_mul_of_nonneg_right h1.le (hq0 h).le
    have h3 : (D / q h + 1) * q h = D + q h := by field_simp
    linarith
  have hdpos : ∀ h, 0 < d h := fun h ↦ Nat.ceil_pos.mpr (div_pos hD0 (hq0 h))
  have hd1 : ∀ h, 1 ≤ d h := hdpos
  have hdD₀ : ∀ h, D₀ ≤ d h := by
    intro h
    have hbig : (D₀ : ℝ) * Qsum ≤ D :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hDD₁
    have h1 : (D₀ : ℝ) ≤ D / q h := by
      rw [le_div_iff₀ (hq0 h)]
      have : (D₀ : ℝ) * q h ≤ (D₀ : ℝ) * Qsum :=
        mul_le_mul_of_nonneg_left (hqQsum h) (Nat.cast_nonneg _)
      linarith
    exact_mod_cast le_trans h1 (Nat.le_ceil _)
  have hratio : ∀ h : Fin m, (d h.succ : ℝ) ≤ σ * d h.castSucc := by
    intro h
    have hDσ : 2 * Qsum / σ ≤ D :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hDD₁
    have hA2 : 2 * Qsum ≤ σ * D := by
      rw [div_le_iff₀ hσ0, mul_comm] at hDσ
      linarith
    have h2qc : 2 * q h.castSucc ≤ σ * D := by linarith [hqQsum h.castSucc]
    exact ceil_div_le_mul_ceil_div hσ0 hD0 (hq0 h.castSucc) (hq0 h.succ) (hgrow h) h2qc
  obtain ⟨P, hP0, hPhom, hPh, -, hPvan⟩ := haux d hdD₀
  set Dsum : ℝ := ∑ h, (d h : ℝ) with hDsumdef
  have hQlowpos : (0 : ℝ) < Qlow := lt_of_lt_of_le zero_lt_one hQlow1
  have hdle : ∀ h, (d h : ℝ) ≤ D / Qlow + 1 := by
    intro h
    have h1 : (d h : ℝ) < D / q h + 1 := Nat.ceil_lt_add_one (div_pos hD0 (hq0 h)).le
    have h2 : D / q h ≤ D / Qlow := div_le_div_of_nonneg_left hD0.le hQlowpos (hQlowh h)
    linarith
  have hDsum0 : 0 ≤ Dsum := Finset.sum_nonneg fun h _ ↦ Nat.cast_nonneg _
  have hDsumle : Dsum ≤ ((m : ℝ) + 1) * (D / Qlow + 1) := by
    calc Dsum ≤ ∑ _h : Fin (m + 1), (D / Qlow + 1) := Finset.sum_le_sum fun h _ ↦ hdle h
      _ = ((m : ℝ) + 1) * (D / Qlow + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hK10 : 0 ≤ K₁ := by
    rw [hK1def]
    have : (0 : ℝ) ≤ max C₂ 0 + 4 * tw := by positivity
    positivity
  have hScard0 : (0 : ℝ) < Scard := by
    rw [hScard]
    have : 0 < Fintype.card (InfinitePlace K) := Fintype.card_pos
    have hc : 0 < Fintype.card (InfinitePlace K) + Sfin.card := by omega
    exact_mod_cast hc
  have hr0 : (0 : ℝ) ≤ D / Qlow := (div_pos hD0 hQlowpos).le
  have hQne : Qlow ≠ 0 := hQlowpos.ne'
  have hrrQ : D / Qlow * Qlow = D := by field_simp
  have hPle : P.logHeight ≤ max C₂ 0 * Dsum :=
    le_trans hPh (mul_le_mul_of_nonneg_right (le_max_left _ _) hDsum0)
  have hQbig : 8 * Scard * (K₁ + max C₅ 0) / ε ≤ Qlow :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hDbig : 8 * Scard * K₁ / ε ≤ D := le_trans (le_max_right _ _) hDD₁
  have hheight53 : ∀ h, (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
      ≤ (d h : ℝ) * Height.logHeight (M h) := by
    intro h
    have hlow : ε * q h / (4 * Scard) - C₅ ≤ Height.logHeight (M h) := by
      rw [hMh h]; exact hhgt h
    have hlhs : (n : ℝ) * σ⁻¹ * (P.logHeight + 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw)
        ≤ K₁ * (D / Qlow + 1) := by
      have hPle2 : P.logHeight ≤ max C₂ 0 * (((m : ℝ) + 1) * (D / Qlow + 1)) :=
        le_trans hPle (mul_le_mul_of_nonneg_left hDsumle (le_max_right _ _))
      have hd0 : 4 * ((m : ℝ) + 1) * (d 0 : ℝ) * tw
          ≤ 4 * ((m : ℝ) + 1) * (D / Qlow + 1) * tw :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hdle 0) (by positivity)) htw0
      have hmul := mul_le_mul_of_nonneg_left (add_le_add hPle2 hd0)
        (show (0 : ℝ) ≤ (n : ℝ) * σ⁻¹ by positivity)
      refine le_trans hmul (le_of_eq ?_)
      rw [hK1def]; ring
    exact le_mul_of_le_mul_div_add_one hε hScard0 hQlowpos hD0 (hq0 h) (hQlowh h)
      (Height.logHeight_nonneg _) (le_max_left C₅ 0) (le_max_right C₅ 0) hQbig hDbig hlow
      (Nat.le_ceil _) hlhs
  have hindex := MvPolynomial.formIndex_le_of_degree_ratio hn hcard hd1 hσ0 hσ1 hratio hP0 hPhom
    (fun h ↦ le_rfl) hM0 hheight53
  rw [hσrpow] at hindex
  have ht0 : (0 : ℝ) ≤ ((m : ℝ) + 1) * η / 2 := by positivity
  have hindex2 : MvPolynomial.formIndex (fun h ↦ (d h : ℝ)) M P
      ≤ ENNReal.ofReal (((m : ℝ) + 1) * η / 2) := by
    refine le_trans hindex (le_of_eq ?_)
    congr 1
    ring
  have hyspan : ∀ (h : Fin (m + 1)) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (yb h)) := by
    intro h x hx
    rw [hyb_span h, hMV h]
    exact hx
  obtain ⟨I, hIsum, hIne⟩ :=
    MvPolynomial.exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
      (fun h ↦ (Nat.cast_nonneg (d h) : (0 : ℝ) ≤ (d h : ℝ))) hM0 hyspan hP0 ht0 hindex2
  have hI2 : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ)
      ≤ (Fintype.card (Fin (m + 1)) : ℝ) * η / 2 := by
    rw [Fintype.card_fin]
    push_cast
    linarith only [hIsum]
  obtain ⟨z, hz, I', -, hI'sum, hne'⟩ :=
    MvPolynomial.exists_eval_hasseDeriv_ne_zero_of_sum_div_le hPhom yb hη0 I hI2 hIne
  have hzB : ∀ h l, (z h l).natAbs ≤ B := by
    intro h l
    have h1 : ((z h l).natAbs : ℝ) ≤ 2 * (Fintype.card (Fin n) : ℝ) / η + 1 := hz h l
    rw [Fintype.card_fin] at h1
    have h2 : 2 * (n : ℝ) / η + 1 ≤ (B : ℝ) := by rw [hBdef]; exact Nat.le_ceil _
    exact_mod_cast le_trans h1 h2
  have hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : Fin (m + 1) × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I' P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)|
        ≤ 2 * (n : ℝ) * ((m : ℝ) + 1) * η := by
    intro a J hJ j
    by_contra hc
    refine hJ (hPvan a I' J hI'sum ⟨j, ?_⟩)
    have hc' : 2 * (n : ℝ) * ((m : ℝ) + 1) * η
        < |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)| := not_le.mp hc
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hgap : 2 * ((m : ℝ) + 1) * η ≤ 2 * (n : ℝ) * ((m : ℝ) + 1) * η := by
      have h3 : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1) * η * ((n : ℝ) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      linarith only [h3]
    rw [Fintype.card_fin]
    push_cast
    rcases abs_cases ((∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - ((m : ℝ) + 1) / ((n : ℝ) + 1)) with
      ⟨he, -⟩ | ⟨he, -⟩
    · rw [he] at hc'
      exact Or.inr (by linarith only [hc'])
    · rw [he] at hc'
      exact Or.inl (by linarith only [hc', hgap])
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hkey := subspace_key_inequality hLinf hLfin hQ1 hyb_mem hzB hdpos hD0.le hdq hdq'
    hP0 hPhom hne' hpat
  have hcastDsum : ((∑ h, d h : ℕ) : ℝ) = Dsum := by rw [hDsumdef]; push_cast; ring
  have hQsumeq : Qsum = ∑ h, Real.log (Q h) := rfl
  rw [hcastDsum, log_box_eq hn hcard (Fintype.card_fin n) d, ← hDsumdef, ← hAWdef, ← htwdef,
    ← hHβdef, ← hQsumeq] at hkey
  have hLsle : ∑ h, Real.log ((d h : ℝ) + 1) ≤ ((m : ℝ) + 1) * Real.log (D + 2) := by
    have hterm : ∀ h : Fin (m + 1), Real.log ((d h : ℝ) + 1) ≤ Real.log (D + 2) := by
      intro h
      refine Real.log_le_log (by positivity) ?_
      have h1 := hdle h
      have h2 : D / Qlow ≤ D := div_le_self hD0.le hQlow1
      linarith
    calc ∑ h, Real.log ((d h : ℝ) + 1) ≤ ∑ _h : Fin (m + 1), Real.log (D + 2) :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = ((m : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have hmix : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + 2 * (n : ℝ) * ((m : ℝ) + 1) * η * AW
      ≤ -(((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1))) := by
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hne1 : ((n : ℝ) + 1) ≠ 0 := hn1.ne'
    have h1 : ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
        ≤ ((m : ℝ) + 1) / ((n : ℝ) + 1) * (-ε / 2) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    have h2 : ((m : ℝ) + 1) * (2 * (n : ℝ) * η * AW)
        ≤ ((m : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hηW (by positivity)
    have h3 : ((m : ℝ) + 1) / ((n : ℝ) + 1) * (-ε / 2)
        = -(2 * (((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1)))) := by field_simp; ring
    have h4 : ((m : ℝ) + 1) * (ε / (4 * ((n : ℝ) + 1)))
        = ((m : ℝ) + 1) * ε / (4 * ((n : ℝ) + 1)) := by ring
    linarith only [h1, h2, h3, h4]
  exact not_of_key_inequality (tw := tw) (n₁ := (n : ℝ) + 1) (m₁ := (m : ℝ) + 1) (Ca := Ca)
    (Cb := Cb) (C₂ := max C₂ 0) (Hb := Hβ)
    (bl := Real.log (2 * ((n : ℝ) + 1) * (n : ℝ)))
    (Ls := ∑ h, Real.log ((d h : ℝ) + 1)) (Dsum := Dsum) (D := D) (Qlow := Qlow)
    (rr := D / Qlow) (lg := Real.log (D + 2)) (ε := ε) (Qsum := Qsum) (AW := AW)
    (mixed := ((m : ℝ) + 1) / ((n : ℝ) + 1) * approxWeight Sfin cf
      + 2 * (n : ℝ) * ((m : ℝ) + 1) * η * AW)
    (Ph := P.logHeight)
    htw0 (by positivity) (by positivity) (le_max_right _ _) hDsum0 hD0 hε hr0 hrrQ hCadef
    (le_max_left _ _) hLsle hDsumle hPle (le_trans (le_max_left _ _) (le_max_right _ _)) hmix
    (by linarith only [hkey]) hDlog
omit [DecidableEq ι] in
theorem exists_forall_approxSpan_mem {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    ∃ 𝒲 : Set (Submodule K (ι → K)), 𝒲.Finite ∧ ∃ Q₀ : ℝ, ∀ Q : ℝ, 1 < Q → Q₀ ≤ Real.log Q →
      Module.finrank K (approxSpan Sfin L cf Q) = n → approxSpan Sfin L cf Q ∈ 𝒲 := by
  classical
  have hlk : 1 + n = Fintype.card ι := by rw [hcard]; ring
  obtain ⟨𝒲, C₄, C₅, C₆, h𝒲fin, hdich⟩ :=
    exists_finite_forall_logHeight_approxSpan hlk hLinf hLfin hε hweight
  obtain ⟨m, σ, Qlow, hσ0, hchain⟩ := exists_forall_not_chain hn hcard hLinf hLfin hε hweight C₅
  refine ⟨𝒲, h𝒲fin, ?_⟩
  by_contra hcon
  push Not at hcon
  choose f hf1 hf2 hf3 hf4 using hcon
  set Qb : ℝ := max Qlow (C₄ / ε) with hQbdef
  obtain ⟨a, ha0, hasucc⟩ : ∃ a : ℕ → ℝ, a 0 = f Qb ∧
      ∀ k, a (k + 1) = f (max Qb (2 * σ⁻¹ * Real.log (a k))) :=
    ⟨fun k ↦ Nat.rec (f Qb) (fun _ prev ↦ f (max Qb (2 * σ⁻¹ * Real.log prev))) k, rfl,
      fun _ ↦ rfl⟩
  have haf : ∀ k, ∃ t : ℝ, a k = f t ∧ Qb ≤ t := by
    intro k
    cases k with
    | zero => exact ⟨Qb, ha0, le_rfl⟩
    | succ k => exact ⟨max Qb (2 * σ⁻¹ * Real.log (a k)), hasucc k, le_max_left _ _⟩
  have ha1 : ∀ k, 1 < a k := by
    intro k
    obtain ⟨t, ht, -⟩ := haf k
    rw [ht]
    exact hf1 t
  have haQb : ∀ k, Qb ≤ Real.log (a k) := by
    intro k
    obtain ⟨t, ht, hQt⟩ := haf k
    rw [ht]
    exact le_trans hQt (hf2 t)
  have harank : ∀ k, Module.finrank K (approxSpan Sfin L cf (a k)) = n := by
    intro k
    obtain ⟨t, ht, -⟩ := haf k
    rw [ht]
    exact hf3 t
  have hanot : ∀ k, approxSpan Sfin L cf (a k) ∉ 𝒲 := by
    intro k
    obtain ⟨t, ht, -⟩ := haf k
    rw [ht]
    exact hf4 t
  have hagrow : ∀ k, 2 * σ⁻¹ * Real.log (a k) ≤ Real.log (a (k + 1)) := by
    intro k
    rw [hasucc k]
    exact le_trans (le_max_right _ _) (hf2 _)
  refine hchain (fun h ↦ a h.val) (fun h ↦ ha1 _)
    (fun h ↦ le_trans (le_max_left _ _) (haQb _)) (fun h ↦ ?_) (fun h ↦ harank _) (fun h ↦ ?_)
  · rw [Fin.val_castSucc, Fin.val_succ]
    exact hagrow h.val
  · rcases hdich (a h.val) (le_of_lt (ha1 _))
      (le_trans (le_max_right _ _) (haQb _)) (harank _) with hw | ⟨hl, -⟩
    · exact absurd hw (hanot _)
    · exact hl
omit [DecidableEq ι] in
theorem finite_setOf_approxSpan {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {ε : ℝ} (hε : 0 < ε) (hweight : approxWeight Sfin cf ≤ -ε / 2) :
    {V : Submodule K (ι → K) | ∃ Q : ℝ, 1 ≤ Q ∧
      Module.finrank K (approxSpan Sfin L cf Q) = n ∧ V = approxSpan Sfin L cf Q}.Finite := by
  classical
  obtain ⟨𝒲, h𝒲fin, Q₀, hmem⟩ := exists_forall_approxSpan_mem hn hcard hLinf hLfin hε hweight
  obtain ⟨C₆, hC₆⟩ := logHeight_approxSpan_le (cf := cf) (n := n) hLinf hLfin
  set W' : ℝ := (n : ℝ) * (∑ w : InfinitePlace K, (w.mult : ℝ) * cMax cf w.1
    + ∑ w ∈ Sfin, cMax cf w.1) with hW'def
  refine Set.Finite.subset
    (h𝒲fin.union (Submodule.finite_setOf_logHeight_le (|W'| * max Q₀ 1 + C₆))) ?_
  rintro V ⟨Q, hQ1, hrank, rfl⟩
  rcases le_or_gt (max Q₀ 1) (Real.log Q) with hbig | hsmall
  · refine Or.inl (hmem Q ?_ (le_trans (le_max_left _ _) hbig) hrank)
    rcases eq_or_lt_of_le hQ1 with he | hlt
    · exfalso
      rw [← he, Real.log_one] at hbig
      have h1 : (1 : ℝ) ≤ max Q₀ 1 := le_max_right _ _
      linarith
    · exact hlt
  · refine Or.inr ?_
    have hlog0 : 0 ≤ Real.log Q := Real.log_nonneg hQ1
    have h1 := hC₆ Q hQ1 hrank
    have h2 : W' * Real.log Q ≤ |W'| * Real.log Q :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hlog0
    have h3 : |W'| * Real.log Q ≤ |W'| * max Q₀ 1 :=
      mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg _)
    exact le_trans h1 (by linarith)
end NumberField
end
end


theorem OMA.solution : OMA.R_mo_11212_R2_H1_R1.H3 := by
  intro a b K _ _ I _ n hn hcard S L c hi hf hc
  classical
  letI : Fact OMA.R_mo_11212_R2_H1_R1.H1 := ⟨a⟩
  letI : Fact OMA.R_mo_11212_R2_H1_R1.H2 := ⟨b⟩
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  letI : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Equiv.injective _)
  exact NumberField.finite_setOf_approxSpan (cf := c) hn hcard hi hf
    (ε := -NumberField.approxWeight S c) (neg_pos.mpr hc) (by
      change NumberField.approxWeight S c < 0 at hc
      linarith)
