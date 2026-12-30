import OMAReductions.R_wp_grand_riemann_hypothesis_R1_H2_R1

-- Step wp-grand-riemann-hypothesis.R1.H2.R1.H1: hypothesis H1 of reduction wp-grand-riemann-hypothesis.R1.H2.R1
-- Credit: @benfavre

namespace OMA.P_wp_grand_riemann_hypothesis_R1_H2_R1_H1

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
open Finset Filter Topology Complex Asymptotics

section LocalCompact

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

private lemma two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := Ideal.absNorm_eq_one_iff.not.mpr v.isMaximal.ne_top
  omega

private lemma localMatrix_one (v : HeightOneSpectrum (𝓞 K)) :
    localMatrix v (1 : GLA K n) = 1 := by
  let φv : Adeles K →+* v.adicCompletion K :=
    { toFun := fun a => a.2 v
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact φv.mapMatrix.map_one

private lemma localMatrix_mul (v : HeightOneSpectrum (𝓞 K)) (g₁ g₂ : GLA K n) :
    localMatrix v (g₁ * g₂) = localMatrix v g₁ * localMatrix v g₂ := by
  let φv : Adeles K →+* v.adicCompletion K :=
    { toFun := fun a => a.2 v
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact φv.mapMatrix.map_mul (g₁ : Matrix (Fin n) (Fin n) (Adeles K))
    (g₂ : Matrix (Fin n) (Fin n) (Adeles K))

private lemma isSupportedAt_one (v : HeightOneSpectrum (𝓞 K)) :
    IsSupportedAt v (1 : GLA K n) := by
  refine ⟨fun i j => ?_, fun w _ => localMatrix_one w⟩
  by_cases h : i = j
  · subst h
    simp only [Units.val_one, Matrix.one_apply_eq]
    rfl
  · simp only [Units.val_one, Matrix.one_apply_ne h]
    rfl

private lemma isSupportedAt_mul {v : HeightOneSpectrum (𝓞 K)} {g₁ g₂ : GLA K n}
    (h₁ : IsSupportedAt v g₁) (h₂ : IsSupportedAt v g₂) :
    IsSupportedAt v (g₁ * g₂) := by
  let π₁ : Adeles K →+* InfiniteAdeleRing K :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hm₁ : π₁.mapMatrix (g₁ : Matrix (Fin n) (Fin n) (Adeles K)) = 1 :=
    Matrix.ext fun i j => h₁.1 i j
  have hm₂ : π₁.mapMatrix (g₂ : Matrix (Fin n) (Fin n) (Adeles K)) = 1 :=
    Matrix.ext fun i j => h₂.1 i j
  have hm : π₁.mapMatrix ((g₁ * g₂ : GLA K n) : Matrix (Fin n) (Fin n) (Adeles K)) = 1 := by
    rw [Units.val_mul, map_mul, hm₁, hm₂, mul_one]
  refine ⟨fun i j => congr_fun (congr_fun hm i) j, fun w hw => ?_⟩
  rw [localMatrix_mul, h₁.2 w hw, h₂.2 w hw, mul_one]

private lemma isSupportedAt_inv {v : HeightOneSpectrum (𝓞 K)} {g : GLA K n}
    (h : IsSupportedAt v g) : IsSupportedAt v g⁻¹ := by
  let π₁ : Adeles K →+* InfiniteAdeleRing K :=
    { toFun := Prod.fst
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmg : π₁.mapMatrix (g : Matrix (Fin n) (Fin n) (Adeles K)) = 1 :=
    Matrix.ext fun i j => h.1 i j
  have hm_prod : π₁.mapMatrix ((g⁻¹ : GLA K n) : Matrix (Fin n) (Fin n) (Adeles K)) *
      π₁.mapMatrix (g : Matrix (Fin n) (Fin n) (Adeles K)) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [hmg, mul_one] at hm_prod
  refine ⟨fun i j => congr_fun (congr_fun hm_prod i) j, fun w hw => ?_⟩
  have hprod : localMatrix w g⁻¹ * localMatrix w g = 1 := by
    rw [← localMatrix_mul, inv_mul_cancel, localMatrix_one]
  rw [h.2 w hw, mul_one] at hprod
  exact hprod

private lemma isInMaximalCompactAt_one (v : HeightOneSpectrum (𝓞 K)) :
    IsInMaximalCompactAt (K := K) (n := n) v 1 := by
  refine ⟨isSupportedAt_one v, fun i j => ?_, fun i j => ?_⟩
  · rw [localMatrix_one]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  · rw [inv_one, localMatrix_one]
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.one_apply_ne h]

private lemma isInMaximalCompactAt_inv {v : HeightOneSpectrum (𝓞 K)} {u : GLA K n}
    (hu : IsInMaximalCompactAt v u) : IsInMaximalCompactAt v u⁻¹ := by
  refine ⟨isSupportedAt_inv hu.1, hu.2.2, ?_⟩
  simpa using hu.2.1

private lemma isInMaximalCompactAt_mul {v : HeightOneSpectrum (𝓞 K)} {u₁ u₂ : GLA K n}
    (h₁ : IsInMaximalCompactAt v u₁) (h₂ : IsInMaximalCompactAt v u₂) :
    IsInMaximalCompactAt v (u₁ * u₂) := by
  refine ⟨isSupportedAt_mul h₁.1 h₂.1, fun i j => ?_, fun i j => ?_⟩
  · rw [localMatrix_mul, Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (h₁.2.1 i l) (h₂.2.1 l j)
  · rw [mul_inv_rev, localMatrix_mul, Matrix.mul_apply]
    exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (h₂.2.2 i l) (h₁.2.2 l j)

private lemma mem_integers_of_det_val_one (v : HeightOneSpectrum (𝓞 K))
    (A B : Matrix (Fin n) (Fin n) (v.adicCompletion K))
    (hBA : B * A = 1)
    (hA : ∀ i j, Valued.v (A i j) ≤ 1)
    (hdet : Valued.v A.det = 1) :
    ∀ i j, B i j ∈ v.adicCompletionIntegers K := by
  let A₀ : Matrix (Fin n) (Fin n) (v.adicCompletionIntegers K) :=
    fun i j => ⟨A i j, (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hA i j)⟩
  have hA₀ : (v.adicCompletionIntegers K).subtype.mapMatrix A₀ = A := by
    ext i j; rfl
  have hadj : A.adjugate = (v.adicCompletionIntegers K).subtype.mapMatrix A₀.adjugate := by
    rw [← hA₀, RingHom.map_adjugate]
  have hinv_adj : A.adjugate = A.det • B := by
    calc A.adjugate = 1 * A.adjugate := (one_mul _).symm
      _ = (B * A) * A.adjugate := by rw [hBA]
      _ = B * (A * A.adjugate) := Matrix.mul_assoc B A A.adjugate
      _ = B * (A.det • (1 : Matrix (Fin n) (Fin n) (v.adicCompletion K))) := by
            rw [Matrix.mul_adjugate]
      _ = A.det • B := by rw [Matrix.mul_smul, mul_one]
  intro i j
  have hadj_le : Valued.v (A.adjugate i j) ≤ 1 := by
    rw [← HeightOneSpectrum.mem_adicCompletionIntegers, hadj]
    exact (A₀.adjugate i j).2
  have hentry : A.adjugate i j = A.det * B i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congr_fun (congr_fun hinv_adj i) j
  rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  have hval : Valued.v (A.adjugate i j) = Valued.v (B i j) := by
    rw [hentry, map_mul, hdet, one_mul]
  rwa [← hval]

private lemma val_le_exp_neg_one_of_lt_one {z : WithZero (Multiplicative ℤ)} (hz : z < 1) :
    z ≤ WithZero.exp (-1 : ℤ) := by
  cases z with
  | zero => exact zero_le
  | coe m =>
    have hm : Multiplicative.toAdd m < 0 := by
      change (m : WithZero (Multiplicative ℤ)) < (1 : WithZero (Multiplicative ℤ)) at hz
      exact WithZero.coe_lt_coe.mp hz
    have hle : Multiplicative.toAdd m ≤ (-1 : ℤ) := by omega
    exact WithZero.coe_le_coe.mpr hle

private lemma valued_algebraMap_eq (v : HeightOneSpectrum (𝓞 K)) (q : K) :
    Valued.v (algebraMap K (v.adicCompletion K) q) = v.valuation K q := by
  simp [HeightOneSpectrum.algebraMap_adicCompletion]

private lemma valued_algebraMap_int_eq (v : HeightOneSpectrum (𝓞 K)) (r : 𝓞 K) :
    Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) = v.intValuation r := by
  have h : algebraMap (𝓞 K) (v.adicCompletion K) r =
      algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K r) := rfl
  rw [h, valued_algebraMap_eq, HeightOneSpectrum.valuation_of_algebraMap]

private lemma exists_approx_ringOfIntegers (v : HeightOneSpectrum (𝓞 K))
    (x : v.adicCompletion K) (hx : Valued.v x ≤ 1) :
    ∃ c : 𝓞 K, Valued.v (x - algebraMap (𝓞 K) (v.adicCompletion K) c) < 1 := by
  have hopen : {y : v.adicCompletion K | Valued.v (y - x) < 1} ∈ 𝓝 x := by
    rw [Valued.mem_nhds]
    exact ⟨1, fun y hy => Valued.v.restrict_lt_one_iff.mp hy⟩
  have hne : ({y : v.adicCompletion K | Valued.v (y - x) < 1} ∩
      Set.range (algebraMap K (v.adicCompletion K))).Nonempty :=
    ((HeightOneSpectrum.denseRange_algebraMap (K := K) v).inter_open_nonempty
      (interior {y : v.adicCompletion K | Valued.v (y - x) < 1})
      isOpen_interior ⟨x, mem_interior_iff_mem_nhds.mpr hopen⟩).mono
      (Set.inter_subset_inter_left _ interior_subset)
  obtain ⟨_, hyx, q, rfl⟩ := hne
  have hqx : Valued.v (algebraMap K (v.adicCompletion K) q - x) < 1 := hyx
  have hq_le : Valued.v (algebraMap K (v.adicCompletion K) q) ≤ 1 := by
    have heq : algebraMap K (v.adicCompletion K) q =
        (algebraMap K (v.adicCompletion K) q - x) + x := by ring
    rw [heq]
    exact le_trans (Valued.v.map_add _ _) (max_le hqx.le hx)
  have hvq : v.valuation K q ≤ 1 := by
    rwa [valued_algebraMap_eq] at hq_le
  have hmem : q ∈ v.valuationSubringAtPrime K := by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact hvq
  rcases hmem with ⟨a, b, hb, hqeq⟩
  have hb_not_mem : b ∉ v.asIdeal := hb
  have : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hqb_ne : Ideal.Quotient.mk v.asIdeal b ≠ 0 := by
    intro h0
    exact hb_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective
    ((Ideal.Quotient.mk v.asIdeal b)⁻¹ * Ideal.Quotient.mk v.asIdeal a)
  have hbc : b * c - a ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hc,
      ← mul_assoc, mul_inv_cancel₀ hqb_ne, one_mul, sub_self]
  have hb_ne_zero : (algebraMap (𝓞 K) K b) ≠ 0 := by
    intro h0
    have : b = 0 := (FaithfulSMul.algebraMap_injective (𝓞 K) K) (by simpa using h0)
    exact hb_not_mem (this ▸ v.asIdeal.zero_mem)
  have hdiff_q : q - algebraMap (𝓞 K) K c =
      algebraMap (𝓞 K) K (a - b * c) / algebraMap (𝓞 K) K b := by
    rw [hqeq, map_sub, map_mul]
    field_simp [hb_ne_zero]
  have hv_num : v.valuation K (algebraMap (𝓞 K) K (a - b * c)) < 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    have : a - b * c = -(b * c - a) := by ring
    rw [this]
    exact v.asIdeal.neg_mem hbc
  have hv_den : v.valuation K (algebraMap (𝓞 K) K b) = 1 := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
    exact hb_not_mem
  have hv_qc : Valued.v (algebraMap K (v.adicCompletion K) q -
      algebraMap (𝓞 K) (v.adicCompletion K) c) < 1 := by
    have hcomp : algebraMap (𝓞 K) (v.adicCompletion K) c =
        algebraMap K (v.adicCompletion K) (algebraMap (𝓞 K) K c) := rfl
    rw [hcomp, ← map_sub, valued_algebraMap_eq, hdiff_q, map_div₀, hv_den, div_one]
    exact hv_num
  refine ⟨c, ?_⟩
  have htri : x - algebraMap (𝓞 K) (v.adicCompletion K) c =
      -(algebraMap K (v.adicCompletion K) q - x) +
      (algebraMap K (v.adicCompletion K) q - algebraMap (𝓞 K) (v.adicCompletion K) c) := by ring
  rw [htri]
  refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt ?_ hv_qc)
  rw [Valued.v.map_neg]
  exact hqx

private lemma hecke_same_coset_of_res_eq (v : HeightOneSpectrum (𝓞 K)) (k : ℕ)
    (h₁ h₂ : GLA K n)
    (hh₁ : IsInHeckeDoubleCosetAt v k h₁) (hh₂ : IsInHeckeDoubleCosetAt v k h₂)
    (hclose : ∀ i j, Valued.v (localMatrix v h₂ i j - localMatrix v h₁ i j) < 1) :
    IsInMaximalCompactAt v (h₁⁻¹ * h₂) := by
  have hsupp : IsSupportedAt v (h₁⁻¹ * h₂) :=
    isSupportedAt_mul (isSupportedAt_inv hh₁.1) hh₂.1
  have hprod_le : ∀ i j, Valued.v (localMatrix v (h₁⁻¹ * h₂) i j) ≤ 1 := by
    intro i j
    have h11 : localMatrix v h₁⁻¹ * localMatrix v h₁ = 1 := by
      rw [← localMatrix_mul, inv_mul_cancel, localMatrix_one]
    have hdiff_mat : localMatrix v (h₁⁻¹ * h₂) =
        1 + localMatrix v h₁⁻¹ * (localMatrix v h₂ - localMatrix v h₁) := by
      rw [localMatrix_mul, Matrix.mul_sub, h11, add_sub_cancel]
    rw [hdiff_mat, Matrix.add_apply]
    refine le_trans (Valued.v.map_add _ _) (max_le ?_ ?_)
    · by_cases hij : i = j
      · subst hij; simp
      · simp [Matrix.one_apply_ne hij]
    · rw [Matrix.mul_apply]
      refine Valued.v.map_sum_le fun l _ => ?_
      rw [map_mul]
      have h1 : Valued.v (localMatrix v h₁⁻¹ i l) ≤ WithZero.exp (1 : ℤ) := hh₁.2.2.1 i l
      have h2 : Valued.v (localMatrix v h₂ l j - localMatrix v h₁ l j) ≤ WithZero.exp (-1 : ℤ) :=
        val_le_exp_neg_one_of_lt_one (hclose l j)
      calc Valued.v (localMatrix v h₁⁻¹ i l) *
            Valued.v (localMatrix v h₂ l j - localMatrix v h₁ l j)
          ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul' h1 h2
        _ = 1 := by rw [← WithZero.exp_add]; simp
  have hdet_one : Valued.v (localMatrix v (h₁⁻¹ * h₂)).det = 1 := by
    have hinv_det : Valued.v (localMatrix v h₁⁻¹).det * Valued.v (localMatrix v h₁).det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, ← localMatrix_mul, inv_mul_cancel,
        localMatrix_one, Matrix.det_one, map_one]
    rw [localMatrix_mul, Matrix.det_mul, map_mul, hh₂.2.2.2, ← hh₁.2.2.2]
    exact hinv_det
  have hinv_mem : ∀ i j, localMatrix v (h₁⁻¹ * h₂)⁻¹ i j ∈ v.adicCompletionIntegers K := by
    apply mem_integers_of_det_val_one v (localMatrix v (h₁⁻¹ * h₂)) (localMatrix v (h₁⁻¹ * h₂)⁻¹)
    · rw [← localMatrix_mul, inv_mul_cancel, localMatrix_one]
    · exact hprod_le
    · exact hdet_one
  refine ⟨hsupp, fun i j => ?_, hinv_mem⟩
  exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hprod_le i j)

private lemma exists_heckeCosetReps_card_le (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) :
    ∃ R : Finset (GLA K n), IsHeckeCosetReps v k R ∧
      R.card ≤ (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
  classical
  have hfin : Finite (𝓞 K ⧸ v.asIdeal) :=
    (Ideal.absNorm_ne_zero_iff v.asIdeal).mp (by have := two_le_absNorm v; omega)
  let : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  let D := {h : GLA K n // IsInHeckeDoubleCosetAt v k h}
  let s : Setoid D :=
    { r := fun x y => IsInMaximalCompactAt v (x.1⁻¹ * y.1)
      iseqv :=
        { refl := fun x => by
            simpa using isInMaximalCompactAt_one (K := K) (n := n) v
          symm := fun {x y} hxy => by
            simpa [mul_inv_rev] using isInMaximalCompactAt_inv hxy
          trans := fun {x y z} hxy hyz => by
            have h := isInMaximalCompactAt_mul hxy hyz
            simpa [mul_assoc] using h } }
  let Q := Quotient s
  let pickRes (x : v.adicCompletion K) (hx : Valued.v x ≤ 1) : 𝓞 K :=
    Classical.choose (exists_approx_ringOfIntegers v x hx)
  let matRes (x : D) : Matrix (Fin n) (Fin n) (𝓞 K ⧸ v.asIdeal) :=
    fun i j => Ideal.Quotient.mk v.asIdeal (pickRes (localMatrix v x.1 i j) (x.2.2.1 i j))
  have hmat_eq : ∀ x y : D, matRes x = matRes y → Quotient.mk s x = Quotient.mk s y := by
    intro x y hxy
    apply Quotient.sound
    apply hecke_same_coset_of_res_eq v k x.1 y.1 x.2 y.2
    intro i j
    have hqeq : Ideal.Quotient.mk v.asIdeal (pickRes (localMatrix v x.1 i j) (x.2.2.1 i j)) =
        Ideal.Quotient.mk v.asIdeal (pickRes (localMatrix v y.1 i j) (y.2.2.1 i j)) :=
      congr_fun (congr_fun hxy i) j
    have hsub_mem : pickRes (localMatrix v y.1 i j) (y.2.2.1 i j) -
        pickRes (localMatrix v x.1 i j) (x.2.2.1 i j) ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hqeq, sub_self]
    have hv_sub : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K)
        (pickRes (localMatrix v y.1 i j) (y.2.2.1 i j)) -
        algebraMap (𝓞 K) (v.adicCompletion K)
        (pickRes (localMatrix v x.1 i j) (x.2.2.1 i j))) < 1 := by
      rw [← map_sub, valued_algebraMap_int_eq, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hsub_mem
    have hx_app := Classical.choose_spec
      (exists_approx_ringOfIntegers v (localMatrix v x.1 i j) (x.2.2.1 i j))
    have hy_app := Classical.choose_spec
      (exists_approx_ringOfIntegers v (localMatrix v y.1 i j) (y.2.2.1 i j))
    have hsplit : localMatrix v y.1 i j - localMatrix v x.1 i j =
        (localMatrix v y.1 i j - algebraMap (𝓞 K) (v.adicCompletion K)
          (pickRes (localMatrix v y.1 i j) (y.2.2.1 i j))) +
        ((algebraMap (𝓞 K) (v.adicCompletion K)
            (pickRes (localMatrix v y.1 i j) (y.2.2.1 i j)) -
          algebraMap (𝓞 K) (v.adicCompletion K)
            (pickRes (localMatrix v x.1 i j) (x.2.2.1 i j))) -
        (localMatrix v x.1 i j - algebraMap (𝓞 K) (v.adicCompletion K)
          (pickRes (localMatrix v x.1 i j) (x.2.2.1 i j)))) := by
      ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hy_app ?_)
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (Valued.v.map_add _ _) (max_lt hv_sub ?_)
    rw [Valued.v.map_neg]
    exact hx_app
  let img : Finset (Matrix (Fin n) (Fin n) (𝓞 K ⧸ v.asIdeal)) :=
    Finset.univ.filter fun M => ∃ x : D, matRes x = M
  let liftM (M : img) : D := Classical.choose (Finset.mem_filter.mp M.2).2
  have hliftM (M : img) : matRes (liftM M) = M.1 :=
    Classical.choose_spec (Finset.mem_filter.mp M.2).2
  let f : img → Q := fun M => Quotient.mk s (liftM M)
  have hf_surj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hmem : matRes x ∈ img := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, rfl⟩
    refine ⟨⟨matRes x, hmem⟩, ?_⟩
    exact hmat_eq _ _ (hliftM ⟨matRes x, hmem⟩)
  have hfinQ : Finite Q := Finite.of_surjective f hf_surj
  let : Fintype Q := Fintype.ofFinite Q
  let rep (q : Q) : D := Classical.choose (Quotient.exists_rep q)
  have hrep (q : Q) : Quotient.mk s (rep q) = q := Classical.choose_spec (Quotient.exists_rep q)
  let R : Finset (GLA K n) := Finset.univ.image fun q : Q => (rep q).1
  refine ⟨R, ⟨?_, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hr
    exact (rep q).2
  · intro h hh
    let q : Q := Quotient.mk s ⟨h, hh⟩
    refine ⟨(rep q).1, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), ?_⟩, ?_⟩
    · exact Quotient.exact (hrep q)
    · rintro r ⟨hrR, hcomp⟩
      obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp hrR
      have hqq' : q' = q := by
        rw [← hrep q']
        exact Quotient.sound hcomp
      subst hqq'
      rfl
  · have hcard1 : R.card ≤ Fintype.card Q := Finset.card_image_le
    have hcard2 : Fintype.card Q ≤ Fintype.card img := Fintype.card_le_of_surjective f hf_surj
    have hcard3 : Fintype.card img ≤ Fintype.card (Matrix (Fin n) (Fin n) (𝓞 K ⧸ v.asIdeal)) := by
      simpa using Finset.card_le_univ img
    have hcard4 : Fintype.card (Matrix (Fin n) (Fin n) (𝓞 K ⧸ v.asIdeal)) =
        (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
      have hqcard : Fintype.card (𝓞 K ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
        rw [← Nat.card_eq_fintype_card, Ideal.absNorm_apply]
        rfl
      calc Fintype.card (Matrix (Fin n) (Fin n) (𝓞 K ⧸ v.asIdeal))
          = Fintype.card (Fin n → Fin n → 𝓞 K ⧸ v.asIdeal) := rfl
        _ = (Fintype.card (Fin n → 𝓞 K ⧸ v.asIdeal)) ^ Fintype.card (Fin n) := Fintype.card_fun
        _ = (Fintype.card (𝓞 K ⧸ v.asIdeal) ^ Fintype.card (Fin n)) ^ Fintype.card (Fin n) := by
            rw [Fintype.card_fun]
        _ = (Ideal.absNorm v.asIdeal) ^ (n ^ 2) := by
            rw [hqcard, Fintype.card_fin, ← pow_mul, sq]
    omega

private lemma norm_hecke_eigenvalue_le (φ : GLA K n → ℂ) (ω : (Adeles K)ˣ → ℂ)
    (hφ : IsUnitaryCuspForm φ ω) (v : HeightOneSpectrum (𝓞 K)) (cv : ℕ → ℂ)
    (hcv : IsSphericalHeckeEigenformAt φ v cv) (k : ℕ) (hk : k ≤ n) :
    ‖cv k‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2) := by
  obtain ⟨⟨g₀, hg₀⟩, _, ⟨C, hC⟩, _⟩ := hφ
  obtain ⟨R, hR, hRcard⟩ := exists_heckeCosetReps_card_le (K := K) (n := n) v k
  let Sval : Set ℝ := Set.range fun g => ‖φ g‖
  have hSne : Sval.Nonempty := ⟨‖φ g₀‖, g₀, rfl⟩
  have hSbdd : BddAbove Sval := ⟨C, by rintro _ ⟨g, rfl⟩; exact hC g⟩
  let M : ℝ := sSup Sval
  have hMpos : 0 < M := lt_of_lt_of_le (norm_pos_iff.mpr hg₀) (le_csSup hSbdd ⟨g₀, rfl⟩)
  have hbound : ‖cv k‖ * M ≤ (R.card : ℝ) * M := by
    have hle : ∀ g, ‖cv k‖ * ‖φ g‖ ≤ (R.card : ℝ) * M := by
      intro g
      have heq := hcv.2 k hk R hR g
      calc ‖cv k‖ * ‖φ g‖ = ‖cv k * φ g‖ := (norm_mul _ _).symm
        _ = ‖∑ r ∈ R, φ (g * r)‖ := by rw [heq]
        _ ≤ ∑ r ∈ R, ‖φ (g * r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ R, M := Finset.sum_le_sum fun r _ => le_csSup hSbdd ⟨g * r, rfl⟩
        _ = (R.card : ℝ) * M := by simp
    by_cases hck : ‖cv k‖ = 0
    · rw [hck, zero_mul]
      positivity
    · have hck_pos : 0 < ‖cv k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hck)
      rw [mul_comm ‖cv k‖ M, ← le_div_iff₀ hck_pos]
      refine csSup_le hSne ?_
      rintro _ ⟨g, rfl⟩
      rw [le_div_iff₀ hck_pos, mul_comm ‖φ g‖ ‖cv k‖]
      exact hle g
  have hck_le : ‖cv k‖ ≤ (R.card : ℝ) := le_of_mul_le_mul_right hbound hMpos
  calc ‖cv k‖ ≤ (R.card : ℝ) := hck_le
    _ ≤ ((Ideal.absNorm v.asIdeal ^ (n ^ 2) : ℕ) : ℝ) := by exact_mod_cast hRcard
    _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (n ^ 2) := by push_cast; rfl

end LocalCompact

section EulerDirichlet

variable {K : Type} [Field K] [NumberField K]

private lemma card_places_absNorm_eq_le (m : ℕ) (hm : 2 ≤ m) :
    ∀ F : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ F, Ideal.absNorm v.asIdeal = m) →
      F.card ≤ Module.finrank ℤ (𝓞 K) := by
  classical
  intro F hF
  have hcop : Set.Pairwise (F : Set (HeightOneSpectrum (𝓞 K))) fun v w =>
      IsCoprime v.asIdeal w.asIdeal := by
    intro v _ w _ hvw
    have hv : v.asIdeal.IsMaximal := v.isMaximal
    have hw : w.asIdeal.IsMaximal := w.isMaximal
    have hne : v.asIdeal ≠ w.asIdeal := fun h => hvw (HeightOneSpectrum.ext h)
    exact Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hv hw hne)
  have hdvd : (∏ v ∈ F, v.asIdeal) ∣ Ideal.span {(m : 𝓞 K)} := by
    rw [Ideal.dvd_iff_le]
    have hinf : ∏ v ∈ F, v.asIdeal = ⨅ v ∈ F, v.asIdeal :=
      Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop
    rw [hinf]
    refine le_iInf fun v => le_iInf fun hv => ?_
    rw [← hF v hv]
    exact Ideal.span_singleton_absNorm_le v.asIdeal
  have hnorm_dvd : Ideal.absNorm (∏ v ∈ F, v.asIdeal) ∣ Ideal.absNorm (Ideal.span {(m : 𝓞 K)}) :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd)
  rw [map_prod, Ideal.absNorm_span_natCast] at hnorm_dvd
  have hprod : ∏ v ∈ F, Ideal.absNorm v.asIdeal = m ^ F.card := by
    rw [Finset.prod_congr rfl hF, Finset.prod_const]
  rw [hprod] at hnorm_dvd
  have hm_pos : 0 < m ^ Module.finrank ℤ (𝓞 K) := pow_pos (by omega) _
  have hle : m ^ F.card ≤ m ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd hm_pos hnorm_dvd
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < m)).mp hle

private lemma summable_absNorm_rpow (σ : ℝ) (hσ : 1 < σ) :
    Summable fun v : HeightOneSpectrum (𝓞 K) => (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
  classical
  have hnat : Summable fun m : ℕ => ((Module.finrank ℤ (𝓞 K) : ℝ)) * ((m : ℝ) ^ σ)⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr hσ).mul_left _
  refine summable_of_sum_le (fun v => by positivity)
    (c := ∑' m : ℕ, ((Module.finrank ℤ (𝓞 K) : ℝ)) * ((m : ℝ) ^ σ)⁻¹) fun F => ?_
  let M : ℕ := (∑ v ∈ F, Ideal.absNorm v.asIdeal) + 1
  have hpart : ∑ v ∈ F, (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) =
      ∑ m ∈ Finset.range M, ∑ v ∈ F.filter (fun v => Ideal.absNorm v.asIdeal = m),
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun w : HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal)
        (fun _ _ => Nat.zero_le _) hv))
  rw [hpart]
  calc ∑ m ∈ Finset.range M, ∑ v ∈ F.filter (fun v => Ideal.absNorm v.asIdeal = m),
        (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ)
      ≤ ∑ m ∈ Finset.range M, ((Module.finrank ℤ (𝓞 K) : ℝ)) * ((m : ℝ) ^ σ)⁻¹ := by
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hm : 2 ≤ m
        · have hcard : (F.filter (fun v => Ideal.absNorm v.asIdeal = m)).card ≤
              Module.finrank ℤ (𝓞 K) :=
            card_places_absNorm_eq_le m hm _ (fun v hv => (Finset.mem_filter.mp hv).2)
          have hsum_eq : ∑ v ∈ F.filter (fun v => Ideal.absNorm v.asIdeal = m),
              (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) =
              ((F.filter (fun v => Ideal.absNorm v.asIdeal = m)).card : ℝ) * ((m : ℝ) ^ σ)⁻¹ := by
            rw [Finset.sum_congr rfl fun v hv => by
              rw [(Finset.mem_filter.mp hv).2, Real.rpow_neg (Nat.cast_nonneg m)],
              Finset.sum_const, nsmul_eq_mul]
          rw [hsum_eq]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        · have hempty : F.filter (fun v => Ideal.absNorm v.asIdeal = m) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro v _
            have h1 := two_le_absNorm v
            omega
          rw [hempty, Finset.sum_empty]
          positivity
    _ ≤ ∑' m : ℕ, ((Module.finrank ℤ (𝓞 K) : ℝ)) * ((m : ℝ) ^ σ)⁻¹ :=
        hnat.sum_le_tsum (Finset.range M) fun m _ => by positivity

private lemma summable_finset_prod_of_summable_norm {ι : Type*} (f : ι → ℂ)
    (hf : Summable fun i => ‖f i‖) :
    Summable fun s : Finset ι => ‖∏ i ∈ s, f i‖ := by
  classical
  refine summable_of_sum_le (fun _ => norm_nonneg _)
    (c := Real.exp (∑' i, ‖f i‖)) fun T => ?_
  let U : Finset ι := T.biUnion id
  have hsub : T ⊆ U.powerset := by
    intro s hs
    exact Finset.mem_powerset.mpr (Finset.subset_biUnion_of_mem id hs)
  calc ∑ s ∈ T, ‖∏ i ∈ s, f i‖
      ≤ ∑ s ∈ U.powerset, ‖∏ i ∈ s, f i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => norm_nonneg _
    _ = ∑ s ∈ U.powerset, ∏ i ∈ s, ‖f i‖ := by
        refine Finset.sum_congr rfl fun s _ => norm_prod _ _
    _ = ∏ i ∈ U, (1 + ‖f i‖) := by
        rw [Finset.prod_one_add]
    _ ≤ ∏ i ∈ U, Real.exp ‖f i‖ :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => by
          linarith [Real.add_one_le_exp ‖f i‖]
    _ = Real.exp (∑ i ∈ U, ‖f i‖) := (Real.exp_sum U _).symm
    _ ≤ Real.exp (∑' i, ‖f i‖) :=
        Real.exp_le_exp.mpr (hf.sum_le_tsum U fun _ _ => norm_nonneg _)

private lemma tprod_one_add_ne_zero {ι : Type*} (f : ι → ℂ)
    (hf : Summable fun i => ‖f i‖) (hsmall : ∀ i, ‖f i‖ ≤ 1 / 2) :
    (∏' i, (1 + f i)) ≠ 0 := by
  classical
  have hsp : Summable fun s : Finset ι => ∏ i ∈ s, f i :=
    (summable_finset_prod_of_summable_norm f hf).of_norm
  have hprod : HasProd (fun i => 1 + f i) (∏' i, (1 + f i)) :=
    (multipliable_one_add_of_summable_prod hsp).hasProd
  have hnorm_prod : Tendsto (fun s : Finset ι => ‖∏ i ∈ s, (1 + f i)‖) atTop
      (𝓝 ‖∏' i, (1 + f i)‖) :=
    (continuous_norm.tendsto _).comp hprod
  have hlb : ∀ s : Finset ι, Real.exp (-(2 * ∑' i, ‖f i‖)) ≤ ‖∏ i ∈ s, (1 + f i)‖ := by
    intro s
    have hterm : ∀ i ∈ s, (Real.exp (2 * ‖f i‖))⁻¹ ≤ ‖1 + f i‖ := by
      intro i _
      have h1 : 1 - ‖f i‖ ≤ ‖1 + f i‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-f i)
        simpa [sub_neg_eq_add] using this
      have h2 : (1 + 2 * ‖f i‖)⁻¹ ≤ 1 - ‖f i‖ := by
        rw [inv_le_comm₀ (by positivity) (by linarith [hsmall i])]
        have h3 : (1 - ‖f i‖) * (1 + 2 * ‖f i‖) = 1 + ‖f i‖ * (1 - 2 * ‖f i‖) := by ring
        have h4 : 0 ≤ ‖f i‖ * (1 - 2 * ‖f i‖) :=
          mul_nonneg (norm_nonneg _) (by linarith [hsmall i])
        have h5 : 1 ≤ (1 - ‖f i‖) * (1 + 2 * ‖f i‖) := by linarith
        exact (inv_le_iff_one_le_mul₀' (by linarith [hsmall i])).mpr h5
      have h3 : (Real.exp (2 * ‖f i‖))⁻¹ ≤ (1 + 2 * ‖f i‖)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2 * ‖f i‖)])
      exact le_trans h3 (le_trans h2 h1)
    calc Real.exp (-(2 * ∑' i, ‖f i‖))
        = (Real.exp (2 * ∑' i, ‖f i‖))⁻¹ := Real.exp_neg _
      _ ≤ (Real.exp (∑ i ∈ s, 2 * ‖f i‖))⁻¹ := by
          refine inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum s fun _ _ => norm_nonneg _) (by norm_num)
      _ = (∏ i ∈ s, Real.exp (2 * ‖f i‖))⁻¹ := by rw [Real.exp_sum]
      _ = ∏ i ∈ s, (Real.exp (2 * ‖f i‖))⁻¹ := by rw [Finset.prod_inv_distrib]
      _ ≤ ∏ i ∈ s, ‖1 + f i‖ := Finset.prod_le_prod (fun _ _ => by positivity) hterm
      _ = ‖∏ i ∈ s, (1 + f i)‖ := (norm_prod _ _).symm
  have hge : Real.exp (-(2 * ∑' i, ‖f i‖)) ≤ ‖∏' i, (1 + f i)‖ :=
    ge_of_tendsto' hnorm_prod hlb
  have hpos : 0 < ‖∏' i, (1 + f i)‖ := lt_of_lt_of_le (Real.exp_pos _) hge
  exact norm_ne_zero_iff.mp hpos.ne'

private lemma localFactor_eq_inv_one_add (n q : ℕ) (hq : 0 < q) (cv : ℕ → ℂ) (hc0 : cv 0 = 1)
    (z : ℂ) :
    localFactor n q cv z =
      (1 + ∑ k ∈ Finset.Icc 1 n,
        ((-1 : ℂ) ^ k * cv k * (q : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2))) *
          ((q ^ k : ℕ) : ℂ) ^ (-z))⁻¹ := by
  unfold localFactor
  congr 1
  rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ n)]
  rw [Finset.sum_insert (by simp)]
  have h0 : (-1 : ℂ) ^ 0 * cv 0 * (q : ℂ) ^ (-(((0 * (n - 0) : ℕ) : ℂ) / 2) - (0 : ℕ) * z) = 1 := by
    simp [hc0]
  have hico : Finset.Ico (0 + 1) (n + 1) = Finset.Icc 1 n := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  rw [h0, hico]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, ← mul_assoc]
  congr 1
  have hpow : ∀ m : ℕ, ((q ^ m : ℕ) : ℂ) ^ (-z) = (q : ℂ) ^ (-((m : ℂ) * z)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Complex.ofReal_natCast, Complex.ofReal_natCast, ih, ← Complex.cpow_add _ _ hq0]
      congr 1
      push_cast
      ring
  exact (hpow k).symm

end EulerDirichlet

end OMA.P_wp_grand_riemann_hypothesis_R1_H2_R1_H1

open NumberField IsDedekindDomain OMA.S_wp_grand_riemann_hypothesis
open Finset Filter Topology Complex Asymptotics
open OMA.P_wp_grand_riemann_hypothesis_R1_H2_R1_H1

theorem OMA.solution : OMA.R_wp_grand_riemann_hypothesis_R1_H2_R1.H1 := by
  classical
  intro K _ _ n hn φ ω hφ S c hc hnorm
  let ι := {v : HeightOneSpectrum (𝓞 K) // v ∉ S}
  let q : ι → ℕ := fun v => Ideal.absNorm v.1.asIdeal
  have hq_ge2 : ∀ v : ι, 2 ≤ q v := fun v => two_le_absNorm v.1
  let b : ι → ℕ → ℂ := fun v k =>
    (-1 : ℂ) ^ k * c v.1 k * (q v : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2))
  have hb_bound : ∀ v : ι, ∀ k ∈ Finset.Icc 1 n, ‖b v k‖ ≤ (q v : ℝ) ^ (n ^ 2) := by
    intro v k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    have hqpos : (0 : ℝ) < (q v : ℝ) := by exact_mod_cast (show 0 < q v by have := hq_ge2 v; omega)
    have hcpow : ‖(q v : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2))‖ ≤ 1 := by
      have hre : (-(((k * (n - k) : ℕ) : ℂ) / 2)).re = -(((k * (n - k) : ℕ) : ℝ) / 2) := by
        simp
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqpos, hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (show 1 ≤ q v by have := hq_ge2 v; omega))
        (neg_nonpos.mpr (by positivity))
    have hcv : ‖c v.1 k‖ ≤ (q v : ℝ) ^ (n ^ 2) :=
      norm_hecke_eigenvalue_le φ ω hφ v.1 (c v.1) (hc v.1 v.2) k hkn
    calc ‖b v k‖ = ‖(-1 : ℂ) ^ k‖ * ‖c v.1 k‖ * ‖(q v : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2))‖ := by
          simp [b]
      _ = ‖c v.1 k‖ * ‖(q v : ℂ) ^ (-(((k * (n - k) : ℕ) : ℂ) / 2))‖ := by simp
      _ ≤ (q v : ℝ) ^ (n ^ 2) * 1 := mul_le_mul hcv hcpow (norm_nonneg _) (by positivity)
      _ = (q v : ℝ) ^ (n ^ 2) := mul_one _
  let r : ℝ := (n ^ 2 : ℝ) + (n : ℝ) + 4
  have hr1 : 1 ≤ r := by
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ 2 + (n : ℝ) := by positivity
    linarith [show r = (n : ℝ) ^ 2 + (n : ℝ) + 4 from rfl]
  let E := Σ s : Finset ι, (s → Finset.Icc 1 n)
  let normE : E → ℕ := fun e => ∏ v : e.1, (q v.1) ^ (e.2 v).1
  let coeffE : E → ℂ := fun e => ∏ v : e.1, b v.1 (e.2 v).1
  have hnormE_pos : ∀ e : E, 0 < normE e := fun e =>
    Finset.prod_pos fun v _ => pow_pos (by have := hq_ge2 v.1; omega) _
  have hE_summable : ∀ σ : ℝ, r ≤ σ →
      Summable fun e : E => ‖coeffE e‖ * ((normE e : ℝ) ^ σ)⁻¹ := by
    intro σ hσ
    let g : ι → ℝ := fun v => ∑ k ∈ Finset.Icc 1 n, ‖b v k‖ * (((q v ^ k : ℕ) : ℝ) ^ σ)⁻¹
    have hg_nonneg : ∀ v : ι, 0 ≤ g v := fun v => Finset.sum_nonneg fun _ _ => by positivity
    have hg_le : ∀ v : ι, g v ≤ (n : ℝ) * (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
      intro v
      have hq1 : (1 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast (show 1 ≤ q v by have := hq_ge2 v; omega)
      have hqpos : (0 : ℝ) < (q v : ℝ) := by linarith
      calc g v ≤ ∑ _k ∈ Finset.Icc 1 n, (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hpow_ge : (q v : ℝ) ^ r ≤ ((q v ^ k : ℕ) : ℝ) ^ σ := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
              refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
              have hσpos : 0 ≤ σ := by linarith
              nlinarith
            have hinv : (((q v ^ k : ℕ) : ℝ) ^ σ)⁻¹ ≤ ((q v : ℝ) ^ r)⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hqpos _) hpow_ge
            calc ‖b v k‖ * (((q v ^ k : ℕ) : ℝ) ^ σ)⁻¹
                ≤ (q v : ℝ) ^ (n ^ 2) * ((q v : ℝ) ^ r)⁻¹ :=
                  mul_le_mul (hb_bound v k hk) hinv (by positivity) (by positivity)
              _ = (q v : ℝ) ^ ((n ^ 2 : ℕ) : ℝ) * (q v : ℝ) ^ (-r) := by
                  rw [Real.rpow_natCast, Real.rpow_neg hqpos.le]
              _ = (q v : ℝ) ^ (((n ^ 2 : ℕ) : ℝ) + (-r)) := (Real.rpow_add hqpos _ _).symm
              _ = (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
                  congr 1; dsimp [r]; push_cast; ring
        _ = (n : ℝ) * (q v : ℝ) ^ (-((n : ℝ) + 4)) := by simp
    have hg_sum : Summable g := by
      have hbase : Summable fun v : ι => (q v : ℝ) ^ (-((n : ℝ) + 4)) :=
        (summable_absNorm_rpow (K := K) ((n : ℝ) + 4) (by
          have : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith)).comp_injective Subtype.val_injective
      exact (hbase.mul_left (n : ℝ)).of_nonneg_of_le hg_nonneg hg_le
    have hfiber : ∀ s : Finset ι,
        ∑ κ : (s → Finset.Icc 1 n), ‖coeffE ⟨s, κ⟩‖ * ((normE ⟨s, κ⟩ : ℝ) ^ σ)⁻¹ =
          ∏ v ∈ s, g v := by
      intro s
      have hterm : ∀ κ : (s → Finset.Icc 1 n),
          ‖coeffE ⟨s, κ⟩‖ * ((normE ⟨s, κ⟩ : ℝ) ^ σ)⁻¹ =
            ∏ v : s, (‖b v.1 (κ v).1‖ * (((q v.1 ^ (κ v).1 : ℕ) : ℝ) ^ σ)⁻¹) := by
        intro κ
        have hnr : ((normE ⟨s, κ⟩ : ℝ) ^ σ)⁻¹ =
            ∏ v : s, (((q v.1 ^ (κ v).1 : ℕ) : ℝ) ^ σ)⁻¹ := by
          dsimp [normE]
          rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => Nat.cast_nonneg _),
            Finset.prod_inv_distrib]
        rw [hnr]
        dsimp [coeffE]
        rw [norm_prod, ← Finset.prod_mul_distrib]
      simp_rw [hterm]
      rw [← Fintype.prod_sum (fun (v : s) (k : Finset.Icc 1 n) =>
        ‖b v.1 k.1‖ * (((q v.1 ^ k.1 : ℕ) : ℝ) ^ σ)⁻¹)]
      rw [← Finset.prod_coe_sort s g]
      refine Finset.prod_congr rfl fun v _ => ?_
      dsimp [g]
      rw [← Finset.sum_coe_sort (Finset.Icc 1 n)]
      rfl
    have hprod_sum : Summable fun s : Finset ι => ∏ v ∈ s, g v := by
      have h1 := summable_finset_prod_of_summable_norm (fun v => (g v : ℂ))
        (by simpa [Complex.norm_real, abs_of_nonneg (hg_nonneg _)] using hg_sum)
      refine h1.congr fun s => ?_
      rw [norm_prod]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Complex.norm_real, Real.norm_of_nonneg (hg_nonneg v)]
    refine (summable_sigma_of_nonneg (f := fun e : E => ‖coeffE e‖ * ((normE e : ℝ) ^ σ)⁻¹)
      (fun _ => by positivity)).mpr ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    exact hprod_sum.congr fun s => by rw [tsum_fintype, hfiber s]
  let a : ℕ → ℂ := fun m => ∑' e : {e : E // normE e = m}, coeffE e.1
  have ha_summable_r : Summable fun m : ℕ => ‖a m‖ * ((m : ℝ) ^ r)⁻¹ := by
    have hE := hE_summable r le_rfl
    have hE_sig : Summable fun p : Σ m : ℕ, {e : E // normE e = m} =>
        ‖coeffE p.2.1‖ * ((normE p.2.1 : ℝ) ^ r)⁻¹ :=
      hE.comp_injective (Equiv.sigmaFiberEquiv normE).injective
    have hfib : Summable fun m : ℕ =>
        ∑' e : {e : E // normE e = m}, ‖coeffE e.1‖ * ((normE e.1 : ℝ) ^ r)⁻¹ :=
      hE_sig.sigma
    refine hfib.of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    have hsub : Summable fun e : {e : E // normE e = m} =>
        ‖coeffE e.1‖ * ((normE e.1 : ℝ) ^ r)⁻¹ :=
      hE.subtype _
    have hsub' : Summable fun e : {e : E // normE e = m} => coeffE e.1 := by
      by_cases hm : m = 0
      · subst hm
        have : IsEmpty {e : E // normE e = 0} := ⟨fun e => (hnormE_pos e.1).ne' e.2⟩
        exact summable_empty
      · have hmp : (0 : ℝ) < ((m : ℝ) ^ r)⁻¹ := by positivity
        have h1 : Summable fun e : {e : E // normE e = m} =>
            ‖coeffE e.1‖ * ((m : ℝ) ^ r)⁻¹ :=
          hsub.congr fun e => by rw [e.2]
        have h2 : Summable fun e : {e : E // normE e = m} => ‖coeffE e.1‖ := by
          refine (h1.mul_right ((m : ℝ) ^ r)).congr fun e => ?_
          rw [mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
        exact h2.of_norm
    calc ‖a m‖ * ((m : ℝ) ^ r)⁻¹
        ≤ (∑' e : {e : E // normE e = m}, ‖coeffE e.1‖) * ((m : ℝ) ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm hsub'.norm) (by positivity)
      _ = ∑' e : {e : E // normE e = m}, ‖coeffE e.1‖ * ((m : ℝ) ^ r)⁻¹ := by
          rw [← tsum_mul_right]
      _ = ∑' e : {e : E // normE e = m}, ‖coeffE e.1‖ * ((normE e.1 : ℝ) ^ r)⁻¹ :=
          tsum_congr fun e => by rw [e.2]
  refine ⟨a, r, hr1, ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound (∑' m : ℕ, ‖a m‖ * ((m : ℝ) ^ r)⁻¹) ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)]
    calc ∑ k ∈ Finset.Icc 1 N, ‖a k‖
        ≤ ∑ k ∈ Finset.Icc 1 N, (‖a k‖ * ((k : ℝ) ^ r)⁻¹) * (N : ℝ) ^ r := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkN : k ≤ N := (Finset.mem_Icc.mp hk).2
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
          have hkr : (k : ℝ) ^ r ≤ (N : ℝ) ^ r :=
            Real.rpow_le_rpow hkpos.le (by exact_mod_cast hkN) (by linarith)
          have h1 : 1 ≤ ((k : ℝ) ^ r)⁻¹ * (N : ℝ) ^ r :=
            (one_le_inv_mul₀ (Real.rpow_pos_of_pos hkpos _)).mpr hkr
          calc ‖a k‖ = ‖a k‖ * 1 := (mul_one _).symm
            _ ≤ ‖a k‖ * (((k : ℝ) ^ r)⁻¹ * (N : ℝ) ^ r) :=
                mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
            _ = (‖a k‖ * ((k : ℝ) ^ r)⁻¹) * (N : ℝ) ^ r := by ring
      _ = (∑ k ∈ Finset.Icc 1 N, ‖a k‖ * ((k : ℝ) ^ r)⁻¹) * (N : ℝ) ^ r := by
          rw [Finset.sum_mul]
      _ ≤ (∑' m : ℕ, ‖a m‖ * ((m : ℝ) ^ r)⁻¹) * (N : ℝ) ^ r :=
          mul_le_mul_of_nonneg_right
            (ha_summable_r.sum_le_tsum (Finset.Icc 1 N) fun _ _ => by positivity)
            (Real.rpow_nonneg hNpos.le _)
  · intro z hz
    let f : ι → ℂ := fun v =>
      ∑ k ∈ Finset.Icc 1 n, b v k * ((q v ^ k : ℕ) : ℂ) ^ (-z)
    have hf_norm_le : ∀ v : ι, ‖f v‖ ≤ (n : ℝ) * (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
      intro v
      have hq1 : (1 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast (show 1 ≤ q v by have := hq_ge2 v; omega)
      have hqpos : (0 : ℝ) < (q v : ℝ) := by linarith
      calc ‖f v‖ ≤ ∑ k ∈ Finset.Icc 1 n, ‖b v k * ((q v ^ k : ℕ) : ℂ) ^ (-z)‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.Icc 1 n, (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hqkpos : (0 : ℝ) < ((q v ^ k : ℕ) : ℝ) := by
              exact_mod_cast pow_pos (show 0 < q v by have := hq_ge2 v; omega) k
            rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hqkpos,
              Complex.neg_re, Real.rpow_neg hqkpos.le]
            have hpow_ge : (q v : ℝ) ^ r ≤ ((q v ^ k : ℕ) : ℝ) ^ z.re := by
              rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
              refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
              have hzpos : 0 ≤ z.re := by linarith
              nlinarith
            have hinv : (((q v ^ k : ℕ) : ℝ) ^ z.re)⁻¹ ≤ ((q v : ℝ) ^ r)⁻¹ :=
              inv_anti₀ (Real.rpow_pos_of_pos hqpos _) hpow_ge
            calc ‖b v k‖ * (((q v ^ k : ℕ) : ℝ) ^ z.re)⁻¹
                ≤ (q v : ℝ) ^ (n ^ 2) * ((q v : ℝ) ^ r)⁻¹ :=
                  mul_le_mul (hb_bound v k hk) hinv (by positivity) (by positivity)
              _ = (q v : ℝ) ^ ((n ^ 2 : ℕ) : ℝ) * (q v : ℝ) ^ (-r) := by
                  rw [Real.rpow_natCast, Real.rpow_neg hqpos.le]
              _ = (q v : ℝ) ^ (((n ^ 2 : ℕ) : ℝ) + (-r)) := (Real.rpow_add hqpos _ _).symm
              _ = (q v : ℝ) ^ (-((n : ℝ) + 4)) := by
                  congr 1; dsimp [r]; push_cast; ring
        _ = (n : ℝ) * (q v : ℝ) ^ (-((n : ℝ) + 4)) := by simp
    have hf_small : ∀ v : ι, ‖f v‖ ≤ 1 / 2 := by
      intro v
      have hq2 : (2 : ℝ) ≤ (q v : ℝ) := by exact_mod_cast hq_ge2 v
      have hpow_ge : (2 : ℝ) ^ (n + 4) ≤ (q v : ℝ) ^ ((n : ℝ) + 4) := by
        rw [← Real.rpow_natCast]
        calc (2 : ℝ) ^ ((n + 4 : ℕ) : ℝ)
            ≤ (q v : ℝ) ^ ((n + 4 : ℕ) : ℝ) := Real.rpow_le_rpow (by norm_num) hq2 (by positivity)
          _ = (q v : ℝ) ^ ((n : ℝ) + 4) := by push_cast; rfl
      have h2n : (2 * n : ℝ) ≤ (2 : ℝ) ^ (n + 4) := by
        have hnat : 2 * n ≤ 2 ^ (n + 4) := by
          have h1 : n < 2 ^ n := Nat.lt_two_pow_self
          have h2 : 2 ^ (n + 4) = 16 * 2 ^ n := by rw [pow_add]; ring
          omega
        exact_mod_cast hnat
      calc ‖f v‖ ≤ (n : ℝ) * (q v : ℝ) ^ (-((n : ℝ) + 4)) := hf_norm_le v
        _ = (n : ℝ) / (q v : ℝ) ^ ((n : ℝ) + 4) := by
            rw [Real.rpow_neg (by linarith), div_eq_mul_inv]
        _ ≤ (n : ℝ) / (2 * n : ℝ) := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans h2n hpow_ge)
        _ = 1 / 2 := by
            have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            field_simp [hn0]
    have hf_summable : Summable fun v : ι => ‖f v‖ := by
      have hbase : Summable fun v : ι => (q v : ℝ) ^ (-((n : ℝ) + 4)) :=
        (summable_absNorm_rpow (K := K) ((n : ℝ) + 4) (by
          have : (0 : ℝ) ≤ (n : ℝ) := by positivity
          linarith)).comp_injective Subtype.val_injective
      exact (hbase.mul_left (n : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) hf_norm_le
    have hsp : Summable fun s : Finset ι => ∏ v ∈ s, f v :=
      (summable_finset_prod_of_summable_norm f hf_summable).of_norm
    have hmult : Multipliable fun v : ι => 1 + f v :=
      multipliable_one_add_of_summable_prod hsp
    have hne0 : (∏' v : ι, (1 + f v)) ≠ 0 :=
      tprod_one_add_ne_zero f hf_summable hf_small
    have hL_eq : partialLFunction K n S c z = (∏' v : ι, (1 + f v))⁻¹ := by
      unfold partialLFunction
      have hfac : (fun v : ι => localFactor n (q v) (c v.1) z) = fun v : ι => (1 + f v)⁻¹ := by
        funext v
        exact localFactor_eq_inv_one_add n (q v) (by have := hq_ge2 v; omega) (c v.1) (hnorm v.1 v.2).1 z
      change ∏' v : ι, localFactor n (q v) (c v.1) z = _
      rw [hfac]
      exact hmult.tprod_inv₀ hne0
    have hE_z_summable : Summable fun e : E => coeffE e * (normE e : ℂ) ^ (-z) := by
      have hE := hE_summable z.re hz.le
      refine (hE.congr fun e => ?_).of_norm
      have hpos : (0 : ℝ) < (normE e : ℝ) := by exact_mod_cast hnormE_pos e
      rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos,
        Complex.neg_re, Real.rpow_neg hpos.le]
    have hLS_eq : LSeries a z = ∑' s : Finset ι, ∏ v ∈ s, f v := by
      let F_term : E → ℂ := fun e => coeffE e * (normE e : ℂ) ^ (-z)
      have h1 : LSeries a z = ∑' m : ℕ, ∑' e : {e : E // normE e = m}, F_term e.1 := by
        unfold LSeries
        refine tsum_congr fun m => ?_
        by_cases hm : m = 0
        · subst hm
          have : IsEmpty {e : E // normE e = 0} := ⟨fun e => (hnormE_pos e.1).ne' e.2⟩
          simp [LSeries.term]
        · rw [LSeries.term_of_ne_zero hm]
          have hsub : Summable fun e : {e : E // normE e = m} => coeffE e.1 * (m : ℂ) ^ (-z) :=
            (hE_z_summable.subtype _).congr fun e => by
              change coeffE e.1 * (normE e.1 : ℂ) ^ (-z) = _
              rw [e.2]
          have hsub_c : Summable fun e : {e : E // normE e = m} => coeffE e.1 := by
            have hmz : (m : ℂ) ^ (-z) ≠ 0 :=
              Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm))
            refine (hsub.mul_right ((m : ℂ) ^ (-z))⁻¹).congr fun e => ?_
            rw [mul_assoc, mul_inv_cancel₀ hmz, mul_one]
          rw [div_eq_mul_inv, ← Complex.cpow_neg]
          change (∑' e : {e : E // normE e = m}, coeffE e.1) * (m : ℂ) ^ (-z) = _
          rw [← tsum_mul_right]
          exact tsum_congr fun e => by
            change coeffE e.1 * (m : ℂ) ^ (-z) = coeffE e.1 * (normE e.1 : ℂ) ^ (-z)
            rw [e.2]
      have hE_sig : Summable fun p : Σ m : ℕ, {e : E // normE e = m} => F_term p.2.1 :=
        hE_z_summable.comp_injective (Equiv.sigmaFiberEquiv normE).injective
      have h2 : (∑' m : ℕ, ∑' e : {e : E // normE e = m}, F_term e.1) = ∑' e : E, F_term e := by
        have h2a : (∑' p : Σ m : ℕ, {e : E // normE e = m}, F_term p.2.1) =
            ∑' m : ℕ, ∑' e : {e : E // normE e = m}, F_term e.1 :=
          hE_sig.tsum_sigma' (fun m => hE_z_summable.subtype _)
        rw [← h2a]
        exact (Equiv.sigmaFiberEquiv normE).tsum_eq F_term
      have h3 : (∑' e : E, F_term e) =
          ∑' s : Finset ι, ∑' κ : (s → Finset.Icc 1 n), F_term ⟨s, κ⟩ :=
        hE_z_summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable)
      have h4 : ∀ s : Finset ι,
          (∑' κ : (s → Finset.Icc 1 n), F_term ⟨s, κ⟩) = ∏ v ∈ s, f v := by
        intro s
        rw [tsum_fintype]
        have hterm : ∀ κ : (s → Finset.Icc 1 n),
            F_term ⟨s, κ⟩ =
              ∏ v : s, (b v.1 (κ v).1 * ((q v.1 ^ (κ v).1 : ℕ) : ℂ) ^ (-z)) := by
          intro κ
          have hprod_cpow : (normE ⟨s, κ⟩ : ℂ) ^ (-z) =
              ∏ v : s, ((q v.1 ^ (κ v).1 : ℕ) : ℂ) ^ (-z) := by
            have hgen : ∀ (T : Finset s),
                ((∏ v ∈ T, q v.1 ^ (κ v).1 : ℕ) : ℂ) ^ (-z) =
                  ∏ v ∈ T, ((q v.1 ^ (κ v).1 : ℕ) : ℂ) ^ (-z) := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp
              | insert v T hv ih =>
                rw [Finset.prod_insert hv, Finset.prod_insert hv, Nat.cast_mul,
                  ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
                  Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
                  Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
            simpa [normE] using hgen Finset.univ
          simp only [F_term, coeffE, hprod_cpow, ← Finset.prod_mul_distrib]
        simp_rw [hterm]
        rw [← Fintype.prod_sum (fun (v : s) (k : Finset.Icc 1 n) =>
          b v.1 k.1 * ((q v.1 ^ k.1 : ℕ) : ℂ) ^ (-z))]
        rw [← Finset.prod_coe_sort s f]
        refine Finset.prod_congr rfl fun v _ => ?_
        dsimp [f]
        rw [← Finset.sum_coe_sort (Finset.Icc 1 n)]
        rfl
      rw [h1, h2, h3]
      exact tsum_congr h4
    rw [hL_eq, hLS_eq, ← tprod_one_add hsp, inv_mul_cancel₀ hne0]
