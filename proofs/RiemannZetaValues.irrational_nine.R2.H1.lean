import OMAReductions.R_RiemannZetaValues_irrational_nine_R2
import Mathlib

-- Step RiemannZetaValues.irrational_nine.R2.H1
-- Credit: @benfavre

namespace OMA.Proof_RiemannZetaValues_irrational_nine_R2_H1

open Filter Topology MeasureTheory Set Finset

private lemma tendsto_pow_mul_neg_log_pow_zero (n j : ℕ) :
    Tendsto (fun u : ℝ => u ^ (n + 1) * (-Real.log u) ^ j) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => Real.exp (-(n + 1 : ℝ) * t) * t ^ j) atTop (𝓝 0) := by
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbase := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (tendsto_id.const_mul_atTop hpos)
    have hscaled := hbase.const_mul (((n : ℝ) + 1) ^ j)⁻¹
    rw [mul_zero] at hscaled
    refine hscaled.congr fun t => ?_
    simp only [Function.comp_apply, id_eq, mul_pow]
    have hpow_ne : ((n : ℝ) + 1) ^ j ≠ 0 := pow_ne_zero j hpos.ne'
    have hexp_eq : -(((n : ℝ) + 1) * t) = -(n + 1 : ℝ) * t := by ring
    rw [hexp_eq]
    field_simp [hpow_ne]
  have hlog : Tendsto (fun u : ℝ => -Real.log u) (𝓝[>] 0) atTop :=
    Filter.tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hcomp := h1.comp hlog
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
  simp only [Function.comp_apply]
  have hexp : Real.exp (-(n + 1 : ℝ) * (-Real.log u)) = u ^ (n + 1) := by
    have hmul : -(n + 1 : ℝ) * (-Real.log u) = ((n + 1 : ℕ) : ℝ) * Real.log u := by
      push_cast; ring
    rw [hmul, mul_comm, Real.exp_mul, Real.exp_log hu, Real.rpow_natCast]
  rw [hexp]

private noncomputable def antideriv (n k : ℕ) (u : ℝ) : ℝ :=
  u ^ (n + 1) * ∑ j ∈ range (k + 1),
    ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))) *
      (-Real.log u) ^ j

private lemma hasDerivAt_antideriv (n k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (antideriv n k) (u ^ n * (-Real.log u) ^ k) u := by
  have hu0 : u ≠ 0 := hu.ne'
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  let c : ℕ → ℝ := fun j =>
    (Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))
  have hterm : ∀ j : ℕ, HasDerivAt (fun x : ℝ => x ^ (n + 1) * (c j * (-Real.log x) ^ j))
      (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
        (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1))) u := by
    intro j
    have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * u ^ n) u := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) u
    have hlog : HasDerivAt (fun x : ℝ => -Real.log x) (-(u⁻¹)) u :=
      (Real.hasDerivAt_log hu0).neg
    have hlogpow : HasDerivAt (fun x : ℝ => (-Real.log x) ^ j)
        ((j : ℝ) * (-Real.log u) ^ (j - 1) * -(u⁻¹)) u :=
      hlog.pow j
    have hmul := hpow.mul (hlogpow.const_mul (c j))
    have hval : ((n : ℝ) + 1) * u ^ n * (c j * (-Real.log u) ^ j) +
        u ^ (n + 1) * (c j * ((j : ℝ) * (-Real.log u) ^ (j - 1) * -u⁻¹)) =
        c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)) := by
      cases j with
      | zero => simp; ring
      | succ m =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hupow : u ^ (n + 1) * u⁻¹ = u ^ n := by
          rw [pow_succ, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
        have h1 : u ^ (n + 1) * (c (m + 1) * (((m + 1 : ℕ) : ℝ) * (-Real.log u) ^ m * -u⁻¹)) =
            -(c (m + 1) * ((m + 1 : ℕ) : ℝ) * (u ^ (n + 1) * u⁻¹) * (-Real.log u) ^ m) := by ring
        rw [h1, hupow]
        ring
    rwa [hval] at hmul
  have hsum : HasDerivAt (fun x : ℝ => ∑ j ∈ range (k + 1),
      x ^ (n + 1) * (c j * (-Real.log x) ^ j))
      (∑ j ∈ range (k + 1),
        (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)))) u :=
    HasDerivAt.fun_sum fun j _ => hterm j
  have hfun_eq : (fun x : ℝ => ∑ j ∈ range (k + 1),
      x ^ (n + 1) * (c j * (-Real.log x) ^ j)) = antideriv n k := by
    ext x
    unfold antideriv
    rw [mul_sum]
  rw [hfun_eq] at hsum
  have hrel : ∀ j : ℕ, j < k →
      c (j + 1) * ((j + 1 : ℕ) : ℝ) = c j * ((n : ℝ) + 1) := by
    intro j hjk
    dsimp only [c]
    have hfac : (Nat.factorial (j + 1) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow_eq : ((n : ℝ) + 1) ^ (k + 1 - j) = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (k + 1 - (j + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    have hfj : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpk : ((n : ℝ) + 1) ^ (k + 1 - (j + 1)) ≠ 0 := pow_ne_zero _ hn1
    rw [hfac, hpow_eq]
    field_simp [hfj, hj1, hn1, hpk]
  have htel : (∑ j ∈ range (k + 1),
      (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
        (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1)))) =
      u ^ n * (-Real.log u) ^ k := by
    let g : ℕ → ℝ := fun j => c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j
    have hstep : ∀ j ∈ range (k + 1),
        (c j * ((n : ℝ) + 1) * u ^ n * (-Real.log u) ^ j -
          (if j = 0 then 0 else c j * (j : ℝ) * u ^ n * (-Real.log u) ^ (j - 1))) =
        g j - (if j = 0 then 0 else g (j - 1)) := by
      intro j hj
      cases j with
      | zero => simp [g]
      | succ m =>
        have hmk : m < k := by
          rw [Finset.mem_range] at hj; omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, g]
        rw [hrel m hmk]
    rw [sum_congr rfl hstep]
    have htele : ∀ m : ℕ, (∑ j ∈ range (m + 1), (g j - (if j = 0 then 0 else g (j - 1)))) = g m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih]
        simp
    rw [htele k]
    dsimp only [g, c]
    have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp only [Nat.add_sub_cancel_left, pow_one]
    field_simp [hfk, hn1]
  rwa [htel] at hsum

private lemma antideriv_one (n k : ℕ) :
    antideriv n k 1 = (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
  unfold antideriv
  rw [one_pow, one_mul, Real.log_one, neg_zero]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0
    rw [zero_pow hj0, mul_zero]
  · intro h0; exact absurd (mem_range.mpr (Nat.succ_pos k)) h0

private lemma tendsto_antideriv_zero (n k : ℕ) :
    Tendsto (antideriv n k) (𝓝[>] 0) (𝓝 0) := by
  have h : antideriv n k = fun u => ∑ j ∈ range (k + 1),
      ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j))) *
        (u ^ (n + 1) * (-Real.log u) ^ j) := by
    ext u
    unfold antideriv
    rw [mul_sum]
    refine sum_congr rfl fun j _ => by ring
  rw [h]
  have hzero : (0 : ℝ) = ∑ _j ∈ range (k + 1), (0 : ℝ) := by simp
  rw [hzero]
  refine tendsto_finsetSum _ fun j _ => ?_
  have ht := (tendsto_pow_mul_neg_log_pow_zero n j).const_mul
    ((Nat.factorial k : ℝ) / ((Nat.factorial j : ℝ) * ((n : ℝ) + 1) ^ (k + 1 - j)))
  simpa using ht

private lemma integral_Ioc_pow_mul_neg_log_pow (n k : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∫ u in Ioc a 1, u ^ n * (-Real.log u) ^ k = antideriv n k 1 - antideriv n k a := by
  rw [← intervalIntegral.integral_of_le ha1]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_
  · intro u hu
    rw [Set.uIcc_of_le ha1] at hu
    exact hasDerivAt_antideriv n k (lt_of_lt_of_le ha0 hu.1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ha1]
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    have hu0 : u ≠ 0 := (lt_of_lt_of_le ha0 hu.1).ne'
    exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu0).neg.pow k)

private lemma lintegral_pow_mul_neg_log_pow (n k : ℕ) :
    ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (u ^ n * (-Real.log u) ^ k) =
      ENNReal.ofReal ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1)) := by
  let f : ℝ → ℝ := fun u => u ^ n * (-Real.log u) ^ k
  let a : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have ha_pos : ∀ m : ℕ, 0 < a m := fun m => by dsimp [a]; positivity
  have ha_lt1 : ∀ m : ℕ, a m < 1 := fun m => by
    dsimp [a]
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ha_anti : Antitone a := by
    intro i j hij
    dsimp [a]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  let seq : ℕ → ℝ → ENNReal := fun m => (Ioc (a m) 1).indicator (fun u => ENNReal.ofReal (f u))
  have hmeas_seq : ∀ m : ℕ, Measurable (seq m) := by
    intro m
    refine Measurable.indicator ?_ measurableSet_Ioc
    exact ENNReal.measurable_ofReal.comp ((measurable_id.pow_const n).mul
      (Real.measurable_log.neg.pow_const k))
  have hmono_seq : Monotone seq := by
    intro i j hij u
    dsimp [seq]
    by_cases hu : u ∈ Ioc (a i) 1
    · have hu' : u ∈ Ioc (a j) 1 := ⟨lt_of_le_of_lt (ha_anti hij) hu.1, hu.2⟩
      simp [hu, hu']
    · simp [hu]
  have hsup_eq : ∀ᵐ u ∂volume, (⨆ m, seq m u) =
      (Ioc (0 : ℝ) 1).indicator (fun u => ENNReal.ofReal (f u)) u := by
    filter_upwards with u
    by_cases hu : u ∈ Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / u)
      have hmem_m : u ∈ Ioc (a m) 1 := by
        refine ⟨?_, hu.2⟩
        dsimp [a]
        rw [div_lt_iff₀ (by positivity)]
        have h1 : 1 < (m : ℝ) * u := (div_lt_iff₀ hu.1).mp hm
        nlinarith [hu.1]
      apply le_antisymm
      · refine iSup_le fun j => ?_
        dsimp [seq]
        by_cases hj : u ∈ Ioc (a j) 1
        · simp [hj]
        · simp [hj]
      · refine le_iSup_of_le m ?_
        simp [seq, hmem_m]
    · rw [Set.indicator_of_notMem hu]
      have hall : ∀ m : ℕ, seq m u = 0 := by
        intro m
        have hnot : u ∉ Ioc (a m) 1 := fun h => hu ⟨lt_trans (ha_pos m) h.1, h.2⟩
        simp [seq, hnot]
      simp [hall]
  have hIoo_eq : ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal (f u) =
      ∫⁻ u in Ioc (0 : ℝ) 1, ENNReal.ofReal (f u) :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  rw [hIoo_eq, ← lintegral_indicator measurableSet_Ioc, ← lintegral_congr_ae hsup_eq,
    lintegral_iSup hmeas_seq hmono_seq]
  have hval_m : ∀ m : ℕ, ∫⁻ u, seq m u = ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m)) := by
    intro m
    dsimp [seq]
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn f (Icc (a m) 1) := by
      intro u hu
      refine ContinuousAt.continuousWithinAt ?_
      have hu0 : u ≠ 0 := (lt_of_lt_of_le (ha_pos m) hu.1).ne'
      exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu0).neg.pow k)
    have hint : IntegrableOn f (Ioc (a m) 1) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have hnonneg : ∀ᵐ u ∂(volume.restrict (Ioc (a m) 1)), 0 ≤ f u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hpos : 0 < u := lt_trans (ha_pos m) hu.1
      exact mul_nonneg (pow_nonneg hpos.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hpos.le hu.2)) k)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
      integral_Ioc_pow_mul_neg_log_pow n k (ha_pos m) (ha_lt1 m).le]
  simp_rw [hval_m]
  have ha_tendsto : Tendsto a atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall ha_pos⟩
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2) |>.congr (fun m => by
      dsimp [a]; push_cast; ring_nf)
  have ht_real : Tendsto (fun m : ℕ => antideriv n k 1 - antideriv n k (a m)) atTop
      (𝓝 ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1))) := by
    have hsub := (tendsto_const_nhds (x := antideriv n k 1)).sub ((tendsto_antideriv_zero n k).comp ha_tendsto)
    simpa [antideriv_one] using hsub
  have ht_enn : Tendsto (fun m : ℕ => ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m)))
      atTop (𝓝 (ENNReal.ofReal ((Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1)))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_real
  have hmono_val : Monotone (fun m : ℕ => ENNReal.ofReal (antideriv n k 1 - antideriv n k (a m))) := by
    intro i j hij
    dsimp only
    rw [← hval_m i, ← hval_m j]
    exact lintegral_mono (hmono_seq hij)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) ht_enn

private lemma integrableOn_pow_mul_neg_log_pow (n k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * (-Real.log u) ^ k) (Ioo 0 1) volume := by
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact ((continuous_pow n).continuousAt).mul ((Real.continuousAt_log hu.1.ne').neg.pow k)
  · rw [HasFiniteIntegral]
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖u ^ n * (-Real.log u) ^ k‖ₑ = ENNReal.ofReal (u ^ n * (-Real.log u) ^ k) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn : 0 ≤ u ^ n * (-Real.log u) ^ k :=
        mul_nonneg (pow_nonneg hu.1.le n)
          (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
      rw [Real.enorm_eq_ofReal hnn]
    rw [lintegral_congr_ae hcongr, lintegral_pow_mul_neg_log_pow n k]
    exact ENNReal.ofReal_lt_top

private lemma integral_pow_mul_neg_log_pow (n k : ℕ) :
    ∫ u in Ioo (0 : ℝ) 1, u ^ n * (-Real.log u) ^ k =
      (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by
  have hint := integrableOn_pow_mul_neg_log_pow n k
  have hnonneg : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ u ^ n * (-Real.log u) ^ k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (pow_nonneg hu.1.le n)
      (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
  have h1 := ofReal_integral_eq_lintegral_ofReal hint hnonneg
  rw [lintegral_pow_mul_neg_log_pow n k] at h1
  have hpos1 : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, u ^ n * (-Real.log u) ^ k :=
    setIntegral_nonneg measurableSet_Ioo fun u hu =>
      mul_nonneg (pow_nonneg hu.1.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) k)
  have hpos2 : 0 ≤ (Nat.factorial k : ℝ) / ((n : ℝ) + 1) ^ (k + 1) := by positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hpos1 hpos2).mp h1

end OMA.Proof_RiemannZetaValues_irrational_nine_R2_H1

theorem OMA.solution : OMA.R_RiemannZetaValues_irrational_nine_R2.H1 := by
  unfold OMA.R_RiemannZetaValues_irrational_nine_R2.H1
  open MeasureTheory Set Filter Topology in
  let g : ℕ → ℝ → ℝ := fun n u => (-1 : ℝ) ^ n * (u ^ n * (-Real.log u) ^ 8)
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (g n) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    intro n
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    intro u hu
    refine ContinuousAt.continuousWithinAt ?_
    exact continuousAt_const.mul (((continuous_pow n).continuousAt).mul
      ((Real.continuousAt_log hu.1.ne').neg.pow 8))
  have hnorm_int : ∀ n : ℕ,
      ∫⁻ u in Ioo (0 : ℝ) 1, ‖g n u‖ₑ =
        ENNReal.ofReal ((Nat.factorial 8 : ℝ) / ((n : ℝ) + 1) ^ 9) := by
    intro n
    have hint := OMA.Proof_RiemannZetaValues_irrational_nine_R2_H1.integrableOn_pow_mul_neg_log_pow n 8
    have hval := OMA.Proof_RiemannZetaValues_irrational_nine_R2_H1.integral_pow_mul_neg_log_pow n 8
    have hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ u ^ n * (-Real.log u) ^ 8 := fun u hu =>
      mul_nonneg (pow_nonneg hu.1.le n)
        (pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) 8)
    have hcongr : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ‖g n u‖ₑ = ENNReal.ofReal (u ^ n * (-Real.log u) ^ 8) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hn0 : 0 ≤ u ^ n * (-Real.log u) ^ 8 := hnonneg u hu
      rw [Real.enorm_eq_ofReal_abs]
      congr 1
      simp only [g, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hn0]
    rw [lintegral_congr_ae hcongr, ← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hnonneg u hu)]
    simpa using congrArg ENNReal.ofReal hval
  have htsum_ne_top : (∑' n : ℕ, ∫⁻ u in Ioo (0 : ℝ) 1, ‖g n u‖ₑ) ≠ ⊤ := by
    simp_rw [hnorm_int]
    have hsum : Summable (fun n : ℕ => (Nat.factorial 8 : ℝ) / ((n : ℝ) + 1) ^ 9) := by
      have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 9)⁻¹) :=
        Real.summable_nat_pow_inv.2 (by decide)
      have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 9)⁻¹) :=
        (summable_nat_add_iff 1).2 h0
      refine (h1.mul_left (Nat.factorial 8 : ℝ)).congr fun n => ?_
      simp [div_eq_mul_inv]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have htsum_int : ∫ u in Ioo (0 : ℝ) 1, ∑' n : ℕ, g n u =
      ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, g n u :=
    integral_tsum hmeas htsum_ne_top
  have hpoint : ∀ u ∈ Ioo (0 : ℝ) 1,
      (∑' n : ℕ, g n u) = (-Real.log u) ^ 8 / (1 + u) := by
    intro u hu
    have hgeom : ∑' n : ℕ, (-u) ^ n = (1 - (-u))⁻¹ :=
      tsum_geometric_of_abs_lt_one (by rw [abs_neg, abs_of_pos hu.1]; exact hu.2)
    have hrewrite : (fun n : ℕ => g n u) = fun n => (-u) ^ n * (-Real.log u) ^ 8 := by
      ext n
      dsimp only [g]
      rw [neg_eq_neg_one_mul, mul_pow]
      ring
    rw [hrewrite, tsum_mul_right, hgeom]
    have hden : 1 - (-u) = 1 + u := by ring
    rw [hden, div_eq_inv_mul]
  have hint_eq : ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u) =
      ∑' n : ℕ, ∫ u in Ioo (0 : ℝ) 1, g n u := by
    rw [← htsum_int]
    exact setIntegral_congr_fun measurableSet_Ioo (fun u hu => (hpoint u hu).symm)
  rw [hint_eq, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  dsimp only [g]
  rw [integral_const_mul,
    OMA.Proof_RiemannZetaValues_irrational_nine_R2_H1.integral_pow_mul_neg_log_pow n 8]
  have hfac : (Nat.factorial 8 : ℝ) = 40320 := by norm_num
  rw [hfac]
  ring
