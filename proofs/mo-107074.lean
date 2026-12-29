import OMAStatements.S_mo_107074

open OMA.S_mo_107074
open scoped BigOperators ContDiff unitInterval
open Set Filter Topology MeasureTheory

namespace MO107074Disproof

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev M := UnitAddCircle × E 3

/-- Helper to build an `E 4` from 4 real coordinates. -/
def mkE4 (a b c d : ℝ) : E 4 :=
  WithLp.toLp 2 ![a, b, c, d]

/-- Helper to build an `E 3` from 3 real coordinates. -/
def mkE3 (a b c : ℝ) : E 3 :=
  WithLp.toLp 2 ![a, b, c]

@[simp] lemma mkE4_apply (a b c d : ℝ) (i : Fin 4) : (mkE4 a b c d) i = ![a, b, c, d] i := rfl
@[simp] lemma mkE3_apply (a b c : ℝ) (i : Fin 3) : (mkE3 a b c) i = ![a, b, c] i := rfl

lemma continuous_e4 (i : Fin 4) : Continuous (fun z : E 4 => z i) :=
  (EuclideanSpace.proj i).continuous

lemma continuous_e3 (i : Fin 3) : Continuous (fun v : E 3 => v i) :=
  (EuclideanSpace.proj i).continuous

lemma contDiff_e4 (i : Fin 4) : ContDiff ℝ ∞ (fun z : E 4 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma contDiff_e4_one (i : Fin 4) : ContDiff ℝ 1 (fun z : E 4 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

lemma hasFDerivAt_e4 (i : Fin 4) (z : E 4) :
    HasFDerivAt (fun w : E 4 => w i) (EuclideanSpace.proj (𝕜 := ℝ) i) z :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

lemma contDiffOn_mkE4 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {S : Set α} {f0 f1 f2 f3 : α → ℝ} {m : WithTop ℕ∞}
    (h0 : ContDiffOn ℝ m f0 S) (h1 : ContDiffOn ℝ m f1 S)
    (h2 : ContDiffOn ℝ m f2 S) (h3 : ContDiffOn ℝ m f3 S) :
    ContDiffOn ℝ m (fun z => mkE4 (f0 z) (f1 z) (f2 z) (f3 z)) S := by
  have hp : ContDiffOn ℝ m (fun z => ![f0 z, f1 z, f2 z, f3 z]) S := by
    rw [contDiffOn_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp_contDiffOn hp

lemma hasFDerivAt_mkE4 {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f0 f1 f2 f3 : α → ℝ} {f0' f1' f2' f3' : α →L[ℝ] ℝ} {z : α}
    (h0 : HasFDerivAt f0 f0' z) (h1 : HasFDerivAt f1 f1' z)
    (h2 : HasFDerivAt f2 f2' z) (h3 : HasFDerivAt f3 f3' z) :
    HasFDerivAt (fun x => mkE4 (f0 x) (f1 x) (f2 x) (f3 x))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![f0', f1', f2', f3'])) z := by
  have hp : HasFDerivAt (fun x => ![f0 x, f1 x, f2 x, f3 x])
      (ContinuousLinearMap.pi ![f0', f1', f2', f3']) z := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i <;> assumption
  exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp z hp

lemma continuousOn_mkE4 {α : Type*} [TopologicalSpace α]
    {S : Set α} {f0 f1 f2 f3 : α → ℝ}
    (h0 : ContinuousOn f0 S) (h1 : ContinuousOn f1 S)
    (h2 : ContinuousOn f2 S) (h3 : ContinuousOn f3 S) :
    ContinuousOn (fun z => mkE4 (f0 z) (f1 z) (f2 z) (f3 z)) S := by
  have hp : ContinuousOn (fun z => ![f0 z, f1 z, f2 z, f3 z]) S := by
    rw [continuousOn_pi]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp_continuousOn hp

lemma continuous_mkE3 {α : Type*} [TopologicalSpace α]
    {f0 f1 f2 : α → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2) :
    Continuous (fun z => mkE3 (f0 z) (f1 z) (f2 z)) := by
  have hp : Continuous (fun z => ![f0 z, f1 z, f2 z]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hp

/-! ### Section 1: Smooth radial cap function `capF` -/

noncomputable def capU (t : ℝ) : ℝ :=
  Real.smoothTransition (3 / 2 - t)

lemma capU_contDiff : ContDiff ℝ ∞ capU :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

lemma capU_eq_one {t : ℝ} (ht : t ≤ 1 / 2) : capU t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma capU_eq_zero {t : ℝ} (ht : 3 / 2 ≤ t) : capU t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma capU_nonneg (t : ℝ) : 0 ≤ capU t :=
  Real.smoothTransition.nonneg _

lemma capU_le_one (t : ℝ) : capU t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma capU_antitone : Antitone capU := by
  intro a b hab
  exact Real.smoothTransition.monotone (by linarith)

lemma deriv_capU_nonpos (t : ℝ) : deriv capU t ≤ 0 := by
  have hd : DifferentiableAt ℝ capU t := (capU_contDiff.differentiable (by simp)).differentiableAt
  have hsub : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx => ne_of_gt hx)
  have hlim : Tendsto (fun h : ℝ => (capU (t + h) - capU t) / h) (𝓝[>] 0) (𝓝 (deriv capU t)) := by
    have := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).mono_left hsub
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using this
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh' : 0 < h := hh
  have hle : capU (t + h) ≤ capU t := capU_antitone (by linarith)
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hh'.le

lemma smoothTransition_add_one_sub (x : ℝ) :
    Real.smoothTransition x + Real.smoothTransition (1 - x) = 1 := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  have hpos : 0 < expNegInvGlue x + expNegInvGlue (1 - x) :=
    Real.smoothTransition.pos_denom x
  rw [add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div]
  exact div_self hpos.ne'

lemma capU_symm (x : ℝ) : capU (1 + x) + capU (1 - x) = 1 := by
  unfold capU
  have h1 : (3 / 2 : ℝ) - (1 + x) = 1 / 2 - x := by ring
  have h2 : (3 / 2 : ℝ) - (1 - x) = 1 - (1 / 2 - x) := by ring
  rw [h1, h2]
  exact smoothTransition_add_one_sub (1 / 2 - x)

noncomputable def capF (r : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..r, capU t

lemma hasDerivAt_capF (r : ℝ) : HasDerivAt capF (capU r) r := by
  have hc : Continuous capU := capU_contDiff.continuous
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 r) (hc.stronglyMeasurableAtFilter volume (𝓝 r)) hc.continuousAt

lemma deriv_capF : deriv capF = capU := by
  ext r
  exact (hasDerivAt_capF r).deriv

lemma capF_contDiff : ContDiff ℝ ∞ capF := by
  have hd : Differentiable ℝ capF := fun r => (hasDerivAt_capF r).differentiableAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨hd, ?_⟩
  rw [deriv_capF]
  exact capU_contDiff

lemma capF_eq_self {r : ℝ} (hr : r ≤ 1 / 2) : capF r = r := by
  unfold capF
  have h : ∀ t ∈ Set.uIcc (0 : ℝ) r, capU t = 1 := by
    intro t ht
    apply capU_eq_one
    rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const]
  simp

lemma capF_three_halves : capF (3 / 2) = 1 := by
  unfold capF
  have hc : Continuous capU := capU_contDiff.continuous
  have hsplit : (∫ t in (0 : ℝ)..(3 / 2), capU t) =
      (∫ t in (0 : ℝ)..(1 / 2), capU t) + ∫ t in (1 / 2 : ℝ)..(3 / 2), capU t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  rw [hsplit]
  have h1 : (∫ t in (0 : ℝ)..(1 / 2), capU t) = 1 / 2 := capF_eq_self le_rfl
  have h2 : (∫ t in (1 / 2 : ℝ)..(3 / 2), capU t) = 1 / 2 := by
    have hshift : (∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 + x)) =
        ∫ t in (1 / 2 : ℝ)..(3 / 2), capU t := by
      have h' := intervalIntegral.integral_comp_add_left capU (1 : ℝ) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      convert h' using 2 <;> ring
    have hrev : (∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 - x)) =
        ∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 + x) := by
      have h' := intervalIntegral.integral_comp_neg (fun x => capU (1 + x)) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
      have hneg : (∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 - x)) =
          ∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 + -x) := by
        simp_rw [sub_eq_add_neg]
      rw [hneg, h']
      have ha : -(1 / 2 : ℝ) = -1 / 2 := by ring
      have hb : -(-1 / 2 : ℝ) = 1 / 2 := by ring
      rw [ha, hb]
    have hint1 : IntervalIntegrable (fun x : ℝ => capU (1 + x)) volume (-1 / 2) (1 / 2) :=
      (hc.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun x : ℝ => capU (1 - x)) volume (-1 / 2) (1 / 2) :=
      (hc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hsum : (∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 + x)) +
        (∫ x in (-1 / 2 : ℝ)..(1 / 2), capU (1 - x)) = 1 := by
      rw [← intervalIntegral.integral_add hint1 hint2]
      simp_rw [capU_symm]
      norm_num
    linarith
  linarith

lemma capF_eq_one {r : ℝ} (hr : 3 / 2 ≤ r) : capF r = 1 := by
  unfold capF
  have hc : Continuous capU := capU_contDiff.continuous
  have hsplit : (∫ t in (0 : ℝ)..r, capU t) =
      (∫ t in (0 : ℝ)..(3 / 2), capU t) + ∫ t in (3 / 2 : ℝ)..r, capU t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  rw [hsplit]
  have h1 : (∫ t in (0 : ℝ)..(3 / 2), capU t) = 1 := capF_three_halves
  have h2 : (∫ t in (3 / 2 : ℝ)..r, capU t) = 0 := by
    have hcongr : ∀ t ∈ Set.uIcc (3 / 2 : ℝ) r, capU t = 0 := by
      intro t ht
      apply capU_eq_zero
      rw [Set.uIcc_of_le hr] at ht
      exact ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith

lemma capF_pos {r : ℝ} (hr : 0 < r) : 0 < capF r := by
  by_cases h : r ≤ 1 / 2
  · rw [capF_eq_self h]; exact hr
  · push Not at h
    unfold capF
    have hc : Continuous capU := capU_contDiff.continuous
    have hsplit : (∫ t in (0 : ℝ)..r, capU t) =
        (∫ t in (0 : ℝ)..(1 / 2), capU t) + ∫ t in (1 / 2 : ℝ)..r, capU t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    rw [hsplit]
    have h1 : (∫ t in (0 : ℝ)..(1 / 2), capU t) = 1 / 2 := capF_eq_self le_rfl
    have h2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..r, capU t :=
      intervalIntegral.integral_nonneg h.le (fun t _ => capU_nonneg t)
    linarith

lemma capF_curv_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ -capF r * deriv capU r := by
  have h1 := capF_pos hr
  have h2 := deriv_capU_nonpos r
  nlinarith

/-! ### Section 2: Global Metric Bilinear Form & Charts on `M = UnitAddCircle × E 3` -/

noncomputable def GBilin (x y : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  if x ^ 2 + y ^ 2 = 0 then
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3
  else
    u 0 * v 0 +
    (x * u 1 + y * u 2) * (x * v 1 + y * v 2) / (x ^ 2 + y ^ 2) +
    (capF (Real.sqrt (x ^ 2 + y ^ 2))) ^ 2 / (x ^ 2 + y ^ 2) ^ 2 *
      (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) *
      (x * v 2 - y * v 1 + (x ^ 2 + y ^ 2) * v 0) +
    u 3 * v 3

lemma GBilin_eq_flat {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ 1 / 4) (u v : Fin 4 → ℝ) :
    GBilin x y u v =
      u 0 * v 0 + (u 1 - y * u 0) * (v 1 - y * v 0) +
      (u 2 + x * u 0) * (v 2 + x * v 0) + u 3 * v 3 := by
  unfold GBilin
  split_ifs with hz
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy; ring
  · have hr2_pos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have hsqrt : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    rw [capF_eq_self hsqrt, Real.sq_sqrt hr2_pos.le]
    field_simp [hr2_pos.ne']
    ring

lemma GBilin_sum_left {ι : Type*} (s : Finset ι) (x y : ℝ)
    (c : ι → ℝ) (u : ι → Fin 4 → ℝ) (v : Fin 4 → ℝ) :
    GBilin x y (fun k => ∑ i ∈ s, c i * u i k) v =
      ∑ i ∈ s, c i * GBilin x y (u i) v := by
  unfold GBilin
  split_ifs with hz
  · simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · have h1 : x * (∑ i ∈ s, c i * u i 1) + y * (∑ i ∈ s, c i * u i 2) =
        ∑ i ∈ s, c i * (x * u i 1 + y * u i 2) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h2 : x * (∑ i ∈ s, c i * u i 2) - y * (∑ i ∈ s, c i * u i 1) +
        (x ^ 2 + y ^ 2) * (∑ i ∈ s, c i * u i 0) =
        ∑ i ∈ s, c i * (x * u i 2 - y * u i 1 + (x ^ 2 + y ^ 2) * u i 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    dsimp only
    rw [h1, h2]
    simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring

lemma GBilin_comm (x y : ℝ) (u v : Fin 4 → ℝ) : GBilin x y u v = GBilin x y v u := by
  unfold GBilin
  split_ifs <;> ring

lemma GBilin_sum_right {ι : Type*} (s : Finset ι) (x y : ℝ)
    (u : Fin 4 → ℝ) (c : ι → ℝ) (v : ι → Fin 4 → ℝ) :
    GBilin x y u (fun k => ∑ i ∈ s, c i * v i k) =
      ∑ i ∈ s, c i * GBilin x y u (v i) := by
  rw [GBilin_comm, GBilin_sum_left]
  refine Finset.sum_congr rfl fun i _ => by rw [GBilin_comm]

lemma GBilin_self_ge_sq0 (x y : ℝ) (u : Fin 4 → ℝ) : u 0 ^ 2 ≤ GBilin x y u u := by
  unfold GBilin
  split_ifs with hz
  · nlinarith [sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  · have hr2 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have h1 : 0 ≤ (x * u 1 + y * u 2) * (x * u 1 + y * u 2) / (x ^ 2 + y ^ 2) :=
      div_nonneg (mul_self_nonneg _) hr2
    have h2 : 0 ≤ (capF (Real.sqrt (x ^ 2 + y ^ 2))) ^ 2 / (x ^ 2 + y ^ 2) ^ 2 *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) := by
      rw [mul_assoc]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_self_nonneg _)
    nlinarith [sq_nonneg (u 3)]

lemma GBilin_self_ge_sq3 (x y : ℝ) (u : Fin 4 → ℝ) : u 3 ^ 2 ≤ GBilin x y u u := by
  unfold GBilin
  split_ifs with hz
  · nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  · have hr2 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have h1 : 0 ≤ (x * u 1 + y * u 2) * (x * u 1 + y * u 2) / (x ^ 2 + y ^ 2) :=
      div_nonneg (mul_self_nonneg _) hr2
    have h2 : 0 ≤ (capF (Real.sqrt (x ^ 2 + y ^ 2))) ^ 2 / (x ^ 2 + y ^ 2) ^ 2 *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) := by
      rw [mul_assoc]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_self_nonneg _)
    nlinarith [sq_nonneg (u 0)]

lemma GBilin_self_ge_rad (x y : ℝ) (u : Fin 4 → ℝ) :
    (x * u 1 + y * u 2) ^ 2 / (x ^ 2 + y ^ 2 + 1) ≤ GBilin x y u u := by
  unfold GBilin
  split_ifs with hz
  · have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
    subst hx; subst hy
    simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  · have hr2_pos : 0 < x ^ 2 + y ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    have hdiv : (x * u 1 + y * u 2) ^ 2 / (x ^ 2 + y ^ 2 + 1) ≤
        (x * u 1 + y * u 2) ^ 2 / (x ^ 2 + y ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hr2_pos (by linarith)
    have h2 : 0 ≤ (capF (Real.sqrt (x ^ 2 + y ^ 2))) ^ 2 / (x ^ 2 + y ^ 2) ^ 2 *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) *
        (x * u 2 - y * u 1 + (x ^ 2 + y ^ 2) * u 0) := by
      rw [mul_assoc]
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_self_nonneg _)
    have hsq : (x * u 1 + y * u 2) * (x * u 1 + y * u 2) = (x * u 1 + y * u 2) ^ 2 := by ring
    rw [hsq]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 3)]

/-- Constant metric matrix for adapted charts on `N`. -/
def CMat : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![2, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 0, 0, 1]]

lemma CMat_isSymm : CMat.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [CMat]

lemma CMat_posDef : CMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [CMat, Matrix.conjTranspose], fun v hv => ?_⟩
  have hval : star v ⬝ᵥ CMat.mulVec v =
      v 0 ^ 2 + (v 0 + v 2) ^ 2 + v 1 ^ 2 + v 3 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, CMat]
    ring
  rw [hval]
  by_contra hle
  push Not at hle
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 3)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 3)]
  have h2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 3)]
  have h3 : v 3 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 0 + v 2), sq_nonneg (v 1), sq_nonneg (v 3)]
  apply hv
  ext i
  fin_cases i <;> simp [h0, h1, h2, h3]

/-! #### Circle base coordinate charts `sBase` & `sCoord` -/

noncomputable def sBase (c : Fin 2) : ℝ :=
  if c = 0 then -(1 / 2) else 0

lemma sBase_cover (s : UnitAddCircle) : ∃ c : Fin 2, s ≠ (sBase c : UnitAddCircle) := by
  by_cases h : s = (0 : UnitAddCircle)
  · refine ⟨0, ?_⟩
    rw [h]
    simp only [sBase, ↓reduceIte]
    intro heq
    have h0 : (0 : ℝ) ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by norm_num
    have h1 : (-(1 / 2) : ℝ) ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by norm_num
    have := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0 h1).mp (by simpa using heq)
    norm_num at this
  · exact ⟨1, by simpa [sBase] using h⟩

noncomputable def sCoord (c : Fin 2) (s : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) (sBase c) s).val

lemma sCoord_mem_Ioo {c : Fin 2} {s : UnitAddCircle} (hs : s ≠ (sBase c : UnitAddCircle)) :
    sCoord c s ∈ Ioo (sBase c) (sBase c + 1) := by
  have hmem := (AddCircle.equivIco (1 : ℝ) (sBase c) s).2
  refine ⟨lt_of_le_of_ne hmem.1 ?_, hmem.2⟩
  intro heq
  apply hs
  have hcoe : (sCoord c s : UnitAddCircle) = s := AddCircle.coe_equivIco
  rw [← hcoe, ← heq]

lemma sCoord_coe {c : Fin 2} {t : ℝ} (ht : t ∈ Ioo (sBase c) (sBase c + 1)) :
    sCoord c (t : UnitAddCircle) = t :=
  AddCircle.equivIco_coe_of_mem (Ioo_subset_Ico_self ht)

lemma coe_sCoord (c : Fin 2) (s : UnitAddCircle) :
    (sCoord c s : UnitAddCircle) = s :=
  AddCircle.coe_equivIco

lemma coe_ne_sBase {c : Fin 2} {t : ℝ} (ht : t ∈ Ioo (sBase c) (sBase c + 1)) :
    (t : UnitAddCircle) ≠ (sBase c : UnitAddCircle) := by
  intro heq
  have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self ht)
    (left_mem_Ico.mpr (by linarith : sBase c < sBase c + 1))).mp heq
  linarith [ht.1]

lemma continuousOn_sCoord (c : Fin 2) :
    ContinuousOn (sCoord c) {(sBase c : UnitAddCircle)}ᶜ := by
  intro s hs
  exact (continuousAt_subtype_val.comp (AddCircle.continuousAt_equivIco (1 : ℝ) (sBase c) hs)).continuousWithinAt

/-! #### 90-degree rotations for polar charts -/

def rotXY (d : Fin 4) (x y : ℝ) : ℝ × ℝ :=
  match d with
  | 0 => (x, y)
  | 1 => (y, -x)
  | 2 => (-x, -y)
  | 3 => (-y, x)

noncomputable def angOffset (d : Fin 4) : ℝ :=
  (d.val : ℝ) * (Real.pi / 2)

lemma rotXY_sq_sum (d : Fin 4) (x y : ℝ) :
    (rotXY d x y).1 ^ 2 + (rotXY d x y).2 ^ 2 = x ^ 2 + y ^ 2 := by
  fin_cases d <;> simp [rotXY] <;> ring

lemma rotXY_cover {x y : ℝ} (h : 0 < x ^ 2 + y ^ 2) :
    ∃ d : Fin 4, 0 < (rotXY d x y).1 := by
  by_cases hx : 0 < x
  · exact ⟨0, hx⟩
  · by_cases hy : 0 < y
    · exact ⟨1, hy⟩
    · by_cases hx' : x < 0
      · exact ⟨2, by simp [rotXY]; linarith⟩
      · have hx0 : x = 0 := by linarith
        have hy' : y < 0 := by
          have hne : y ≠ 0 := by
            intro hy0; subst hx0; subst hy0; norm_num at h
          exact lt_of_le_of_ne (le_of_not_gt hy) hne
        exact ⟨3, by simp [rotXY]; linarith⟩

lemma rotXY_polar_left_inv (d : Fin 4) {x y : ℝ} (hx : 0 < (rotXY d x y).1) :
    let r := Real.sqrt (x ^ 2 + y ^ 2)
    let φ := angOffset d + Real.arctan ((rotXY d x y).2 / (rotXY d x y).1)
    r * Real.cos φ = x ∧ r * Real.sin φ = y := by
  intro r φ
  have hbase : ∀ (a b : ℝ), 0 < a → a ^ 2 + b ^ 2 = x ^ 2 + y ^ 2 →
      r * Real.cos (Real.arctan (b / a)) = a ∧ r * Real.sin (Real.arctan (b / a)) = b := by
    intro a b ha hab
    have hsqrt_eq : Real.sqrt (1 + (b / a) ^ 2) = r / a := by
      have hsq : (r / a) ^ 2 = 1 + (b / a) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by positivity), ← hab]
        field_simp [ha.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) ha.le)]
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith [hab, sq_nonneg b])
    refine ⟨?_, ?_⟩
    · rw [Real.cos_arctan, hsqrt_eq]; field_simp [ha.ne', hr_pos.ne']
    · rw [Real.sin_arctan, hsqrt_eq]; field_simp [ha.ne', hr_pos.ne']
  fin_cases d
  · obtain ⟨hcos, hsin⟩ := hbase x y hx rfl
    have hφ : φ = Real.arctan (y / x) := by simp [φ, angOffset, rotXY]
    rw [hφ]; exact ⟨hcos, hsin⟩
  · obtain ⟨hcos, hsin⟩ := hbase y (-x) hx (by ring)
    have hφ : φ = Real.arctan (-x / y) + Real.pi / 2 := by simp [φ, angOffset, rotXY]; ring
    rw [hφ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg, hsin, hcos]
    exact ⟨by ring, rfl⟩
  · obtain ⟨hcos, hsin⟩ := hbase (-x) (-y) hx (by ring)
    have hφ : φ = Real.arctan (-y / -x) + Real.pi := by simp [φ, angOffset, rotXY]; ring
    rw [hφ, Real.cos_add_pi, Real.sin_add_pi, mul_neg, mul_neg, hcos, hsin]
    exact ⟨by ring, by ring⟩
  · obtain ⟨hcos, hsin⟩ := hbase (-y) x hx (by ring)
    have hφ : φ = Real.arctan (x / -y) + Real.pi + Real.pi / 2 := by simp [φ, angOffset, rotXY]; ring
    rw [hφ, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
      Real.sin_add_pi, Real.cos_add_pi, neg_neg, mul_neg, hsin, hcos]
    exact ⟨rfl, by ring⟩

lemma rotXY_polar_right_inv (d : Fin 4) {r φ : ℝ} (hr : 0 < r)
    (hφ : φ ∈ Ioo (angOffset d - Real.pi / 2) (angOffset d + Real.pi / 2)) :
    0 < (rotXY d (r * Real.cos φ) (r * Real.sin φ)).1 ∧
    angOffset d + Real.arctan
      ((rotXY d (r * Real.cos φ) (r * Real.sin φ)).2 /
       (rotXY d (r * Real.cos φ) (r * Real.sin φ)).1) = φ := by
  set t := φ - angOffset d
  have ht1 : -(Real.pi / 2) < t := by linarith [hφ.1]
  have ht2 : t < Real.pi / 2 := by linarith [hφ.2]
  have hcost : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨ht1, ht2⟩
  have hrot : rotXY d (r * Real.cos φ) (r * Real.sin φ) = (r * Real.cos t, r * Real.sin t) := by
    have hφeq : φ = t + angOffset d := by ring
    fin_cases d
    · have h0 : φ = t := by simp [t, angOffset]
      rw [h0]; rfl
    · have h1 : φ = t + Real.pi / 2 := by simp [t, angOffset]
      rw [h1]; simp only [rotXY, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ext <;> ring
    · have h2 : φ = t + Real.pi := by simp [t, angOffset]; ring
      rw [h2]; simp only [rotXY, Real.cos_add_pi, Real.sin_add_pi]; ext <;> ring
    · have h3 : φ = t + Real.pi + Real.pi / 2 := by simp [t, angOffset]; ring
      rw [h3]; simp only [rotXY, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
        Real.sin_add_pi, Real.cos_add_pi]; ext <;> ring
  rw [hrot]
  refine ⟨mul_pos hr hcost, ?_⟩
  have hdiv : r * Real.sin t / (r * Real.cos t) = Real.tan t := by
    rw [mul_div_mul_left _ _ hr.ne', Real.tan_eq_sin_div_cos]
  rw [hdiv, Real.arctan_tan ht1 ht2]
  ring

/-! #### Chart Specifications & `OpenPartialHomeomorph`s -/

inductive ChartId where
  | axis (c : Fin 2)
  | polar (c : Fin 2) (d : Fin 4)
  | adapt (c : Fin 2)
  deriving DecidableEq

def chartIdx : ℕ → ChartId
  | 0 => .axis 0
  | 1 => .axis 1
  | 2 => .polar 0 0
  | 3 => .polar 0 1
  | 4 => .polar 0 2
  | 5 => .polar 0 3
  | 6 => .polar 1 0
  | 7 => .polar 1 1
  | 8 => .polar 1 2
  | 9 => .polar 1 3
  | 10 => .adapt 0
  | 11 => .adapt 1
  | _ => .axis 0

def ChartId.sFin : ChartId → Fin 2
  | .axis c => c
  | .polar c _ => c
  | .adapt c => c

def chartSource : ChartId → Set M
  | .axis c => { p | p.1 ≠ (sBase c : UnitAddCircle) ∧ p.2 0 ^ 2 + p.2 1 ^ 2 < 1 / 4 }
  | .polar c d => { p | p.1 ≠ (sBase c : UnitAddCircle) ∧
      1 / 16 < p.2 0 ^ 2 + p.2 1 ^ 2 ∧ 0 < (rotXY d (p.2 0) (p.2 1)).1 }
  | .adapt c => { p | p.1 ≠ (sBase c : UnitAddCircle) ∧
      9 / 4 < p.2 0 ^ 2 + p.2 1 ^ 2 ∧ 0 < p.2 0 }

def chartTarget : ChartId → Set (E 4)
  | .axis c => { z | z 0 ∈ Ioo (sBase c) (sBase c + 1) ∧ z 1 ^ 2 + z 2 ^ 2 < 1 / 4 }
  | .polar c d => { z | z 0 ∈ Ioo (sBase c) (sBase c + 1) ∧ 1 / 4 < z 1 ∧
      z 2 - z 0 ∈ Ioo (angOffset d - Real.pi / 2) (angOffset d + Real.pi / 2) }
  | .adapt c => { z | z 0 ∈ Ioo (sBase c) (sBase c + 1) ∧ 3 / 2 - 4 < z 1 ∧
      z 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) }

noncomputable def liftFwd : ChartId → E 4 → E 4
  | .axis _, z =>
    mkE4 (z 0) (z 1 * Real.cos (z 0) - z 2 * Real.sin (z 0))
      (z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) (z 3)
  | .polar _ d, z =>
    let xy := rotXY d (z 1) (z 2)
    mkE4 (z 0) (Real.sqrt (z 1 ^ 2 + z 2 ^ 2))
      (angOffset d + Real.arctan (xy.2 / xy.1) + z 0) (z 3)
  | .adapt _, z =>
    mkE4 (z 0) (Real.sqrt (z 1 ^ 2 + z 2 ^ 2) - 4) (Real.arctan (z 2 / z 1)) (z 3)

noncomputable def liftInv : ChartId → E 4 → E 4
  | .axis _, z =>
    mkE4 (z 0) (z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0))
      (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) (z 3)
  | .polar _ _, z =>
    mkE4 (z 0) (z 1 * Real.cos (z 2 - z 0)) (z 1 * Real.sin (z 2 - z 0)) (z 3)
  | .adapt _, z =>
    mkE4 (z 0) ((z 1 + 4) * Real.cos (z 2)) ((z 1 + 4) * Real.sin (z 2)) (z 3)

def projM (z : E 4) : M :=
  ((z 0 : UnitAddCircle), mkE3 (z 1) (z 2) (z 3))

noncomputable def chartJunk : ChartId → E 4
  | .axis _ => mkE4 10 0 0 0
  | .polar _ _ => mkE4 0 0 0 0
  | .adapt _ => mkE4 0 (-10) 0 0

lemma chartJunk_not_mem_target (id : ChartId) : chartJunk id ∉ chartTarget id := by
  cases id with
  | axis c =>
    intro h
    have h1 := h.1.2
    fin_cases c <;> simp [chartJunk, sBase] at h1 <;> norm_num at h1
  | polar c d =>
    intro h
    have h1 := h.2.1
    simp [chartJunk] at h1
    norm_num at h1
  | adapt c =>
    intro h
    have h1 := h.2.1
    simp [chartJunk] at h1
    norm_num at h1

open Classical in
noncomputable def chartToFun (id : ChartId) (p : M) : E 4 :=
  if p ∈ chartSource id then
    liftFwd id (mkE4 (sCoord id.sFin p.1) (p.2 0) (p.2 1) (p.2 2))
  else
    chartJunk id

noncomputable def chartInvFun (id : ChartId) (z : E 4) : M :=
  projM (liftInv id z)

lemma chartSource_isOpen (id : ChartId) : IsOpen (chartSource id) := by
  have hc0 : Continuous (fun p : M => p.2 0) := (continuous_e3 0).comp continuous_snd
  have hc1 : Continuous (fun p : M => p.2 1) := (continuous_e3 1).comp continuous_snd
  cases id with
  | axis c =>
    refine IsOpen.inter ?_ ?_
    · exact isOpen_compl_singleton.preimage continuous_fst
    · exact isOpen_lt ((hc0.pow 2).add (hc1.pow 2)) continuous_const
  | polar c d =>
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_compl_singleton.preimage continuous_fst
    · exact isOpen_lt continuous_const ((hc0.pow 2).add (hc1.pow 2))
    · fin_cases d
      · exact isOpen_lt continuous_const hc0
      · exact isOpen_lt continuous_const hc1
      · exact isOpen_lt continuous_const hc0.neg
      · exact isOpen_lt continuous_const hc1.neg
  | adapt c =>
    refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
    · exact isOpen_compl_singleton.preimage continuous_fst
    · exact isOpen_lt continuous_const ((hc0.pow 2).add (hc1.pow 2))
    · exact isOpen_lt continuous_const hc0

lemma chartTarget_isOpen (id : ChartId) : IsOpen (chartTarget id) := by
  have h0 : Continuous (fun z : E 4 => z 0) := continuous_e4 0
  have h1 : Continuous (fun z : E 4 => z 1) := continuous_e4 1
  have h2 : Continuous (fun z : E 4 => z 2) := continuous_e4 2
  cases id with
  | axis c =>
    exact (isOpen_Ioo.preimage h0).inter (isOpen_lt ((h1.pow 2).add (h2.pow 2)) continuous_const)
  | polar c d =>
    exact (isOpen_Ioo.preimage h0).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_Ioo.preimage (h2.sub h0)))
  | adapt c =>
    exact (isOpen_Ioo.preimage h0).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_Ioo.preimage h2))

lemma chart_map_source (id : ChartId) {p : M} (hp : p ∈ chartSource id) :
    chartToFun id p ∈ chartTarget id := by
  simp only [chartToFun, if_pos hp]
  cases id with
  | axis c =>
    refine ⟨by simpa [liftFwd, ChartId.sFin] using sCoord_mem_Ioo hp.1, ?_⟩
    simp only [liftFwd, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, ChartId.sFin]
    have hc := Real.cos_sq_add_sin_sq (sCoord c p.1)
    nlinarith [hp.2]
  | polar c d =>
    refine ⟨by simpa [liftFwd, ChartId.sFin] using sCoord_mem_Ioo hp.1, ?_, ?_⟩
    · simp only [liftFwd, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [Real.lt_sqrt (by norm_num)]
      linarith [hp.2.1]
    · simp only [liftFwd, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_right]
      have h1 := Real.neg_pi_div_two_lt_arctan ((rotXY d (p.2 0) (p.2 1)).2 / (rotXY d (p.2 0) (p.2 1)).1)
      have h2 := Real.arctan_lt_pi_div_two ((rotXY d (p.2 0) (p.2 1)).2 / (rotXY d (p.2 0) (p.2 1)).1)
      exact ⟨by linarith, by linarith⟩
  | adapt c =>
    refine ⟨by simpa [liftFwd, ChartId.sFin] using sCoord_mem_Ioo hp.1, ?_, ?_⟩
    · simp only [liftFwd, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have : (3 / 2 : ℝ) < Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2) := by
        rw [Real.lt_sqrt (by norm_num)]
        linarith [hp.2.1]
      linarith
    · simp only [liftFwd, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

lemma chart_map_target (id : ChartId) {z : E 4} (hz : z ∈ chartTarget id) :
    chartInvFun id z ∈ chartSource id := by
  cases id with
  | axis c =>
    refine ⟨coe_ne_sBase hz.1, ?_⟩
    simp only [chartInvFun, projM, liftInv, mkE3_apply, mkE4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hc := Real.cos_sq_add_sin_sq (z 0)
    nlinarith [hz.2]
  | polar c d =>
    refine ⟨coe_ne_sBase hz.1, ?_, ?_⟩
    · simp only [chartInvFun, projM, liftInv, mkE3_apply, mkE4_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hc := Real.cos_sq_add_sin_sq (z 2 - z 0)
      have hsq : (z 1 * Real.cos (z 2 - z 0)) ^ 2 + (z 1 * Real.sin (z 2 - z 0)) ^ 2 = z 1 ^ 2 := by
        nlinarith
      rw [hsq]
      nlinarith [hz.2.1]
    · simp only [chartInvFun, projM, liftInv, mkE3_apply, mkE4_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact (rotXY_polar_right_inv d (by linarith [hz.2.1]) hz.2.2).1
  | adapt c =>
    refine ⟨coe_ne_sBase hz.1, ?_, ?_⟩
    · simp only [chartInvFun, projM, liftInv, mkE3_apply, mkE4_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hc := Real.cos_sq_add_sin_sq (z 2)
      have hsq : ((z 1 + 4) * Real.cos (z 2)) ^ 2 + ((z 1 + 4) * Real.sin (z 2)) ^ 2 = (z 1 + 4) ^ 2 := by
        nlinarith
      rw [hsq]
      nlinarith [hz.2.1]
    · simp only [chartInvFun, projM, liftInv, mkE3_apply, mkE4_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact mul_pos (by linarith [hz.2.1]) (Real.cos_pos_of_mem_Ioo hz.2.2)

lemma chart_left_inv (id : ChartId) {p : M} (hp : p ∈ chartSource id) :
    chartInvFun id (chartToFun id p) = p := by
  simp only [chartToFun, if_pos hp]
  cases id with
  | axis c =>
    rcases p with ⟨s, v⟩
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine Prod.ext (coe_sCoord c s) ?_
    ext i
    have hc := Real.cos_sq_add_sin_sq (sCoord c s)
    fin_cases i
    · change (v 0 * Real.cos (sCoord c s) - v 1 * Real.sin (sCoord c s)) * Real.cos (sCoord c s) +
        (v 0 * Real.sin (sCoord c s) + v 1 * Real.cos (sCoord c s)) * Real.sin (sCoord c s) = v 0
      calc _ = v 0 * (Real.cos (sCoord c s) ^ 2 + Real.sin (sCoord c s) ^ 2) := by ring
        _ = v 0 := by rw [hc, mul_one]
    · change -(v 0 * Real.cos (sCoord c s) - v 1 * Real.sin (sCoord c s)) * Real.sin (sCoord c s) +
        (v 0 * Real.sin (sCoord c s) + v 1 * Real.cos (sCoord c s)) * Real.cos (sCoord c s) = v 1
      calc _ = v 1 * (Real.cos (sCoord c s) ^ 2 + Real.sin (sCoord c s) ^ 2) := by ring
        _ = v 1 := by rw [hc, mul_one]
    · rfl
  | polar c d =>
    rcases p with ⟨s, v⟩
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, add_sub_cancel_right]
    refine Prod.ext (coe_sCoord c s) ?_
    obtain ⟨hx, hy⟩ := rotXY_polar_left_inv d hp.2.2
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · rfl
  | adapt c =>
    rcases p with ⟨s, v⟩
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, sub_add_cancel]
    refine Prod.ext (coe_sCoord c s) ?_
    obtain ⟨hx, hy⟩ := rotXY_polar_left_inv 0 (by simpa [rotXY] using hp.2.2)
    simp only [rotXY, angOffset, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add] at hx hy
    ext i
    fin_cases i
    · exact hx
    · exact hy
    · rfl

lemma chart_right_inv (id : ChartId) {z : E 4} (hz : z ∈ chartTarget id) :
    chartToFun id (chartInvFun id z) = z := by
  have hm := chart_map_target id hz
  simp only [chartToFun, if_pos hm]
  cases id with
  | axis c =>
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply, mkE3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [sCoord_coe hz.1]
    ext i
    have hc := Real.cos_sq_add_sin_sq (z 0)
    fin_cases i
    · rfl
    · change (z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0)) * Real.cos (z 0) -
        (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) * Real.sin (z 0) = z 1
      calc _ = z 1 * (Real.cos (z 0) ^ 2 + Real.sin (z 0) ^ 2) := by ring
        _ = z 1 := by rw [hc, mul_one]
    · change (z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0)) * Real.sin (z 0) +
        (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) * Real.cos (z 0) = z 2
      calc _ = z 2 * (Real.cos (z 0) ^ 2 + Real.sin (z 0) ^ 2) := by ring
        _ = z 2 := by rw [hc, mul_one]
    · rfl
  | polar c d =>
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply, mkE3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [sCoord_coe hz.1]
    have hr : 0 < z 1 := by linarith [hz.2.1]
    have hsq : (z 1 * Real.cos (z 2 - z 0)) ^ 2 + (z 1 * Real.sin (z 2 - z 0)) ^ 2 = z 1 ^ 2 := by
      have hc := Real.cos_sq_add_sin_sq (z 2 - z 0)
      nlinarith
    have hang := (rotXY_polar_right_inv d hr hz.2.2).2
    ext i
    fin_cases i
    · rfl
    · change Real.sqrt ((z 1 * Real.cos (z 2 - z 0)) ^ 2 + (z 1 * Real.sin (z 2 - z 0)) ^ 2) = z 1
      rw [hsq, Real.sqrt_sq hr.le]
    · change angOffset d + Real.arctan
        ((rotXY d (z 1 * Real.cos (z 2 - z 0)) (z 1 * Real.sin (z 2 - z 0))).2 /
         (rotXY d (z 1 * Real.cos (z 2 - z 0)) (z 1 * Real.sin (z 2 - z 0))).1) + z 0 = z 2
      rw [hang]; ring
    · rfl
  | adapt c =>
    simp only [chartInvFun, projM, liftInv, liftFwd, ChartId.sFin, mkE4_apply, mkE3_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    rw [sCoord_coe hz.1]
    have hr : 0 < z 1 + 4 := by linarith [hz.2.1]
    have hsq : ((z 1 + 4) * Real.cos (z 2)) ^ 2 + ((z 1 + 4) * Real.sin (z 2)) ^ 2 = (z 1 + 4) ^ 2 := by
      have hc := Real.cos_sq_add_sin_sq (z 2)
      nlinarith
    have hang := (rotXY_polar_right_inv 0 hr (by simpa [angOffset] using hz.2.2)).2
    simp only [rotXY, angOffset, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add] at hang
    ext i
    fin_cases i
    · rfl
    · change Real.sqrt (((z 1 + 4) * Real.cos (z 2)) ^ 2 + ((z 1 + 4) * Real.sin (z 2)) ^ 2) - 4 = z 1
      rw [hsq, Real.sqrt_sq hr.le]; ring
    · change Real.arctan (((z 1 + 4) * Real.sin (z 2)) / ((z 1 + 4) * Real.cos (z 2))) = z 2
      exact hang
    · rfl

lemma chartToFun_continuousOn (id : ChartId) :
    ContinuousOn (chartToFun id) (chartSource id) := by
  have hcongr : EqOn (chartToFun id)
      (fun p => liftFwd id (mkE4 (sCoord id.sFin p.1) (p.2 0) (p.2 1) (p.2 2)))
      (chartSource id) := fun p hp => by simp [chartToFun, hp]
  refine ContinuousOn.congr ?_ hcongr
  have hs : ContinuousOn (fun p : M => sCoord id.sFin p.1) (chartSource id) := by
    refine (continuousOn_sCoord id.sFin).comp continuous_fst.continuousOn ?_
    intro p hp
    cases id <;> exact hp.1
  have hx : ContinuousOn (fun p : M => p.2 0) (chartSource id) :=
    ((continuous_e3 0).comp continuous_snd).continuousOn
  have hy : ContinuousOn (fun p : M => p.2 1) (chartSource id) :=
    ((continuous_e3 1).comp continuous_snd).continuousOn
  have hw : ContinuousOn (fun p : M => p.2 2) (chartSource id) :=
    ((continuous_e3 2).comp continuous_snd).continuousOn
  cases id with
  | axis c =>
    refine continuousOn_mkE4 hs ?_ ?_ hw
    · exact (hx.mul (Real.continuous_cos.comp_continuousOn hs)).sub
        (hy.mul (Real.continuous_sin.comp_continuousOn hs))
    · exact (hx.mul (Real.continuous_sin.comp_continuousOn hs)).add
        (hy.mul (Real.continuous_cos.comp_continuousOn hs))
  | polar c d =>
    refine continuousOn_mkE4 hs ?_ ?_ hw
    · exact Real.continuous_sqrt.comp_continuousOn ((hx.pow 2).add (hy.pow 2))
    · have hrot1 : ContinuousOn (fun p : M => (rotXY d (p.2 0) (p.2 1)).1) (chartSource (.polar c d)) := by
        fin_cases d
        · exact hx
        · exact hy
        · exact hx.neg
        · exact hy.neg
      have hrot2 : ContinuousOn (fun p : M => (rotXY d (p.2 0) (p.2 1)).2) (chartSource (.polar c d)) := by
        fin_cases d
        · exact hy
        · exact hx.neg
        · exact hy.neg
        · exact hx
      have hne : ∀ p ∈ chartSource (.polar c d), (rotXY d (p.2 0) (p.2 1)).1 ≠ 0 :=
        fun p hp => hp.2.2.ne'
      exact (continuousOn_const.add (Real.continuous_arctan.comp_continuousOn (hrot2.div hrot1 hne))).add hs
  | adapt c =>
    refine continuousOn_mkE4 hs ?_ ?_ hw
    · exact (Real.continuous_sqrt.comp_continuousOn ((hx.pow 2).add (hy.pow 2))).sub continuousOn_const
    · have hne : ∀ p ∈ chartSource (.adapt c), p.2 0 ≠ 0 := fun p hp => hp.2.2.ne'
      exact Real.continuous_arctan.comp_continuousOn (hy.div hx hne)

lemma chartInvFun_continuousOn (id : ChartId) :
    ContinuousOn (chartInvFun id) (chartTarget id) := by
  have h0 : Continuous (fun z : E 4 => z 0) := continuous_e4 0
  have h1 : Continuous (fun z : E 4 => z 1) := continuous_e4 1
  have h2 : Continuous (fun z : E 4 => z 2) := continuous_e4 2
  have h3 : Continuous (fun z : E 4 => z 3) := continuous_e4 3
  have hs : Continuous (fun z : E 4 => (z 0 : UnitAddCircle)) :=
    (AddCircle.continuous_mk' 1).comp h0
  cases id with
  | axis _ =>
    refine (hs.prodMk (continuous_mkE3
      ((h1.mul (Real.continuous_cos.comp h0)).add (h2.mul (Real.continuous_sin.comp h0)))
      ((h1.neg.mul (Real.continuous_sin.comp h0)).add (h2.mul (Real.continuous_cos.comp h0)))
      h3)).continuousOn
  | polar _ _ =>
    refine (hs.prodMk (continuous_mkE3
      (h1.mul (Real.continuous_cos.comp (h2.sub h0)))
      (h1.mul (Real.continuous_sin.comp (h2.sub h0)))
      h3)).continuousOn
  | adapt _ =>
    refine (hs.prodMk (continuous_mkE3
      ((h1.add continuous_const).mul (Real.continuous_cos.comp h2))
      ((h1.add continuous_const).mul (Real.continuous_sin.comp h2))
      h3)).continuousOn

noncomputable def mkChart (id : ChartId) : OpenPartialHomeomorph M (E 4) where
  toFun := chartToFun id
  invFun := chartInvFun id
  source := chartSource id
  target := chartTarget id
  map_source' := fun _ hp => chart_map_source id hp
  map_target' := fun _ hz => chart_map_target id hz
  left_inv' := fun _ hp => chart_left_inv id hp
  right_inv' := fun _ hz => chart_right_inv id hz
  open_source := chartSource_isOpen id
  open_target := chartTarget_isOpen id
  continuousOn_toFun := chartToFun_continuousOn id
  continuousOn_invFun := chartInvFun_continuousOn id

lemma mkChart_mem_target_iff (id : ChartId) (p : M) :
    mkChart id p ∈ (mkChart id).target ↔ p ∈ (mkChart id).source := by
  constructor
  · intro h
    by_contra hp
    have hp' : p ∉ chartSource id := hp
    have heq : mkChart id p = chartJunk id := by
      change chartToFun id p = chartJunk id
      simp [chartToFun, hp']
    rw [heq] at h
    exact chartJunk_not_mem_target id h
  · exact (mkChart id).map_source

/-! #### Smoothness of `liftInv`, `liftFwd`, and Universal `transSmooth` + `g_compat` -/

lemma liftInv_contDiff (id : ChartId) : ContDiff ℝ ∞ (liftInv id) := by
  rw [← contDiffOn_univ]
  have hp0 : ContDiffOn ℝ ∞ (fun z : E 4 => z 0) univ := (contDiff_e4 0).contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun z : E 4 => z 1) univ := (contDiff_e4 1).contDiffOn
  have hp2 : ContDiffOn ℝ ∞ (fun z : E 4 => z 2) univ := (contDiff_e4 2).contDiffOn
  have hp3 : ContDiffOn ℝ ∞ (fun z : E 4 => z 3) univ := (contDiff_e4 3).contDiffOn
  cases id with
  | axis _ =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact (hp1.mul (Real.contDiff_cos.comp_contDiffOn hp0)).add
        (hp2.mul (Real.contDiff_sin.comp_contDiffOn hp0))
    · exact (hp1.neg.mul (Real.contDiff_sin.comp_contDiffOn hp0)).add
        (hp2.mul (Real.contDiff_cos.comp_contDiffOn hp0))
  | polar _ _ =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact hp1.mul (Real.contDiff_cos.comp_contDiffOn (hp2.sub hp0))
    · exact hp1.mul (Real.contDiff_sin.comp_contDiffOn (hp2.sub hp0))
  | adapt _ =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact (hp1.add contDiffOn_const).mul (Real.contDiff_cos.comp_contDiffOn hp2)
    · exact (hp1.add contDiffOn_const).mul (Real.contDiff_sin.comp_contDiffOn hp2)

def liftDomain : ChartId → Set (E 4)
  | .axis _ => univ
  | .polar _ d => { z | 1 / 16 < z 1 ^ 2 + z 2 ^ 2 ∧ 0 < (rotXY d (z 1) (z 2)).1 }
  | .adapt _ => { z | 9 / 4 < z 1 ^ 2 + z 2 ^ 2 ∧ 0 < z 1 }

lemma liftDomain_isOpen (id : ChartId) : IsOpen (liftDomain id) := by
  have h1 : Continuous (fun z : E 4 => z 1) := continuous_e4 1
  have h2 : Continuous (fun z : E 4 => z 2) := continuous_e4 2
  cases id with
  | axis _ => exact isOpen_univ
  | polar _ d =>
    refine (isOpen_lt continuous_const ((h1.pow 2).add (h2.pow 2))).inter ?_
    fin_cases d
    · exact isOpen_lt continuous_const h1
    · exact isOpen_lt continuous_const h2
    · exact isOpen_lt continuous_const h1.neg
    · exact isOpen_lt continuous_const h2.neg
  | adapt _ =>
    exact (isOpen_lt continuous_const ((h1.pow 2).add (h2.pow 2))).inter (isOpen_lt continuous_const h1)

lemma liftFwd_contDiffOn (id : ChartId) : ContDiffOn ℝ ∞ (liftFwd id) (liftDomain id) := by
  have hp0 : ContDiffOn ℝ ∞ (fun z : E 4 => z 0) (liftDomain id) := (contDiff_e4 0).contDiffOn
  have hp1 : ContDiffOn ℝ ∞ (fun z : E 4 => z 1) (liftDomain id) := (contDiff_e4 1).contDiffOn
  have hp2 : ContDiffOn ℝ ∞ (fun z : E 4 => z 2) (liftDomain id) := (contDiff_e4 2).contDiffOn
  have hp3 : ContDiffOn ℝ ∞ (fun z : E 4 => z 3) (liftDomain id) := (contDiff_e4 3).contDiffOn
  cases id with
  | axis _ =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact (hp1.mul (Real.contDiff_cos.comp_contDiffOn hp0)).sub
        (hp2.mul (Real.contDiff_sin.comp_contDiffOn hp0))
    · exact (hp1.mul (Real.contDiff_sin.comp_contDiffOn hp0)).add
        (hp2.mul (Real.contDiff_cos.comp_contDiffOn hp0))
  | polar c d =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact ((hp1.pow 2).add (hp2.pow 2)).sqrt (fun z hz => by linarith [hz.1])
    · have hrot1 : ContDiffOn ℝ ∞ (fun z : E 4 => (rotXY d (z 1) (z 2)).1) (liftDomain (.polar c d)) := by
        fin_cases d
        · exact hp1
        · exact hp2
        · exact hp1.neg
        · exact hp2.neg
      have hrot2 : ContDiffOn ℝ ∞ (fun z : E 4 => (rotXY d (z 1) (z 2)).2) (liftDomain (.polar c d)) := by
        fin_cases d
        · exact hp2
        · exact hp1.neg
        · exact hp2.neg
        · exact hp1
      exact (contDiffOn_const.add
        (Real.contDiff_arctan.comp_contDiffOn (hrot2.div hrot1 (fun z hz => hz.2.ne')))).add hp0
  | adapt _ =>
    refine contDiffOn_mkE4 hp0 ?_ ?_ hp3
    · exact (((hp1.pow 2).add (hp2.pow 2)).sqrt (fun z hz => by linarith [hz.1])).sub contDiffOn_const
    · exact Real.contDiff_arctan.comp_contDiffOn (hp2.div hp1 (fun z hz => hz.2.ne'))

def shiftS (k : ℤ) (z : E 4) : E 4 :=
  mkE4 (z 0 + k) (z 1) (z 2) (z 3)

lemma shiftS_contDiff (k : ℤ) : ContDiff ℝ ∞ (shiftS k) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_mkE4
    ((contDiff_e4 0).contDiffOn.add contDiffOn_const)
    (contDiff_e4 1).contDiffOn
    (contDiff_e4 2).contDiffOn
    (contDiff_e4 3).contDiffOn

lemma fderiv_shiftS (k : ℤ) (z : E 4) :
    fderiv ℝ (shiftS k) z = ContinuousLinearMap.id ℝ (E 4) := by
  have heq : shiftS k = fun w => w + mkE4 (k : ℝ) 0 0 0 := by
    ext w i
    fin_cases i <;> simp [shiftS]
  rw [heq]
  exact (hasFDerivAt_id z |>.add_const (mkE4 (k : ℝ) 0 0 0)).fderiv

lemma trans_eventuallyEq (id1 id2 : ChartId) {z : E 4}
    (hz : z ∈ (mkChart id1).target) (hm : (mkChart id1).symm z ∈ (mkChart id2).source) :
    ∃ k : ℤ,
      (fun w => mkChart id2 ((mkChart id1).symm w)) =ᶠ[𝓝 z]
        (fun w => liftFwd id2 (shiftS k (liftInv id1 w))) ∧
      (fun w => shiftS k (liftInv id1 w)) =ᶠ[𝓝 z]
        (fun w => liftInv id2 (mkChart id2 ((mkChart id1).symm w))) ∧
      shiftS k (liftInv id1 z) ∈ liftDomain id2 := by
  set p := (mkChart id1).symm z
  have hs_eq : (sCoord id2.sFin p.1 : UnitAddCircle) = (z 0 : UnitAddCircle) := by
    rw [coe_sCoord]
    cases id1 <;> rfl
  have hzdiff : ((sCoord id2.sFin p.1 - z 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hs_eq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzdiff
  obtain ⟨k, hk⟩ := hzdiff
  have hk' : sCoord id2.sFin p.1 = z 0 + k := by
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  have hS : (liftInv id1 z) 0 = z 0 := by cases id1 <;> rfl
  have hIoo : z 0 + k ∈ Ioo (sBase id2.sFin) (sBase id2.sFin + 1) := by
    rw [← hk']
    exact sCoord_mem_Ioo (by cases id2 <;> exact hm.1)
  have hopen_s : ∀ᶠ w in 𝓝 z, (liftInv id1 w) 0 + k ∈ Ioo (sBase id2.sFin) (sBase id2.sFin + 1) := by
    have hc : Continuous (fun w : E 4 => (liftInv id1 w) 0 + k) :=
      ((continuous_e4 0).comp (liftInv_contDiff id1).continuous).add continuous_const
    exact hc.continuousAt.eventually (isOpen_Ioo.mem_nhds (by change (liftInv id1 z) 0 + k ∈ _; rwa [hS]))
  have hopen_src : ∀ᶠ w in 𝓝 z, (mkChart id1).symm w ∈ (mkChart id2).source := by
    have hc : ContinuousAt (mkChart id1).symm z :=
      ((mkChart id1).continuousOn_invFun).continuousAt ((mkChart id1).open_target.mem_nhds hz)
    exact hc.eventually ((mkChart id2).open_source.mem_nhds hm)
  have hdom : shiftS k (liftInv id1 z) ∈ liftDomain id2 := by
    cases id2 with
    | axis _ => trivial
    | polar c d => exact ⟨hm.2.1, hm.2.2⟩
    | adapt c => exact ⟨hm.2.1, hm.2.2⟩
  refine ⟨k, ?_, ?_, hdom⟩
  · filter_upwards [hopen_s, hopen_src] with w hws hwsrc
    change chartToFun id2 (chartInvFun id1 w) = liftFwd id2 (shiftS k (liftInv id1 w))
    have hwsrc' : chartInvFun id1 w ∈ chartSource id2 := hwsrc
    rw [chartToFun, if_pos hwsrc']
    simp only [chartInvFun, projM]
    congr 1
    ext i
    have hco : sCoord id2.sFin ((liftInv id1 w) 0 : UnitAddCircle) = (liftInv id1 w) 0 + k := by
      have hper' : (((liftInv id1 w) 0 : ℝ) : UnitAddCircle) =
          (((liftInv id1 w) 0 + (k : ℝ) : ℝ) : UnitAddCircle) := by
        symm
        rw [AddCircle.coe_add]
        have : ((k : ℝ) : UnitAddCircle) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨k, by simp⟩
        rw [this, add_zero]
      rw [hper', sCoord_coe hws]
    fin_cases i
    · change sCoord id2.sFin ((liftInv id1 w) 0 : UnitAddCircle) = (liftInv id1 w) 0 + k
      exact hco
    · rfl
    · rfl
    · rfl
  · filter_upwards [hopen_s, hopen_src] with w hws hwsrc
    have hwsrc' : chartInvFun id1 w ∈ chartSource id2 := hwsrc
    have hli : chartInvFun id2 (chartToFun id2 (chartInvFun id1 w)) = chartInvFun id1 w :=
      chart_left_inv id2 hwsrc'
    have hco : (chartToFun id2 (chartInvFun id1 w)) 0 = (liftInv id1 w) 0 + k := by
      rw [chartToFun, if_pos hwsrc']
      have hper' : (((liftInv id1 w) 0 : ℝ) : UnitAddCircle) =
          (((liftInv id1 w) 0 + (k : ℝ) : ℝ) : UnitAddCircle) := by
        symm
        rw [AddCircle.coe_add]
        have : ((k : ℝ) : UnitAddCircle) = 0 := by
          rw [AddCircle.coe_eq_zero_iff]
          exact ⟨k, by simp⟩
        rw [this, add_zero]
      have hsc : sCoord id2.sFin ((liftInv id1 w) 0 : UnitAddCircle) = (liftInv id1 w) 0 + k := by
        rw [hper', sCoord_coe hws]
      cases id2 <;> simpa [chartInvFun, projM, liftFwd] using hsc
    have h0_inv : ∀ u, (liftInv id2 u) 0 = u 0 := fun u => by cases id2 <;> rfl
    ext i
    fin_cases i
    · change (liftInv id1 w) 0 + k = (liftInv id2 (chartToFun id2 (chartInvFun id1 w))) 0
      rw [h0_inv, hco]
    · have := congrArg (fun q : M => q.2 0) hli
      exact this.symm
    · have := congrArg (fun q : M => q.2 1) hli
      exact this.symm
    · have := congrArg (fun q : M => q.2 2) hli
      exact this.symm

lemma trans_contDiffOn (id1 id2 : ChartId) :
    ContDiffOn ℝ ∞ ((mkChart id2) ∘ (mkChart id1).symm)
      ((mkChart id1).target ∩ (mkChart id1).symm ⁻¹' (mkChart id2).source) := by
  intro z ⟨hz, hm⟩
  obtain ⟨k, heq, _, hdom⟩ := trans_eventuallyEq id1 id2 hz hm
  have hc1 : ContDiffAt ℝ ∞ (fun w => shiftS k (liftInv id1 w)) z :=
    (shiftS_contDiff k).contDiffAt.comp z (liftInv_contDiff id1).contDiffAt
  have hc2 : ContDiffAt ℝ ∞ (liftFwd id2) (shiftS k (liftInv id1 z)) :=
    (liftFwd_contDiffOn id2).contDiffAt ((liftDomain_isOpen id2).mem_nhds hdom)
  exact ((hc2.comp z hc1).congr_of_eventuallyEq heq).contDiffWithinAt

/-! #### Chart Metrics and Pullback Identity `g_pullback` -/

noncomputable def chartG : ChartId → E 4 → Matrix (Fin 4) (Fin 4) ℝ
  | .axis _, _ => 1
  | .polar _ _, z => Matrix.diagonal ![1, 1, capF (z 1) ^ 2, 1]
  | .adapt _, _ => CMat

lemma chartG_isSymm (id : ChartId) (z : E 4) (_ : z ∈ (mkChart id).target) :
    (chartG id z).IsSymm := by
  cases id with
  | axis _ => exact Matrix.isSymm_one
  | polar _ _ => exact Matrix.isSymm_diagonal _
  | adapt _ => exact CMat_isSymm

lemma chartG_posDef (id : ChartId) (z : E 4) (hz : z ∈ (mkChart id).target) :
    (chartG id z).PosDef := by
  cases id with
  | axis _ => exact Matrix.PosDef.one
  | polar _ _ =>
    rw [chartG, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i
    · norm_num
    · norm_num
    · exact sq_pos_of_pos (capF_pos (by linarith [hz.2.1]))
    · norm_num
  | adapt _ => exact CMat_posDef

lemma chartG_smooth (id : ChartId) (i j : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => chartG id z i j) (mkChart id).target := by
  cases id with
  | axis _ => exact contDiffOn_const
  | polar _ _ =>
    fin_cases i <;> fin_cases j <;> simp only [chartG, Matrix.diagonal_apply, Fin.isValue]
    all_goals try exact contDiffOn_const
    exact (capF_contDiff.comp_contDiffOn (EuclideanSpace.proj (1 : Fin 4)).contDiff.contDiffOn).pow 2
  | adapt _ => exact contDiffOn_const

lemma fderiv_liftInv_axis (c : Fin 2) (z : E 4) (i : Fin 4) :
    fderiv ℝ (liftInv (.axis c)) z (EuclideanSpace.single i 1) =
      match i with
      | 0 => mkE4 1 (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0))
               (-(z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0))) 0
      | 1 => mkE4 0 (Real.cos (z 0)) (-Real.sin (z 0)) 0
      | 2 => mkE4 0 (Real.sin (z 0)) (Real.cos (z 0)) 0
      | 3 => mkE4 0 0 0 1 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  have hcos : HasFDerivAt (fun w : E 4 => Real.cos (w 0)) ((-Real.sin (z 0)) • p0) z := by
    simpa [Function.comp_def, p0] using (Real.hasDerivAt_cos (z 0)).comp_hasFDerivAt z (hasFDerivAt_e4 0 z)
  have hsin : HasFDerivAt (fun w : E 4 => Real.sin (w 0)) ((Real.cos (z 0)) • p0) z := by
    simpa [Function.comp_def, p0] using (Real.hasDerivAt_sin (z 0)).comp_hasFDerivAt z (hasFDerivAt_e4 0 z)
  have hf1 : HasFDerivAt (fun w : E 4 => w 1 * Real.cos (w 0) + w 2 * Real.sin (w 0))
      ((z 1 • ((-Real.sin (z 0)) • p0) + Real.cos (z 0) • p1) +
       (z 2 • ((Real.cos (z 0)) • p0) + Real.sin (z 0) • p2)) z :=
    (p1.hasFDerivAt.mul hcos).add (p2.hasFDerivAt.mul hsin)
  have hf2 : HasFDerivAt (fun w : E 4 => -w 1 * Real.sin (w 0) + w 2 * Real.cos (w 0))
      (((-z 1) • ((Real.cos (z 0)) • p0) + Real.sin (z 0) • (-p1)) +
       (z 2 • ((-Real.sin (z 0)) • p0) + Real.cos (z 0) • p2)) z :=
    ((p1.hasFDerivAt.neg).mul hsin).add (p2.hasFDerivAt.mul hcos)
  have hfull : HasFDerivAt (liftInv (.axis c))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![p0,
          (z 1 • ((-Real.sin (z 0)) • p0) + Real.cos (z 0) • p1) +
            (z 2 • ((Real.cos (z 0)) • p0) + Real.sin (z 0) • p2),
          ((-z 1) • ((Real.cos (z 0)) • p0) + Real.sin (z 0) • (-p1)) +
            (z 2 • ((-Real.sin (z 0)) • p0) + Real.cos (z 0) • p2),
          p3])) z :=
    hasFDerivAt_mkE4 p0.hasFDerivAt hf1 hf2 p3.hasFDerivAt
  rw [hfull.fderiv]
  fin_cases i <;> (ext k; fin_cases k <;> simp [p0, p1, p2, p3, PiLp.single_apply] <;> ring)

lemma fderiv_liftInv_polar (c : Fin 2) (d : Fin 4) (z : E 4) (i : Fin 4) :
    fderiv ℝ (liftInv (.polar c d)) z (EuclideanSpace.single i 1) =
      match i with
      | 0 => mkE4 1 (z 1 * Real.sin (z 2 - z 0)) (-(z 1 * Real.cos (z 2 - z 0))) 0
      | 1 => mkE4 0 (Real.cos (z 2 - z 0)) (Real.sin (z 2 - z 0)) 0
      | 2 => mkE4 0 (-(z 1 * Real.sin (z 2 - z 0))) (z 1 * Real.cos (z 2 - z 0)) 0
      | 3 => mkE4 0 0 0 1 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  have hsub : HasFDerivAt (fun w : E 4 => w 2 - w 0) (p2 - p0) z :=
    (hasFDerivAt_e4 2 z).sub (hasFDerivAt_e4 0 z)
  have hcos : HasFDerivAt (fun w : E 4 => Real.cos (w 2 - w 0)) ((-Real.sin (z 2 - z 0)) • (p2 - p0)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (z 2 - z 0)).comp_hasFDerivAt z hsub
  have hsin : HasFDerivAt (fun w : E 4 => Real.sin (w 2 - w 0)) ((Real.cos (z 2 - z 0)) • (p2 - p0)) z := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (z 2 - z 0)).comp_hasFDerivAt z hsub
  have hf1 : HasFDerivAt (fun w : E 4 => w 1 * Real.cos (w 2 - w 0))
      (z 1 • ((-Real.sin (z 2 - z 0)) • (p2 - p0)) + Real.cos (z 2 - z 0) • p1) z :=
    p1.hasFDerivAt.mul hcos
  have hf2 : HasFDerivAt (fun w : E 4 => w 1 * Real.sin (w 2 - w 0))
      (z 1 • ((Real.cos (z 2 - z 0)) • (p2 - p0)) + Real.sin (z 2 - z 0) • p1) z :=
    p1.hasFDerivAt.mul hsin
  have hfull : HasFDerivAt (liftInv (.polar c d))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![p0,
          z 1 • ((-Real.sin (z 2 - z 0)) • (p2 - p0)) + Real.cos (z 2 - z 0) • p1,
          z 1 • ((Real.cos (z 2 - z 0)) • (p2 - p0)) + Real.sin (z 2 - z 0) • p1,
          p3])) z :=
    hasFDerivAt_mkE4 p0.hasFDerivAt hf1 hf2 p3.hasFDerivAt
  rw [hfull.fderiv]
  fin_cases i <;> (ext k; fin_cases k <;> simp [p0, p1, p2, p3, PiLp.single_apply] <;> ring)

lemma fderiv_liftInv_adapt (c : Fin 2) (z : E 4) (i : Fin 4) :
    fderiv ℝ (liftInv (.adapt c)) z (EuclideanSpace.single i 1) =
      match i with
      | 0 => mkE4 1 0 0 0
      | 1 => mkE4 0 (Real.cos (z 2)) (Real.sin (z 2)) 0
      | 2 => mkE4 0 (-((z 1 + 4) * Real.sin (z 2))) ((z 1 + 4) * Real.cos (z 2)) 0
      | 3 => mkE4 0 0 0 1 := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)
  let p2 := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)
  let p3 := EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)
  have hr : HasFDerivAt (fun w : E 4 => w 1 + 4) p1 z := (hasFDerivAt_e4 1 z).add_const 4
  have hcos : HasFDerivAt (fun w : E 4 => Real.cos (w 2)) ((-Real.sin (z 2)) • p2) z := by
    simpa [Function.comp_def, p2] using (Real.hasDerivAt_cos (z 2)).comp_hasFDerivAt z (hasFDerivAt_e4 2 z)
  have hsin : HasFDerivAt (fun w : E 4 => Real.sin (w 2)) ((Real.cos (z 2)) • p2) z := by
    simpa [Function.comp_def, p2] using (Real.hasDerivAt_sin (z 2)).comp_hasFDerivAt z (hasFDerivAt_e4 2 z)
  have hf1 := hr.mul hcos
  have hf2 := hr.mul hsin
  have hfull : HasFDerivAt (liftInv (.adapt c))
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![p0,
          (z 1 + 4) • ((-Real.sin (z 2)) • p2) + Real.cos (z 2) • p1,
          (z 1 + 4) • ((Real.cos (z 2)) • p2) + Real.sin (z 2) • p1,
          p3])) z :=
    hasFDerivAt_mkE4 p0.hasFDerivAt hf1 hf2 p3.hasFDerivAt
  rw [hfull.fderiv]
  fin_cases i <;> (ext k; fin_cases k <;> simp [p0, p1, p2, p3, PiLp.single_apply] <;> ring)

lemma g_pullback (id : ChartId) {z : E 4} (hz : z ∈ (mkChart id).target) (i j : Fin 4) :
    chartG id z i j =
      GBilin ((liftInv id z) 1) ((liftInv id z) 2)
        (fun k => fderiv ℝ (liftInv id) z (EuclideanSpace.single i 1) k)
        (fun k => fderiv ℝ (liftInv id) z (EuclideanSpace.single j 1) k) := by
  cases id with
  | axis c =>
    have hxy : ((liftInv (.axis c) z) 1) ^ 2 + ((liftInv (.axis c) z) 2) ^ 2 ≤ 1 / 4 := by
      change (z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0)) ^ 2 +
          (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) ^ 2 ≤ 1 / 4
      have hcs := Real.cos_sq' (z 0)
      have hsq : (z 1 * Real.cos (z 0) + z 2 * Real.sin (z 0)) ^ 2 +
          (-z 1 * Real.sin (z 0) + z 2 * Real.cos (z 0)) ^ 2 = z 1 ^ 2 + z 2 ^ 2 := by
        have := Real.cos_sq_add_sin_sq (z 0); nlinarith
      linarith [hz.2]
    rw [GBilin_eq_flat hxy]
    simp only [fderiv_liftInv_axis, liftInv]
    have hcs := Real.cos_sq' (z 0)
    fin_cases i <;> fin_cases j <;>
      simp [chartG, Matrix.one_apply] <;>
      (try ring) <;>
      (try (simp only [Real.cos_sq']; ring)) <;>
      (try (have := Real.cos_sq_add_sin_sq (z 0); nlinarith))
  | polar c d =>
    have hr : 0 < z 1 := by linarith [hz.2.1]
    have hcs := Real.cos_sq' (z 2 - z 0)
    have hcs4 : Real.cos (z 2 - z 0) ^ 4 = (1 - Real.sin (z 2 - z 0) ^ 2) ^ 2 := by
      calc Real.cos (z 2 - z 0) ^ 4 = (Real.cos (z 2 - z 0) ^ 2) ^ 2 := by ring
        _ = (1 - Real.sin (z 2 - z 0) ^ 2) ^ 2 := by rw [hcs]
    have hr2 : ((liftInv (.polar c d) z) 1) ^ 2 + ((liftInv (.polar c d) z) 2) ^ 2 = z 1 ^ 2 := by
      change (z 1 * Real.cos (z 2 - z 0)) ^ 2 + (z 1 * Real.sin (z 2 - z 0)) ^ 2 = z 1 ^ 2
      linear_combination z 1 ^ 2 * Real.cos_sq_add_sin_sq (z 2 - z 0)
    have hne : ((liftInv (.polar c d) z) 1) ^ 2 + ((liftInv (.polar c d) z) 2) ^ 2 ≠ 0 := by
      rw [hr2]; positivity
    unfold GBilin
    rw [if_neg hne, hr2, Real.sqrt_sq hr.le]
    simp only [fderiv_liftInv_polar, liftInv]
    fin_cases i <;> fin_cases j <;>
      simp [chartG] <;>
      (try field_simp [hr.ne']) <;>
      simp only [hcs4, hcs] <;> ring
  | adapt c =>
    have hr : 3 / 2 < z 1 + 4 := by linarith [hz.2.1]
    have hr_pos : 0 < z 1 + 4 := by linarith
    have hr2 : ((liftInv (.adapt c) z) 1) ^ 2 + ((liftInv (.adapt c) z) 2) ^ 2 = (z 1 + 4) ^ 2 := by
      change ((z 1 + 4) * Real.cos (z 2)) ^ 2 + ((z 1 + 4) * Real.sin (z 2)) ^ 2 = (z 1 + 4) ^ 2
      linear_combination (z 1 + 4) ^ 2 * Real.cos_sq_add_sin_sq (z 2)
    have hne : ((liftInv (.adapt c) z) 1) ^ 2 + ((liftInv (.adapt c) z) 2) ^ 2 ≠ 0 := by
      rw [hr2]; positivity
    unfold GBilin
    rw [if_neg hne, hr2, Real.sqrt_sq hr_pos.le, capF_eq_one hr.le]
    simp only [fderiv_liftInv_adapt, liftInv]
    set r := z 1 + 4
    have hcs := Real.cos_sq' (z 2)
    have hcs4 : Real.cos (z 2) ^ 4 = (1 - Real.sin (z 2) ^ 2) ^ 2 := by
      calc Real.cos (z 2) ^ 4 = (Real.cos (z 2) ^ 2) ^ 2 := by ring
        _ = (1 - Real.sin (z 2) ^ 2) ^ 2 := by rw [hcs]
    fin_cases i <;> fin_cases j <;>
      simp [chartG, CMat] <;>
      (try field_simp [hr_pos.ne']) <;>
      (try simp only [hcs]) <;>
      (try simp) <;>
      (try ring)

lemma chart_g_compat (id1 id2 : ChartId) {z : E 4}
    (hz : z ∈ (mkChart id1).target) (hm : (mkChart id1).symm z ∈ (mkChart id2).source)
    (i j : Fin 4) :
    chartG id1 z i j = ∑ p : Fin 4, ∑ q : Fin 4,
      fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z (EuclideanSpace.single i 1) p *
      chartG id2 ((mkChart id2) ((mkChart id1).symm z)) p q *
      fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z (EuclideanSpace.single j 1) q := by
  obtain ⟨k, heq1, heq2, hdom⟩ := trans_eventuallyEq id1 id2 hz hm
  set z' := (mkChart id2) ((mkChart id1).symm z)
  have hz' : z' ∈ (mkChart id2).target := (mkChart id2).map_source hm
  have htrans_diff : DifferentiableAt ℝ ((mkChart id2) ∘ (mkChart id1).symm) z := by
    have hc1 : ContDiffAt ℝ ∞ (fun w => shiftS k (liftInv id1 w)) z :=
      (shiftS_contDiff k).contDiffAt.comp z (liftInv_contDiff id1).contDiffAt
    have hc2 : ContDiffAt ℝ ∞ (liftFwd id2) (shiftS k (liftInv id1 z)) :=
      (liftFwd_contDiffOn id2).contDiffAt ((liftDomain_isOpen id2).mem_nhds hdom)
    exact ((hc2.comp z hc1).congr_of_eventuallyEq heq1).differentiableAt (by simp)
  have hchain : fderiv ℝ (liftInv id1) z =
      (fderiv ℝ (liftInv id2) z').comp (fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z) := by
    have hL : fderiv ℝ (fun w => shiftS k (liftInv id1 w)) z = fderiv ℝ (liftInv id1) z := by
      have hfd := ((shiftS_contDiff k).differentiable (by simp) (liftInv id1 z)).hasFDerivAt.comp z
        ((liftInv_contDiff id1).differentiable (by simp) z).hasFDerivAt
      change fderiv ℝ (shiftS k ∘ liftInv id1) z = _
      rw [hfd.fderiv, fderiv_shiftS, ContinuousLinearMap.id_comp]
    have hR : fderiv ℝ (fun w => liftInv id2 (((mkChart id2) ∘ (mkChart id1).symm) w)) z =
        (fderiv ℝ (liftInv id2) z').comp (fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z) := by
      exact (((liftInv_contDiff id2).differentiable (by simp) z').hasFDerivAt.comp z
        htrans_diff.hasFDerivAt).fderiv
    rw [← hL, ← hR]
    exact heq2.fderiv_eq
  have hxy : (liftInv id1 z) 1 = (liftInv id2 z') 1 ∧ (liftInv id1 z) 2 = (liftInv id2 z') 2 := by
    have hpt := heq2.self_of_nhds
    exact ⟨by simpa [shiftS] using congrArg (fun u : E 4 => u 1) hpt,
           by simpa [shiftS] using congrArg (fun u : E 4 => u 2) hpt⟩
  have hvec (idx : Fin 4) :
      (fun m => fderiv ℝ (liftInv id1) z (EuclideanSpace.single idx 1) m) =
        fun m => ∑ p : Fin 4,
          fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z (EuclideanSpace.single idx 1) p *
          fderiv ℝ (liftInv id2) z' (EuclideanSpace.single p 1) m := by
    funext m
    rw [hchain, ContinuousLinearMap.comp_apply]
    set v := fderiv ℝ ((mkChart id2) ∘ (mkChart id1).symm) z (EuclideanSpace.single idx 1)
    have hv : v = ∑ p : Fin 4, v p • EuclideanSpace.single p (1 : ℝ) := by
      ext r
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  rw [g_pullback id1 hz i j, hxy.1, hxy.2, hvec i, hvec j]
  rw [GBilin_sum_left]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [GBilin_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← g_pullback id2 hz' p q]
  ring

noncomputable def R : OpenRiemManifold M 4 where
  charts a := mkChart (chartIdx a)
  cover p := by
    obtain ⟨c, hc⟩ := sBase_cover p.1
    by_cases hr : p.2 0 ^ 2 + p.2 1 ^ 2 < 1 / 4
    · fin_cases c
      · exact ⟨0, ⟨hc, hr⟩⟩
      · exact ⟨1, ⟨hc, hr⟩⟩
    · push Not at hr
      have hpos : 0 < p.2 0 ^ 2 + p.2 1 ^ 2 := by linarith
      obtain ⟨d, hd⟩ := rotXY_cover hpos
      have h16 : (1 : ℝ) / 16 < p.2 0 ^ 2 + p.2 1 ^ 2 := by linarith
      fin_cases c <;> fin_cases d
      · exact ⟨2, ⟨hc, h16, hd⟩⟩
      · exact ⟨3, ⟨hc, h16, hd⟩⟩
      · exact ⟨4, ⟨hc, h16, hd⟩⟩
      · exact ⟨5, ⟨hc, h16, hd⟩⟩
      · exact ⟨6, ⟨hc, h16, hd⟩⟩
      · exact ⟨7, ⟨hc, h16, hd⟩⟩
      · exact ⟨8, ⟨hc, h16, hd⟩⟩
      · exact ⟨9, ⟨hc, h16, hd⟩⟩
  transSmooth a b := trans_contDiffOn (chartIdx a) (chartIdx b)
  g a := chartG (chartIdx a)
  g_symm a z hz := chartG_isSymm (chartIdx a) z hz
  g_posDef a z hz := chartG_posDef (chartIdx a) z hz
  g_smooth a i j := chartG_smooth (chartIdx a) i j
  g_compat a b z hz hm i j := chart_g_compat (chartIdx a) (chartIdx b) hz hm i j

/-! ### Section 3: Nonnegative Complex Sectional Curvature -/

lemma partialDir_const {n : ℕ} (k : Fin n) (c : ℝ) (x : E n) :
    partialDir k (fun _ => c) x = 0 := by
  simp [partialDir]

lemma christoffel_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : E n) (k i j : Fin n) :
    christoffel (fun _ => A) x k i j = 0 := by
  simp [christoffel, partialDir_const]

lemma riem04_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : E n) (i j k l : Fin n) :
    riem04 (fun _ => A) x i j k l = 0 := by
  simp [riem04, christoffel_const, partialDir_const]

lemma nonnegComplexSecAt_const {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : E n) :
    NonnegComplexSecAt (fun _ => A) x := by
  intro X Y
  simp [riem04_const]

lemma curvature_of_surface_factor {n : ℕ}
    (g : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n)
    (A : Fin n → Fin n → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hR : ∀ i j k l, riem04 g x i j k l = c * A i j * A l k) :
    NonnegComplexSecAt g x := by
  intro X Y
  let z := ∑ i, ∑ j, (A i j : ℂ) * X i * Y j
  have h : (∑ i, ∑ j, ∑ k, ∑ l,
      (riem04 g x i j k l : ℂ) * X i * Y j * starRingEnd ℂ (Y k) * starRingEnd ℂ (X l)) =
      (c : ℂ) * z * starRingEnd ℂ z := by
    rw [mul_comm ((c : ℂ) * z) (starRingEnd ℂ z)]
    unfold z
    simp only [map_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    rw [hR]
    simp only [Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
    ring
  rw [h, mul_assoc, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg hc (Complex.normSq_nonneg _)

noncomputable def polarG (z : E 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, 1, capF (z 1) ^ 2, 1]

lemma partialDir_proj1 (k : Fin 4) {φ : ℝ → ℝ} {φ' : ℝ} {z : E 4}
    (hφ : HasDerivAt φ φ' (z 1)) :
    partialDir k (fun y : E 4 => φ (y 1)) z = if k = 1 then φ' else 0 := by
  have hd : HasFDerivAt (fun y : E 4 => φ (y 1))
      (φ' • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) z :=
    HasDerivAt.comp_hasFDerivAt z hφ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  unfold partialDir
  rw [hd.fderiv]
  fin_cases k <;> simp [PiLp.single_apply]

lemma christoffel_polarG {z : E 4} (hz : 0 < z 1) (k i j : Fin 4) :
    christoffel polarG z k i j =
      if k = 1 ∧ i = 2 ∧ j = 2 then -capF (z 1) * capU (z 1)
      else if k = 2 ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)) then capU (z 1) / capF (z 1)
      else 0 := by
  have hfp : 0 < capF (z 1) := capF_pos hz
  have hinv : (polarG z)⁻¹ = Matrix.diagonal ![1, 1, (capF (z 1) ^ 2)⁻¹, 1] := by
    apply Matrix.inv_eq_right_inv
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [polarG, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, hfp.ne']
  have hderiv : ∀ m a b : Fin 4,
      partialDir m (fun y => polarG y a b) z =
        if m = 1 ∧ a = 2 ∧ b = 2 then 2 * capF (z 1) * capU (z 1) else 0 := by
    intro m a b
    by_cases hab : a = 2 ∧ b = 2
    · obtain ⟨rfl, rfl⟩ := hab
      have heq : (fun y : E 4 => polarG y 2 2) = fun y => capF (y 1) ^ 2 := by
        ext y; simp [polarG]
      rw [heq]
      have hd : HasDerivAt (fun r => capF r ^ 2) (2 * capF (z 1) * capU (z 1)) (z 1) := by
        have h2 := (hasDerivAt_capF (z 1)).mul (hasDerivAt_capF (z 1))
        have hfun : (fun r => capF r ^ 2) = fun r => capF r * capF r := by ext r; ring
        have hval : 2 * capF (z 1) * capU (z 1) = capU (z 1) * capF (z 1) + capF (z 1) * capU (z 1) := by ring
        rw [hfun, hval]; exact h2
      simpa using partialDir_proj1 m hd
    · have heq : (fun y : E 4 => polarG y a b) = fun _ => if a = b then 1 else 0 := by
        ext y
        fin_cases a <;> fin_cases b <;> simp_all [polarG]
      rw [heq, partialDir_const]
      simp [hab]
  unfold christoffel
  rw [hinv]
  have hsum : (∑ m : Fin 4,
      (Matrix.diagonal ![(1 : ℝ), 1, (capF (z 1) ^ 2)⁻¹, 1]) k m *
        (partialDir i (fun y => polarG y j m) z + partialDir j (fun y => polarG y i m) z -
         partialDir m (fun y => polarG y i j) z)) =
      (![(1 : ℝ), 1, (capF (z 1) ^ 2)⁻¹, 1] k) *
        (partialDir i (fun y => polarG y j k) z + partialDir j (fun y => polarG y i k) z -
         partialDir k (fun y => polarG y i j) z) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hsum]
  simp only [hderiv]
  have hcancel : capF (z 1) * (capF (z 1))⁻¹ ^ 2 * capU (z 1) = (capF (z 1))⁻¹ * capU (z 1) := by
    field_simp [hfp.ne']
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    (simp; try ring; try exact hcancel)

lemma polarG_riem04 {z : E 4} (hz : 0 < z 1) (i j k l : Fin 4) :
    riem04 polarG z i j k l =
      (-capF (z 1) * deriv capU (z 1)) *
        (if i = 1 ∧ j = 2 then (1 : ℝ) else if i = 2 ∧ j = 1 then -1 else 0) *
        (if l = 1 ∧ k = 2 then (1 : ℝ) else if l = 2 ∧ k = 1 then -1 else 0) := by
  have hfp : 0 < capF (z 1) := capF_pos hz
  have hUdiff : DifferentiableAt ℝ capU (z 1) :=
    (capU_contDiff.differentiable (by simp)).differentiableAt
  have hch_ev (m a b : Fin 4) :
      (fun y : E 4 => christoffel polarG y m a b) =ᶠ[𝓝 z]
        fun y : E 4 =>
          if m = 1 ∧ a = 2 ∧ b = 2 then -capF (y 1) * capU (y 1)
          else if m = 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then capU (y 1) / capF (y 1)
          else 0 := by
    have hopen : ∀ᶠ y : E 4 in 𝓝 z, 0 < y 1 :=
      (continuous_e4 1).continuousAt.eventually (Ioi_mem_nhds hz)
    filter_upwards [hopen] with y hy
    exact christoffel_polarG hy m a b
  have hpd (p m a b : Fin 4) :
      partialDir p (fun y => christoffel polarG y m a b) z =
        if p = 1 ∧ m = 1 ∧ a = 2 ∧ b = 2 then
          -(capU (z 1) ^ 2 + capF (z 1) * deriv capU (z 1))
        else if p = 1 ∧ m = 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then
          (deriv capU (z 1) * capF (z 1) - capU (z 1) ^ 2) / capF (z 1) ^ 2
        else 0 := by
    unfold partialDir
    rw [(hch_ev m a b).fderiv_eq]
    by_cases h1 : m = 1 ∧ a = 2 ∧ b = 2
    · obtain ⟨rfl, rfl, rfl⟩ := h1
      have hd : HasDerivAt (fun r => -capF r * capU r)
          (-(capU (z 1) ^ 2 + capF (z 1) * deriv capU (z 1))) (z 1) := by
        have h' := ((hasDerivAt_capF (z 1)).neg).mul hUdiff.hasDerivAt
        have hval : -(capU (z 1) ^ 2 + capF (z 1) * deriv capU (z 1)) =
            -capU (z 1) * capU (z 1) + -capF (z 1) * deriv capU (z 1) := by ring
        rw [hval]; exact h'
      simpa [partialDir] using partialDir_proj1 p hd
    · by_cases h2 : m = 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1))
      · have hd : HasDerivAt (fun r => capU r / capF r)
            ((deriv capU (z 1) * capF (z 1) - capU (z 1) ^ 2) / capF (z 1) ^ 2) (z 1) := by
          have h' := hUdiff.hasDerivAt.div (hasDerivAt_capF (z 1)) hfp.ne'
          have hval : (deriv capU (z 1) * capF (z 1) - capU (z 1) ^ 2) / capF (z 1) ^ 2 =
              (deriv capU (z 1) * capF (z 1) - capU (z 1) * capU (z 1)) / capF (z 1) ^ 2 := by ring
          rw [hval]; exact h'
        rcases h2 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · simpa [partialDir] using partialDir_proj1 p hd
        · simpa [partialDir] using partialDir_proj1 p hd
      · have hzero : (fun y : E 4 =>
            if m = 1 ∧ a = 2 ∧ b = 2 then -capF (y 1) * capU (y 1)
            else if m = 2 ∧ ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) then capU (y 1) / capF (y 1)
            else 0) = fun _ => 0 := by
          ext y; simp [h1, h2]
        rw [hzero]
        simp [h1, h2]
  have hcollapse : riem04 polarG z i j k l =
      (![(1 : ℝ), 1, capF (z 1) ^ 2, 1] l) *
        (partialDir i (fun y => christoffel polarG y l j k) z -
         partialDir j (fun y => christoffel polarG y l i k) z +
         ∑ p : Fin 4,
           (christoffel polarG z l i p * christoffel polarG z p j k -
            christoffel polarG z l j p * christoffel polarG z p i k)) := by
    unfold riem04 polarG
    rw [Finset.sum_eq_single l]
    · simp
    · intro m _ hm; simp [hm.symm]
    · intro hl; exact absurd (Finset.mem_univ l) hl
  rw [hcollapse, Fin.sum_univ_four]
  simp only [hpd, christoffel_polarG hz]
  by_cases hi : i = 0 ∨ i = 3
  · rcases hi with rfl | rfl <;> simp
  · by_cases hj : j = 0 ∨ j = 3
    · rcases hj with rfl | rfl <;> simp
    · by_cases hk : k = 0 ∨ k = 3
      · rcases hk with rfl | rfl <;> simp
      · by_cases hl : l = 0 ∨ l = 3
        · rcases hl with rfl | rfl <;> simp
        · have hi' : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
          have hj' : j = 1 ∨ j = 2 := by fin_cases j <;> simp_all
          have hk' : k = 1 ∨ k = 2 := by fin_cases k <;> simp_all
          have hl' : l = 1 ∨ l = 2 := by fin_cases l <;> simp_all
          rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
            rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl <;>
            (simp; try (field_simp [hfp.ne']; ring))

lemma nonnegComplexSecAt_R (a : ℕ) (z : E 4) (hz : z ∈ (R.charts a).target) :
    NonnegComplexSecAt (R.g a) z := by
  change NonnegComplexSecAt (chartG (chartIdx a)) z
  cases h : chartIdx a with
  | axis _ => exact nonnegComplexSecAt_const 1 z
  | adapt _ => exact nonnegComplexSecAt_const CMat z
  | polar c d =>
    have hz1 : 0 < z 1 := by
      have hz' : z ∈ chartTarget (.polar c d) := by
        simpa [R, mkChart, h] using hz
      linarith [hz'.2.1]
    exact curvature_of_surface_factor polarG z
      (fun i j => if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 1 then -1 else 0)
      (-capF (z 1) * deriv capU (z 1)) (capF_curv_nonneg hz1) (polarG_riem04 hz1)

/-! ### Section 4: Curve Lifting, `speedSq`, `riemDist`, and `IsComplete R` -/

lemma unitAddCircle_norm_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  have hhalf : |t - round t| ≤ 1 / 2 := abs_sub_round t
  by_cases hr : round t = 0
  · simp [hr]
  · have hr1 : (1 : ℝ) ≤ |(round t : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |round t| by have := abs_pos.mpr hr; omega)
    have htri : |(round t : ℝ)| - |t| ≤ |t - round t| := by
      have := abs_sub_abs_le_abs_sub (round t : ℝ) t
      rw [abs_sub_comm] at this
      exact this
    linarith

lemma exists_addCircle_arc (x y : UnitAddCircle) :
    ∃ a d : ℝ, (a : UnitAddCircle) = x ∧ ((a + d : ℝ) : UnitAddCircle) = y ∧
      |d| = dist x y ∧ |d| ≤ 1 / 2 := by
  let a : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val
  let b : ℝ := (AddCircle.equivIco (1 : ℝ) 0 y).val
  let d : ℝ := (b - a) - round (b - a)
  have ha : (a : UnitAddCircle) = x := AddCircle.coe_equivIco
  have hb : (b : UnitAddCircle) = y := AddCircle.coe_equivIco
  refine ⟨a, d, ha, ?_, ?_, abs_sub_round (b - a)⟩
  · have hsum : a + d = b - (round (b - a) : ℝ) := by dsimp only [d]; ring
    rw [hsum, AddCircle.coe_sub, hb]
    have h0 : ((round (b - a) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨round (b - a), by simp⟩
    rw [h0, sub_zero]
  · rw [dist_comm, dist_eq_norm, ← hb, ← ha, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]

/-- Lift a continuous curve `γ : [0, 1] → UnitAddCircle` to a continuous real function. -/
lemma exists_circle_lift (f : ℝ → UnitAddCircle) (hf : ContinuousOn f (Icc 0 1))
    (s₀ : ℝ) (hs₀ : (s₀ : UnitAddCircle) = f 0) :
    ∃ S : ℝ → ℝ, Continuous S ∧ S 0 = s₀ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (S t : UnitAddCircle) = f t := by
  let p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let fI : C(I, UnitAddCircle) :=
    ⟨fun t => f t.val, hf.comp_continuous continuous_subtype_val (fun t => t.2)⟩
  let L : C(I, ℝ) := p.liftPath fI s₀ (by simpa [fI] using hs₀.symm)
  refine ⟨fun t => L (Set.projIcc (0 : ℝ) 1 zero_le_one t),
    L.continuous.comp continuous_projIcc, ?_, ?_⟩
  · have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) = (0 : I) := by
      ext; simp [Set.projIcc_left]
    dsimp only
    rw [h0]
    exact p.liftPath_zero fI s₀ (by simpa [fI] using hs₀.symm)
  · intro t ht
    have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one t = ⟨t, ht⟩ := Set.projIcc_of_mem zero_le_one ht
    dsimp only
    rw [hproj]
    exact congrFun (p.liftPath_lifts fI s₀ (by simpa [fI] using hs₀.symm)) ⟨t, ht⟩

/-- Lift an `IsC1Curve R γ` to a `C¹` curve `Γ : ℝ → E 4` with `projM (Γ t) = γ t`. -/
lemma liftC1Curve {γ : ℝ → M} (hγ : IsC1Curve R γ) (s₀ : ℝ) (hs₀ : (s₀ : UnitAddCircle) = (γ 0).1) :
    ∃ Γ : ℝ → E 4,
      ContDiffOn ℝ 1 Γ (Icc 0 1) ∧
      Γ 0 = mkE4 s₀ ((γ 0).2 0) ((γ 0).2 1) ((γ 0).2 2) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, projM (Γ t) = γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℕ, γ t ∈ (R.charts a).source →
        ∃ k : ℤ, Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
          fun u => shiftS k (liftInv (chartIdx a) (R.charts a (γ u)))) := by
  obtain ⟨S, hS_cont, hS0, hS_coe⟩ :=
    exists_circle_lift (fun t => (γ t).1) (continuous_fst.comp_continuousOn hγ.1) s₀ hs₀
  let Γ : ℝ → E 4 := fun t => mkE4 (S t) ((γ t).2 0) ((γ t).2 1) ((γ t).2 2)
  have hproj : ∀ t ∈ Icc (0 : ℝ) 1, projM (Γ t) = γ t := by
    intro t ht
    rcases h : γ t with ⟨s, v⟩
    have hst : (S t : UnitAddCircle) = s := by simpa [h] using hS_coe t ht
    refine Prod.ext hst ?_
    ext i
    fin_cases i <;> simp [Γ, projM, h]
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℕ, γ t ∈ (R.charts a).source →
      ∃ k : ℤ, Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
        fun u => shiftS k (liftInv (chartIdx a) (R.charts a (γ u))) := by
    intro t ht a ha
    have hnear : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, γ u ∈ (R.charts a).source :=
      (hγ.1 t ht).eventually ((R.charts a).open_source.mem_nhds ha)
    let g0 : ℝ → ℝ := fun u => S u - (liftInv (chartIdx a) (R.charts a (γ u))) 0
    have hg0_cont : ContinuousWithinAt g0 (Icc (0 : ℝ) 1) t := by
      have h1 : ContinuousWithinAt (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t :=
        (hγ.2 t ht a ha).continuousWithinAt
      have h2 : ContinuousWithinAt (fun u => (liftInv (chartIdx a) (R.charts a (γ u))) 0)
          (Icc (0 : ℝ) 1) t :=
        ((continuous_e4 0).comp (liftInv_contDiff (chartIdx a)).continuous).continuousAt.comp_continuousWithinAt h1
      exact hS_cont.continuousWithinAt.sub h2
    have hcoe_eq : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, ((g0 u : ℝ) : UnitAddCircle) = 0 := by
      filter_upwards [hnear, self_mem_nhdsWithin] with u hu huI
      dsimp only [g0]
      rw [AddCircle.coe_sub, hS_coe u huI]
      have hli := (R.charts a).left_inv hu
      have h0 : ((liftInv (chartIdx a) (R.charts a (γ u))) 0 : UnitAddCircle) = (γ u).1 :=
        congrArg Prod.fst hli
      rw [h0, sub_self]
    have hgt : ((g0 t : ℝ) : UnitAddCircle) = 0 := by
      have hli := (R.charts a).left_inv ha
      have h0 : ((liftInv (chartIdx a) (R.charts a (γ t))) 0 : UnitAddCircle) = (γ t).1 :=
        congrArg Prod.fst hli
      dsimp only [g0]
      rw [AddCircle.coe_sub, hS_coe t ht, h0, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hgt
    obtain ⟨k, hk⟩ := hgt
    have hk' : g0 t = k := by simpa using hk.symm
    have hsmall : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, |g0 u - g0 t| < 1 :=
      hg0_cont.eventually (Metric.ball_mem_nhds (g0 t) zero_lt_one)
    refine ⟨k, ?_⟩
    filter_upwards [hnear, hcoe_eq, hsmall, self_mem_nhdsWithin] with u hu huc hus huI
    rw [AddCircle.coe_eq_zero_iff] at huc
    obtain ⟨m, hm⟩ := huc
    have hm' : g0 u = m := by simpa using hm.symm
    rw [hm', hk'] at hus
    have hmk : m = k := by
      have habs : |(m - k : ℤ)| < 1 := by exact_mod_cast hus
      have hlt := abs_lt.mp habs
      omega
    have hSu : S u = (liftInv (chartIdx a) (R.charts a (γ u))) 0 + k := by
      have : g0 u = k := by rw [hm', hmk]
      dsimp only [g0] at this
      linarith
    have hli : projM (liftInv (chartIdx a) (R.charts a (γ u))) = γ u :=
      (R.charts a).left_inv hu
    ext i
    fin_cases i
    · simpa [Γ, shiftS] using hSu
    · have := congrArg (fun q : M => q.2 0) hli
      simpa [Γ, shiftS, projM] using this.symm
    · have := congrArg (fun q : M => q.2 1) hli
      simpa [Γ, shiftS, projM] using this.symm
    · have := congrArg (fun q : M => q.2 2) hli
      simpa [Γ, shiftS, projM] using this.symm
  refine ⟨Γ, ?_, by simp [Γ, hS0], hproj, hloc⟩
  intro t ht
  obtain ⟨a, ha⟩ := R.cover (γ t)
  obtain ⟨k, heq⟩ := hloc t ht a ha
  have h1 : ContDiffWithinAt ℝ 1 (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t := hγ.2 t ht a ha
  have h2 : ContDiffAt ℝ 1 (fun w => shiftS k (liftInv (chartIdx a) w)) (R.charts a (γ t)) :=
    (((shiftS_contDiff k).comp (liftInv_contDiff (chartIdx a))).of_le (by simp)).contDiffAt
  have heq' : Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t] (fun w => shiftS k (liftInv (chartIdx a) w)) ∘ (R.charts a ∘ γ) := heq
  exact (h2.comp_contDiffWithinAt t h1).congr_of_eventuallyEq heq' (heq'.self_of_nhdsWithin ht)

/-- For any `IsC1Curve R γ` and its lift `Γ`, `speedSq R γ t` equals `GBilin` of `Γ'`. -/
lemma speedSq_eq_GBilin {γ : ℝ → M} (hγ : IsC1Curve R γ) {Γ : ℝ → E 4}
    (hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℕ, γ t ∈ (R.charts a).source →
      ∃ k : ℤ, Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
        fun u => shiftS k (liftInv (chartIdx a) (R.charts a (γ u))))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    speedSq R γ t =
      GBilin ((Γ t) 1) ((Γ t) 2) (fun i => derivWithin Γ (Icc (0 : ℝ) 1) t i)
        (fun i => derivWithin Γ (Icc (0 : ℝ) 1) t i) := by
  have hcov : ∃ a : ℕ, γ t ∈ (R.charts a).source := R.cover (γ t)
  unfold speedSq
  rw [dif_pos hcov]
  set a := Classical.choose hcov
  have ha : γ t ∈ (R.charts a).source := Classical.choose_spec hcov
  set z := R.charts a (γ t)
  have hz : z ∈ (R.charts a).target := (R.charts a).map_source ha
  set v := derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t
  obtain ⟨k, heq⟩ := hloc t ht a ha
  have hdiff_c : DifferentiableWithinAt ℝ (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t :=
    (hγ.2 t ht a ha).differentiableWithinAt (by simp)
  have hderiv_eq : derivWithin Γ (Icc (0 : ℝ) 1) t =
      fderiv ℝ (liftInv (chartIdx a)) z v := by
    have hcomp : HasDerivWithinAt
        (fun u => shiftS k (liftInv (chartIdx a) ((R.charts a ∘ γ) u)))
        (fderiv ℝ (liftInv (chartIdx a)) z v) (Icc (0 : ℝ) 1) t := by
      have hf1 : HasFDerivAt (fun w => shiftS k (liftInv (chartIdx a) w))
          (fderiv ℝ (liftInv (chartIdx a)) z) z := by
        have := ((shiftS_contDiff k).differentiable (by simp) (liftInv (chartIdx a) z)).hasFDerivAt.comp z
          ((liftInv_contDiff (chartIdx a)).differentiable (by simp) z).hasFDerivAt
        rwa [fderiv_shiftS, ContinuousLinearMap.id_comp] at this
      exact hf1.comp_hasDerivWithinAt t hdiff_c.hasDerivWithinAt
    have hG : HasDerivWithinAt Γ (fderiv ℝ (liftInv (chartIdx a)) z v) (Icc (0 : ℝ) 1) t :=
      hcomp.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)
    exact hG.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hxy : (Γ t) 1 = (liftInv (chartIdx a) z) 1 ∧ (Γ t) 2 = (liftInv (chartIdx a) z) 2 := by
    have hpt := heq.self_of_nhdsWithin ht
    exact ⟨by simpa [shiftS] using congrArg (fun u : E 4 => u 1) hpt,
           by simpa [shiftS] using congrArg (fun u : E 4 => u 2) hpt⟩
  have hv_exp : (fun m => derivWithin Γ (Icc (0 : ℝ) 1) t m) =
      fun m => ∑ i : Fin 4, v i * fderiv ℝ (liftInv (chartIdx a)) z (EuclideanSpace.single i 1) m := by
    funext m
    rw [hderiv_eq]
    have hv : v = ∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  rw [hxy.1, hxy.2, hv_exp, GBilin_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GBilin_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := g_pullback (chartIdx a) hz i j
  change R.g a z i j * v i * v j = _
  change chartG (chartIdx a) z i j * v i * v j = _
  rw [hg]
  ring

lemma speedSq_eq_in_chart {γ : ℝ → M} (hγ : IsC1Curve R γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (a : ℕ) (ha : γ t ∈ (R.charts a).source) :
    speedSq R γ t =
      let v := derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t
      ∑ i : Fin 4, ∑ j : Fin 4, R.g a (R.charts a (γ t)) i j * v i * v j := by
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (γ 0).1
  obtain ⟨Γ, _, _, _, hloc⟩ := liftC1Curve hγ s₀ hs₀
  rw [speedSq_eq_GBilin hγ hloc ht]
  obtain ⟨k, heq⟩ := hloc t ht a ha
  set z := R.charts a (γ t)
  have hz : z ∈ (R.charts a).target := (R.charts a).map_source ha
  set v := derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t
  have hdiff_c : DifferentiableWithinAt ℝ (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t :=
    (hγ.2 t ht a ha).differentiableWithinAt (by simp)
  have hderiv_eq : derivWithin Γ (Icc (0 : ℝ) 1) t = fderiv ℝ (liftInv (chartIdx a)) z v := by
    have hf1 : HasFDerivAt (fun w => shiftS k (liftInv (chartIdx a) w))
        (fderiv ℝ (liftInv (chartIdx a)) z) z := by
      have := ((shiftS_contDiff k).differentiable (by simp) (liftInv (chartIdx a) z)).hasFDerivAt.comp z
        ((liftInv_contDiff (chartIdx a)).differentiable (by simp) z).hasFDerivAt
      rwa [fderiv_shiftS, ContinuousLinearMap.id_comp] at this
    exact ((hf1.comp_hasDerivWithinAt t hdiff_c.hasDerivWithinAt).congr_of_eventuallyEq
      heq (heq.self_of_nhdsWithin ht)).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hxy : (Γ t) 1 = (liftInv (chartIdx a) z) 1 ∧ (Γ t) 2 = (liftInv (chartIdx a) z) 2 := by
    have hpt := heq.self_of_nhdsWithin ht
    exact ⟨by simpa [shiftS] using congrArg (fun u : E 4 => u 1) hpt,
           by simpa [shiftS] using congrArg (fun u : E 4 => u 2) hpt⟩
  have hv_exp : (fun m => derivWithin Γ (Icc (0 : ℝ) 1) t m) =
      fun m => ∑ i : Fin 4, v i * fderiv ℝ (liftInv (chartIdx a)) z (EuclideanSpace.single i 1) m := by
    funext m
    rw [hderiv_eq]
    have hv : v = ∑ i : Fin 4, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext r; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp [Finset.sum_apply, map_smul, smul_eq_mul]
  rw [hxy.1, hxy.2, hv_exp, GBilin_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [GBilin_sum_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hg := g_pullback (chartIdx a) hz i j
  change _ = chartG (chartIdx a) z i j * v i * v j
  rw [hg]
  ring

lemma speedSq_continuousOn {γ : ℝ → M} (hγ : IsC1Curve R γ) :
    ContinuousOn (speedSq R γ) (Icc (0 : ℝ) 1) := by
  intro t ht
  obtain ⟨a, ha⟩ := R.cover (γ t)
  have hnear : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, γ u ∈ (R.charts a).source :=
    (hγ.1 t ht).eventually ((R.charts a).open_source.mem_nhds ha)
  have heq : speedSq R γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
      fun u => ∑ i : Fin 4, ∑ j : Fin 4,
        R.g a (R.charts a (γ u)) i j *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j := by
    filter_upwards [hnear, self_mem_nhdsWithin] with u hu huI
    exact speedSq_eq_in_chart hγ huI a hu
  have hc_chart : ContinuousWithinAt (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t :=
    (hγ.2 t ht a ha).continuousWithinAt
  have hc_deriv : ContinuousWithinAt (derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t := by
    have hcd : ContDiffWithinAt ℝ 1 (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t := hγ.2 t ht a ha
    have hfd : ContinuousWithinAt (fderivWithin ℝ (R.charts a ∘ γ) (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) t :=
      (hcd.fderivWithin_right (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp) ht).continuousWithinAt
    have hev : derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) =
        fun u => fderivWithin ℝ (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u 1 := by
      ext u; simp [fderivWithin_derivWithin]
    rw [hev]
    exact hfd.clm_apply continuousWithinAt_const
  have hcont : ContinuousWithinAt
      (fun u => ∑ i : Fin 4, ∑ j : Fin 4,
        R.g a (R.charts a (γ u)) i j *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) (Icc (0 : ℝ) 1) t := by
    have hterm : ∀ i j : Fin 4, ContinuousWithinAt
        (fun u => R.g a (R.charts a (γ u)) i j *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) (Icc (0 : ℝ) 1) t := by
      intro i j
      have hg : ContinuousWithinAt (fun u => R.g a (R.charts a (γ u)) i j) (Icc (0 : ℝ) 1) t :=
        ContinuousAt.comp_continuousWithinAt (g := fun x : E 4 => R.g a x i j) (f := R.charts a ∘ γ)
          ((R.g_smooth a i j).continuousOn.continuousAt
            ((R.charts a).open_target.mem_nhds ((R.charts a).map_source ha))) hc_chart
      have hvi : ContinuousWithinAt (fun u => derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i) (Icc (0 : ℝ) 1) t :=
        ContinuousAt.comp_continuousWithinAt (g := fun z : E 4 => z i) (f := derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1))
          (continuous_e4 i).continuousAt hc_deriv
      have hvj : ContinuousWithinAt (fun u => derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) (Icc (0 : ℝ) 1) t :=
        ContinuousAt.comp_continuousWithinAt (g := fun z : E 4 => z j) (f := derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1))
          (continuous_e4 j).continuousAt hc_deriv
      exact (hg.mul hvi).mul hvj
    have hadd : ∀ {f1 f2 : ℝ → ℝ}, ContinuousWithinAt f1 (Icc (0 : ℝ) 1) t →
        ContinuousWithinAt f2 (Icc (0 : ℝ) 1) t → ContinuousWithinAt (fun u => f1 u + f2 u) (Icc (0 : ℝ) 1) t :=
      fun h1 h2 => h1.add h2
    have hrow : ∀ i : Fin 4, ContinuousWithinAt
        (fun u => ∑ j : Fin 4, R.g a (R.charts a (γ u)) i j *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) (Icc (0 : ℝ) 1) t := fun i => by
      simp_rw [Fin.sum_univ_four]
      exact hadd (hadd (hadd (hterm i 0) (hterm i 1)) (hterm i 2)) (hterm i 3)
    have houter : (fun u => ∑ i : Fin 4, ∑ j : Fin 4,
        R.g a (R.charts a (γ u)) i j *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u i *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) =
      fun u =>
        (∑ j : Fin 4, R.g a (R.charts a (γ u)) 0 j * derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u 0 *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) +
        (∑ j : Fin 4, R.g a (R.charts a (γ u)) 1 j * derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u 1 *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) +
        (∑ j : Fin 4, R.g a (R.charts a (γ u)) 2 j * derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u 2 *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) +
        (∑ j : Fin 4, R.g a (R.charts a (γ u)) 3 j * derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u 3 *
          derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) u j) := by
      ext u; rw [Fin.sum_univ_four]
    rw [houter]
    exact hadd (hadd (hadd (hrow 0) (hrow 1)) (hrow 2)) (hrow 3)
  exact hcont.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)

lemma isC1Curve_of_lift {Γ : ℝ → E 4} (hΓ : ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1)) :
    IsC1Curve R (projM ∘ Γ) := by
  have hproj_cont : Continuous projM :=
    ((AddCircle.continuous_mk' 1).comp (continuous_e4 0)).prodMk
      (continuous_mkE3 (continuous_e4 1) (continuous_e4 2) (continuous_e4 3))
  refine ⟨hproj_cont.comp_continuousOn hΓ.continuousOn, ?_⟩
  intro t ht a ha
  change projM (Γ t) ∈ (mkChart (chartIdx a)).source at ha
  change ContDiffWithinAt ℝ 1 (mkChart (chartIdx a) ∘ (projM ∘ Γ)) (Icc (0 : ℝ) 1) t
  generalize chartIdx a = id at ha ⊢
  set p := projM (Γ t)
  have hs_eq : (sCoord id.sFin p.1 : UnitAddCircle) = ((Γ t) 0 : UnitAddCircle) := coe_sCoord _ _
  have hzdiff : ((sCoord id.sFin p.1 - (Γ t) 0 : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, hs_eq, sub_self]
  rw [AddCircle.coe_eq_zero_iff] at hzdiff
  obtain ⟨k, hk⟩ := hzdiff
  have hk' : sCoord id.sFin p.1 = (Γ t) 0 + k := by simp only [zsmul_eq_mul, mul_one] at hk; linarith
  have hIoo : (Γ t) 0 + k ∈ Ioo (sBase id.sFin) (sBase id.sFin + 1) := by
    rw [← hk']
    have hne : p.1 ≠ (sBase id.sFin : UnitAddCircle) := by
      cases id <;> exact ha.1
    exact sCoord_mem_Ioo hne
  have hopen_s : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, (Γ u) 0 + k ∈ Ioo (sBase id.sFin) (sBase id.sFin + 1) :=
    (((continuous_e4 0).comp_continuousOn hΓ.continuousOn) t ht |>.add continuousWithinAt_const).eventually
      (isOpen_Ioo.mem_nhds hIoo)
  have hopen_src : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] t, projM (Γ u) ∈ (mkChart id).source :=
    (hproj_cont.comp_continuousOn hΓ.continuousOn t ht).eventually ((mkChart id).open_source.mem_nhds ha)
  have heq : (mkChart id ∘ (projM ∘ Γ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] t]
      (fun w => liftFwd id (shiftS k w)) ∘ Γ := by
    filter_upwards [hopen_s, hopen_src] with u hus husrc
    change chartToFun id (projM (Γ u)) = liftFwd id (shiftS k (Γ u))
    have husrc' : projM (Γ u) ∈ chartSource id := husrc
    rw [chartToFun, if_pos husrc']
    congr 1
    have hco : sCoord id.sFin ((Γ u) 0 : UnitAddCircle) = (Γ u) 0 + k := by
      have hper : (((Γ u) 0 : ℝ) : UnitAddCircle) = (((Γ u) 0 + (k : ℝ) : ℝ) : UnitAddCircle) := by
        symm; rw [AddCircle.coe_add]
        have : ((k : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_eq_zero_iff]; exact ⟨k, by simp⟩
        rw [this, add_zero]
      rw [hper, sCoord_coe hus]
    ext i
    fin_cases i
    · simpa [projM, shiftS] using hco
    · rfl
    · rfl
    · rfl
  have hdom : shiftS k (Γ t) ∈ liftDomain id := by
    cases id with
    | axis _ => trivial
    | polar c d => exact ⟨ha.2.1, ha.2.2⟩
    | adapt c => exact ⟨ha.2.1, ha.2.2⟩
  have hc : ContDiffAt ℝ 1 (fun w => liftFwd id (shiftS k w)) (Γ t) :=
    (((liftFwd_contDiffOn id).contDiffAt ((liftDomain_isOpen id).mem_nhds hdom)).comp (Γ t)
      (shiftS_contDiff k).contDiffAt).of_le (by simp)
  exact (hc.comp_contDiffWithinAt t (hΓ t ht)).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin ht)

lemma speedSq_of_lift {Γ : ℝ → E 4} (hΓ : ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    speedSq R (projM ∘ Γ) t =
      GBilin ((Γ t) 1) ((Γ t) 2) (fun i => derivWithin Γ (Icc (0 : ℝ) 1) t i)
        (fun i => derivWithin Γ (Icc (0 : ℝ) 1) t i) := by
  have hγ := isC1Curve_of_lift hΓ
  have hloc : ∀ u ∈ Icc (0 : ℝ) 1, ∀ a : ℕ, (projM ∘ Γ) u ∈ (R.charts a).source →
      ∃ k : ℤ, Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] u]
        fun r => shiftS k (liftInv (chartIdx a) (R.charts a ((projM ∘ Γ) r))) := by
    intro u hu a ha
    have hnear : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] u, (projM ∘ Γ) r ∈ (R.charts a).source :=
      (hγ.1 u hu).eventually ((R.charts a).open_source.mem_nhds ha)
    let g0 : ℝ → ℝ := fun r => (Γ r) 0 - (liftInv (chartIdx a) (R.charts a ((projM ∘ Γ) r))) 0
    have hg0_cont : ContinuousWithinAt g0 (Icc (0 : ℝ) 1) u := by
      have h1 := (hγ.2 u hu a ha).continuousWithinAt
      have h2 := ((continuous_e4 0).comp (liftInv_contDiff (chartIdx a)).continuous).continuousAt.comp_continuousWithinAt h1
      exact ((continuous_e4 0).continuousAt.comp_continuousWithinAt (hΓ.continuousOn u hu)).sub h2
    have hcoe_eq : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] u, ((g0 r : ℝ) : UnitAddCircle) = 0 := by
      filter_upwards [hnear] with r hr
      dsimp only [g0]
      rw [AddCircle.coe_sub]
      have hli : ((liftInv (chartIdx a) (R.charts a (projM (Γ r)))) 0 : UnitAddCircle) = ((Γ r) 0 : UnitAddCircle) :=
        congrArg Prod.fst ((R.charts a).left_inv hr)
      have h0eq : (liftInv (chartIdx a) (R.charts a ((projM ∘ Γ) r))) 0 =
          (liftInv (chartIdx a) (R.charts a (projM (Γ r)))) 0 := rfl
      rw [h0eq, hli, sub_self]
    have hgu : ((g0 u : ℝ) : UnitAddCircle) = 0 := hcoe_eq.self_of_nhdsWithin hu
    rw [AddCircle.coe_eq_zero_iff] at hgu
    obtain ⟨k, hk⟩ := hgu
    have hk' : g0 u = k := by simpa using hk.symm
    have hsmall : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] u, |g0 r - g0 u| < 1 :=
      hg0_cont.eventually (Metric.ball_mem_nhds (g0 u) zero_lt_one)
    refine ⟨k, ?_⟩
    filter_upwards [hnear, hcoe_eq, hsmall] with r hr hrc hrs
    rw [AddCircle.coe_eq_zero_iff] at hrc
    obtain ⟨m, hm⟩ := hrc
    have hm' : g0 r = m := by simpa using hm.symm
    rw [hm', hk'] at hrs
    have hmk : m = k := by
      have habs : |(m - k : ℤ)| < 1 := by exact_mod_cast hrs
      have hlt := abs_lt.mp habs
      omega
    have h0r : (Γ r) 0 = (liftInv (chartIdx a) (R.charts a ((projM ∘ Γ) r))) 0 + k := by
      have : g0 r = k := by rw [hm', hmk]
      dsimp only [g0] at this; linarith
    have hli : projM (liftInv (chartIdx a) (R.charts a (projM (Γ r)))) = projM (Γ r) :=
      (R.charts a).left_inv hr
    ext i
    fin_cases i
    · simpa [shiftS] using h0r
    · have := congrArg (fun q : M => q.2 0) hli
      simpa [shiftS, projM] using this.symm
    · have := congrArg (fun q : M => q.2 1) hli
      simpa [shiftS, projM] using this.symm
    · have := congrArg (fun q : M => q.2 2) hli
      simpa [shiftS, projM] using this.symm
  exact speedSq_eq_GBilin hγ hloc ht

/-- Lower bounds from `curveLen R γ`: radial `F = √(x²+y²+1)` and `w`-coordinate. -/
noncomputable def radF (p : M) : ℝ :=
  Real.sqrt (p.2 0 ^ 2 + p.2 1 ^ 2 + 1)

lemma radF_sub_le_curveLen {γ : ℝ → M} (hγ : IsC1Curve R γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |radF (γ t) - radF (γ 0)| ≤ curveLen R γ := by
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (γ 0).1
  obtain ⟨Γ, hΓ, _, hproj, hloc⟩ := liftC1Curve hγ s₀ hs₀
  let f : ℝ → ℝ := fun u => Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1)
  have hf_eq : ∀ u ∈ Icc (0 : ℝ) 1, f u = radF (γ u) := by
    intro u hu
    have hp := hproj u hu
    simp only [f, radF, ← hp, projM, mkE3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
  have hf_diff : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) := by
    have h1 : ContDiffOn ℝ 1 (fun u => (Γ u) 1) (Icc (0 : ℝ) 1) :=
      (contDiff_e4_one 1).comp_contDiffOn hΓ
    have h2 : ContDiffOn ℝ 1 (fun u => (Γ u) 2) (Icc (0 : ℝ) 1) :=
      (contDiff_e4_one 2).comp_contDiffOn hΓ
    exact (((h1.pow 2).add (h2.pow 2)).add contDiffOn_const).sqrt
      (fun u _ => by positivity)
  have hB_cont : ContinuousOn (fun u => Real.sqrt (speedSq R γ u)) (Icc (0 : ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ)
  have hle_sub : |f t - f 0| ≤ ∫ u in (0 : ℝ)..t, Real.sqrt (speedSq R γ u) := by
    rw [← Real.norm_eq_abs]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le ht.1
      (hf_diff.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
      ((hf_diff.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)))
      (Filter.Eventually.of_forall fun u hu => ?_)
      ((hB_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1)
    have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le.trans ht.2⟩
    have hG_at : HasDerivAt Γ (derivWithin Γ (Icc (0 : ℝ) 1) u) u :=
      ((hΓ.differentiableOn (by simp) u huI).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))
    have h1' : HasDerivAt (fun r => (Γ r) 1) (derivWithin Γ (Icc (0 : ℝ) 1) u 1) u :=
      (hasFDerivAt_e4 1 (Γ u)).comp_hasDerivAt u hG_at
    have h2' : HasDerivAt (fun r => (Γ r) 2) (derivWithin Γ (Icc (0 : ℝ) 1) u 2) u :=
      (hasFDerivAt_e4 2 (Γ u)).comp_hasDerivAt u hG_at
    have hsq' : HasDerivAt (fun r => (Γ r) 1 ^ 2 + (Γ r) 2 ^ 2 + 1)
        (2 * (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 +
         2 * (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2) u := by
      have ha : HasDerivAt (fun r => (Γ r) 1 ^ 2) (2 * (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1) u := by
        have := h1'.mul h1'
        have hfun : (fun r => (Γ r) 1 ^ 2) = fun r => (Γ r) 1 * (Γ r) 1 := by ext r; ring
        have hval : 2 * (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 =
            derivWithin Γ (Icc (0 : ℝ) 1) u 1 * (Γ u) 1 + (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 := by ring
        rw [hfun, hval]; exact this
      have hb : HasDerivAt (fun r => (Γ r) 2 ^ 2) (2 * (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2) u := by
        have := h2'.mul h2'
        have hfun : (fun r => (Γ r) 2 ^ 2) = fun r => (Γ r) 2 * (Γ r) 2 := by ext r; ring
        have hval : 2 * (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2 =
            derivWithin Γ (Icc (0 : ℝ) 1) u 2 * (Γ u) 2 + (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2 := by ring
        rw [hfun, hval]; exact this
      exact (ha.add hb).add_const 1
    have hpos : (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1 ≠ 0 := by positivity
    have hf' := hsq'.sqrt hpos
    rw [hf'.deriv, Real.norm_eq_abs, speedSq_eq_GBilin hγ hloc huI]
    have hsq_bound : ((2 * (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 +
          2 * (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2) /
          (2 * Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1))) ^ 2 ≤
        GBilin ((Γ u) 1) ((Γ u) 2) (fun i => derivWithin Γ (Icc (0 : ℝ) 1) u i)
          (fun i => derivWithin Γ (Icc (0 : ℝ) 1) u i) := by
      have hsimp : ((2 * (Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 +
            2 * (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2) /
            (2 * Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1))) ^ 2 =
          ((Γ u) 1 * derivWithin Γ (Icc (0 : ℝ) 1) u 1 +
           (Γ u) 2 * derivWithin Γ (Icc (0 : ℝ) 1) u 2) ^ 2 /
          ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1) := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hpos]
      rw [hsimp]
      exact GBilin_self_ge_rad _ _ _
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq_bound
  have hle_full : (∫ u in (0 : ℝ)..t, Real.sqrt (speedSq R γ u)) ≤ curveLen R γ := by
    unfold curveLen
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hB_cont.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1)
      ((hB_cont.mono (Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable_of_Icc (μ := volume) ht.2)
    have hnonneg : 0 ≤ ∫ u in t..1, Real.sqrt (speedSq R γ u) :=
      intervalIntegral.integral_nonneg ht.2 (fun _ _ => Real.sqrt_nonneg _)
    linarith
  rw [← hf_eq t ht, ← hf_eq 0 ⟨le_rfl, zero_le_one⟩]
  exact hle_sub.trans hle_full

lemma w_sub_le_curveLen {γ : ℝ → M} (hγ : IsC1Curve R γ) :
    |(γ 1).2 2 - (γ 0).2 2| ≤ curveLen R γ := by
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective (γ 0).1
  obtain ⟨Γ, hΓ, _, hproj, hloc⟩ := liftC1Curve hγ s₀ hs₀
  let f : ℝ → ℝ := fun u => (Γ u) 3
  have hf_eq : ∀ u ∈ Icc (0 : ℝ) 1, f u = (γ u).2 2 := by
    intro u hu
    have hp := hproj u hu
    simp only [f, ← hp, projM, mkE3_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hf_diff : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) :=
    (contDiff_e4_one 3).comp_contDiffOn hΓ
  have hB_cont : ContinuousOn (fun u => Real.sqrt (speedSq R γ u)) (Icc (0 : ℝ) 1) :=
    Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ)
  rw [← hf_eq 1 ⟨zero_le_one, le_rfl⟩, ← hf_eq 0 ⟨le_rfl, zero_le_one⟩, ← Real.norm_eq_abs]
  refine norm_sub_le_integral_of_norm_deriv_le_of_le zero_le_one
    hf_diff.continuousOn (hf_diff.differentiableOn (by simp) |>.mono Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun u hu => ?_)
    (hB_cont.intervalIntegrable_of_Icc zero_le_one)
  have huI : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
  have hG_at : HasDerivAt Γ (derivWithin Γ (Icc (0 : ℝ) 1) u) u :=
    ((hΓ.differentiableOn (by simp) u huI).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hu.1 hu.2)
  have hf' : HasDerivAt f (derivWithin Γ (Icc (0 : ℝ) 1) u 3) u :=
    (hasFDerivAt_e4 3 (Γ u)).comp_hasDerivAt u hG_at
  rw [hf'.deriv, Real.norm_eq_abs, speedSq_eq_GBilin hγ hloc huI, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (GBilin_self_ge_sq3 _ _ _)

lemma curveLen_nonneg (γ : ℝ → M) : 0 ≤ curveLen R γ :=
  intervalIntegral.integral_nonneg zero_le_one (fun _ _ => Real.sqrt_nonneg _)

lemma exists_c1Curve (p q : M) :
    ∃ γ : ℝ → M, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q := by
  obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨s₁, hs₁⟩ := QuotientAddGroup.mk_surjective q.1
  let Γ : ℝ → E 4 := fun t =>
    mkE4 ((1 - t) * s₀ + t * s₁) ((1 - t) * p.2 0 + t * q.2 0)
      ((1 - t) * p.2 1 + t * q.2 1) ((1 - t) * p.2 2 + t * q.2 2)
  have hΓ : ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1) := by
    refine contDiffOn_mkE4 ?_ ?_ ?_ ?_ <;>
      exact (((contDiffOn_const.sub contDiffOn_id).mul contDiffOn_const).add
        (contDiffOn_id.mul contDiffOn_const))
  refine ⟨projM ∘ Γ, isC1Curve_of_lift hΓ, ?_, ?_⟩
  · rcases p with ⟨sp, vp⟩
    refine Prod.ext (by simpa [Γ, projM] using hs₀) ?_
    ext i; fin_cases i <;> simp [Γ, projM]
  · rcases q with ⟨sq, vq⟩
    refine Prod.ext (by simpa [Γ, projM] using hs₁) ?_
    ext i; fin_cases i <;> simp [Γ, projM]

lemma riemDist_bddBelow (p q : M) :
    BddBelow { L : ℝ | ∃ γ : ℝ → M, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q ∧ curveLen R γ = L } :=
  ⟨0, by rintro L ⟨γ, _, _, _, rfl⟩; exact curveLen_nonneg γ⟩

lemma riemDist_nonempty (p q : M) :
    { L : ℝ | ∃ γ : ℝ → M, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q ∧ curveLen R γ = L }.Nonempty := by
  obtain ⟨γ, hγ, h0, h1⟩ := exists_c1Curve p q
  exact ⟨curveLen R γ, γ, hγ, h0, h1, rfl⟩

lemma riemDist_le_curveLen {p q : M} {γ : ℝ → M} (hγ : IsC1Curve R γ) (h0 : γ 0 = p) (h1 : γ 1 = q) :
    riemDist R p q ≤ curveLen R γ :=
  csInf_le (riemDist_bddBelow p q) ⟨γ, hγ, h0, h1, rfl⟩

lemma radF_sub_le_riemDist (p q : M) : |radF q - radF p| ≤ riemDist R p q := by
  refine le_csInf (riemDist_nonempty p q) ?_
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  rw [← h0, ← h1]
  exact radF_sub_le_curveLen hγ ⟨zero_le_one, le_rfl⟩

lemma w_sub_le_riemDist (p q : M) : |q.2 2 - p.2 2| ≤ riemDist R p q := by
  refine le_csInf (riemDist_nonempty p q) ?_
  rintro L ⟨γ, hγ, h0, h1, rfl⟩
  rw [← h0, ← h1]
  exact w_sub_le_curveLen hγ

/-! #### Smooth Cubic Reparametrization & Triangle Inequality for `riemDist` -/

private def smoothStep (t : ℝ) : ℝ := 3 * t ^ 2 - 2 * t ^ 3

private lemma hasDerivAt_smoothStep (t : ℝ) :
    HasDerivAt smoothStep (6 * t * (1 - t)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * (2 * t)) t := by
    have := (hasDerivAt_pow 2 t).const_mul 3
    simpa [pow_one] using this
  have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * (3 * t ^ 2)) t := by
    have := (hasDerivAt_pow 3 t).const_mul 2
    simpa using this
  have h := h1.sub h2
  have heq : 6 * t * (1 - t) = 3 * (2 * t) - 2 * (3 * t ^ 2) := by ring
  rw [heq]; exact h

private lemma smoothStep_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    smoothStep t ∈ Icc (0 : ℝ) 1 := by
  unfold smoothStep
  constructor
  · nlinarith [ht.1, ht.2, sq_nonneg t]
  · nlinarith [ht.1, ht.2, sq_nonneg (1 - t)]

private lemma smoothStep_deriv_nonneg {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ 6 * t * (1 - t) := by nlinarith [ht.1, ht.2]

private lemma integral_reparam_step {a b : ℝ} (hab : a ≤ b) {φ φ' : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ' t) t)
    (hφ'_cont : ContinuousOn φ' (Icc a b))
    (hφ_mem : ∀ t ∈ Icc a b, φ t ∈ Icc (0 : ℝ) 1)
    (hφa : φ a = 0) (hφb : φ b = 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ t in a..b, φ' t * g (φ t)) = ∫ u in (0 : ℝ)..1, g u := by
  let gExt : ℝ → ℝ := fun u => g (Set.projIcc (0 : ℝ) 1 zero_le_one u).val
  have hgExt_cont : Continuous gExt :=
    hg.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc (0 : ℝ) 1 zero_le_one x).2)
  have hgExt_eq : ∀ u ∈ Icc (0 : ℝ) 1, gExt u = g u := fun u hu => by
    simp [gExt, Set.projIcc_of_mem zero_le_one hu]
  let G : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, gExt s
  have hG_deriv : ∀ u : ℝ, HasDerivAt G (gExt u) u := fun u =>
    intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 u)
      (hgExt_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hgExt_cont.continuousAt
  have hφ_cont : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hcomp_deriv : ∀ t ∈ Icc a b, HasDerivAt (fun r => G (φ r)) (φ' t * g (φ t)) t := by
    intro t ht
    have h1 := (hG_deriv (φ t)).comp t (hφ t ht)
    rw [hgExt_eq (φ t) (hφ_mem t ht), mul_comm] at h1
    exact h1
  have hint : IntervalIntegrable (fun t => φ' t * g (φ t)) volume a b :=
    (hφ'_cont.mul (hg.comp hφ_cont hφ_mem)).intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hcomp_deriv t (Ioo_subset_Icc_self ht)) hint
  rw [hftc, hφb, hφa]
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  rw [hG0, sub_zero]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  exact hgExt_eq u hu

private lemma GBilin_smul (x y c : ℝ) (u : Fin 4 → ℝ) :
    GBilin x y (fun i => c * u i) (fun i => c * u i) = c ^ 2 * GBilin x y u u := by
  unfold GBilin
  split_ifs <;> ring

private lemma concat_c1_lift {Γ₁ Γ₂ : ℝ → E 4}
    (hΓ₁ : ContDiffOn ℝ 1 Γ₁ (Icc (0 : ℝ) 1))
    (hΓ₂ : ContDiffOn ℝ 1 Γ₂ (Icc (0 : ℝ) 1))
    (hjoin : Γ₁ 1 = Γ₂ 0) :
    let φ₁ : ℝ → ℝ := fun t => smoothStep (2 * t)
    let φ₂ : ℝ → ℝ := fun t => smoothStep (2 * t - 1)
    let Γ : ℝ → E 4 := fun t => if t ≤ 1 / 2 then Γ₁ (φ₁ t) else Γ₂ (φ₂ t)
    ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 2),
      derivWithin Γ (Icc (0 : ℝ) 1) t =
        (2 * (6 * (2 * t) * (1 - 2 * t))) • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t)) ∧
    (∀ t ∈ Icc (1 / 2 : ℝ) 1,
      derivWithin Γ (Icc (0 : ℝ) 1) t =
        (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t)) := by
  intro φ₁ φ₂ Γ
  let ψ₁ : ℝ → ℝ := fun t => 2 * (6 * (2 * t) * (1 - 2 * t))
  let ψ₂ : ℝ → ℝ := fun t => 2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))
  let Γ' : ℝ → E 4 := fun t =>
    if t ≤ 1 / 2 then ψ₁ t • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t)
    else ψ₂ t • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t)
  have hφ₁_d : ∀ t : ℝ, HasDerivAt φ₁ (ψ₁ t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hcomp := (hasDerivAt_smoothStep (2 * t)).comp t hlin
    have hval : ψ₁ t = 6 * (2 * t) * (1 - 2 * t) * 2 := by dsimp only [ψ₁]; ring
    rw [hval]; exact hcomp
  have hφ₂_d : ∀ t : ℝ, HasDerivAt φ₂ (ψ₂ t) t := by
    intro t
    have hlin : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have hcomp := (hasDerivAt_smoothStep (2 * t - 1)).comp t hlin
    have hval : ψ₂ t = 6 * (2 * t - 1) * (1 - (2 * t - 1)) * 2 := by dsimp only [ψ₂]; ring
    rw [hval]; exact hcomp
  have hφ₁_mem : ∀ t ∈ Icc (0 : ℝ) (1 / 2), φ₁ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hφ₂_mem : ∀ t ∈ Icc (1 / 2 : ℝ) 1, φ₂ t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hL_deriv : ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      HasDerivWithinAt (fun r => Γ₁ (φ₁ r)) (ψ₁ t • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t))
        (Icc (0 : ℝ) (1 / 2)) t := by
    intro t ht
    have hd1 : HasDerivWithinAt Γ₁ (derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t)) (Icc (0 : ℝ) 1) (φ₁ t) :=
      (hΓ₁.differentiableOn (by simp) _ (hφ₁_mem t ht)).hasDerivWithinAt
    exact hd1.scomp t (hφ₁_d t).hasDerivWithinAt (fun r hr => hφ₁_mem r hr)
  have hR_deriv : ∀ t ∈ Icc (1 / 2 : ℝ) 1,
      HasDerivWithinAt (fun r => Γ₂ (φ₂ r)) (ψ₂ t • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t))
        (Icc (1 / 2 : ℝ) 1) t := by
    intro t ht
    have hd2 : HasDerivWithinAt Γ₂ (derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t)) (Icc (0 : ℝ) 1) (φ₂ t) :=
      (hΓ₂.differentiableOn (by simp) _ (hφ₂_mem t ht)).hasDerivWithinAt
    exact hd2.scomp t (hφ₂_d t).hasDerivWithinAt (fun r hr => hφ₂_mem r hr)
  have hhalf_eq : Γ₁ (φ₁ (1 / 2)) = Γ₂ (φ₂ (1 / 2)) := by
    have h1 : φ₁ (1 / 2) = 1 := by dsimp only [φ₁, smoothStep]; norm_num
    have h2 : φ₂ (1 / 2) = 0 := by dsimp only [φ₂, smoothStep]; norm_num
    rw [h1, h2, hjoin]
  have hΓ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt Γ (Γ' t) (Icc (0 : ℝ) 1) t := by
    intro t ht
    rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
    · have hsub : Icc (0 : ℝ) (1 / 2) ∈ 𝓝[Icc (0 : ℝ) 1] t := by
        refine mem_nhdsWithin.mpr ⟨Iio (1 / 2), isOpen_Iio, hlt, ?_⟩
        intro u ⟨hu1, hu2⟩; exact ⟨hu2.1, le_of_lt hu1⟩
      have heq : Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t] fun r => Γ₁ (φ₁ r) := by
        filter_upwards [hsub] with r hr; exact if_pos hr.2
      have hd := (hL_deriv t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hsub
      have hG't : Γ' t = ψ₁ t • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t) := if_pos hlt.le
      rw [hG't]
      exact hd.congr_of_eventuallyEq heq (if_pos hlt.le)
    · have hψ1 : ψ₁ (1 / 2) = 0 := by dsimp only [ψ₁]; ring
      have hψ2 : ψ₂ (1 / 2) = 0 := by dsimp only [ψ₂]; ring
      have hL : HasDerivWithinAt Γ 0 (Icc (0 : ℝ) (1 / 2)) (1 / 2) := by
        have hd := hL_deriv (1 / 2) ⟨by norm_num, le_rfl⟩
        rw [hψ1, zero_smul] at hd
        exact hd.congr (fun r hr => if_pos hr.2) (if_pos le_rfl)
      have hR : HasDerivWithinAt Γ 0 (Icc (1 / 2 : ℝ) 1) (1 / 2) := by
        have hd := hR_deriv (1 / 2) ⟨le_rfl, by norm_num⟩
        rw [hψ2, zero_smul] at hd
        refine hd.congr (fun r hr => ?_) ?_
        · by_cases hle : r ≤ 1 / 2
          · have hr' : r = 1 / 2 := le_antisymm hle hr.1
            subst hr'; rw [show Γ (1 / 2) = Γ₁ (φ₁ (1 / 2)) from if_pos le_rfl, hhalf_eq]
          · exact if_neg hle
        · rw [show Γ (1 / 2) = Γ₁ (φ₁ (1 / 2)) from if_pos le_rfl, hhalf_eq]
      have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 = Icc (0 : ℝ) 1 :=
        Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      have hboth := hL.union hR
      rw [hunion] at hboth
      have hG'h : Γ' (1 / 2) = 0 := by rw [show Γ' (1 / 2) = ψ₁ (1 / 2) • _ from if_pos le_rfl, hψ1, zero_smul]
      rwa [hG'h]
    · have hsub : Icc (1 / 2 : ℝ) 1 ∈ 𝓝[Icc (0 : ℝ) 1] t := by
        refine mem_nhdsWithin.mpr ⟨Ioi (1 / 2), isOpen_Ioi, hgt, ?_⟩
        intro u ⟨hu1, hu2⟩; exact ⟨le_of_lt hu1, hu2.2⟩
      have heq : Γ =ᶠ[𝓝[Icc (0 : ℝ) 1] t] fun r => Γ₂ (φ₂ r) := by
        have hopen : ∀ᶠ r in 𝓝[Icc (0 : ℝ) 1] t, (1 / 2 : ℝ) < r :=
          nhdsWithin_le_nhds (Ioi_mem_nhds hgt)
        filter_upwards [hopen] with r hr; exact if_neg (not_le.mpr hr)
      have hd := (hR_deriv t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hsub
      have hG't : Γ' t = ψ₂ t • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t) := if_neg (not_le.mpr hgt)
      rw [hG't]
      exact hd.congr_of_eventuallyEq heq (if_neg (not_le.mpr hgt))
  have hderiv_eq : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin Γ (Icc (0 : ℝ) 1) t = Γ' t := fun t ht =>
    (hΓ_deriv t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
  have hΓ'_cont : ContinuousOn Γ' (Icc (0 : ℝ) 1) := by
    have hd1_cont : ContinuousOn (derivWithin Γ₁ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (hΓ₁.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn
    have hd2_cont : ContinuousOn (derivWithin Γ₂ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (hΓ₂.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn
    have hψ1_cont : Continuous ψ₁ := by unfold ψ₁; fun_prop
    have hψ2_cont : Continuous ψ₂ := by unfold ψ₂; fun_prop
    have hφ1_cont : Continuous φ₁ := by unfold φ₁ smoothStep; fun_prop
    have hφ2_cont : Continuous φ₂ := by unfold φ₂ smoothStep; fun_prop
    have hL_cont : ContinuousOn (fun t => ψ₁ t • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t))
        (Icc (0 : ℝ) (1 / 2)) :=
      hψ1_cont.continuousOn.smul (hd1_cont.comp hφ1_cont.continuousOn hφ₁_mem)
    have hR_cont : ContinuousOn (fun t => ψ₂ t • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t))
        (Icc (1 / 2 : ℝ) 1) :=
      hψ2_cont.continuousOn.smul (hd2_cont.comp hφ2_cont.continuousOn hφ₂_mem)
    have hL' : ContinuousOn Γ' (Icc (0 : ℝ) (1 / 2)) :=
      hL_cont.congr fun t ht => if_pos ht.2
    have hR' : ContinuousOn Γ' (Icc (1 / 2 : ℝ) 1) := by
      refine hR_cont.congr fun t ht => ?_
      by_cases hle : t ≤ 1 / 2
      · have ht' : t = 1 / 2 := le_antisymm hle ht.1
        subst ht'
        have h1 : ψ₁ (1 / 2) = 0 := by dsimp only [ψ₁]; ring
        have h2 : ψ₂ (1 / 2) = 0 := by dsimp only [ψ₂]; ring
        change Γ' (1 / 2) = ψ₂ (1 / 2) • derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ (1 / 2))
        rw [show Γ' (1 / 2) = ψ₁ (1 / 2) • _ from if_pos le_rfl, h1, h2, zero_smul, zero_smul]
      · exact if_neg hle
    have hunion : Icc (0 : ℝ) (1 / 2) ∪ Icc (1 / 2 : ℝ) 1 = Icc (0 : ℝ) 1 :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← hunion]
    exact hL'.union_of_isClosed hR' isClosed_Icc isClosed_Icc
  refine ⟨?_, ?_, ?_⟩
  · have h1eq : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
    rw [h1eq, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
    refine ⟨fun t ht => (hΓ_deriv t ht).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hΓ'_cont.congr hderiv_eq
  · intro t ht
    rw [hderiv_eq t ⟨ht.1, ht.2.trans (by norm_num)⟩]
    exact if_pos ht.2
  · intro t ht
    rw [hderiv_eq t ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩]
    by_cases hle : t ≤ 1 / 2
    · have ht' : t = 1 / 2 := le_antisymm hle ht.1
      subst ht'
      have h1 : ψ₁ (1 / 2) = 0 := by dsimp only [ψ₁]; ring
      have h2 : (2 * (6 * (2 * (1 / 2 : ℝ) - 1) * (1 - (2 * (1 / 2) - 1)))) = 0 := by ring
      rw [show Γ' (1 / 2) = ψ₁ (1 / 2) • _ from if_pos le_rfl, h1, h2, zero_smul, zero_smul]
    · exact if_neg hle

lemma riemDist_triangle (p q r : M) : riemDist R p r ≤ riemDist R p q + riemDist R q r := by
  have hstep : ∀ L₁ ∈ { L | ∃ γ, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q ∧ curveLen R γ = L },
      ∀ L₂ ∈ { L | ∃ γ, IsC1Curve R γ ∧ γ 0 = q ∧ γ 1 = r ∧ curveLen R γ = L },
      riemDist R p r ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, hγ₁, h10, h11, rfl⟩ L₂ ⟨γ₂, hγ₂, h20, h21, rfl⟩
    obtain ⟨s₀, hs₀⟩ := QuotientAddGroup.mk_surjective p.1
    obtain ⟨Γ₁, hΓ₁, _, hproj₁, hloc₁⟩ := liftC1Curve hγ₁ s₀ (by rw [h10]; exact hs₀)
    have hs₁ : ((Γ₁ 1) 0 : UnitAddCircle) = (γ₂ 0).1 := by
      have hp1 := hproj₁ 1 ⟨zero_le_one, le_rfl⟩
      rw [h20, ← h11, ← hp1]; rfl
    obtain ⟨Γ₂, hΓ₂, hΓ₂0, hproj₂, hloc₂⟩ := liftC1Curve hγ₂ ((Γ₁ 1) 0) hs₁
    have hjoin : Γ₁ 1 = Γ₂ 0 := by
      rw [hΓ₂0, h20, ← h11]
      have hp1 := hproj₁ 1 ⟨zero_le_one, le_rfl⟩
      ext i
      fin_cases i
      · rfl
      · exact congrArg (fun x : M => x.2 0) hp1
      · exact congrArg (fun x : M => x.2 1) hp1
      · exact congrArg (fun x : M => x.2 2) hp1
    obtain ⟨hΓ_c1, hΓ_dL, hΓ_dR⟩ := concat_c1_lift hΓ₁ hΓ₂ hjoin
    let φ₁ : ℝ → ℝ := fun t => smoothStep (2 * t)
    let φ₂ : ℝ → ℝ := fun t => smoothStep (2 * t - 1)
    let Γ : ℝ → E 4 := fun t => if t ≤ 1 / 2 then Γ₁ (φ₁ t) else Γ₂ (φ₂ t)
    let γ : ℝ → M := projM ∘ Γ
    have hγ : IsC1Curve R γ := isC1Curve_of_lift hΓ_c1
    have hγ0 : γ 0 = p := by
      have h0 : φ₁ 0 = 0 := by simp [φ₁, smoothStep]
      change projM (Γ 0) = p
      simp only [Γ, show (0 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte, h0]
      rw [hproj₁ 0 ⟨le_rfl, zero_le_one⟩, h10]
    have hγ1 : γ 1 = r := by
      have h1 : φ₂ 1 = 1 := by simp [φ₂, smoothStep]; norm_num
      change projM (Γ 1) = r
      simp only [Γ, show ¬((1 : ℝ) ≤ 1 / 2) by norm_num, ↓reduceIte, h1]
      rw [hproj₂ 1 ⟨zero_le_one, le_rfl⟩, h21]
    have hlen : curveLen R γ = curveLen R γ₁ + curveLen R γ₂ := by
      have hc : ContinuousOn (fun t => Real.sqrt (speedSq R γ t)) (Icc (0 : ℝ) 1) :=
        Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ)
      unfold curveLen
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hc.mono (Icc_subset_Icc le_rfl (by norm_num : (1 / 2 : ℝ) ≤ 1))).intervalIntegrable_of_Icc (by norm_num))
        ((hc.mono (Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl)).intervalIntegrable_of_Icc (by norm_num))]
      have hL_int : (∫ t in (0 : ℝ)..(1 / 2), Real.sqrt (speedSq R γ t)) =
          ∫ u in (0 : ℝ)..1, Real.sqrt (speedSq R γ₁ u) := by
        have hcongr : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
            Real.sqrt (speedSq R γ t) =
              (2 * (6 * (2 * t) * (1 - 2 * t))) * Real.sqrt (speedSq R γ₁ (φ₁ t)) := by
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (by norm_num)⟩
          have hφt : φ₁ t ∈ Icc (0 : ℝ) 1 := smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [speedSq_of_lift hΓ_c1 htI, hΓ_dL t ht, speedSq_eq_GBilin hγ₁ hloc₁ hφt]
          have hΓt : Γ t = Γ₁ (φ₁ t) := if_pos ht.2
          change Real.sqrt (GBilin ((Γ t) 1) ((Γ t) 2) _ _) = _
          rw [hΓt]
          have hsc : (fun i => ((2 * (6 * (2 * t) * (1 - 2 * t))) • derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t)) i) =
              fun i => (2 * (6 * (2 * t) * (1 - 2 * t))) * derivWithin Γ₁ (Icc (0 : ℝ) 1) (φ₁ t) i := rfl
          rw [hsc, GBilin_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith [ht.1, ht.2])]
        rw [intervalIntegral.integral_congr hcongr]
        refine integral_reparam_step (by norm_num)
          (fun t _ => by
            have hcomp := (hasDerivAt_smoothStep (2 * t)).comp t (by simpa using (hasDerivAt_id t).const_mul 2)
            have hval : 2 * (6 * (2 * t) * (1 - 2 * t)) = 6 * (2 * t) * (1 - 2 * t) * 2 := by ring
            rw [hval]; exact hcomp)
          (by fun_prop)
          (fun t ht => smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (by dsimp only [φ₁, smoothStep]; norm_num)
          (by dsimp only [φ₁, smoothStep]; norm_num)
          (Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ₁))
      have hR_int : (∫ t in (1 / 2 : ℝ)..1, Real.sqrt (speedSq R γ t)) =
          ∫ u in (0 : ℝ)..1, Real.sqrt (speedSq R γ₂ u) := by
        have hcongr : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1,
            Real.sqrt (speedSq R γ t) =
              (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) * Real.sqrt (speedSq R γ₂ (φ₂ t)) := by
          intro t ht
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1, ht.2⟩
          have hφt : φ₂ t ∈ Icc (0 : ℝ) 1 := smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [speedSq_of_lift hΓ_c1 htI, hΓ_dR t ht, speedSq_eq_GBilin hγ₂ hloc₂ hφt]
          have hΓt : Γ t = Γ₂ (φ₂ t) := by
            by_cases hle : t ≤ 1 / 2
            · have ht' : t = 1 / 2 := le_antisymm hle ht.1
              subst ht'
              have h1 : φ₁ (1 / 2) = 1 := by dsimp only [φ₁, smoothStep]; norm_num
              have h2 : φ₂ (1 / 2) = 0 := by dsimp only [φ₂, smoothStep]; norm_num
              rw [show Γ (1 / 2) = Γ₁ (φ₁ (1 / 2)) from if_pos le_rfl, h1, h2, hjoin]
            · exact if_neg hle
          change Real.sqrt (GBilin ((Γ t) 1) ((Γ t) 2) _ _) = _
          rw [hΓt]
          have hsc : (fun i => ((2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) •
                derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t)) i) =
              fun i => (2 * (6 * (2 * t - 1) * (1 - (2 * t - 1)))) *
                derivWithin Γ₂ (Icc (0 : ℝ) 1) (φ₂ t) i := rfl
          rw [hsc, GBilin_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by nlinarith [ht.1, ht.2])]
        rw [intervalIntegral.integral_congr hcongr]
        refine integral_reparam_step (by norm_num)
          (fun t _ => by
            have hlin : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 t := by
              simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
            have hcomp := (hasDerivAt_smoothStep (2 * t - 1)).comp t hlin
            have hval : 2 * (6 * (2 * t - 1) * (1 - (2 * t - 1))) = 6 * (2 * t - 1) * (1 - (2 * t - 1)) * 2 := by ring
            rw [hval]; exact hcomp)
          (by fun_prop)
          (fun t ht => smoothStep_mem_Icc ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          (by dsimp only [φ₂, smoothStep]; norm_num)
          (by dsimp only [φ₂, smoothStep]; norm_num)
          (Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ₂))
      rw [hL_int, hR_int]
    rw [← hlen]
    exact riemDist_le_curveLen hγ hγ0 hγ1
  have h1 : ∀ L₁ ∈ { L | ∃ γ, IsC1Curve R γ ∧ γ 0 = p ∧ γ 1 = q ∧ curveLen R γ = L },
      riemDist R p r - L₁ ≤ riemDist R q r := by
    intro L₁ hL₁
    refine le_csInf (riemDist_nonempty q r) fun L₂ hL₂ => ?_
    linarith [hstep L₁ hL₁ L₂ hL₂]
  have h2 : riemDist R p r - riemDist R q r ≤ riemDist R p q := by
    refine le_csInf (riemDist_nonempty p q) fun L₁ hL₁ => ?_
    linarith [h1 L₁ hL₁]
  linarith

lemma riemDist_tendsto_zero (p : M) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in 𝓝 p, riemDist R q p < ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := R.cover p
  set z₀ := R.charts a p
  have hz₀ : z₀ ∈ (R.charts a).target := (R.charts a).map_source ha
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (R.charts a).open_target z₀ hz₀
  have hcb_sub : Metric.closedBall z₀ (δ / 2) ⊆ (R.charts a).target :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  let Gnorm : E 4 → ℝ := fun z => ∑ i : Fin 4, ∑ j : Fin 4, |R.g a z i j|
  have hGnorm_cont : ContinuousOn Gnorm (Metric.closedBall z₀ (δ / 2)) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((R.g_smooth a i j).continuousOn.mono hcb_sub).abs
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ (δ / 2)).exists_bound_of_continuousOn hGnorm_cont
  have hB_nonneg : 0 ≤ B := by
    have h0 := hB z₀ (Metric.mem_closedBall_self (by positivity))
    have hgn : 0 ≤ Gnorm z₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [Real.norm_of_nonneg hgn] at h0
    exact hgn.trans h0
  let η : ℝ := min (δ / 2) (ε / (Real.sqrt B + 1))
  have hη_pos : 0 < η := lt_min (by positivity) (div_pos hε (by positivity))
  have hcont : ContinuousAt (R.charts a) p :=
    (R.charts a).continuousOn_toFun.continuousAt ((R.charts a).open_source.mem_nhds ha)
  have hnear_src : ∀ᶠ q in 𝓝 p, q ∈ (R.charts a).source :=
    (R.charts a).open_source.mem_nhds ha
  have hnear_ball : ∀ᶠ q in 𝓝 p, dist (R.charts a q) z₀ < η :=
    hcont.eventually (Metric.ball_mem_nhds z₀ hη_pos)
  filter_upwards [hnear_src, hnear_ball] with q hq hdist
  set z₁ := R.charts a q
  let L : ℝ → E 4 := fun t => (1 - t) • z₁ + t • z₀
  have hL_in : ∀ t ∈ Icc (0 : ℝ) 1, L t ∈ Metric.closedBall z₀ (δ / 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : L t - z₀ = (1 - t) • (z₁ - z₀) := by
      dsimp only [L]; module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    have hle1 : (1 - t) * ‖z₁ - z₀‖ ≤ 1 * ‖z₁ - z₀‖ :=
      mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
    have hle2 : ‖z₁ - z₀‖ < δ / 2 := (by simpa [dist_eq_norm] using hdist : ‖z₁ - z₀‖ < η).trans_le (min_le_left _ _)
    linarith
  have hL_cd : ContDiffOn ℝ 1 L (Icc (0 : ℝ) 1) := by
    have : ContDiff ℝ 1 L :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
    exact this.contDiffOn
  let Γ : ℝ → E 4 := fun t => liftInv (chartIdx a) (L t)
  have hΓ_cd : ContDiffOn ℝ 1 Γ (Icc (0 : ℝ) 1) :=
    ((liftInv_contDiff (chartIdx a)).of_le (by simp)).comp_contDiffOn hL_cd
  let γ : ℝ → M := projM ∘ Γ
  have hγ : IsC1Curve R γ := isC1Curve_of_lift hΓ_cd
  have hγ_eq : ∀ t ∈ Icc (0 : ℝ) 1, γ t = (R.charts a).symm (L t) := fun _ _ => rfl
  have hγ0 : γ 0 = q := by
    rw [hγ_eq 0 ⟨le_rfl, zero_le_one⟩]
    have hL0 : L 0 = z₁ := by simp [L]
    rw [hL0]
    exact (R.charts a).left_inv hq
  have hγ1 : γ 1 = p := by
    rw [hγ_eq 1 ⟨zero_le_one, le_rfl⟩]
    have hL1 : L 1 = z₀ := by simp [L]
    rw [hL1]
    exact (R.charts a).left_inv ha
  have hspeed : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (speedSq R γ t) ≤ Real.sqrt B * dist z₁ z₀ := by
    intro t ht
    have hLt : L t ∈ (R.charts a).target := hcb_sub (hL_in t ht)
    have hγt_src : γ t ∈ (R.charts a).source := by
      rw [hγ_eq t ht]; exact (R.charts a).map_target hLt
    rw [speedSq_eq_in_chart hγ ht a hγt_src]
    have hcomp_eq : ∀ u ∈ Icc (0 : ℝ) 1, (R.charts a ∘ γ) u = L u := fun u hu => by
      change R.charts a ((R.charts a).symm (L u)) = L u
      exact (R.charts a).right_inv (hcb_sub (hL_in u hu))
    have hL_deriv : HasDerivAt L (z₀ - z₁) t := by
      have h1 : HasDerivAt (fun r : ℝ => (1 - r) • z₁) ((-1 : ℝ) • z₁) t := by
        have h := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const z₁
        simpa using h
      have h2 : HasDerivAt (fun r : ℝ => r • z₀) ((1 : ℝ) • z₀) t :=
        (hasDerivAt_id t).smul_const z₀
      have h3 := h1.add h2
      have hval : z₀ - z₁ = (-1 : ℝ) • z₁ + (1 : ℝ) • z₀ := by module
      rw [hval]; exact h3
    have hdv : derivWithin (R.charts a ∘ γ) (Icc (0 : ℝ) 1) t = z₀ - z₁ := by
      have h1 : HasDerivWithinAt (R.charts a ∘ γ) (z₀ - z₁) (Icc (0 : ℝ) 1) t :=
        hL_deriv.hasDerivWithinAt.congr hcomp_eq (hcomp_eq t ht)
      exact h1.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)
    have hchar : R.charts a (γ t) = L t := hcomp_eq t ht
    rw [hdv, hchar]
    have hbound : (∑ i : Fin 4, ∑ j : Fin 4, R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j) ≤
        B * dist z₁ z₀ ^ 2 := by
      have hcoord : ∀ i : Fin 4, |(z₀ - z₁) i| ≤ dist z₁ z₀ := fun i => by
        rw [dist_comm, dist_eq_norm]
        exact PiLp.norm_apply_le (z₀ - z₁) i
      have hterm : ∀ i j : Fin 4,
          R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j ≤ |R.g a (L t) i j| * dist z₁ z₀ ^ 2 := by
        intro i j
        calc R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j
            ≤ |R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j| := le_abs_self _
          _ = |R.g a (L t) i j| * |(z₀ - z₁) i| * |(z₀ - z₁) j| := by simp [abs_mul]
          _ ≤ |R.g a (L t) i j| * dist z₁ z₀ * dist z₁ z₀ := by
              have hi := hcoord i; have hj := hcoord j
              have h1 := mul_le_mul_of_nonneg_left hi (abs_nonneg (R.g a (L t) i j))
              exact mul_le_mul h1 hj (abs_nonneg _) (mul_nonneg (abs_nonneg _) dist_nonneg)
          _ = |R.g a (L t) i j| * dist z₁ z₀ ^ 2 := by ring
      have hsum1 : (∑ i : Fin 4, ∑ j : Fin 4, R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j) ≤
          Gnorm (L t) * dist z₁ z₀ ^ 2 := by
        unfold Gnorm
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => hterm i j
      have hG_le : Gnorm (L t) ≤ B := by
        have h0 := hB (L t) (hL_in t ht)
        have hgn : 0 ≤ Gnorm (L t) := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
        rwa [Real.norm_of_nonneg hgn] at h0
      exact hsum1.trans (mul_le_mul_of_nonneg_right hG_le (sq_nonneg _))
    calc Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, R.g a (L t) i j * (z₀ - z₁) i * (z₀ - z₁) j)
        ≤ Real.sqrt (B * dist z₁ z₀ ^ 2) := Real.sqrt_le_sqrt hbound
      _ = Real.sqrt B * dist z₁ z₀ := by
          rw [Real.sqrt_mul hB_nonneg, Real.sqrt_sq dist_nonneg]
  have hlen : curveLen R γ ≤ Real.sqrt B * dist z₁ z₀ := by
    unfold curveLen
    have hint : IntervalIntegrable (fun t => Real.sqrt (speedSq R γ t)) volume 0 1 :=
      (Real.continuous_sqrt.comp_continuousOn (speedSq_continuousOn hγ)).intervalIntegrable_of_Icc zero_le_one
    have := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hspeed
    simpa using this
  have hlt_eps : Real.sqrt B * dist z₁ z₀ < ε := by
    have hd1 : dist z₁ z₀ < ε / (Real.sqrt B + 1) := hdist.trans_le (min_le_right _ _)
    have hpos : 0 < Real.sqrt B + 1 := by positivity
    have hmul : (Real.sqrt B + 1) * dist z₁ z₀ < ε := by
      rwa [lt_div_iff₀' hpos] at hd1
    nlinarith [dist_nonneg (x := z₁) (y := z₀)]
  exact (riemDist_le_curveLen hγ hγ0 hγ1).trans_lt (hlen.trans_lt hlt_eps)

theorem isComplete_R : IsComplete R := by
  intro u hu
  obtain ⟨N0, hN0⟩ := hu 1 zero_lt_one
  let Bfin : ℝ := Finset.sup' (Finset.range (N0 + 1)) ⟨0, by simp⟩ (fun n => ‖(u n).2‖)
  let B : ℝ := max Bfin (radF (u N0) + |(u N0).2 2| + 2)
  have hB_bound : ∀ n : ℕ, u n ∈ (univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : E 3) B := by
    intro n
    refine ⟨trivial, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hn : n ≤ N0
    · have hmem : n ∈ Finset.range (N0 + 1) := Finset.mem_range.mpr (by omega)
      exact (Finset.le_sup' (fun k => ‖(u k).2‖) hmem).trans (le_max_left _ _)
    · push Not at hn
      have hd : riemDist R (u N0) (u n) < 1 := hN0 N0 n le_rfl hn.le
      have hrad : |radF (u n) - radF (u N0)| ≤ 1 := (radF_sub_le_riemDist _ _).trans hd.le
      have hw : |(u n).2 2 - (u N0).2 2| ≤ 1 := (w_sub_le_riemDist _ _).trans hd.le
      have hrad_le : radF (u n) ≤ radF (u N0) + 1 := by linarith [(abs_le.mp hrad).2]
      have hw_le : |(u n).2 2| ≤ |(u N0).2 2| + 1 := by
        have := abs_sub_abs_le_abs_sub ((u n).2 2) ((u N0).2 2); linarith
      have hnorm : ‖(u n).2‖ ≤ radF (u n) + |(u n).2 2| := by
        have hsq : ‖(u n).2‖ ^ 2 = (u n).2 0 ^ 2 + (u n).2 1 ^ 2 + (u n).2 2 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        have hrad_sq : radF (u n) ^ 2 = (u n).2 0 ^ 2 + (u n).2 1 ^ 2 + 1 :=
          Real.sq_sqrt (by positivity)
        have hrad_nn : 0 ≤ radF (u n) := Real.sqrt_nonneg _
        nlinarith [norm_nonneg (u n).2, abs_nonneg ((u n).2 2), sq_abs ((u n).2 2)]
      exact (hnorm.trans (by linarith)).trans (le_max_right _ _)
  have hcomp : IsCompact ((univ : Set UnitAddCircle) ×ˢ Metric.closedBall (0 : E 3) B) :=
    isCompact_univ.prod (isCompact_closedBall 0 B)
  obtain ⟨p, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hB_bound
  refine ⟨p, fun ε hε => ?_⟩
  obtain ⟨N1, hN1⟩ := hu (ε / 2) (by positivity)
  have hnear : ∀ᶠ k in atTop, riemDist R (u (φ k)) p < ε / 2 :=
    hφ_lim.eventually (riemDist_tendsto_zero p (ε / 2) (by positivity))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hnear
  let k := max K N1
  have hk_ge : N1 ≤ φ k := (le_max_right K N1).trans (hφ_mono.id_le k)
  have hk_dist : riemDist R (u (φ k)) p < ε / 2 := hK k (le_max_left K N1)
  refine ⟨N1, fun i hi => ?_⟩
  have htri := riemDist_triangle (u i) (u (φ k)) p
  have h1 := hN1 i (φ k) hi hk_ge
  linarith

/-! ### Section 5: The Soul `N` and `IsSoul R 1 N` -/

def pN : E 3 := mkE3 4 0 0

def N : Set M := { p : M | p.2 = pN }

lemma isAdaptedChart_adapt (c : Fin 2) : IsAdaptedChart R 1 N (10 + c.val) := by
  have hidx : chartIdx (10 + c.val) = .adapt c := by fin_cases c <;> rfl
  unfold IsAdaptedChart
  change N ∩ (mkChart (chartIdx (10 + c.val))).source =
    (mkChart (chartIdx (10 + c.val))).symm ''
      { x ∈ (mkChart (chartIdx (10 + c.val))).target | ∀ j : Fin 4, 1 ≤ j.val → x j = 0 }
  rw [hidx]
  ext p
  constructor
  · rintro ⟨hpN, hpsrc⟩
    refine ⟨mkE4 (sCoord c p.1) 0 0 0, ⟨?_, ?_⟩, ?_⟩
    · refine ⟨sCoord_mem_Ioo hpsrc.1, ?_, ?_⟩
      · change 3 / 2 - 4 < (0 : ℝ); norm_num
      · change (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    · intro j hj
      fin_cases j
      · simp at hj
      · rfl
      · rfl
      · rfl
    · rcases p with ⟨s, v⟩
      have hv : v = pN := hpN
      refine Prod.ext (coe_sCoord c s) ?_
      rw [hv]
      ext i
      fin_cases i <;> simp [mkChart, chartInvFun, projM, liftInv, pN]
  · rintro ⟨z, ⟨hzt, hz0⟩, rfl⟩
    have hz1 : z 1 = 0 := hz0 1 (by decide)
    have hz2 : z 2 = 0 := hz0 2 (by decide)
    have hz3 : z 3 = 0 := hz0 3 (by decide)
    refine ⟨?_, (mkChart (.adapt c)).map_target hzt⟩
    change mkE3 ((z 1 + 4) * Real.cos (z 2)) ((z 1 + 4) * Real.sin (z 2)) (z 3) = pN
    rw [hz1, hz2, hz3]
    ext i
    fin_cases i <;> simp [pN]

/-! #### Helix Minimizing Convexity Helpers (adapted from `Helix.lean`) -/

private lemma helix_displacement (d : ℝ) (hd : |d| ≤ 1 / 2) (j k : ℤ)
    (h : (d + j) ^ 2 + (d + j + 2 * Real.pi * k) ^ 2 ≤ 2 * d ^ 2) :
    k = 0 ∧ (d + j) ^ 2 = d ^ 2 := by
  obtain ⟨hd₁, hd₂⟩ := abs_le.mp hd
  have hd' : d ^ 2 ≤ 1 / 4 := by nlinarith
  have hk : (2 * Real.pi * k) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (2 * (d + j) + 2 * Real.pi * k)]
  have hk0 : k = 0 := by
    by_contra hne
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |k| from by have := abs_pos.mpr hne; omega)
    have hlt : 1 < |2 * Real.pi * k| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [Real.pi_gt_three]
    nlinarith [sq_abs (2 * Real.pi * k)]
  refine ⟨hk0, ?_⟩
  subst k
  simp only [Int.cast_zero, mul_zero, add_zero] at h
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    nlinarith
  · simp
  · have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    nlinarith

private lemma stays_on_helix (d : ℝ) (hd : |d| ≤ 1 / 2) (j k : ℤ)
    (f : ℝ → E 4) (hf : ContDiffOn ℝ 1 f (Icc 0 1)) (h0 : f 0 = 0)
    (h1 : f 1 = mkE4 (d + j) (d + j + 2 * Real.pi * k) 0 0)
    (hlen : (∫ t in (0 : ℝ)..1, ‖derivWithin f (Icc 0 1) t‖) ≤ Real.sqrt (2 * d ^ 2))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t 0 = f t 1 ∧ f t 2 = 0 ∧ f t 3 = 0 := by
  let B := fun x => ‖derivWithin f (Icc 0 1) x‖
  have hc : ContinuousOn B (Icc (0 : ℝ) 1) :=
    (hf.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn.norm
  have hi {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      IntervalIntegrable B volume a b :=
    (hc.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have bound {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
      dist (f a) (f b) ≤ ∫ x in a..b, B x := by
    rw [dist_comm, dist_eq_norm]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab
      (hf.continuousOn.mono (Icc_subset_Icc ha hb))
      ((hf.differentiableOn (by simp)).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb)))
      (Filter.Eventually.of_forall fun x hx => ?_) (hi ha hb hab)
    unfold B
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds (ha.trans_lt hx.1) (hx.2.trans_le hb))]
  have htri : dist (f 0) (f t) + dist (f t) (f 1) ≤ Real.sqrt (2 * d ^ 2) := by
    apply (add_le_add (bound le_rfl ht.2 ht.1) (bound ht.1 le_rfl ht.2)).trans
    rw [intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ht.2 ht.1)
      (hi ht.1 le_rfl ht.2)]
    exact hlen
  have hdist := (dist_triangle _ _ _).trans htri
  have he : dist (f 0) (f 1) ^ 2 = (d + j) ^ 2 + (d + j + 2 * Real.pi * k) ^ 2 := by
    rw [h0, dist_zero_left, EuclideanSpace.real_norm_sq_eq, h1]
    simp [Fin.sum_univ_four]
  have hsq := pow_le_pow_left₀ dist_nonneg hdist 2
  rw [he, Real.sq_sqrt (by positivity)] at hsq
  obtain ⟨rfl, hj⟩ := helix_displacement d hd j k hsq
  simp only [Int.cast_zero, mul_zero, add_zero] at he h1
  have heq : Real.sqrt (2 * d ^ 2) = dist (f 0) (f 1) := by
    rw [← Real.sqrt_sq dist_nonneg, he, hj, two_mul]
  rw [heq] at htri
  have hw := dist_add_dist_eq_iff.mp (le_antisymm htri (dist_triangle _ _ _))
  obtain ⟨a, b, _, _, _, h⟩ := hw.mem_segment
  rw [← h, h0, h1]
  simp

private lemma constant_piece {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f 0 (Icc a b) x) : f b = f a := by
  have h' := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := f)
    (f' := fun _ => (0 : ℝ)) h (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    intervalIntegrable_const
  simpa [eq_comm, sub_eq_zero] using h'

lemma isSoul_R : IsSoul R 1 N := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(0, pN), rfl⟩
  · have heq : N = (fun s : UnitAddCircle => (s, pN)) '' univ := by
      ext ⟨s, v⟩; simp [N, eq_comm]
    rw [heq]
    exact isCompact_univ.image (continuous_id.prodMk continuous_const)
  · have heq : N = (fun s : UnitAddCircle => (s, pN)) '' univ := by
      ext ⟨s, v⟩; simp [N, eq_comm]
    rw [heq]
    exact isConnected_univ.image _ (continuous_id.prodMk continuous_const).continuousOn
  · intro p hp
    obtain ⟨c, hc⟩ := sBase_cover p.1
    refine ⟨10 + c.val, ?_, isAdaptedChart_adapt c⟩
    have hidx : chartIdx (10 + c.val) = .adapt c := by fin_cases c <;> rfl
    change p ∈ (mkChart (chartIdx (10 + c.val))).source
    rw [hidx]
    have hp' : p.2 = pN := hp
    refine ⟨hc, ?_, ?_⟩
    · rw [hp']; simp [pN]; norm_num
    · rw [hp']; simp [pN]
  · intro a _ x hx hx0 i j m _ _ _
    change christoffel (chartG (chartIdx a)) x m i j = 0
    cases h : chartIdx a with
    | axis _ => exact christoffel_const 1 x m i j
    | adapt _ => exact christoffel_const CMat x m i j
    | polar c d =>
      have hx1 : x 1 = 0 := hx0 1 (by decide)
      have hgt : 1 / 4 < x 1 := by
        have hx' : x ∈ chartTarget (.polar c d) := by simpa [R, mkChart, h] using hx
        exact hx'.2.1
      linarith
  · -- Minimizing convexity
    intro p hp q hq γ hγ hγ0 hγ1 hlen t ht
    obtain ⟨s₀, d, hs₀, hs₁, _, hd_half⟩ := exists_addCircle_arc p.1 q.1
    -- Upper bound `riemDist R p q ≤ √(2 * d^2)` using helix arc
    have hdist_le : riemDist R p q ≤ Real.sqrt (2 * d ^ 2) := by
      let Γσ : ℝ → E 4 := fun u => mkE4 (s₀ + u * d) 4 0 0
      have hΓσ : ContDiffOn ℝ 1 Γσ (Icc (0 : ℝ) 1) :=
        contDiffOn_mkE4 (contDiffOn_const.add (contDiffOn_id.mul contDiffOn_const))
          contDiffOn_const contDiffOn_const contDiffOn_const
      let γσ : ℝ → M := projM ∘ Γσ
      have hσ : IsC1Curve R γσ := isC1Curve_of_lift hΓσ
      have hσ0 : γσ 0 = p := by
        rcases p with ⟨sp, vp⟩
        have hv : vp = pN := hp
        refine Prod.ext (by simpa [γσ, Γσ, projM] using hs₀) ?_
        rw [hv]; ext i; fin_cases i <;> simp [γσ, Γσ, projM, pN]
      have hσ1 : γσ 1 = q := by
        rcases q with ⟨sq, vq⟩
        have hv : vq = pN := hq
        refine Prod.ext (by simpa [γσ, Γσ, projM] using hs₁) ?_
        rw [hv]; ext i; fin_cases i <;> simp [γσ, Γσ, projM, pN]
      have hσ_len : curveLen R γσ = Real.sqrt (2 * d ^ 2) := by
        unfold curveLen
        have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1, Real.sqrt (speedSq R γσ u) = Real.sqrt (2 * d ^ 2) := by
          intro u hu
          rw [Set.uIcc_of_le zero_le_one] at hu
          rw [speedSq_of_lift hΓσ hu]
          have hdΓ : derivWithin Γσ (Icc (0 : ℝ) 1) u = mkE4 d 0 0 0 := by
            have hda : HasDerivAt Γσ (mkE4 d 0 0 0) u := by
              have h0 : HasDerivAt (fun r : ℝ => s₀ + r * d) d u := by
                have h := ((hasDerivAt_id u).mul_const d).const_add s₀
                rw [one_mul] at h
                exact h
              have h1 := hasDerivAt_const u (4 : ℝ)
              have h2 := hasDerivAt_const u (0 : ℝ)
              have h3 := hasDerivAt_const u (0 : ℝ)
              have hpi : HasDerivAt (fun r : ℝ => ![s₀ + r * d, 4, 0, 0]) ![d, 0, 0, 0] u := by
                rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption
              exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt u hpi
            exact hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
          rw [hdΓ]
          have hgb : GBilin ((Γσ u) 1) ((Γσ u) 2) (fun i => mkE4 d 0 0 0 i) (fun i => mkE4 d 0 0 0 i) =
              2 * d ^ 2 := by
            unfold GBilin
            have h16 : (4 : ℝ) ^ 2 + 0 ^ 2 = 16 := by norm_num
            have hne : (4 : ℝ) ^ 2 + 0 ^ 2 ≠ 0 := by norm_num
            have hsq4 : Real.sqrt 16 = 4 := by
              have : (16 : ℝ) = 4 ^ 2 := by norm_num
              rw [this, Real.sqrt_sq (by norm_num)]
            simp only [Γσ, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
            rw [if_neg hne, h16, hsq4, capF_eq_one (by norm_num)]
            ring
          rw [hgb]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
        simp
      rw [← hσ_len]
      exact riemDist_le_curveLen hσ hσ0 hσ1
    have hlen_le : curveLen R γ ≤ Real.sqrt (2 * d ^ 2) := hlen ▸ hdist_le
    have hlen_lt1 : curveLen R γ < 1 := by
      have hd2 : 2 * d ^ 2 ≤ 1 / 2 := by
        have := abs_le.mp hd_half; nlinarith
      have hsq : Real.sqrt (2 * d ^ 2) < 1 := by
        rw [Real.sqrt_lt' zero_lt_one]; linarith
      exact hlen_le.trans_lt hsq
    -- Lift γ to Γ : ℝ → E 4
    obtain ⟨Γ, hΓ, hΓ0, hproj, hloc⟩ := liftC1Curve hγ s₀ (by rw [hγ0]; exact hs₀)
    have hΓ0_eq : Γ 0 = mkE4 s₀ 4 0 0 := by
      rw [hΓ0, hγ0]
      have hp' : p.2 = pN := hp
      rw [hp']; rfl
    have hΓ1_xyw : (Γ 1) 1 = 4 ∧ (Γ 1) 2 = 0 ∧ (Γ 1) 3 = 0 := by
      have hp1 := hproj 1 ⟨zero_le_one, le_rfl⟩
      rw [hγ1] at hp1
      have hq' : q.2 = pN := hq
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (fun x : M => x.2 0) hp1; rw [hq'] at this; simpa [projM, pN] using this
      · have := congrArg (fun x : M => x.2 1) hp1; rw [hq'] at this; simpa [projM, pN] using this
      · have := congrArg (fun x : M => x.2 2) hp1; rw [hq'] at this; simpa [projM, pN] using this
    -- Show Γ stays in the flat cylinder r > 3/2 for all u ∈ [0, 1]
    have hr_big : ∀ u ∈ Icc (0 : ℝ) 1, 8 < (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 := by
      intro u hu
      have hrad := (radF_sub_le_curveLen hγ hu).trans_lt hlen_lt1
      have hp0 : radF (γ 0) = Real.sqrt 17 := by
        rw [hγ0]; unfold radF
        have hp' : p.2 = pN := hp; rw [hp']; simp [pN]; norm_num
      have hpu : radF (γ u) = Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1) := by
        have := hproj u hu; unfold radF; rw [← this]; rfl
      rw [hp0, hpu] at hrad
      have hgt4 : (4 : ℝ) < Real.sqrt 17 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hgt3 : (3 : ℝ) < Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1) := by
        linarith [(abs_lt.mp hrad).1]
      have hsq : (9 : ℝ) < (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 + 1 := by
        have := (Real.lt_sqrt (by norm_num)).mp hgt3; linarith
      linarith
    -- Polar radius and integrated polar angle Φ
    let r : ℝ → ℝ := fun u => Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2)
    let x' : ℝ → ℝ := fun u => derivWithin Γ (Icc (0 : ℝ) 1) u 1
    let y' : ℝ → ℝ := fun u => derivWithin Γ (Icc (0 : ℝ) 1) u 2
    let angVel : ℝ → ℝ := fun u => ((Γ u) 1 * y' u - (Γ u) 2 * x' u) / ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2)
    have hΓ'_cont : ContinuousOn (derivWithin Γ (Icc (0 : ℝ) 1)) (Icc (0 : ℝ) 1) :=
      (hΓ.derivWithin (m := 0) (uniqueDiffOn_Icc zero_lt_one) (by simp)).continuousOn
    have hangVel_cont : ContinuousOn angVel (Icc (0 : ℝ) 1) := by
      have h1 : ContinuousOn (fun u => (Γ u) 1) (Icc (0 : ℝ) 1) :=
        (continuous_e4 1).comp_continuousOn hΓ.continuousOn
      have h2 : ContinuousOn (fun u => (Γ u) 2) (Icc (0 : ℝ) 1) :=
        (continuous_e4 2).comp_continuousOn hΓ.continuousOn
      have hx' : ContinuousOn x' (Icc (0 : ℝ) 1) := (continuous_e4 1).comp_continuousOn hΓ'_cont
      have hy' : ContinuousOn y' (Icc (0 : ℝ) 1) := (continuous_e4 2).comp_continuousOn hΓ'_cont
      exact ((h1.mul hy').sub (h2.mul hx')).div ((h1.pow 2).add (h2.pow 2))
        (fun u hu => by linarith [hr_big u hu])
    let angVelExt : ℝ → ℝ := fun u => angVel (Set.projIcc (0 : ℝ) 1 zero_le_one u).val
    have hangVelExt_cont : Continuous angVelExt :=
      hangVel_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun x => (Set.projIcc (0 : ℝ) 1 zero_le_one x).2)
    let Φ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, angVelExt s
    have hΦ_deriv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (angVel u) u := by
      intro u hu
      have h := intervalIntegral.integral_hasDerivAt_right (hangVelExt_cont.intervalIntegrable 0 u)
        (hangVelExt_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hangVelExt_cont.continuousAt
      simpa [angVelExt, Set.projIcc_of_mem zero_le_one hu] using h
    have hΦ_c1 : ContDiffOn ℝ 1 Φ (Icc (0 : ℝ) 1) := by
      have h1eq : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
      rw [h1eq, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)]
      refine ⟨fun u hu => (hΦ_deriv u hu).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      rw [contDiffOn_zero]
      exact hangVel_cont.congr fun u hu => (hΦ_deriv u hu).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)
    have hr_c1 : ContDiffOn ℝ 1 r (Icc (0 : ℝ) 1) := by
      have h1 : ContDiffOn ℝ 1 (fun u => (Γ u) 1) (Icc (0 : ℝ) 1) :=
        (contDiff_e4_one 1).comp_contDiffOn hΓ
      have h2 : ContDiffOn ℝ 1 (fun u => (Γ u) 2) (Icc (0 : ℝ) 1) :=
        (contDiff_e4_one 2).comp_contDiffOn hΓ
      exact ((h1.pow 2).add (h2.pow 2)).sqrt (fun u hu => by linarith [hr_big u hu])
    have hr_deriv : ∀ u ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt r (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u) (Icc (0 : ℝ) 1) u := by
      intro u hu
      have hG_at : HasDerivWithinAt Γ (derivWithin Γ (Icc (0 : ℝ) 1) u) (Icc (0 : ℝ) 1) u :=
        (hΓ.differentiableOn (by simp) u hu).hasDerivWithinAt
      have h1' : HasDerivWithinAt (fun s => (Γ s) 1) (x' u) (Icc (0 : ℝ) 1) u :=
        (hasFDerivAt_e4 1 (Γ u)).comp_hasDerivWithinAt u hG_at
      have h2' : HasDerivWithinAt (fun s => (Γ s) 2) (y' u) (Icc (0 : ℝ) 1) u :=
        (hasFDerivAt_e4 2 (Γ u)).comp_hasDerivWithinAt u hG_at
      have hsq' : HasDerivWithinAt (fun s => (Γ s) 1 ^ 2 + (Γ s) 2 ^ 2)
          (2 * (Γ u) 1 * x' u + 2 * (Γ u) 2 * y' u) (Icc (0 : ℝ) 1) u := by
        have ha := h1'.mul h1'
        have hb := h2'.mul h2'
        have hf : (fun s => (Γ s) 1 ^ 2 + (Γ s) 2 ^ 2) =
            fun s => (Γ s) 1 * (Γ s) 1 + (Γ s) 2 * (Γ s) 2 := by ext s; ring
        have hv : 2 * (Γ u) 1 * x' u + 2 * (Γ u) 2 * y' u =
            (x' u * (Γ u) 1 + (Γ u) 1 * x' u) + (y' u * (Γ u) 2 + (Γ u) 2 * y' u) := by ring
        rw [hf, hv]; exact ha.add hb
      have hne : (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 ≠ 0 := by linarith [hr_big u hu]
      have hrt := hsq'.sqrt hne
      have hval : (2 * (Γ u) 1 * x' u + 2 * (Γ u) 2 * y' u) / (2 * r u) =
          ((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u := by
        have hrp : 0 < r u := Real.sqrt_pos.mpr (by linarith [hr_big u hu])
        field_simp [hrp.ne']
      rw [← hval]; exact hrt
    -- Prove `(Γ u 1, Γ u 2) = (r u * cos (Φ u), r u * sin (Φ u))` on `[0, 1]`
    have hpolar : ∀ u ∈ Icc (0 : ℝ) 1,
        (Γ u) 1 = r u * Real.cos (Φ u) ∧ (Γ u) 2 = r u * Real.sin (Φ u) := by
      let cx : ℝ → ℝ := fun u => (Γ u) 1 / r u
      let cy : ℝ → ℝ := fun u => (Γ u) 2 / r u
      have hcx_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt cx (-cy u * angVel u) (Icc (0 : ℝ) 1) u := by
        intro u hu
        have hrp : 0 < r u := Real.sqrt_pos.mpr (by linarith [hr_big u hu])
        have hG_at := (hΓ.differentiableOn (by simp) u hu).hasDerivWithinAt
        have h1' : HasDerivWithinAt (fun s => (Γ s) 1) (x' u) (Icc (0 : ℝ) 1) u :=
          (hasFDerivAt_e4 1 (Γ u)).comp_hasDerivWithinAt u hG_at
        have hd := h1'.div (hr_deriv u hu) hrp.ne'
        have hr2 : r u ^ 2 = (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 := Real.sq_sqrt (by linarith [hr_big u hu])
        have hval : (x' u * r u - (Γ u) 1 * (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u)) / r u ^ 2 =
            -cy u * angVel u := by
          dsimp only [cy, angVel]
          have hne : (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 ≠ 0 := by linarith [hr_big u hu]
          field_simp [hrp.ne', hne]
          rw [hr2]; ring
        rw [← hval]; exact hd
      have hcy_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt cy (cx u * angVel u) (Icc (0 : ℝ) 1) u := by
        intro u hu
        have hrp : 0 < r u := Real.sqrt_pos.mpr (by linarith [hr_big u hu])
        have hG_at := (hΓ.differentiableOn (by simp) u hu).hasDerivWithinAt
        have h2' : HasDerivWithinAt (fun s => (Γ s) 2) (y' u) (Icc (0 : ℝ) 1) u :=
          (hasFDerivAt_e4 2 (Γ u)).comp_hasDerivWithinAt u hG_at
        have hd := h2'.div (hr_deriv u hu) hrp.ne'
        have hr2 : r u ^ 2 = (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 := Real.sq_sqrt (by linarith [hr_big u hu])
        have hval : (y' u * r u - (Γ u) 2 * (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u)) / r u ^ 2 =
            cx u * angVel u := by
          dsimp only [cx, angVel]
          have hne : (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 ≠ 0 := by linarith [hr_big u hu]
          field_simp [hrp.ne', hne]
          rw [hr2]; ring
        rw [← hval]; exact hd
      let A : ℝ → ℝ := fun u => cx u * Real.cos (Φ u) + cy u * Real.sin (Φ u)
      let B : ℝ → ℝ := fun u => -cx u * Real.sin (Φ u) + cy u * Real.cos (Φ u)
      have hA_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt A 0 (Icc (0 : ℝ) 1) u := by
        intro u hu
        have hcos := (Real.hasDerivAt_cos (Φ u)).comp u (hΦ_deriv u hu) |>.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hsin := (Real.hasDerivAt_sin (Φ u)).comp u (hΦ_deriv u hu) |>.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hd := ((hcx_d u hu).mul hcos).add ((hcy_d u hu).mul hsin)
        have hval : (-cy u * angVel u * Real.cos (Φ u) + cx u * (-Real.sin (Φ u) * angVel u)) +
            (cx u * angVel u * Real.sin (Φ u) + cy u * (Real.cos (Φ u) * angVel u)) = 0 := by ring
        exact hval ▸ hd
      have hB_d : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt B 0 (Icc (0 : ℝ) 1) u := by
        intro u hu
        have hcos := (Real.hasDerivAt_cos (Φ u)).comp u (hΦ_deriv u hu) |>.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hsin := (Real.hasDerivAt_sin (Φ u)).comp u (hΦ_deriv u hu) |>.hasDerivWithinAt (s := Icc (0 : ℝ) 1)
        have hd := ((hcx_d u hu).neg.mul hsin).add ((hcy_d u hu).mul hcos)
        have hval : (-(-cy u * angVel u) * Real.sin (Φ u) + -cx u * (Real.cos (Φ u) * angVel u)) +
            (cx u * angVel u * Real.cos (Φ u) + cy u * (-Real.sin (Φ u) * angVel u)) = 0 := by ring
        exact hval ▸ hd
      have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
      have hr0 : r 0 = 4 := by simp [r, hΓ0_eq]
      have hA0 : A 0 = 1 := by simp [A, cx, cy, hΓ0_eq, hr0, hΦ0]
      have hB0 : B 0 = 0 := by simp [B, cx, cy, hΓ0_eq, hr0, hΦ0]
      intro u hu
      have hAu : A u = 1 := by
        rw [← hA0]
        exact constant_piece hu.1 fun s hs => (hA_d s ⟨hs.1, hs.2.trans hu.2⟩).mono (Icc_subset_Icc le_rfl hu.2)
      have hBu : B u = 0 := by
        rw [← hB0]
        exact constant_piece hu.1 fun s hs => (hB_d s ⟨hs.1, hs.2.trans hu.2⟩).mono (Icc_subset_Icc le_rfl hu.2)
      have hrp : 0 < r u := Real.sqrt_pos.mpr (by linarith [hr_big u hu])
      have hcs := Real.cos_sq_add_sin_sq (Φ u)
      have hcx_eq : cx u = Real.cos (Φ u) := by
        calc cx u = cx u * (Real.cos (Φ u) ^ 2 + Real.sin (Φ u) ^ 2) := by rw [hcs, mul_one]
          _ = A u * Real.cos (Φ u) - B u * Real.sin (Φ u) := by dsimp only [A, B]; ring
          _ = Real.cos (Φ u) := by rw [hAu, hBu]; ring
      have hcy_eq : cy u = Real.sin (Φ u) := by
        calc cy u = cy u * (Real.cos (Φ u) ^ 2 + Real.sin (Φ u) ^ 2) := by rw [hcs, mul_one]
          _ = A u * Real.sin (Φ u) + B u * Real.cos (Φ u) := by dsimp only [A, B]; ring
          _ = Real.sin (Φ u) := by rw [hAu, hBu]; ring
      exact ⟨by have := (div_eq_iff hrp.ne').mp hcx_eq; linarith,
             by have := (div_eq_iff hrp.ne').mp hcy_eq; linarith⟩
    -- Extract integers j, k at u = 1
    have hj_ex : ∃ j : ℤ, (Γ 1) 0 - s₀ = d + j := by
      have h1 : (((Γ 1) 0 - (s₀ + d) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, hs₁]
        have hp1 := hproj 1 ⟨zero_le_one, le_rfl⟩
        rw [hγ1] at hp1
        have := congrArg Prod.fst hp1
        simpa [projM] using sub_eq_zero.mpr this
      rw [AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨j, hj⟩ := h1
      exact ⟨j, by simp only [zsmul_eq_mul, mul_one] at hj; linarith⟩
    obtain ⟨j, hj⟩ := hj_ex
    have hk_ex : ∃ k : ℤ, Φ 1 = 2 * Real.pi * k := by
      obtain ⟨hc1, _⟩ := hpolar 1 ⟨zero_le_one, le_rfl⟩
      have hr1 : r 1 = 4 := by
        simp only [r, hΓ1_xyw.1, hΓ1_xyw.2.1]
        have : (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [hΓ1_xyw.1, hr1] at hc1
      have hcos1 : Real.cos (Φ 1) = 1 := by linarith
      rw [Real.cos_eq_one_iff] at hcos1
      obtain ⟨k, hk⟩ := hcos1
      exact ⟨k, by linarith⟩
    obtain ⟨k, hk⟩ := hk_ex
    -- Apply `stays_on_helix` to `f(u) = (Γ u 0 - s₀, Γ u 0 - s₀ + Φ u, r u - 4, Γ u 3)`
    let f : ℝ → E 4 := fun u => mkE4 ((Γ u) 0 - s₀) ((Γ u) 0 - s₀ + Φ u) (r u - 4) ((Γ u) 3)
    have hf_c1 : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1) := by
      have h0 := (contDiff_e4_one 0).comp_contDiffOn hΓ
      have h3 := (contDiff_e4_one 3).comp_contDiffOn hΓ
      exact contDiffOn_mkE4 (h0.sub contDiffOn_const) ((h0.sub contDiffOn_const).add hΦ_c1)
        (hr_c1.sub contDiffOn_const) h3
    have hf0 : f 0 = 0 := by
      have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
      have hr0 : r 0 = 4 := by simp [r, hΓ0_eq]
      ext i; fin_cases i <;> simp [f, hΓ0_eq, hΦ0, hr0]
    have hf1 : f 1 = mkE4 (d + j) (d + j + 2 * Real.pi * k) 0 0 := by
      have hr1 : r 1 = 4 := by
        simp only [r, hΓ1_xyw.1, hΓ1_xyw.2.1]
        have : (4 : ℝ) ^ 2 + 0 ^ 2 = 4 ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      ext i; fin_cases i <;> simp [f, hj, hk, hr1, hΓ1_xyw.2.2]
    have hf_len : (∫ u in (0 : ℝ)..1, ‖derivWithin f (Icc (0 : ℝ) 1) u‖) ≤ Real.sqrt (2 * d ^ 2) := by
      have hcongr : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          ‖derivWithin f (Icc (0 : ℝ) 1) u‖ = Real.sqrt (speedSq R γ u) := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hG_at := (hΓ.differentiableOn (by simp) u hu).hasDerivWithinAt
        have hd0 : HasDerivWithinAt (fun s => (Γ s) 0 - s₀) (derivWithin Γ (Icc (0 : ℝ) 1) u 0)
            (Icc (0 : ℝ) 1) u := by
          simpa using ((hasFDerivAt_e4 0 (Γ u)).comp_hasDerivWithinAt u hG_at).sub_const s₀
        have hd1 : HasDerivWithinAt (fun s => (Γ s) 0 - s₀ + Φ s)
            (derivWithin Γ (Icc (0 : ℝ) 1) u 0 + angVel u) (Icc (0 : ℝ) 1) u :=
          hd0.add (hΦ_deriv u hu).hasDerivWithinAt
        have hd2 : HasDerivWithinAt (fun s => r s - 4)
            (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u) (Icc (0 : ℝ) 1) u :=
          (hr_deriv u hu).sub_const 4
        have hd3 : HasDerivWithinAt (fun s => (Γ s) 3) (derivWithin Γ (Icc (0 : ℝ) 1) u 3)
            (Icc (0 : ℝ) 1) u :=
          (hasFDerivAt_e4 3 (Γ u)).comp_hasDerivWithinAt u hG_at
        have hdf : HasDerivWithinAt f
            (mkE4 (derivWithin Γ (Icc (0 : ℝ) 1) u 0) (derivWithin Γ (Icc (0 : ℝ) 1) u 0 + angVel u)
              (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u) (derivWithin Γ (Icc (0 : ℝ) 1) u 3))
            (Icc (0 : ℝ) 1) u := by
          have hpi : HasDerivWithinAt
              (fun s => ![(Γ s) 0 - s₀, (Γ s) 0 - s₀ + Φ s, r s - 4, (Γ s) 3])
              ![derivWithin Γ (Icc (0 : ℝ) 1) u 0, derivWithin Γ (Icc (0 : ℝ) 1) u 0 + angVel u,
                ((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u, derivWithin Γ (Icc (0 : ℝ) 1) u 3]
              (Icc (0 : ℝ) 1) u := by
            rw [hasDerivWithinAt_pi]; intro i; fin_cases i <;> assumption
          exact ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivWithinAt u hpi
        rw [hdf.derivWithin (uniqueDiffOn_Icc zero_lt_one u hu), speedSq_eq_GBilin hγ hloc hu]
        have hsq : ‖mkE4 (derivWithin Γ (Icc (0 : ℝ) 1) u 0) (derivWithin Γ (Icc (0 : ℝ) 1) u 0 + angVel u)
              (((Γ u) 1 * x' u + (Γ u) 2 * y' u) / r u) (derivWithin Γ (Icc (0 : ℝ) 1) u 3)‖ ^ 2 =
            GBilin ((Γ u) 1) ((Γ u) 2) (fun i => derivWithin Γ (Icc (0 : ℝ) 1) u i)
              (fun i => derivWithin Γ (Icc (0 : ℝ) 1) u i) := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
          have hne : (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 ≠ 0 := by linarith [hr_big u hu]
          have hru_gt : 3 / 2 ≤ r u := by
            have : (3 / 2 : ℝ) < r u := by rw [Real.lt_sqrt (by norm_num)]; linarith [hr_big u hu]
            exact this.le
          have hr2 : r u ^ 2 = (Γ u) 1 ^ 2 + (Γ u) 2 ^ 2 := Real.sq_sqrt (by linarith [hr_big u hu])
          unfold GBilin
          rw [if_neg hne, show Real.sqrt ((Γ u) 1 ^ 2 + (Γ u) 2 ^ 2) = r u from rfl,
            capF_eq_one hru_gt]
          simp only [mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, angVel, x', y']
          rw [div_pow, hr2]
          field_simp [hne]
          ring
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [intervalIntegral.integral_congr hcongr]
      exact hlen_le
    obtain ⟨h01, h20, h30⟩ := stays_on_helix d hd_half j k f hf_c1 hf0 hf1 hf_len ht
    have hΦt : Φ t = 0 := by
      simp only [f, mkE4_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons] at h01
      linarith
    have hrt : r t = 4 := by
      simp only [f, mkE4_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h20
      linarith
    have hwt : (Γ t) 3 = 0 := by
      simpa [f] using h30
    obtain ⟨hxt, hyt⟩ := hpolar t ht
    rw [hrt, hΦt, Real.cos_zero, mul_one] at hxt
    rw [hrt, hΦt, Real.sin_zero, mul_zero] at hyt
    have hpt := hproj t ht
    change (γ t).2 = pN
    rw [← hpt]
    ext i
    fin_cases i <;> simp [projM, pN, hxt, hyt, hwt]
  · -- Strong deformation retract onto N
    refine ⟨fun x => (x.2.1, (1 - x.1) • x.2.2 + x.1 • pN), ?_, ?_, ?_, ?_⟩
    · have h1 : Continuous (fun x : ℝ × M => x.2.1) := continuous_fst.comp continuous_snd
      have h2 : Continuous (fun x : ℝ × M => (1 - x.1) • x.2.2 + x.1 • pN) :=
        ((continuous_const.sub continuous_fst).smul (continuous_snd.comp continuous_snd)).add
          (continuous_fst.smul continuous_const)
      exact h1.prodMk h2
    · intro p; simp
    · intro p; change (1 - (1 : ℝ)) • p.2 + (1 : ℝ) • pN = pN; simp
    · intro t _ q hq
      rcases q with ⟨sq, vq⟩
      change vq = pN at hq
      subst hq
      refine Prod.ext rfl ?_
      change (1 - t) • pN + t • pN = pN
      module

/-! ### Section 6: `HasTrivialNormalHolonomy R 1 N` -/

lemma adapt_trans_fderiv (c1 c2 : Fin 2) {z : E 4}
    (hz : z ∈ (mkChart (.adapt c1)).target)
    (hm : (mkChart (.adapt c1)).symm z ∈ (mkChart (.adapt c2)).source) (i j : Fin 4) :
    fderiv ℝ ((mkChart (.adapt c2)) ∘ (mkChart (.adapt c1)).symm) z (EuclideanSpace.single i 1) j =
      if i = j then 1 else 0 := by
  obtain ⟨k, heq, _, _⟩ := trans_eventuallyEq (.adapt c1) (.adapt c2) hz hm
  have heq_shift : (fun w => mkChart (.adapt c2) ((mkChart (.adapt c1)).symm w)) =ᶠ[𝓝 z] shiftS k := by
    have ht : ∀ᶠ w in 𝓝 z, w ∈ (mkChart (.adapt c1)).target :=
      (mkChart (.adapt c1)).open_target.mem_nhds hz
    filter_upwards [heq, ht] with w hw hwt
    rw [hw]
    have hr : 0 < w 1 + 4 := by linarith [hwt.2.1]
    have hsq : ((w 1 + 4) * Real.cos (w 2)) ^ 2 + ((w 1 + 4) * Real.sin (w 2)) ^ 2 = (w 1 + 4) ^ 2 := by
      linear_combination (w 1 + 4) ^ 2 * Real.cos_sq_add_sin_sq (w 2)
    have hang := (rotXY_polar_right_inv 0 hr (by simpa [angOffset] using hwt.2.2)).2
    simp only [rotXY, angOffset, Fin.val_zero, Nat.cast_zero, zero_mul, zero_add] at hang
    ext m
    fin_cases m
    · rfl
    · change Real.sqrt (((w 1 + 4) * Real.cos (w 2)) ^ 2 + ((w 1 + 4) * Real.sin (w 2)) ^ 2) - 4 = w 1
      rw [hsq, Real.sqrt_sq hr.le]; ring
    · change Real.arctan (((w 1 + 4) * Real.sin (w 2)) / ((w 1 + 4) * Real.cos (w 2))) = w 2
      exact hang
    · rfl
  change fderiv ℝ (fun w => mkChart (.adapt c2) ((mkChart (.adapt c1)).symm w)) z (EuclideanSpace.single i 1) j = _
  rw [heq_shift.fderiv_eq, fderiv_shiftS, ContinuousLinearMap.id_apply]
  rw [PiLp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem hasTrivialNormalHolonomy_R : HasTrivialNormalHolonomy R 1 N := by
  classical
  intro m s γ V hs0 hs1 hmono hγ hloop hN hdiff htr hnorm hpar c hc
  have hcover : ∀ p ∈ N, ∃ a ∈ ({10, 11} : Set ℕ), p ∈ (R.charts a).source := by
    intro p hp
    obtain ⟨cf, hcf⟩ := sBase_cover p.1
    refine ⟨10 + cf.val, by fin_cases cf <;> simp, ?_⟩
    have hidx : chartIdx (10 + cf.val) = .adapt cf := by fin_cases cf <;> rfl
    change p ∈ (mkChart (chartIdx (10 + cf.val))).source
    rw [hidx]
    have hp' : p.2 = pN := hp
    exact ⟨hcf, by rw [hp']; simp [pN]; norm_num, by rw [hp']; simp [pN]⟩
  have hadapt : ∀ a ∈ ({10, 11} : Set ℕ), IsAdaptedChart R 1 N a := by
    intro a ha
    rcases ha with rfl | rfl
    · exact isAdaptedChart_adapt 0
    · exact isAdaptedChart_adapt 1
  have hmetric : ∀ a ∈ ({10, 11} : Set ℕ), ∀ x, R.g a x = CMat := by
    intro a ha x
    rcases ha with rfl | rfl <;> rfl
  have hflat : ∀ a ∈ ({10, 11} : Set ℕ), ∀ x i j k, christoffel (R.g a) x i j k = 0 := by
    intro a ha x i j k
    have hg : R.g a = fun _ => CMat := funext (hmetric a ha)
    rw [hg]
    exact christoffel_const CMat x i j k
  have htrans : ∀ a ∈ ({10, 11} : Set ℕ), ∀ b ∈ ({10, 11} : Set ℕ), ∀ p,
      p ∈ (R.charts a).source → p ∈ (R.charts b).source →
      ∀ i j, fderiv ℝ ((R.charts b) ∘ (R.charts a).symm) (R.charts a p)
        (EuclideanSpace.single i 1) j = if i = j then 1 else 0 := by
    intro a ha b hb p hpa hpb i j
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · have hpa' : p ∈ (mkChart (.adapt 0)).source := hpa
      have hpb' : p ∈ (mkChart (.adapt 0)).source := hpb
      exact adapt_trans_fderiv 0 0 ((mkChart (.adapt 0)).map_source hpa')
        (by rw [(mkChart (.adapt 0)).left_inv hpa']; exact hpb') i j
    · have hpa' : p ∈ (mkChart (.adapt 0)).source := hpa
      have hpb' : p ∈ (mkChart (.adapt 1)).source := hpb
      exact adapt_trans_fderiv 0 1 ((mkChart (.adapt 0)).map_source hpa')
        (by rw [(mkChart (.adapt 0)).left_inv hpa']; exact hpb') i j
    · have hpa' : p ∈ (mkChart (.adapt 1)).source := hpa
      have hpb' : p ∈ (mkChart (.adapt 0)).source := hpb
      exact adapt_trans_fderiv 1 0 ((mkChart (.adapt 1)).map_source hpa')
        (by rw [(mkChart (.adapt 1)).left_inv hpa']; exact hpb') i j
    · have hpa' : p ∈ (mkChart (.adapt 1)).source := hpa
      have hpb' : p ∈ (mkChart (.adapt 1)).source := hpb
      exact adapt_trans_fderiv 1 1 ((mkChart (.adapt 1)).map_source hpa')
        (by rw [(mkChart (.adapt 1)).left_inv hpa']; exact hpb') i j
  let a : ℝ → ℕ := fun t => if h : γ t ∈ N then (hcover _ h).choose else 10
  have ha (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      a t ∈ ({10, 11} : Set ℕ) ∧ γ t ∈ (R.charts (a t)).source := by
    unfold a; rw [dif_pos (hN t ht)]; exact (hcover _ (hN t ht)).choose_spec
  let W := fun t => V (a t) t
  have hW (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (b : ℕ) (hb : b ∈ ({10, 11} : Set ℕ))
      (hm : γ t ∈ (R.charts b).source) (j : Fin 4) : W t j = V b t j := by
    obtain ⟨ha', ha''⟩ := ha t ht
    unfold W
    rw [htr t ht b (a t) hm ha'' j]
    simp [htrans b hb _ ha' _ hm ha'']
  have step (r : Fin m) : W (s r.succ) = W (s r.castSucc) := by
    have hlt : s r.castSucc < s r.succ := hmono Fin.castSucc_lt_succ
    let S := Icc (s r.castSucc) (s r.succ)
    have hsub : S ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (hs0 ▸ hmono.monotone (Fin.zero_le r.castSucc))
        (by rw [← hs1]; exact hmono.monotone (Fin.le_last _))
    funext j
    apply constant_piece (f := fun t => W t j) hlt.le
    intro t ht
    have ht' := hsub ht
    obtain ⟨ha', hm⟩ := ha t ht'
    have hnear : ∀ᶠ u in 𝓝[S] t, γ u ∈ (R.charts (a t)).source :=
      ((hγ.mono hsub) t ht).eventually ((R.charts (a t)).open_source.eventually_mem hm)
    have he : (fun u => W u j) =ᶠ[𝓝[S] t] fun u => V (a t) u j := by
      filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu'
      exact hW _ (hsub hu') _ ha' hu j
    apply (he.hasDerivWithinAt_iff_of_mem ht).mpr
    let V' : Fin 4 → ℝ := fun k => derivWithin (fun u => V (a t) u k) S t
    have hV_diff : ∀ k : Fin 4, HasDerivWithinAt (fun u => V (a t) u k) (V' k) S t := fun k =>
      ((hdiff r t ht _ hm).2 k).differentiableWithinAt (by simp) |>.hasDerivWithinAt
    have hV'_norm : ∀ i : Fin 4, i.val < 1 → ∑ k : Fin 4, R.g (a t) (R.charts (a t) (γ t)) i k * V' k = 0 := by
      intro i hi
      have hlin_zero : (fun u => ∑ k : Fin 4, CMat i k * V (a t) u k) =ᶠ[𝓝[S] t] fun _ => (0 : ℝ) := by
        filter_upwards [hnear, self_mem_nhdsWithin] with u hu hu'
        have hn := hnorm u (hsub hu') (a t) (hadapt _ ha') hu i hi
        rwa [hmetric _ ha'] at hn
      have hsum_d : HasDerivWithinAt (fun u => ∑ k : Fin 4, CMat i k * V (a t) u k)
          (∑ k : Fin 4, CMat i k * V' k) S t := by
        simpa using HasDerivWithinAt.fun_sum (u := Finset.univ)
          fun k _ => (hV_diff k).const_mul (CMat i k)
      have hzero_d : HasDerivWithinAt (fun u => ∑ k : Fin 4, CMat i k * V (a t) u k) 0 S t :=
        (hasDerivWithinAt_const t S (0 : ℝ)).congr_of_eventuallyEq_of_mem hlin_zero ht
      have heq0 : ∑ k : Fin 4, CMat i k * V' k = 0 := by
        have h1 := hsum_d.derivWithin (uniqueDiffOn_Icc hlt t ht)
        have h2 := hzero_d.derivWithin (uniqueDiffOn_Icc hlt t ht)
        rw [h1] at h2
        exact h2
      rwa [hmetric _ ha']
    have hp := hpar r t ht (a t) (hadapt _ ha') hm V' hV'_norm
    simp only [hmetric _ ha', hflat _ ha', zero_mul, Finset.sum_const_zero, add_zero] at hp
    have hdot : star V' ⬝ᵥ CMat.mulVec V' = 0 := by
      have : star V' ⬝ᵥ CMat.mulVec V' = ∑ p : Fin 4, ∑ k : Fin 4, CMat p k * V' p * V' k := by
        simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun k _ => by ring
      rw [this]; exact hp
    have hV'0 : V' = 0 := by
      by_contra hne
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp CMat_posDef).2 hne
      linarith
    have hV'j : V' j = 0 := congrFun hV'0 j
    rw [← hV'j]
    exact hV_diff j
  have hall (i : Fin (m + 1)) : W (s i) = W (s 0) := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (step i).trans ih
  have h10 := hall ⟨m, Nat.lt_succ_self m⟩
  rw [hs0, hs1] at h10
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ha0, hm0⟩ := ha 0 h0
  have hm1 : γ 1 ∈ (R.charts (a 0)).source := hloop ▸ hm0
  funext j
  rw [htr 1 h1 (a 0) c hm1 (hloop ▸ hc) j, htr 0 h0 (a 0) c hm0 hc j]
  apply Finset.sum_congr rfl
  intro i _
  rw [← hW 1 h1 _ ha0 hm1, h10, ← hloop]

/-! ### Section 7: `¬ SplitsIsometrically R 1 N` -/

private lemma noSection (g : UnitAddCircle → ℝ) (hg : Continuous g)
    (hs : ∀ x, (g x : UnitAddCircle) = x) : False := by
  have h : (fun t : ℝ => g t) = (fun t : ℝ => t + g 0) := by
    refine (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      (hg.comp (AddCircle.continuous_mk' 1)) (continuous_id.add continuous_const) ?_ 0 ?_
    · funext t
      change (↑(g ↑t) : UnitAddCircle) = ↑(t + g 0)
      rw [hs, AddCircle.coe_add, hs, add_zero]
    · simp
  have h1 := congrFun h 1
  change g (↑(1 : ℝ) : UnitAddCircle) = 1 + g 0 at h1
  rw [AddCircle.coe_period] at h1
  linarith

private lemma axis_surjective {F : Type} [TopologicalSpace F] [Zero F]
    (e : UnitAddCircle × E 3 ≃ₜ UnitAddCircle × F) :
    Function.Surjective (fun x : UnitAddCircle => (e (x, 0)).1) := by
  rintro ⟨a⟩
  by_contra h
  let H : C(I × UnitAddCircle, UnitAddCircle) :=
    ⟨fun z => (e ((e.symm (z.2, 0)).1, (z.1 : ℝ) • (e.symm (z.2, 0)).2)).1, by fun_prop⟩
  have hmiss (x : UnitAddCircle) : H (0, x) ≠ (a : UnitAddCircle) := by
    intro he
    apply h
    refine ⟨(e.symm (x, 0)).1, ?_⟩
    simp [H] at he
    exact he
  let f : C(UnitAddCircle, ℝ) :=
    ⟨fun x => (AddCircle.equivIco (1 : ℝ) a (H (0, x))).val, by
      apply continuous_subtype_val.comp
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have hc : ContinuousAt (fun y : UnitAddCircle => H (0, y)) x := by fun_prop
      exact (AddCircle.continuousAt_equivIco 1 a (hmiss x)).comp
        (f := fun y : UnitAddCircle => H (0, y)) hc⟩
  have h0 (x : UnitAddCircle) : H (0, x) = (f x : UnitAddCircle) :=
    ((AddCircle.equivIco (1 : ℝ) a).symm_apply_apply (H (0, x))).symm
  let p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let L := p.liftHomotopy H f h0
  refine noSection (fun x => L (1, x)) (by fun_prop) fun x => ?_
  have hl : (L (1, x) : UnitAddCircle) = H (1, x) :=
    congrFun (p.liftHomotopy_lifts H f h0) (1, x)
  rw [hl]
  simp [H]

private lemma axis_obstruction {F : Type} [TopologicalSpace F] [Zero F]
    (e : UnitAddCircle × E 3 ≃ₜ UnitAddCircle × F)
    (hb : ∀ x y : UnitAddCircle, 2 * dist (e (x, 0)).1 (e (y, 0)).1 ^ 2 ≤ dist x y ^ 2) :
    False := by
  obtain ⟨x, hx⟩ := axis_surjective e (↑((1 : ℝ) / 2) : UnitAddCircle)
  obtain ⟨y, hy⟩ := axis_surjective e 0
  have h := hb x y
  dsimp at hx hy
  rw [hx, hy, dist_zero_right, AddCircle.norm_half_period_eq, abs_one] at h
  have hu : dist x y ≤ 1 / 2 := by
    rw [dist_eq_norm]
    simpa using AddCircle.norm_le_half_period (x := x - y) 1 one_ne_zero
  nlinarith [dist_nonneg (x := x) (y := y)]

private lemma base_diff {n d : ℕ} (hd : d < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} {C : Matrix (Fin d) (Fin d) ℝ}
    {f : E n → E n} {g : E n → E d} {x : E n}
    (hA : A.PosDef)
    (he : ∀ i j : Fin n, A i j =
        (∑ p : Fin n, ∑ q : Fin n,
          fderiv ℝ f x (EuclideanSpace.single i 1) p * B p q *
          fderiv ℝ f x (EuclideanSpace.single j 1) q) +
        (∑ r : Fin d, ∑ s : Fin d,
          fderiv ℝ g x (EuclideanSpace.single i 1) r * C r s *
          fderiv ℝ g x (EuclideanSpace.single j 1) s)) :
    DifferentiableAt ℝ f x := by
  by_contra hn
  let D : Matrix (Fin n) (Fin d) ℝ :=
    Matrix.of fun i r => fderiv ℝ g x (EuclideanSpace.single i 1) r
  have ha : A = D * (C * D.transpose) := by
    ext i j
    simpa [fderiv_zero_of_not_differentiableAt hn, D, Matrix.mul_apply,
      Finset.mul_sum, mul_assoc] using he i j
  have hs := (Matrix.rank_mul_le_left D (C * D.transpose)).trans D.rank_le_width
  rw [← ha, Matrix.rank_of_isUnit A hA.isUnit, Fintype.card_fin] at hs
  exact hd.not_ge hs

private lemma energy_nonneg {d : ℕ} {C : Matrix (Fin d) (Fin d) ℝ}
    (hC : C.PosDef) (w : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * C i j * w j := by
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using
    hC.posSemidef.dotProduct_mulVec_nonneg w

def NHomeoCircle : N ≃ₜ UnitAddCircle where
  toFun q := q.1.1
  invFun s := ⟨(s, pN), rfl⟩
  left_inv q := Subtype.ext (Prod.ext rfl q.2.symm)
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

open Classical in
theorem not_splitsIsometrically_R : ¬ SplitsIsometrically R 1 N := by
  rintro ⟨gF, Φ, _, hgF_pos, _, _, _, hlocal, hinv⟩
  -- 1. Prove `Continuous Φ.symm`
  have hΦsymm_cont : Continuous Φ.symm := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q, y⟩
    set p := Φ.symm (q, y)
    obtain ⟨cb, hcb⟩ := sBase_cover q.1.1
    let b : ℕ := 10 + cb.val
    have hb_idx : chartIdx b = .adapt cb := by fin_cases cb <;> rfl
    have hb : IsAdaptedChart R 1 N b := isAdaptedChart_adapt cb
    have hq_src : q.1 ∈ (R.charts b).source := by
      change q.1 ∈ (mkChart (chartIdx b)).source
      rw [hb_idx]
      exact ⟨hcb, by rw [q.2]; simp [pN]; norm_num, by rw [q.2]; simp [pN]⟩
    obtain ⟨a, ha⟩ := R.cover p
    let embed : E 1 → E 4 := fun u =>
      WithLp.toLp 2 (fun j : Fin 4 => if h : j.val < 1 then u ⟨j.val, h⟩ else 0)
    let invChart : (z : E 1 × E 3) → E 4 := fun z =>
      if hz : embed z.1 ∈ (R.charts b).target then
        have hmem : (R.charts b).symm (embed z.1) ∈ N := by
          have hset : (R.charts b).symm (embed z.1) ∈ N ∩ (R.charts b).source := by
            rw [hb]
            exact ⟨embed z.1, ⟨hz, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
          exact hset.1
        R.charts a (Φ.symm (⟨(R.charts b).symm (embed z.1), hmem⟩, z.2))
      else 0
    let u0 : E 1 := WithLp.toLp 2 ![sCoord cb q.1.1]
    have hembed_u0 : embed u0 = mkE4 (sCoord cb q.1.1) 0 0 0 := by
      ext j; fin_cases j <;> simp [embed, u0]
    have hu0_tgt : embed u0 ∈ (R.charts b).target := by
      change embed u0 ∈ (mkChart (chartIdx b)).target
      rw [hb_idx, hembed_u0]
      refine ⟨sCoord_mem_Ioo hcb, by change 3 / 2 - 4 < (0 : ℝ); norm_num, ?_⟩
      change (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsymm_u0 : (R.charts b).symm (embed u0) = q.1 := by
      change (mkChart (chartIdx b)).symm (embed u0) = q.1
      rw [hb_idx, hembed_u0]
      refine Prod.ext (coe_sCoord cb q.1.1) ?_
      change mkE3 ((0 + 4) * Real.cos 0) ((0 + 4) * Real.sin 0) 0 = q.1.2
      rw [q.2]; ext i; fin_cases i <;> simp [pN]
    have hinv_cd : ContDiffAt ℝ ∞ invChart (u0, y) := by
      refine hinv a b hb (u0, y) hu0_tgt ?_
      have hq_eq : (⟨(R.charts b).symm (embed u0), by
          have hset : (R.charts b).symm (embed u0) ∈ N ∩ (R.charts b).source := by
            rw [hb]
            exact ⟨embed u0, ⟨hu0_tgt, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
          exact hset.1⟩ : N) = q := Subtype.ext hsymm_u0
      rw [hq_eq]
      exact ha
    have hinv_cont : ContinuousAt invChart (u0, y) := hinv_cd.continuousAt
    let toZ : N × E 3 → E 1 × E 3 := fun xy => (WithLp.toLp 2 ![sCoord cb xy.1.1.1], xy.2)
    have htoZ_cont : ContinuousAt toZ (q, y) := by
      have hs : ContinuousAt (fun xy : N × E 3 => sCoord cb xy.1.1.1) (q, y) :=
        ContinuousAt.comp (g := sCoord cb) (f := fun xy : N × E 3 => xy.1.1.1)
          ((continuousOn_sCoord cb).continuousAt (isOpen_compl_singleton.mem_nhds hcb))
          (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).continuousAt
      have h1 : ContinuousAt (fun xy : N × E 3 => WithLp.toLp 2 ![sCoord cb xy.1.1.1]) (q, y) := by
        have hpi : ContinuousAt (fun xy : N × E 3 => ![sCoord cb xy.1.1.1]) (q, y) := by
          rw [continuousAt_pi]; intro i; fin_cases i; exact hs
        exact ContinuousAt.comp (g := (EuclideanSpace.equiv (Fin 1) ℝ).symm)
          (f := fun xy : N × E 3 => ![sCoord cb xy.1.1.1])
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.continuousAt hpi
      exact h1.prodMk continuous_snd.continuousAt
    have hcomp_cont : ContinuousAt (fun xy => invChart (toZ xy)) (q, y) :=
      ContinuousAt.comp (g := invChart) (f := toZ) hinv_cont htoZ_cont
    have hinv_val : invChart (toZ (q, y)) = R.charts a p := by
      have ht0 : toZ (q, y) = (u0, y) := rfl
      rw [ht0]
      dsimp only [invChart]
      rw [dif_pos hu0_tgt]
      have hq_eq : (⟨(R.charts b).symm (embed u0), by
          have hset : (R.charts b).symm (embed u0) ∈ N ∩ (R.charts b).source := by
            rw [hb]
            exact ⟨embed u0, ⟨hu0_tgt, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
          exact hset.1⟩ : N) = q := Subtype.ext hsymm_u0
      rw [hq_eq]
    have hnear_tgt : ∀ᶠ xy in 𝓝 (q, y), invChart (toZ xy) ∈ (R.charts a).target := by
      refine hcomp_cont.eventually ((R.charts a).open_target.mem_nhds ?_)
      dsimp only
      rw [hinv_val]; exact (R.charts a).map_source ha
    have hnear_cb : ∀ᶠ xy : N × E 3 in 𝓝 (q, y), xy.1.1.1 ≠ (sBase cb : UnitAddCircle) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).continuousAt.eventually
        (isOpen_compl_singleton.mem_nhds hcb)
    have hloc_eq : Φ.symm =ᶠ[𝓝 (q, y)] fun xy => (R.charts a).symm (invChart (toZ xy)) := by
      filter_upwards [hnear_tgt, hnear_cb] with xy hxy_tgt hxy_cb
      have hembed_xy : embed (toZ xy).1 = mkE4 (sCoord cb xy.1.1.1) 0 0 0 := by
        ext j; fin_cases j <;> simp [embed, toZ]
      have hxy_btgt : embed (toZ xy).1 ∈ (R.charts b).target := by
        change embed (toZ xy).1 ∈ (mkChart (chartIdx b)).target
        rw [hb_idx, hembed_xy]
        refine ⟨sCoord_mem_Ioo hxy_cb, by change 3 / 2 - 4 < (0 : ℝ); norm_num, ?_⟩
        change (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      have hxy_symm : (R.charts b).symm (embed (toZ xy).1) = xy.1.1 := by
        change (mkChart (chartIdx b)).symm (embed (toZ xy).1) = xy.1.1
        rw [hb_idx, hembed_xy]
        refine Prod.ext (coe_sCoord cb xy.1.1.1) ?_
        change mkE3 ((0 + 4) * Real.cos 0) ((0 + 4) * Real.sin 0) 0 = xy.1.1.2
        rw [xy.1.2]; ext i; fin_cases i <;> simp [pN]
      have hinv_eq : invChart (toZ xy) = R.charts a (Φ.symm xy) := by
        dsimp only [invChart]
        rw [dif_pos hxy_btgt]
        have hq_eq : (⟨(R.charts b).symm (embed (toZ xy).1), by
            have hset : (R.charts b).symm (embed (toZ xy).1) ∈ N ∩ (R.charts b).source := by
              rw [hb]
              exact ⟨embed (toZ xy).1, ⟨hxy_btgt, fun j hj => by simp [embed, Nat.not_lt.mpr hj]⟩, rfl⟩
            exact hset.1⟩ : N) = xy.1 := Subtype.ext hxy_symm
        rw [hq_eq]
      rw [hinv_eq] at hxy_tgt ⊢
      have hsrc : Φ.symm xy ∈ (R.charts a).source :=
        (mkChart_mem_target_iff (chartIdx a) (Φ.symm xy)).mp hxy_tgt
      exact ((R.charts a).left_inv hsrc).symm
    have hfinal : ContinuousAt (fun xy => (R.charts a).symm (invChart (toZ xy))) (q, y) := by
      have ha_symm : ContinuousAt (R.charts a).symm (invChart (toZ (q, y))) :=
        (R.charts a).continuousOn_invFun.continuousAt
          ((R.charts a).open_target.mem_nhds (by rw [hinv_val]; exact (R.charts a).map_source ha))
      exact ContinuousAt.comp (g := (R.charts a).symm) (f := fun xy => invChart (toZ xy)) ha_symm hcomp_cont
    exact hfinal.congr hloc_eq.symm
  -- 2. Local smoothness helper for `(Φ ∘ (R.charts a).symm)` + `Continuous Φ`
  have hlocal_open : ∀ (a : ℕ) (cb : Fin 2) (x : E 4),
      x ∈ (R.charts a).target →
      (Φ ((R.charts a).symm x)).1.val ∈ (R.charts (10 + cb.val)).source →
      let b := 10 + cb.val
      let U := { y ∈ (R.charts a).target | (Φ ((R.charts a).symm y)).1.val ∈ (R.charts b).source }
      let φ₁ := fun y => R.charts b (Φ ((R.charts a).symm y)).1.val
      let φ₂ := fun y => (Φ ((R.charts a).symm y)).2
      U ∈ 𝓝 x ∧ ContDiffAt ℝ ∞ φ₁ x ∧ ContDiffAt ℝ ∞ φ₂ x := by
    intro a cb x hx hy
    let b := 10 + cb.val
    have hb : IsAdaptedChart R 1 N b := isAdaptedChart_adapt cb
    obtain ⟨hcd1, hcd2, heq⟩ := hlocal a b hb
    let U := { y ∈ (R.charts a).target | (Φ ((R.charts a).symm y)).1.val ∈ (R.charts b).source }
    let φ₁ := fun y => R.charts b (Φ ((R.charts a).symm y)).1.val
    let φ₂ := fun y => (Φ ((R.charts a).symm y)).2
    have hdiff1 : DifferentiableAt ℝ φ₁ x :=
      base_diff (d := 3) (g := φ₂) (B := R.g b (φ₁ x)) (C := gF (φ₂ x)) (by decide)
        (R.g_posDef a x hx) (heq x ⟨hx, hy⟩)
    have hU_mem : U ∈ 𝓝 x := by
      have hnear_b : ∀ᶠ y in 𝓝 x, φ₁ y ∈ (R.charts b).target :=
        hdiff1.continuousAt.eventually ((R.charts b).open_target.mem_nhds ((R.charts b).map_source hy))
      filter_upwards [(R.charts a).open_target.mem_nhds hx, hnear_b] with y hya hyb
      exact ⟨hya, (mkChart_mem_target_iff (chartIdx b) _).mp hyb⟩
    exact ⟨hU_mem, hcd1.contDiffAt hU_mem, hcd2.contDiffAt hU_mem⟩
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro p
    obtain ⟨a, ha⟩ := R.cover p
    obtain ⟨cb, hcb⟩ := sBase_cover (Φ p).1.1.1
    let b := 10 + cb.val
    have hb_idx : chartIdx b = .adapt cb := by fin_cases cb <;> rfl
    have hΦp_src : (Φ p).1.val ∈ (R.charts b).source := by
      change (Φ p).1.val ∈ (mkChart (chartIdx b)).source
      rw [hb_idx]
      exact ⟨hcb, by rw [(Φ p).1.2]; simp [pN]; norm_num, by rw [(Φ p).1.2]; simp [pN]⟩
    set x := R.charts a p
    have hx : x ∈ (R.charts a).target := (R.charts a).map_source ha
    have hy : (Φ ((R.charts a).symm x)).1.val ∈ (R.charts b).source := by
      rwa [(R.charts a).left_inv ha]
    obtain ⟨hU_mem, hcd1, hcd2⟩ := hlocal_open a cb x hx hy
    have hchart_cont : ContinuousAt (fun q : M => R.charts a q) p :=
      (R.charts a).continuousOn_toFun.continuousAt ((R.charts a).open_source.mem_nhds ha)
    have h1_cont : ContinuousAt (fun q : M => (R.charts b).symm (R.charts b (Φ ((R.charts a).symm (R.charts a q))).1.val)) p := by
      have hb_symm : ContinuousAt (R.charts b).symm (R.charts b (Φ ((R.charts a).symm x)).1.val) :=
        (R.charts b).continuousOn_invFun.continuousAt ((R.charts b).open_target.mem_nhds ((R.charts b).map_source hy))
      have hcomp1 : ContinuousAt (fun y : E 4 => (R.charts b).symm (R.charts b (Φ ((R.charts a).symm y)).1.val)) x :=
        ContinuousAt.comp (g := (R.charts b).symm) (f := fun y : E 4 => R.charts b (Φ ((R.charts a).symm y)).1.val)
          hb_symm hcd1.continuousAt
      exact ContinuousAt.comp (g := fun y : E 4 => (R.charts b).symm (R.charts b (Φ ((R.charts a).symm y)).1.val))
        (f := fun q : M => R.charts a q) hcomp1 hchart_cont
    have h2_cont : ContinuousAt (fun q : M => (Φ ((R.charts a).symm (R.charts a q))).2) p :=
      ContinuousAt.comp (g := fun y : E 4 => (Φ ((R.charts a).symm y)).2)
        (f := fun q : M => R.charts a q) hcd2.continuousAt hchart_cont
    have hnear_a : ∀ᶠ q in 𝓝 p, q ∈ (R.charts a).source :=
      (R.charts a).open_source.mem_nhds ha
    have hnear_U : ∀ᶠ q in 𝓝 p, R.charts a q ∈
        { y ∈ (R.charts a).target | (Φ ((R.charts a).symm y)).1.val ∈ (R.charts b).source } :=
      hchart_cont.eventually hU_mem
    have heq1 : (fun q => (Φ q).1.val) =ᶠ[𝓝 p]
        fun q => (R.charts b).symm (R.charts b (Φ ((R.charts a).symm (R.charts a q))).1.val) := by
      filter_upwards [hnear_a, hnear_U] with q hqa hqU
      rw [(R.charts a).left_inv hqa]
      have hqb : (Φ q).1.val ∈ (R.charts b).source := by
        have := hqU.2; rwa [(R.charts a).left_inv hqa] at this
      exact ((R.charts b).left_inv hqb).symm
    have heq2 : (fun q => (Φ q).2) =ᶠ[𝓝 p]
        fun q => (Φ ((R.charts a).symm (R.charts a q))).2 := by
      filter_upwards [hnear_a] with q hqa
      rw [(R.charts a).left_inv hqa]
    have h1_c : ContinuousAt (fun q => (Φ q).1) p := by
      rw [ContinuousAt, nhds_induced, Filter.tendsto_comap_iff]
      exact h1_cont.congr heq1.symm
    have h2_c : ContinuousAt (fun q => (Φ q).2) p :=
      h2_cont.congr heq2.symm
    exact h1_c.prodMk h2_c
  -- 3. Build homeomorphism `e : UnitAddCircle × E 3 ≃ₜ UnitAddCircle × E 3` and contradict via `axis_obstruction`
  let e : UnitAddCircle × E 3 ≃ₜ UnitAddCircle × E 3 :=
    ({ toEquiv := Φ
       continuous_toFun := hΦ_cont
       continuous_invFun := hΦsymm_cont } : M ≃ₜ N × E 3).trans
      (NHomeoCircle.prodCongr (Homeomorph.refl (E 3)))
  refine axis_obstruction e ?_
  intro x y
  obtain ⟨s₀, d, hs₀, hs₁, hd_dist, _⟩ := exists_addCircle_arc x y
  let h : UnitAddCircle → UnitAddCircle := fun s => (e (s, 0)).1
  have hh_cont : Continuous h := continuous_fst.comp (e.continuous.comp (continuous_id.prodMk continuous_const))
  obtain ⟨u₀, hu₀⟩ := QuotientAddGroup.mk_surjective (h x)
  obtain ⟨u, hu_cont, hu0, hu_coe⟩ := exists_circle_lift (fun t => h ((s₀ + t * d : ℝ) : UnitAddCircle))
    (hh_cont.comp ((AddCircle.continuous_mk' 1).comp (continuous_const.add (continuous_id.mul continuous_const)))).continuousOn
    u₀ (by simpa [hs₀] using hu₀)
  have hu_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ u t ∧ 2 * (deriv u t) ^ 2 ≤ d ^ 2 := by
    intro t ht
    set s := ((s₀ + t * d : ℝ) : UnitAddCircle)
    obtain ⟨ca, hca⟩ := sBase_cover s
    let a : ℕ := ca.val
    have ha_idx : chartIdx a = .axis ca := by fin_cases ca <;> rfl
    have ha_src : (s, (0 : E 3)) ∈ (R.charts a).source := by
      change (s, (0 : E 3)) ∈ (mkChart (chartIdx a)).source
      rw [ha_idx]
      exact ⟨hca, by simp⟩
    obtain ⟨cb, hcb⟩ := sBase_cover (h s)
    let b : ℕ := 10 + cb.val
    have hb_idx : chartIdx b = .adapt cb := by fin_cases cb <;> rfl
    have hb : IsAdaptedChart R 1 N b := isAdaptedChart_adapt cb
    have hb_src : (Φ (s, 0)).1.val ∈ (R.charts b).source := by
      change (Φ (s, 0)).1.val ∈ (mkChart (chartIdx b)).source
      rw [hb_idx]
      have hhs : (Φ (s, 0)).1.1.1 = h s := rfl
      exact ⟨by rwa [hhs], by rw [(Φ (s, 0)).1.2]; simp [pN]; norm_num, by rw [(Φ (s, 0)).1.2]; simp [pN]⟩
    -- Find integer shifts k1, k2 around t
    have hs_eq : (sCoord ca s : UnitAddCircle) = ((s₀ + t * d : ℝ) : UnitAddCircle) := coe_sCoord ca s
    have hdiff1 : ((sCoord ca s - (s₀ + t * d) : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hs_eq, sub_self]
    rw [AddCircle.coe_eq_zero_iff] at hdiff1
    obtain ⟨k1, hk1⟩ := hdiff1
    have hk1' : sCoord ca s = s₀ + t * d + k1 := by simp only [zsmul_eq_mul, mul_one] at hk1; linarith
    let curve : ℝ → E 4 := fun r => mkE4 (s₀ + r * d + k1) 0 0 0
    have hcurve_t : curve t = R.charts a (s, 0) := by
      change curve t = chartToFun (chartIdx a) (s, 0)
      rw [ha_idx, chartToFun, if_pos (by exact ⟨hca, by simp⟩)]
      ext i; fin_cases i <;> simp [curve, liftFwd, ChartId.sFin, hk1']
    set x₀ := curve t
    have hx₀_tgt : x₀ ∈ (R.charts a).target := by rw [hcurve_t]; exact (R.charts a).map_source ha_src
    have hy₀_src : (Φ ((R.charts a).symm x₀)).1.val ∈ (R.charts b).source := by
      rw [hcurve_t, (R.charts a).left_inv ha_src]; exact hb_src
    obtain ⟨hU_mem, hcd1, _⟩ := hlocal_open a cb x₀ hx₀_tgt hy₀_src
    obtain ⟨_, _, hmet⟩ := hlocal a b hb
    let φ₁ : E 4 → E 4 := fun z => R.charts b (Φ ((R.charts a).symm z)).1.val
    let φ₂ : E 4 → E 3 := fun z => (Φ ((R.charts a).symm z)).2
    -- Show `u` agrees near `t` with `r ↦ φ₁ (curve r) 0 + k2`
    have hcurve_cont : Continuous curve := by
      have h0 : Continuous (fun r : ℝ => s₀ + r * d + k1) := by fun_prop
      have hpi : Continuous (fun r : ℝ => ![s₀ + r * d + k1, 0, 0, 0]) := by
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact h0
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const
      exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp hpi
    have hnear_U : ∀ᶠ r in 𝓝 t, curve r ∈
        { z ∈ (R.charts a).target | (Φ ((R.charts a).symm z)).1.val ∈ (R.charts b).source } :=
      hcurve_cont.continuousAt.eventually hU_mem
    have hnear_I : ∀ᶠ r in 𝓝 t, r ∈ Icc (0 : ℝ) 1 := Icc_mem_nhds ht.1 ht.2
    have hsymm_curve : ∀ r, (R.charts a).symm (curve r) = (((s₀ + r * d : ℝ) : UnitAddCircle), 0) := by
      intro r
      change chartInvFun (chartIdx a) (curve r) = _
      rw [ha_idx]
      refine Prod.ext ?_ ?_
      · change ((s₀ + r * d + k1 : ℝ) : UnitAddCircle) = _
        rw [AddCircle.coe_add]
        have : ((k1 : ℝ) : UnitAddCircle) = 0 := by rw [AddCircle.coe_eq_zero_iff]; exact ⟨k1, by simp⟩
        rw [this, add_zero]
      · ext i; fin_cases i <;> simp [chartInvFun, projM, liftInv, curve]
    let g0 : ℝ → ℝ := fun r => u r - φ₁ (curve r) 0
    have hg0_cont : ContinuousAt g0 t :=
      hu_cont.continuousAt.sub
        (ContinuousAt.comp (g := fun z : E 4 => z 0) (f := fun r => φ₁ (curve r))
          (continuous_e4 0).continuousAt
          (ContinuousAt.comp (g := φ₁) (f := curve) hcd1.continuousAt hcurve_cont.continuousAt))
    have hcoe_g0 : ∀ᶠ r in 𝓝 t, ((g0 r : ℝ) : UnitAddCircle) = 0 := by
      filter_upwards [hnear_U, hnear_I] with r hrU hrI
      dsimp only [g0]
      rw [AddCircle.coe_sub, hu_coe r hrI]
      have hφ1_0 : ((φ₁ (curve r) 0 : ℝ) : UnitAddCircle) = h ((s₀ + r * d : ℝ) : UnitAddCircle) := by
        have hli := (R.charts b).left_inv hrU.2
        have h1 : ((liftInv (chartIdx b) (φ₁ (curve r))) 0 : UnitAddCircle) =
            (Φ ((R.charts a).symm (curve r))).1.val.1 := congrArg Prod.fst hli
        rw [hsymm_curve r] at h1
        have h2 : (liftInv (chartIdx b) (φ₁ (curve r))) 0 = φ₁ (curve r) 0 := by rw [hb_idx]; rfl
        rw [h2] at h1
        exact h1
      rw [hφ1_0, sub_self]
    have hg0_t : ((g0 t : ℝ) : UnitAddCircle) = 0 := hcoe_g0.self_of_nhds
    rw [AddCircle.coe_eq_zero_iff] at hg0_t
    obtain ⟨k2, hk2⟩ := hg0_t
    have hk2' : g0 t = k2 := by simp only [zsmul_eq_mul, mul_one] at hk2; linarith
    have hu_eq : u =ᶠ[𝓝 t] fun r => φ₁ (curve r) 0 + k2 := by
      have hsmall : ∀ᶠ r in 𝓝 t, |g0 r - g0 t| < 1 :=
        hg0_cont.eventually (Metric.ball_mem_nhds (g0 t) zero_lt_one)
      filter_upwards [hcoe_g0, hsmall] with r hrc hrs
      rw [AddCircle.coe_eq_zero_iff] at hrc
      obtain ⟨m, hm⟩ := hrc
      have hm' : g0 r = m := by simp only [zsmul_eq_mul, mul_one] at hm; linarith
      rw [hm', hk2'] at hrs
      have hmk : m = k2 := by
        have habs : |(m - k2 : ℤ)| < 1 := by exact_mod_cast hrs
        have hlt := abs_lt.mp habs
        omega
      have : g0 r = k2 := by rw [hm', hmk]
      dsimp only [g0] at this; linarith
    -- Compute derivative of `u` at `t`
    have hcurve_deriv : HasDerivAt curve (d • EuclideanSpace.single (0 : Fin 4) 1) t := by
      have h0 : HasDerivAt (fun r : ℝ => s₀ + r * d + k1) d t := by
        simpa using ((hasDerivAt_const t s₀).add ((hasDerivAt_id t).mul_const d)).add_const (k1 : ℝ)
      have hpi : HasDerivAt (fun r : ℝ => ![s₀ + r * d + k1, 0, 0, 0]) ![d, 0, 0, 0] t := by
        rw [hasDerivAt_pi]; intro i; fin_cases i
        · exact h0
        · exact hasDerivAt_const t 0
        · exact hasDerivAt_const t 0
        · exact hasDerivAt_const t 0
      have hd := ((EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hpi
      have hvec : d • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) =
          (EuclideanSpace.equiv (Fin 4) ℝ).symm ![d, 0, 0, 0] := by
        ext i; fin_cases i <;> simp [EuclideanSpace.equiv]
      rw [hvec]; exact hd
    have hφ1_diff : DifferentiableAt ℝ φ₁ x₀ := hcd1.differentiableAt (by simp)
    have hu_hasDeriv : HasDerivAt u (d * fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) 0) t := by
      have h1 := ((hasFDerivAt_e4 0 (φ₁ x₀)).comp x₀ hφ1_diff.hasFDerivAt).comp_hasDerivAt t hcurve_deriv
      have h2 := h1.add_const (k2 : ℝ)
      have h3 := h2.congr_of_eventuallyEq hu_eq
      have hval : ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (fderiv ℝ φ₁ x₀))
            (d • EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) =
          d * fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) 0 := by
        simp [ContinuousLinearMap.comp_apply, map_smul, smul_eq_mul]
      rwa [hval] at h3
    -- Show `fderiv φ₁ x₀ (e_0)` has components 1, 2, 3 equal to 0!
    have hv_zero : ∀ j : Fin 4, 1 ≤ j.val → fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) j = 0 := by
      intro j hj
      have hzero_ev : (fun z => φ₁ z j) =ᶠ[𝓝 x₀] fun _ => (0 : ℝ) := by
        filter_upwards [hU_mem] with z hzU
        have hmemN : (Φ ((R.charts a).symm z)).1.val ∈ N ∩ (R.charts b).source :=
          ⟨(Φ ((R.charts a).symm z)).1.2, hzU.2⟩
        rw [hb] at hmemN
        obtain ⟨w, ⟨hwt, hw0⟩, hweq⟩ := hmemN
        have hφw : φ₁ z = w := by
          dsimp only [φ₁]; rw [← hweq]; exact (R.charts b).right_inv hwt
        rw [hφw]
        exact hw0 j hj
      have hd_j : HasFDerivAt (fun z => φ₁ z j) ((EuclideanSpace.proj (𝕜 := ℝ) j).comp (fderiv ℝ φ₁ x₀)) x₀ :=
        (hasFDerivAt_e4 j (φ₁ x₀)).comp x₀ hφ1_diff.hasFDerivAt
      have hd_0 : HasFDerivAt (fun z => φ₁ z j) 0 x₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).congr_of_eventuallyEq hzero_ev
      have hfeq := hd_j.unique hd_0
      exact congrArg (fun L : E 4 →L[ℝ] ℝ => L (EuclideanSpace.single 0 1)) hfeq
    -- Apply metric equation at `i = j = 0`
    have hmet00 := hmet x₀ ⟨hx₀_tgt, hy₀_src⟩ 0 0
    have hga : R.g a x₀ 0 0 = 1 := by
      change chartG (chartIdx a) x₀ 0 0 = 1; rw [ha_idx]; simp [chartG]
    have hgb : R.g b (φ₁ x₀) = CMat := by
      change chartG (chartIdx b) (φ₁ x₀) = CMat; rw [hb_idx]; rfl
    rw [hga, hgb] at hmet00
    have hsum_v : (∑ p : Fin 4, ∑ q : Fin 4,
        fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) p * CMat p q *
        fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) q) =
        2 * (fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) 0) ^ 2 := by
      have hv1 := hv_zero 1 (by decide)
      have hv2 := hv_zero 2 (by decide)
      have hv3 := hv_zero 3 (by decide)
      simp [Fin.sum_univ_four, CMat, hv1, hv2, hv3]
      ring
    have henergy := energy_nonneg (hgF_pos (φ₂ x₀)) (fun r => fderiv ℝ φ₂ x₀ (EuclideanSpace.single 0 1) r)
    rw [hsum_v] at hmet00
    have hv0_bound : 2 * (fderiv ℝ φ₁ x₀ (EuclideanSpace.single 0 1) 0) ^ 2 ≤ 1 := by linarith
    refine ⟨hu_hasDeriv.differentiableAt, ?_⟩
    rw [hu_hasDeriv.deriv]
    nlinarith [sq_nonneg d]
  -- Apply Mean Value Theorem on `[0, 1]` to `u`
  have hsq2 : 2 * (u 1 - u 0) ^ 2 ≤ d ^ 2 := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) zero_lt_one
      hu_cont.continuousOn (fun t ht => (hu_deriv t ht).1.hasDerivAt)
    have heq : deriv u c = u 1 - u 0 := by simpa using hslope
    rw [← heq]
    exact (hu_deriv c hc).2
  have hdist_h : dist (h x) (h y) ≤ |u 1 - u 0| := by
    have hx_eq : h x = (u 0 : UnitAddCircle) := by
      have := hu_coe 0 ⟨le_rfl, zero_le_one⟩
      simpa [hs₀] using this.symm
    have hy_eq : h y = (u 1 : UnitAddCircle) := by
      have := hu_coe 1 ⟨zero_le_one, le_rfl⟩
      simpa [hs₁] using this.symm
    rw [hx_eq, hy_eq, dist_comm, dist_eq_norm, ← AddCircle.coe_sub]
    exact unitAddCircle_norm_le_abs (u 1 - u 0)
  have hsq1 : dist (h x) (h y) ^ 2 ≤ (u 1 - u 0) ^ 2 := by
    have h1 := pow_le_pow_left₀ dist_nonneg hdist_h 2
    rwa [sq_abs] at h1
  rw [← hd_dist, sq_abs]
  linarith

lemma not_compactSpace_M : ¬ CompactSpace M := by
  intro hcomp
  have hcont : Continuous (fun p : M => p.2 0) := (continuous_e3 0).comp continuous_snd
  have himg : IsCompact (Set.range (fun p : M => p.2 0)) := isCompact_range hcont
  obtain ⟨C, hC⟩ := himg.isBounded.subset_closedBall (0 : ℝ)
  have hmem : |C| + 1 ∈ Set.range (fun p : M => p.2 0) := ⟨(0, mkE3 (|C| + 1) 0 0), rfl⟩
  have hle := hC hmem
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
  linarith [le_abs_self C, le_abs_self (|C| + 1)]

end MO107074Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107074.main) := by
  intro hmain
  exact MO107074Disproof.not_splitsIsometrically_R
    (hmain 4 1 (by decide) (by decide) MO107074Disproof.M
      MO107074Disproof.not_compactSpace_M
      MO107074Disproof.R MO107074Disproof.N
      MO107074Disproof.isComplete_R
      MO107074Disproof.nonnegComplexSecAt_R
      MO107074Disproof.isSoul_R
      MO107074Disproof.hasTrivialNormalHolonomy_R)


