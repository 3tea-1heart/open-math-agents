import OMAStatements.S_mo_412640_c2

namespace OMA.P_mo_412640_c2
open MeasureTheory Filter Topology Set
open scoped ENNReal
open OMA.S_mo_412640_c2

lemma cube_eq {n : ℕ} (x : Fin n → ℝ) (l : ℝ) :
    cube x l = Set.pi univ (fun i => Icc (x i) (x i + l)) := by
  unfold cube; rw [Set.pi_univ_Icc]

lemma vol_cube {n : ℕ} (x : Fin n → ℝ) (l : ℝ) :
    volume (cube x l) = ENNReal.ofReal l ^ n := by
  rw [cube_eq, volume_pi_pi]; simp

lemma vol_cube_ne_top {n : ℕ} (x : Fin n → ℝ) (l : ℝ) : volume (cube x l) ≠ ∞ := by
  rw [vol_cube]; exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

lemma volr_cube {n : ℕ} (x : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    volume.real (cube x l) = l ^ n := by
  rw [Measure.real, vol_cube, ENNReal.toReal_pow, ENNReal.toReal_ofReal hl.le]

lemma cube_compact {n : ℕ} (x : Fin n → ℝ) (l : ℝ) : IsCompact (cube x l) := isCompact_Icc

/-- integrals over a cube of a function of the coordinate `0` -/
lemma cubeint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ} (f : ℝ → G)
    (hf : AEStronglyMeasurable f volume) (x : Fin (m + 1) → ℝ) {l : ℝ} (hl : 0 < l) :
    ∫ y in cube x l, f (y 0) = l ^ m • ∫ t in Icc (x 0) (x 0 + l), f t := by
  have h1 : (volume.restrict (cube x l)) =
      Measure.pi (fun i => volume.restrict (Icc (x i) (x i + l))) := by
    rw [cube_eq, volume_pi, Measure.restrict_pi_pi]
  have h2 : Measure.map (Function.eval (0 : Fin (m+1))) (volume.restrict (cube x l)) =
      ENNReal.ofReal (l ^ m) • volume.restrict (Icc (x 0) (x 0 + l)) := by
    rw [h1, Measure.pi_map_eval]
    congr 1
    simp [Finset.prod_const, ENNReal.ofReal_pow hl.le]
  have h3 : ∫ y in cube x l, f (y 0) =
      ∫ t, f t ∂(Measure.map (Function.eval (0 : Fin (m+1))) (volume.restrict (cube x l))) := by
    rw [integral_map (measurable_pi_apply 0).aemeasurable]
    rw [show (fun f : Fin (m+1) → ℝ => f 0) = Function.eval 0 from rfl, h2]
    exact (hf.restrict).smul_measure _
  rw [h3, h2, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]

/-- the unit vector -/
noncomputable def e (m : ℕ) : EuclideanSpace ℝ (Fin (m+1)) := EuclideanSpace.single 0 1

lemma norm_e (m : ℕ) : ‖e m‖ = 1 := by simp [e]

/-- the field `f(x₀) e₀` -/
noncomputable def fld (m : ℕ) (f : ℝ → ℝ) : VecField (m+1) := fun x => f (x 0) • e m

lemma norm_fld (m : ℕ) (f : ℝ → ℝ) (x) : ‖fld m f x‖ = |f (x 0)| := by
  simp [fld, norm_smul, norm_e]

lemma meas_fld (m : ℕ) {f : ℝ → ℝ} (hf : Measurable f) : StronglyMeasurable (fld m f) :=
  ((hf.comp (measurable_pi_apply 0)).stronglyMeasurable).smul_const _

lemma locint_fld (m : ℕ) {f b : ℝ → ℝ} (hf : Measurable f) (hb : Continuous b)
    (h : ∀ t, |f t| ≤ b t) : LocallyIntegrable (fld m f) := by
  have : LocallyIntegrable (fun x : Fin (m+1) → ℝ => b (x 0)) :=
    (hb.comp (continuous_apply 0)).locallyIntegrable
  refine this.mono (meas_fld m hf).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_fld]; exact (h _).trans (le_abs_self _)

lemma locint1 {f b : ℝ → ℝ} (hf : Measurable f) (hb : Continuous b)
    (h : ∀ t, |f t| ≤ b t) : LocallyIntegrable f :=
  hb.locallyIntegrable.mono hf.aestronglyMeasurable
    (Eventually.of_forall fun x => (h x).trans (le_abs_self _))

lemma lii {f : ℝ → ℝ} (h : LocallyIntegrable f) (a b : ℝ) : IntervalIntegrable f volume a b :=
  (h.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

lemma va_fld (m : ℕ) {f b : ℝ → ℝ} (hf : Measurable f) (hb : Continuous b)
    (h : ∀ t, |f t| ≤ b t) (C : ℝ) (hC : ∀ a b, a ≤ b → |∫ t in Icc a b, f t| ≤ C) :
    VanishingAverages (fld m f) := by
  refine ⟨locint_fld m hf hb h, ?_⟩
  have hlim : Tendsto (fun l : ℝ => ENNReal.ofReal (C / l)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_const_nhds.div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  refine iSup_le fun x => ?_
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  have h1 : ∫ y in cube (0 : Fin (m+1) → ℝ) l, fld m f (x + y) =
      l ^ m • ((∫ t in Icc (x 0) (x 0 + l), f t) • e m) := by
    have := cubeint (fun t => f (x 0 + t) • e m)
      (((hf.comp (measurable_const_add _)).stronglyMeasurable).smul_const _).aestronglyMeasurable
      (0 : Fin (m+1) → ℝ) hl
    simp only [fld, Pi.add_apply]
    rw [this, integral_smul_const]
    congr 2
    simp only [Pi.zero_apply, zero_add]
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hl.le, ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_add_left (fun t => f t)]
    simp
  rw [h1, norm_smul, norm_smul, norm_smul, norm_e, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  have h2 := hC (x 0) (x 0 + l) (by linarith)
  calc (l ^ (m+1))⁻¹ * (l ^ m * |∫ t in Icc (x 0) (x 0 + l), f t|)
      = |∫ t in Icc (x 0) (x 0 + l), f t| / l := by rw [pow_succ]; field_simp
    _ ≤ C / l := by gcongr

/-- a jump gives a lower bound for the mean oscillation -/
lemma osc_fld (m : ℕ) {f b : ℝ → ℝ} (hf : Measurable f) (hb : Continuous b)
    (h : ∀ t, |f t| ≤ b t) (p d A : ℝ) (hd : 0 < d) (h1 : ∀ t ∈ Ioo (p - d) p, A ≤ f t)
    (h2 : ∀ t ∈ Ioo p (p + d), f t ≤ -A) :
    A ≤ meanOsc (fld m f) (fun _ => p - d) (2 * d) := by
  unfold meanOsc
  set c := ⨍ z in cube (fun _ : Fin (m+1) => p - d) (2 * d), fld m f z
  have hmk : Measurable (fun t => ‖f t • e m - c‖) :=
    (((hf.stronglyMeasurable).smul_const _).sub stronglyMeasurable_const).norm.measurable
  have hk := cubeint (fun t => ‖f t • e m - c‖) hmk.aestronglyMeasurable
    (fun _ : Fin (m+1) => p - d) (l := 2 * d) (by linarith)
  rw [setAverage_eq, volr_cube _ (by linarith : 0 < 2 * d)]
  simp only [fld] at hk ⊢
  rw [hk, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hloc : LocallyIntegrable (fun t => ‖f t • e m - c‖) := by
    refine (locint1 (b := fun t => b t + ‖c‖) hmk (by fun_prop) fun t => ?_)
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_e, mul_one]
    have := h t
    simpa using this
  have hii : ∀ a b, IntervalIntegrable (fun t => ‖f t • e m - c‖) volume a b := fun a b =>
    lii hloc a b
  have hcoord : ∀ t, |f t - c 0| ≤ ‖f t • e m - c‖ := by
    intro t
    have := PiLp.norm_apply_le (f t • e m - c) 0
    simpa [e] using this
  have e1 : p - d + 2 * d = p + d := by ring
  rw [e1, ← intervalIntegral.integral_add_adjacent_intervals (hii (p-d) p) (hii p (p+d))]
  have i1 : d * (A - c 0) ≤ ∫ t in (p-d)..p, ‖f t • e m - c‖ := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := p - d) (b := p)
      (f := fun _ => A - c 0) (g := fun t => ‖f t • e m - c‖) (by linarith) (by simp) (hii _ _)
      (fun t ht => by
        have := h1 t ht
        have h3 := hcoord t
        have h4 := le_abs_self (f t - c 0)
        linarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have i2 : d * (A + c 0) ≤ ∫ t in p..(p+d), ‖f t • e m - c‖ := by
    have := intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume) (a := p) (b := p + d)
      (f := fun _ => A + c 0) (g := fun t => ‖f t • e m - c‖) (by linarith) (by simp) (hii _ _)
      (fun t ht => by
        have := h2 t ht
        have h3 := hcoord t
        have h4 := neg_abs_le (f t - c 0)
        linarith)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  rw [smul_eq_mul, smul_eq_mul]
  have e2 : ((2 * d) ^ (m+1))⁻¹ * ((2 * d) ^ m * ((∫ t in (p-d)..p, ‖f t • e m - c‖) +
      ∫ t in p..(p+d), ‖f t • e m - c‖)) = ((∫ t in (p-d)..p, ‖f t • e m - c‖) +
      ∫ t in p..(p+d), ‖f t • e m - c‖) / (2 * d) := by rw [pow_succ]; field_simp
  rw [e2, le_div_iff₀ (by linarith)]
  linarith

/-- the square wave -/
noncomputable def s (t : ℝ) : ℝ := if Even ⌊t⌋ then 1 else -1

lemma s_abs (t) : |s t| = 1 := by unfold s; split_ifs <;> simp

lemma s_meas : Measurable s := by
  unfold s
  exact Measurable.ite (Int.measurable_floor (MeasurableSet.of_discrete (s := {k : ℤ | Even k})))
    measurable_const measurable_const

lemma s_anti (t) : s (t + 1) = - s t := by
  unfold s
  by_cases h : Even ⌊t⌋ <;> simp [h]

lemma s_ii (a b) : IntervalIntegrable s volume a b :=
  lii (locint1 (b := fun _ => 1) s_meas continuous_const fun t => (s_abs t).le) a b

lemma s_two (t : ℝ) : ∫ u in t..(t+2), s u = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (s_ii t (t+1)) (s_ii (t+1) (t+2))]
  have : ∫ u in (t+1)..(t+2), s u = ∫ u in t..(t+1), s (u + 1) := by
    rw [intervalIntegral.integral_comp_add_right]; congr 1; ring
  rw [this]; simp [s_anti]

lemma s_int_bound (a b : ℝ) (hab : a ≤ b) : |∫ t in Icc a b, s t| ≤ 4 := by
  have hper : Function.Periodic (fun t => ∫ u in (0:ℝ)..t, s u) 2 := by
    intro t
    show ∫ u in (0:ℝ)..(t+2), s u = _
    rw [← intervalIntegral.integral_add_adjacent_intervals (s_ii 0 t) (s_ii t (t+2)), s_two,
      add_zero]
  have hb : ∀ t, |∫ u in (0:ℝ)..t, s u| ≤ 2 := by
    intro t
    obtain ⟨y, hy, hy2⟩ := hper.exists_mem_Ico₀ (by norm_num) t
    rw [hy2]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := y) (f := s) (C := 1)
      (fun t _ => (s_abs t).le)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [sub_zero, one_mul, abs_of_nonneg hy.1]; exact hy.2.le
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_interval_sub_left (s_ii 0 b) (s_ii 0 a)]
  have h1 := abs_le.1 (hb a)
  have h2 := abs_le.1 (hb b)
  rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma s_val (k : ℤ) (t : ℝ) (h1 : (k:ℝ) ≤ t) (h2 : t < k + 1) :
    s t = if Even k then 1 else -1 := by
  unfold s; rw [Int.floor_eq_iff.2 ⟨h1, h2⟩]

/-- the exponential chirp -/
noncomputable def g (t : ℝ) : ℝ := Real.exp t * s (Real.exp t)

lemma g_meas : Measurable g := Real.measurable_exp.mul (s_meas.comp Real.measurable_exp)

lemma g_abs (t) : |g t| = Real.exp t := by
  unfold g; rw [abs_mul, s_abs, mul_one, abs_of_pos (Real.exp_pos _)]

lemma g_int_bound (a b : ℝ) (hab : a ≤ b) : |∫ t in Icc a b, g t| ≤ 4 := by
  have him : Real.exp '' Icc a b = Icc (Real.exp a) (Real.exp b) := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨Real.exp_le_exp.2 hx.1, Real.exp_le_exp.2 hx.2⟩
    · intro hy
      have hy0 : 0 < y := (Real.exp_pos a).trans_le hy.1
      exact ⟨Real.log y, ⟨(Real.le_log_iff_exp_le hy0).2 hy.1, (Real.log_le_iff_le_exp hy0).2 hy.2⟩,
        Real.exp_log hy0⟩
  have := integral_image_eq_integral_abs_deriv_smul (s := Icc a b) (f := Real.exp)
    (f' := Real.exp) measurableSet_Icc (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
    Real.exp_injective.injOn s
  rw [him] at this
  have h2 : ∫ t in Icc a b, g t = ∫ t in Icc a b, |Real.exp t| • s (Real.exp t) := by
    simp [g]
  rw [h2, ← this]
  exact s_int_bound _ _ (Real.exp_le_exp.2 hab)


lemma va_Lp {m : ℕ} (V : VecField (m+1)) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp' : p ≠ ∞) (hV : MemLp V p) :
    VanishingAverages V := by
  refine ⟨hV.locallyIntegrable hp, ?_⟩
  have hr : 0 < 1 / p.toReal := by
    have := ENNReal.toReal_pos (by positivity : p ≠ 0) hp'
    positivity
  have hlim : Tendsto (fun l : ℝ => eLpNorm V p volume *
      ENNReal.ofReal ((l ^ (m+1)) ^ (-(1 / p.toReal)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun l : ℝ => (l ^ (m+1)) ^ (-(1 / p.toReal))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hr).comp (tendsto_pow_atTop (by omega))
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1)
      (Or.inr hV.eLpNorm_ne_top)
    simpa using h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with l hl
  refine iSup_le fun x => ?_
  have hL : 0 < l ^ (m+1) := by positivity
  have hmp := measurePreserving_add_left (volume : Measure (Fin (m+1) → ℝ)) x
  have hVx : MemLp (fun y => V (x + y)) p := hV.comp_measurePreserving hmp
  have e1 : eLpNorm (fun y => V (x + y)) p volume = eLpNorm V p volume :=
    eLpNorm_comp_measurePreserving hV.aestronglyMeasurable hmp
  have h1 : ‖∫ y in cube 0 l, V (x + y)‖ₑ ≤
      eLpNorm V p volume * ENNReal.ofReal (l ^ (m+1)) ^ (1 - 1 / p.toReal) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hVx.aestronglyMeasurable.restrict).trans ?_
    rw [Measure.restrict_apply_univ, vol_cube, ← ENNReal.ofReal_pow hl.le, ENNReal.toReal_one,
      div_one, ← e1]
    gcongr
    exact Measure.restrict_le_self
  rw [enorm_smul]
  have h2 : ‖(l ^ (m+1))⁻¹‖ₑ = ENNReal.ofReal (l ^ (m+1)) ^ (-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hL, Real.enorm_eq_ofReal (by positivity)]
  have h0 : ENNReal.ofReal (l ^ (m+1)) ≠ 0 := by simpa using hL
  calc _ ≤ ENNReal.ofReal (l ^ (m+1)) ^ (-1 : ℝ) *
        (eLpNorm V p volume * ENNReal.ofReal (l ^ (m+1)) ^ (1 - 1 / p.toReal)) := by
        rw [h2]; gcongr
    _ = eLpNorm V p volume * (ENNReal.ofReal (l ^ (m+1)) ^ (-1 : ℝ) *
        ENNReal.ofReal (l ^ (m+1)) ^ (1 - 1 / p.toReal)) := by ring
    _ = _ := by
        rw [← ENNReal.rpow_add _ _ h0 ENNReal.ofReal_ne_top, ENNReal.ofReal_rpow_of_pos hL]
        congr 3; ring

lemma sob_Lp {n : ℕ} {p : ℝ≥0∞} {k : ℕ} {V : VecField n} (h : MemSobolev p k V) : MemLp V p := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

lemma weak_const {n : ℕ} (i : Fin n) (c : EuclideanSpace ℝ (Fin n)) :
    IsWeakPartial i (fun _ => c) (fun _ => 0) := by
  intro φ h1 h2
  have hd : Differentiable ℝ φ := h1.differentiable (by simp)
  have hc : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (h1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
    (h2.fderiv (𝕜 := ℝ)).comp_left (g := fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) rfl
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure (Fin n → ℝ)))
    (f := fun _ => (1:ℝ)) (g := φ) (v := Pi.single i 1) (by simp)
    (by simpa using hc.integrable_of_hasCompactSupport hs)
    (by simpa using h1.continuous.integrable_of_hasCompactSupport h2)
    (by fun_prop) (fun x _ => hd x)
  simp only [one_mul] at this
  rw [integral_smul_const, this]
  simp

lemma sob_const {n : ℕ} (k : ℕ) : ∀ c : EuclideanSpace ℝ (Fin n),
    MemSobolev (n := n) ∞ k (fun _ => c) := by
  induction k with
  | zero => intro c; exact memLp_top_const c
  | succ k ih => intro c; exact ⟨memLp_top_const c, fun i => ⟨_, weak_const i c, ih 0⟩⟩

lemma avg_bound {n : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : (Fin n → ℝ) → G) (C : ℝ) (hC : ∀ᵐ y, ‖h y‖ ≤ C) (x : Fin n → ℝ) {l : ℝ} (hl : 0 < l) :
    ‖⨍ y in cube x l, h y‖ ≤ C := by
  have h1 := norm_setIntegral_le_of_norm_le_const_ae' (μ := volume) (s := cube x l) (f := h) (C := C)
    (vol_cube_ne_top x l).lt_top (hC.mono fun y hy _ => hy)
  rw [volr_cube x hl] at h1
  rw [setAverage_eq, volr_cube x hl, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  linarith

lemma bmo_top {n : ℕ} (V : VecField n) (hV : MemLp V ∞) : MemBMO V := by
  refine ⟨hV.locallyIntegrable le_top, ?_⟩
  have hb : ∀ᵐ y, ‖V y‖ ≤ (eLpNorm V ∞ volume).toReal := by
    have := ae_le_eLpNormEssSup (f := V) (μ := volume)
    filter_upwards [this] with y hy
    rw [← eLpNorm_exponent_top] at hy
    have := ENNReal.toReal_mono hV.eLpNorm_ne_top hy
    simpa using this
  set M := (eLpNorm V ∞ volume).toReal
  refine ⟨M + M, fun x l hl => ?_⟩
  have h1 := avg_bound V M hb x hl
  refine (le_abs_self _).trans ?_
  refine avg_bound (fun y => ‖V y - ⨍ z in cube x l, V z‖) (M + M) ?_ x hl
  filter_upwards [hb] with y hy
  rw [norm_norm]
  exact (norm_sub_le _ _).trans (add_le_add hy h1)

lemma osc_const {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℝ) (l : ℝ) (hl : 0 < l) :
    meanOsc (fun _ => c) x l = 0 := by
  unfold meanOsc
  have h0 : volume (cube x l) ≠ 0 := by
    rw [vol_cube]; exact pow_ne_zero _ (by simpa using hl)
  have h1 : (⨍ _z in cube x l, c) = c := setAverage_const h0 (vol_cube_ne_top x l) c
  simp only [h1, sub_self, norm_zero]
  exact setAverage_const h0 (vol_cube_ne_top x l) (0 : ℝ)

lemma not_va_const (m : ℕ) : ¬ VanishingAverages (fun _ => e m : VecField (m+1)) := by
  rintro ⟨-, h⟩
  have : (1 : ℝ≥0∞) ≤ 0 := by
    refine ge_of_tendsto h ?_
    filter_upwards [eventually_gt_atTop 0] with l hl
    refine le_trans ?_ (le_iSup _ (0 : Fin (m+1) → ℝ))
    rw [setIntegral_const, volr_cube _ hl, smul_smul, inv_mul_cancel₀ (by positivity), one_smul,
      ← ofReal_norm, norm_e]
    simp
  simp at this

lemma vol_half (m : ℕ) : volume {x : Fin (m+1) → ℝ | 0 ≤ x 0} = ∞ := by
  by_contra hne
  set v := volume {x : Fin (m+1) → ℝ | 0 ≤ x 0}
  have h1 : volume (cube (0 : Fin (m+1) → ℝ) (v.toReal + 1)) ≤ v :=
    measure_mono fun x hx => hx.1 0
  rw [vol_cube, ← ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_le_iff_le_toReal hne] at h1
  have h2 : v.toReal + 1 ≤ (v.toReal + 1) ^ (m+1) :=
    le_self_pow₀ (by linarith [ENNReal.toReal_nonneg (a := v)]) (by omega)
  linarith

lemma not_Lp (m : ℕ) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ t → 1 ≤ |f t|) (p : ℝ≥0∞) (hp : 1 ≤ p)
    (hp' : p ≠ ∞) : ¬ MemLp (fld m f) p := by
  intro h
  have h1 := h.meas_ge_lt_top (by positivity) hp' (ε := 1) one_ne_zero
  refine absurd (lt_of_le_of_lt (measure_mono ?_) h1) (by rw [← vol_half m]; exact lt_irrefl _)
  intro x hx
  have := hf _ hx
  rw [← norm_fld m] at this
  exact_mod_cast this

lemma not_bmo_g (m : ℕ) : ¬ MemBMO (fld m g) := by
  rintro ⟨-, C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (|C| + 1)
  have hCk := le_abs_self C
  have hk1 : (1:ℝ) < k := by linarith [abs_nonneg C]
  set N : ℝ := 2 * k + 1 with hN
  have hN0 : 0 < N := by linarith
  have hd : 0 < Real.log (N+1) - Real.log N := sub_pos.2 (Real.log_lt_log hN0 (by linarith))
  have hexp1 : Real.exp (Real.log N - (Real.log (N+1) - Real.log N)) = N * N / (N+1) := by
    rw [Real.exp_sub, Real.exp_sub, Real.exp_log hN0, Real.exp_log (by linarith)]
    field_simp
  have := osc_fld m g_meas Real.continuous_exp (fun t => (g_abs t).le) (Real.log N)
    (Real.log (N+1) - Real.log N) (N-1) hd ?_ ?_
  · have h2 := hC (fun _ => Real.log N - (Real.log (N+1) - Real.log N))
      (2 * (Real.log (N+1) - Real.log N)) (by linarith)
    linarith
  · intro t ht
    have h1 : N - 1 ≤ Real.exp t := by
      refine le_trans ?_ (Real.exp_le_exp.2 ht.1.le)
      rw [hexp1, le_div_iff₀ (by linarith)]; nlinarith
    have h2 : Real.exp t < N := by
      rw [← Real.lt_log_iff_exp_lt hN0]; exact ht.2
    have := s_val (2 * k) (Real.exp t) (by push_cast; linarith) (by push_cast; linarith)
    rw [if_pos (by simp)] at this
    unfold g; rw [this]; linarith
  · intro t ht
    have h1 : N < Real.exp t := (Real.log_lt_iff_lt_exp hN0).1 ht.1
    have h2 : Real.exp t < N + 1 := by
      rw [← Real.lt_log_iff_exp_lt (by linarith)]; linarith [ht.2]
    have := s_val (2 * k + 1) (Real.exp t) (by push_cast; linarith) (by push_cast; linarith)
    rw [if_neg (by simp)] at this
    unfold g; rw [this]; linarith

lemma s_left (t : ℝ) (h0 : 0 ≤ t) (h1 : t < 1) : s t = 1 := by
  have := s_val 0 t (by simpa using h0) (by simpa using h1)
  simpa using this

lemma s_right (t : ℝ) (h0 : 1 ≤ t) (h1 : t < 2) : s t = -1 := by
  have := s_val 1 t (by simpa using h0) (by push_cast; linarith)
  simpa using this

lemma not_vmo_s (m : ℕ) : ¬ MemVMO (fld m s) := by
  rintro ⟨-, h⟩
  obtain ⟨δ, hδ, h⟩ := h (1/2) (by norm_num)
  have hd : 0 < min (δ/4) (1/2) := by positivity
  have h1 := min_le_left (δ/4) (1/2)
  have h2 := min_le_right (δ/4) (1/2)
  set d := min (δ/4) (1/2)
  have h3 := osc_fld m s_meas (b := fun _ => 1) continuous_const (fun t => (s_abs t).le) 1 d 1 hd
    (fun t ht => (s_left t (by linarith [ht.1]) ht.2).ge)
    (fun t ht => (s_right t ht.1.le (by linarith [ht.2])).le)
  have h4 := h (fun _ => 1 - d) (2 * d) (by linarith) (by linarith)
  linarith

/-! ### no weak derivative -/

noncomputable def χ : ContDiffBump (0 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩

lemma χ_zero (t : ℝ) (h : 1/2 ≤ |t|) : χ t = 0 :=
  χ.zero_of_le_dist (by simpa [χ] using h)

noncomputable def ψ (k : ℕ) (t : ℝ) : ℝ := χ ((k + 1) * (t - 1))

lemma ψ_zero (k : ℕ) (t : ℝ) (h : 1/2 ≤ |t - 1|) : ψ k t = 0 := by
  refine χ_zero _ ?_
  rw [abs_mul, abs_of_nonneg (by positivity)]
  nlinarith [abs_nonneg (t-1), (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

lemma ψ_smooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) := by
  unfold ψ
  exact χ.contDiff.comp (by fun_prop)

lemma ψ_supp (k : ℕ) : tsupport (ψ k) ⊆ Icc (1/2) (3/2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro t ht
  by_contra hn
  refine ht (ψ_zero k t ?_)
  by_contra h2
  rw [not_le, abs_lt] at h2
  exact hn ⟨by linarith [h2.1], by linarith [h2.2]⟩

lemma ψ_int (k : ℕ) : ∫ t, deriv (ψ k) t * s t = 2 := by
  have hc : Continuous (deriv (ψ k)) := (ψ_smooth k).continuous_deriv (by simp)
  have hd : ∀ t, HasDerivAt (ψ k) (deriv (ψ k) t) t := fun t =>
    ((ψ_smooth k).differentiable (by simp) t).hasDerivAt
  have hsup : Function.support (fun t => deriv (ψ k) t * s t) ⊆ Ioc 0 2 := by
    intro t ht
    have : t ∈ Function.support (deriv (ψ k)) := left_ne_zero_of_mul ht
    have := ψ_supp k (support_deriv_subset this)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup]
  have hii : ∀ a b, IntervalIntegrable (fun t => deriv (ψ k) t * s t) volume a b := fun a b =>
    lii (locint1 (b := fun t => |deriv (ψ k) t|) (hc.measurable.mul s_meas) (by fun_prop)
      fun t => by rw [Pi.mul_apply, abs_mul, s_abs, mul_one]) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 1) (hii 1 2)]
  have hne : ∀ a : ℝ, ∀ᵐ t : ℝ, t ≠ a := fun a => by simp [ae_iff]
  have i1 : ∫ t in (0:ℝ)..1, deriv (ψ k) t * s t = ∫ t in (0:ℝ)..1, deriv (ψ k) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne 1] with t ht h
    rw [uIoc_of_le (by norm_num)] at h
    rw [s_left t h.1.le (lt_of_le_of_ne h.2 ht), mul_one]
  have i2 : ∫ t in (1:ℝ)..2, deriv (ψ k) t * s t = ∫ t in (1:ℝ)..2, -deriv (ψ k) t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne 2] with t ht h
    rw [uIoc_of_le (by norm_num)] at h
    rw [s_right t h.1.le (lt_of_le_of_ne h.2 ht), mul_neg_one]
  rw [i1, i2, intervalIntegral.integral_neg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    ψ_zero k 0 (by norm_num), ψ_zero k 2 (by norm_num)]
  have : ψ k 1 = 1 := by
    unfold ψ
    refine χ.one_of_mem_closedBall ?_
    simp [χ]
  rw [this]; norm_num

noncomputable def φ (m k : ℕ) (x : Fin (m+1) → ℝ) : ℝ := ψ k (x 0) * ∏ i : Fin m, χ (x i.succ)

lemma φ_smooth (m k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ m k) := by
  unfold φ
  refine ((ψ_smooth k).comp (contDiff_apply ℝ ℝ 0)).mul (contDiff_prod fun i _ => ?_)
  exact χ.contDiff.comp (contDiff_apply ℝ ℝ i.succ)

lemma φ_zero (m k : ℕ) (x : Fin (m+1) → ℝ) (hx : x ∉ Icc (fun _ => (-2:ℝ)) (fun _ => 2)) :
    φ m k x = 0 := by
  have : ∃ i, 2 < |x i| := by
    by_contra h
    push Not at h
    exact hx ⟨fun i => (abs_le.1 (h i)).1, fun i => (abs_le.1 (h i)).2⟩
  obtain ⟨i, hi⟩ := this
  unfold φ
  refine Fin.cases (fun hi => ?_) (fun j hj => ?_) i hi
  · rw [ψ_zero, zero_mul]
    have := abs_sub_abs_le_abs_sub (x 0) 1
    rw [abs_one] at this; linarith
  · rw [Finset.prod_eq_zero (Finset.mem_univ j) (χ_zero _ (by linarith)), mul_zero]

lemma φ_le (m k : ℕ) (x) : |φ m k x| ≤ 1 := by
  have h0 : ∀ t, 0 ≤ χ t := fun t => χ.nonneg
  have h1 : ∀ t, χ t ≤ 1 := fun t => χ.le_one
  unfold φ ψ
  rw [abs_of_nonneg (mul_nonneg (h0 _) (Finset.prod_nonneg fun _ _ => h0 _))]
  exact mul_le_one₀ (h1 _) (Finset.prod_nonneg fun _ _ => h0 _)
    (Finset.prod_le_one (fun _ _ => h0 _) fun _ _ => h1 _)

lemma φ_cs (m k : ℕ) : HasCompactSupport (φ m k) :=
  HasCompactSupport.intro isCompact_Icc (φ_zero m k)

lemma φ_deriv (m k : ℕ) (x : Fin (m+1) → ℝ) : fderiv ℝ (φ m k) x (Pi.single 0 1) =
    deriv (ψ k) (x 0) * ∏ i : Fin m, χ (x i.succ) := by
  have hd : DifferentiableAt ℝ (φ m k) x := (φ_smooth m k).differentiable (by simp) x
  rw [← hd.lineDeriv_eq_fderiv, lineDeriv]
  have : (fun t : ℝ => φ m k (x + t • Pi.single 0 1)) =
      fun t => ψ k (x 0 + t) * ∏ i : Fin m, χ (x i.succ) := by
    funext t; simp [φ]
  rw [this, deriv_mul_const_field, deriv_comp_const_add, add_zero]

lemma no_weak (m : ℕ) (G : VecField (m+1)) (hG : LocallyIntegrable G) :
    ¬ IsWeakPartial 0 (fld m s) G := by
  intro h
  have hc : 0 < ∫ t, χ t := χ.integral_pos
  have h1 : ∀ k, ∫ x, fderiv ℝ (φ m k) x (Pi.single 0 1) • fld m s x =
      (2 * (∫ t, χ t) ^ m) • e m := by
    intro k
    have h2 : ∀ x : Fin (m+1) → ℝ, fderiv ℝ (φ m k) x (Pi.single 0 1) • fld m s x =
        (∏ i, (Fin.cons (fun t => deriv (ψ k) t * s t) (fun _ t => χ t) :
          Fin (m+1) → ℝ → ℝ) i (x i)) • e m := by
      intro x
      rw [φ_deriv, Fin.prod_univ_succ, fld, smul_smul]
      simp only [Fin.cons_zero, Fin.cons_succ]
      congr 1; ring
    simp_rw [h2]
    rw [integral_smul_const, integral_fintype_prod_volume_eq_prod, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ψ_int]
    simp
  have h3 : Tendsto (fun k => ∫ x, φ m k x • G x) atTop (𝓝 (∫ _x : Fin (m+1) → ℝ, 0)) := by
    refine tendsto_integral_of_dominated_convergence
      ((Icc (fun _ => (-2:ℝ)) (fun _ => 2) : Set (Fin (m+1) → ℝ)).indicator fun x => ‖G x‖)
      (fun k => (φ_smooth m k).continuous.aestronglyMeasurable.smul hG.aestronglyMeasurable)
      ?_ (fun k => Eventually.of_forall fun x => ?_) ?_
    · exact (integrable_indicator_iff measurableSet_Icc).2 (hG.integrableOn_isCompact isCompact_Icc).norm
    · by_cases hx : x ∈ Icc (fun _ => (-2:ℝ)) (fun _ => 2)
      · rw [indicator_of_mem hx, norm_smul]
        exact mul_le_of_le_one_left (norm_nonneg _) (φ_le m k x)
      · rw [indicator_of_notMem hx, φ_zero m k x hx]; simp
    · have hne : ∀ᵐ x : Fin (m+1) → ℝ, x 0 ≠ 1 := by
        rw [ae_iff]; simp only [not_not]
        exact Measure.pi_hyperplane (fun _ => volume) 0 1
      filter_upwards [hne] with x hx
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < |x 0 - 1| := abs_pos.2 (sub_ne_zero.2 hx)
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / |x 0 - 1|)
      filter_upwards [eventually_ge_atTop K] with k hk
      have hk' : (K:ℝ) ≤ k := by exact_mod_cast hk
      have : φ m k x = 0 := by
        unfold φ ψ
        rw [χ_zero, zero_mul]
        rw [abs_mul, abs_of_nonneg (by positivity)]
        rw [div_lt_iff₀ hpos] at hK
        nlinarith
      rw [this, zero_smul]
  have h4 : ∀ k, ∫ x, φ m k x • G x = -((2 * (∫ t, χ t) ^ m) • e m) := by
    intro k
    rw [← h1 k, h (φ m k) (φ_smooth m k) (φ_cs m k), neg_neg]
  simp_rw [h4] at h3
  have h5 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [integral_zero, eq_comm, neg_eq_zero, smul_eq_zero] at h5
  rcases h5 with h5 | h5
  · have : 0 < 2 * (∫ t, χ t) ^ m := by positivity
    linarith
  · have := norm_e m
    rw [h5] at this; simp at this

end OMA.P_mo_412640_c2

open MeasureTheory OMA.S_mo_412640_c2 OMA.P_mo_412640_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_412640_c2.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hnotg : ∀ p : ENNReal, 1 ≤ p → ¬ MemLp (fld m g) p := by
    intro p hp h
    by_cases hp' : p = ⊤
    · subst hp'; exact not_bmo_g m (bmo_top _ h)
    · exact not_Lp m g (fun t ht => by rw [g_abs]; exact Real.one_le_exp ht) p hp hp' h
  have hs : MemLp (fld m s) ⊤ :=
    memLp_top_of_bound (meas_fld m s_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [norm_fld, s_abs])
  have hcb : MemBMO (fun _ => e m : VecField (m+1)) := bmo_top _ (memLp_top_const _)
  refine ⟨?_, ⟨fun _ => e m, hcb, ⟨hcb, ?_⟩, memLp_top_const _, fun k => sob_const k _,
      not_va_const m⟩,
    ⟨fld m g, va_fld m g_meas Real.continuous_exp (fun t => (g_abs t).le) 4 g_int_bound,
      not_bmo_g m, fun h => not_bmo_g m h.1, hnotg, fun p k hp h => hnotg p hp (sob_Lp h)⟩,
    fun V h _ => bmo_top V h,
    ⟨fld m s, hs, va_fld m s_meas (b := fun _ => 1) continuous_const (fun t => (s_abs t).le) 4
      s_int_bound, not_vmo_s m, fun p hp hp' => not_Lp m s (fun t _ => (s_abs t).ge) p hp hp', ?_⟩⟩
  · rintro V p k hp hp' (h | h)
    · exact va_Lp V p hp hp' h
    · exact va_Lp V p hp hp' (sob_Lp h)
  · intro ε hε
    exact ⟨1, one_pos, fun x l hl _ => by rw [osc_const _ _ _ hl]; exact hε.le⟩
  · intro p k hp hk h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨G, hG1, hG2⟩ := h.2 0
    exact no_weak m G ((sob_Lp hG2).locallyIntegrable hp) hG1
