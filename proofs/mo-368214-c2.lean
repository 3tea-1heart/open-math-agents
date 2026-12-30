import OMAStatements.S_mo_368214_c2

namespace OMA.P_mo_368214_c2
open MeasureTheory OMA.S_mo_368214_c2 Filter Topology
open scoped ENNReal ContDiff

abbrev T := AddCircle (1:ℝ)
noncomputable abbrev μ : Measure T := AddCircle.haarAddCircle
noncomputable abbrev H := Lp ℂ 2 μ

noncomputable def r (z : T) : ℝ := (AddCircle.measurableEquivIco 1 0 z : ℝ)

lemma r_meas : Measurable r :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

lemma r_coe (x : ℝ) : r (x : T) = Int.fract x := by
  have := AddCircle.coe_equivIco_mk_apply (1:ℝ) x
  rw [div_one, mul_one] at this
  exact this

lemma r_abs (z : T) : |r z| ≤ 1 := by
  induction z using QuotientAddGroup.induction_on with
  | H x =>
    have h := r_coe x
    change |r (x:T)| ≤ 1
    rw [h, abs_of_nonneg (Int.fract_nonneg x)]
    exact (Int.fract_lt_one x).le

lemma mul_memLp {u : T → ℂ} (hu : Measurable u) (h : ∀ z, ‖u z‖ ≤ 1) (f : H) :
    MemLp (fun z => u z * f z) 2 μ :=
  (Lp.memLp f).of_le (hu.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun z => by
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (h z))

noncomputable def mul {u : T → ℂ} (hu : Measurable u) (h : ∀ z, ‖u z‖ ≤ 1) (f : H) : H :=
  (mul_memLp hu h f).toLp

lemma mul_coe {u : T → ℂ} (hu : Measurable u) (h : ∀ z, ‖u z‖ ≤ 1) (f : H) :
    mul hu h f =ᵐ[μ] fun z => u z * f z := MemLp.coeFn_toLp _

noncomputable def e (t : ℝ) (z : T) : ℂ := Complex.exp (((t * r z : ℝ) : ℂ) * Complex.I)

lemma e_meas (t : ℝ) : Measurable (e t) := by
  unfold e
  have := r_meas
  fun_prop

lemma e_norm (t : ℝ) (z : T) : ‖e t z‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma e_add (s t : ℝ) (z : T) : e (s + t) z = e s z * e t z := by
  unfold e
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma e_zero (z : T) : e 0 z = 1 := by simp [e]

noncomputable def M (t : ℝ) (f : H) : H := mul (e_meas t) (fun z => (e_norm t z).le) f

lemma M_coe (t : ℝ) (f : H) : M t f =ᵐ[μ] fun z => e t z * f z := mul_coe _ _ _

lemma M_add (s t : ℝ) (f : H) : M (s + t) f = M s (M t f) := by
  apply Lp.ext
  filter_upwards [M_coe (s + t) f, M_coe s (M t f), M_coe t f] with z h1 h2 h3
  rw [h1, h2, h3, e_add]; ring

lemma M_zero (f : H) : M 0 f = f := by
  apply Lp.ext
  filter_upwards [M_coe 0 f] with z h1
  rw [h1, e_zero, one_mul]

noncomputable def U (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := M t
  invFun := M (-t)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [M_coe t (f + g), M_coe t f, M_coe t g, Lp.coeFn_add f g,
      Lp.coeFn_add (M t f) (M t g)] with z h1 h2 h3 h4 h5
    rw [h1, h4, h5]; simp only [Pi.add_apply]; rw [h2, h3]; ring
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [M_coe t (c • f), M_coe t f, Lp.coeFn_smul c f,
      Lp.coeFn_smul c (M t f)] with z h1 h2 h3 h4
    rw [h1, h3, RingHom.id_apply, h4]; simp only [Pi.smul_apply, smul_eq_mul]; rw [h2]; ring
  left_inv f := by rw [← M_add]; simp [M_zero]
  right_inv f := by rw [← M_add]; simp [M_zero]
  norm_map' f := by
    change ‖M t f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [M_coe t f] with z h
    rw [h, norm_mul, e_norm, one_mul]

lemma U_coe (t : ℝ) (f : H) : U t f =ᵐ[μ] fun z => e t z * f z := M_coe t f

lemma tr_mp (s : ℝ) : MeasurePreserving (fun z : T => z + (s : T)) μ μ :=
  measurePreserving_add_right μ _

noncomputable def L (s : ℝ) : H →ₗᵢ[ℂ] H := Lp.compMeasurePreservingₗᵢ ℂ _ (tr_mp s)

lemma L_coe (s : ℝ) (f : H) : L s f =ᵐ[μ] fun z => f (z + (s : T)) :=
  Lp.coeFn_compMeasurePreserving f (tr_mp s)

lemma L_add (s t : ℝ) (f : H) : L (s + t) f = L s (L t f) := by
  apply Lp.ext
  have h3 := (tr_mp s).quasiMeasurePreserving.ae (L_coe t f)
  filter_upwards [L_coe (s + t) f, L_coe s (L t f), h3] with z h1 h2 h3
  rw [h1, h2, h3]; congr 1; rw [AddCircle.coe_add]; abel

lemma L_of (s : ℝ) (hs : (s : T) = 0) (f : H) : L s f = f := by
  apply Lp.ext
  filter_upwards [L_coe s f] with z h1
  rw [h1, hs, add_zero]

lemma L_zero (f : H) : L 0 f = f := L_of 0 (by simp) f

noncomputable def V (s : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := L s
  invFun := L (-s)
  map_add' f g := (L s).map_add f g
  map_smul' c f := (L s).map_smul c f
  left_inv f := by rw [← L_add]; simp [L_zero]
  right_inv f := by rw [← L_add]; simp [L_zero]
  norm_map' f := (L s).norm_map f

lemma V_coe (t : ℝ) (f : H) : V t f =ᵐ[μ] fun z => f (z + (t : T)) := L_coe t f

/-- quadratic remainder gives the derivative at zero -/
lemma hasDeriv_of_quad {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {W : ℝ → (K ≃ₗᵢ[ℂ] K)} (h0 : ∀ f, W 0 f = f) {f y : K} {C : ℝ}
    (h : ∀ t : ℝ, |t| ≤ 1 → ‖W t f - f - (t:ℂ) • (Complex.I • y)‖ ≤ C * t ^ 2) : Gen W f y := by
  unfold Gen
  refine hasDerivAt_iff_isLittleO_nhds_zero.2 ?_
  have h1 : (fun t : ℝ => W (0 + t) f - W 0 f - t • (Complex.I • y)) =O[𝓝 0] fun t : ℝ => t ^ 2 := by
    apply Asymptotics.IsBigO.of_bound C
    have : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
      have := Metric.closedBall_mem_nhds (0:ℝ) one_pos
      filter_upwards [this] with t ht
      simpa using ht
    filter_upwards [this] with t ht
    have := h t ht
    rw [zero_add, h0, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    simpa using this
  exact h1.trans_isLittleO (by simpa using Asymptotics.isLittleO_pow_id (𝕜 := ℝ) one_lt_two)

lemma cont_of_dense {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (h0 : ∀ f, W 0 f = f)
    (hadd : ∀ s t x, W (s + t) x = W s (W t x)) {D : Set H} (hD : Dense D)
    (h : ∀ x ∈ D, ContinuousAt (fun t => W t x) 0) (x : H) : Continuous fun t => W t x := by
  have key : Tendsto (fun t => W t x) (𝓝 0) (𝓝 x) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨d, hd, hxd⟩ := Metric.dense_iff.1 hD x (ε/3) (by positivity)
    have h1 : Tendsto (fun t => W t d) (𝓝 0) (𝓝 (W 0 d)) := h d hxd
    rw [h0, Metric.tendsto_nhds] at h1
    filter_upwards [h1 (ε/3) (by positivity)] with t ht
    have hd' : dist d x < ε/3 := hd
    calc dist (W t x) x ≤ dist (W t x) (W t d) + dist (W t d) d + dist d x := dist_triangle4 _ _ _ _
      _ = dist d x + dist (W t d) d + dist d x := by rw [(W t).dist_map, dist_comm x d]
      _ < ε := by linarith
  rw [continuous_iff_continuousAt]
  intro s
  have h2 : Tendsto (fun t => W (t - s) x) (𝓝 s) (𝓝 x) := by
    apply key.comp
    have : Tendsto (fun t : ℝ => t - s) (𝓝 s) (𝓝 (s - s)) := by
      exact (continuous_id.sub continuous_const).tendsto s
    simpa using this
  have h3 := ((W s).continuous.tendsto x).comp h2
  unfold ContinuousAt
  refine h3.congr fun t => ?_
  simp only [Function.comp]
  rw [← hadd]; congr 2; ring

/-! ### generator of U -/
lemma rc_meas : Measurable fun z => (r z : ℂ) := Complex.measurable_ofReal.comp r_meas
lemma rc_norm (z : T) : ‖(r z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact r_abs z

noncomputable def R (f : H) : H := mul rc_meas rc_norm f

lemma genU (f : H) : Gen U f (R f) := by
  apply hasDeriv_of_quad (C := ‖f‖) M_zero
  intro t ht
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (U t f - f) ((t:ℂ) • (Complex.I • R f)), Lp.coeFn_sub (U t f) f,
    Lp.coeFn_smul (t:ℂ) (Complex.I • R f), Lp.coeFn_smul Complex.I (R f), U_coe t f,
    mul_coe rc_meas rc_norm f] with z h1 h2 h3 h4 h5 h6
  have h6' : (R f) z = (r z : ℂ) * f z := h6
  rw [h1]; simp only [Pi.sub_apply]
  rw [h2, h3]; simp only [Pi.sub_apply, Pi.smul_apply]
  rw [h4]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [h5, h6']
  have : e t z * f z - f z - t * (Complex.I * (r z * f z))
      = (Complex.exp (((t * r z : ℝ) : ℂ) * Complex.I) - 1 - ((t * r z : ℝ) : ℂ) * Complex.I) * f z := by
    unfold e; push_cast; ring
  rw [this, norm_mul]
  gcongr
  have hb : ‖((t * r z : ℝ) : ℂ) * Complex.I‖ ≤ |t| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (r_abs z)
  refine (Complex.norm_exp_sub_one_sub_id_le (hb.trans ht)).trans ?_
  rw [← sq_abs t]
  gcongr

/-! ### the subspace -/
structure S (g : T → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ fun x : ℝ => g (x : T)
  van : ∀ᶠ z in 𝓝 (0:T), g z = 0

lemma coe_cont : Continuous fun x : ℝ => (x : T) := AddCircle.continuous_mk' 1

lemma S.cont {g : T → ℂ} (h : S g) : Continuous g :=
  (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 h.smooth.continuous

lemma S.bdd {g : T → ℂ} (h : S g) : ∃ C, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.cont.continuousOn
  exact ⟨C, (norm_nonneg _).trans (hC 0 trivial), fun z => hC z trivial⟩

lemma S.memLp {g : T → ℂ} (h : S g) : MemLp g 2 μ := by
  obtain ⟨C, -, hC⟩ := h.bdd
  exact MemLp.of_bound h.cont.aestronglyMeasurable C (Eventually.of_forall hC)

lemma S.near {g : T → ℂ} (h : S g) {x : ℝ} (hx : (x : T) = 0) :
    (fun y : ℝ => g (y : T)) =ᶠ[𝓝 x] fun _ => 0 := by
  have := h.van
  rw [← hx] at this
  exact (coe_cont.tendsto x).eventually this

lemma S.smul {g : T → ℂ} (h : S g) (c : ℂ) : S fun z => c * g z :=
  ⟨contDiff_const.mul h.smooth, by filter_upwards [h.van] with z hz; rw [hz, mul_zero]⟩

lemma S.add {g k : T → ℂ} (h : S g) (h' : S k) : S fun z => g z + k z :=
  ⟨h.smooth.add h'.smooth, by filter_upwards [h.van, h'.van] with z hz hz'; rw [hz, hz', add_zero]⟩

lemma S.deriv {g : T → ℂ} (h : S g) :
    ∃ g', S g' ∧ ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : T)) (g' (x : T)) x := by
  have hp : Function.Periodic (_root_.deriv fun y : ℝ => g (y : T)) 1 := by
    intro x
    have h1 : (fun y : ℝ => g (y : T)) = fun y : ℝ => g ((y + 1 : ℝ) : T) := by
      funext y; congr 1; simp
    conv_rhs => rw [h1]
    rw [deriv_comp_add_const (f := fun y : ℝ => g (y : T))]
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : T)) (hp.lift (x : T)) x := by
    intro x
    have : hp.lift (x : T) = _root_.deriv (fun y : ℝ => g (y : T)) x := hp.lift_coe x
    rw [this]
    exact (h.smooth.differentiable (by simp) x).hasDerivAt
  refine ⟨hp.lift, ⟨?_, ?_⟩, hd⟩
  · have : (fun x : ℝ => hp.lift (x : T)) = _root_.deriv fun y : ℝ => g (y : T) := by
      funext x; exact hp.lift_coe x
    rw [this]
    exact (contDiff_infty_iff_deriv.1 h.smooth).2
  · filter_upwards [h.van.eventually_nhds] with z hz
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have h1 : (fun y : ℝ => g (y : T)) =ᶠ[𝓝 x] fun _ => 0 := (coe_cont.tendsto x).eventually hz
      exact (hd x).unique ((hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq h1)

lemma S.rmul {g g' : T → ℂ} (h : S g) (h' : S g')
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : T)) (g' (x : T)) x) :
    S (fun z => (r z : ℂ) * g z) ∧
    ∀ x : ℝ, HasDerivAt (fun y : ℝ => (r (y : T) : ℂ) * g (y : T)) (g (x : T) + r (x : T) * g' (x : T)) x := by
  have hloc : ∀ x : ℝ, Int.fract x ≠ 0 →
      (fun y : ℝ => (r (y : T) : ℂ) * g (y : T)) =ᶠ[𝓝 x] fun y => ((y - ⌊x⌋ : ℝ) : ℂ) * g (y : T) := by
    intro x hx
    have h1 : (⌊x⌋ : ℝ) < x := by
      have := Int.fract_nonneg x
      have h2 : 0 < Int.fract x := lt_of_le_of_ne this (Ne.symm hx)
      rw [Int.fract] at h2; linarith
    filter_upwards [Ioo_mem_nhds h1 (Int.lt_floor_add_one x)] with y hy
    have : ⌊y⌋ = ⌊x⌋ := Int.floor_eq_iff.2 ⟨hy.1.le, hy.2⟩
    rw [r_coe, Int.fract, this]
  have hint : ∀ x : ℝ, Int.fract x = 0 → (x : T) = 0 := by
    intro x hx
    rw [AddCircle.coe_eq_zero_iff]
    refine ⟨⌊x⌋, ?_⟩
    rw [Int.fract] at hx
    simp; linarith
  have hz : ∀ x : ℝ, (x : T) = 0 →
      (fun y : ℝ => (r (y : T) : ℂ) * g (y : T)) =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [h.near hx] with y hy
    rw [hy, mul_zero]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : Int.fract x = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hz x (hint x hx))
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hloc x hx)
      refine ContDiffAt.mul ?_ h.smooth.contDiffAt
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
  · filter_upwards [h.van] with z hz; rw [hz, mul_zero]
  · intro x
    by_cases hx : Int.fract x = 0
    · have h0 := hint x hx
      have h1 : g (x : T) = 0 := by rw [h0]; exact h.van.self_of_nhds
      have h2 : g' (x : T) = 0 := by rw [h0]; exact h'.van.self_of_nhds
      rw [h1, h2]
      simpa using (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq (hz x h0)
    · refine HasDerivAt.congr_of_eventuallyEq ?_ (hloc x hx)
      have h1 : HasDerivAt (fun y : ℝ => ((y - ⌊x⌋ : ℝ) : ℂ)) ((1:ℝ):ℂ) x :=
        ((hasDerivAt_id x).sub_const _).ofReal_comp
      have h2 := h1.mul (hd x)
      rw [r_coe]
      rw [Complex.ofReal_one, one_mul] at h2
      exact h2

lemma taylor {g g' g'' : ℝ → ℂ} {C : ℝ} (hC : ∀ x, ‖g'' x‖ ≤ C)
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : ∀ x, HasDerivAt g' (g'' x) x) (x h : ℝ) :
    ‖g (x + h) - g x - h * g' x‖ ≤ C * h ^ 2 := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have a1 : ∀ y, ‖g' y - g' x‖ ≤ C * ‖y - x‖ := fun y =>
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ => (h2 z).hasDerivWithinAt) (fun z _ => hC z) trivial trivial
  have a2 : ∀ y ∈ Set.uIcc x (x + h), HasDerivWithinAt (fun y : ℝ => g y - ((y - x : ℝ) : ℂ) * g' x)
      (g' y - g' x) (Set.uIcc x (x + h)) y := by
    intro y _
    have h3 : HasDerivAt (fun y : ℝ => ((y - x : ℝ) : ℂ)) ((1:ℝ):ℂ) y :=
      ((hasDerivAt_id y).sub_const _).ofReal_comp
    have := ((h1 y).sub (h3.mul_const (g' x))).hasDerivWithinAt (s := Set.uIcc x (x + h))
    rw [Complex.ofReal_one, one_mul] at this
    exact this
  have a3 := (convex_uIcc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C * |h|) a2
    (fun y hy => (a1 y).trans (by
      gcongr
      have := Set.abs_sub_left_of_mem_uIcc hy
      simpa using this)) Set.left_mem_uIcc Set.right_mem_uIcc
  have a4 : g (x + h) - g x - h * g' x = (g (x + h) - ((x + h - x : ℝ) : ℂ) * g' x)
      - (g x - ((x - x : ℝ) : ℂ) * g' x) := by push_cast; ring
  rw [a4]
  refine a3.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← sq_abs h]; ring

lemma genV {g g' : T → ℂ} (h' : S g')
    (hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => g (y : T)) (g' (x : T)) x) {f y : H}
    (hf : f =ᵐ[μ] g) (hy : y =ᵐ[μ] fun z => -Complex.I * g' z) : Gen V f y := by
  obtain ⟨g'', h'', hd'⟩ := h'.deriv
  obtain ⟨C, hC0, hC⟩ := h''.bdd
  apply hasDeriv_of_quad (C := C) L_zero
  intro t ht
  have key : ∀ᵐ z ∂μ, ‖(V t f - f - (t:ℂ) • (Complex.I • y) : H) z‖ ≤ C * t ^ 2 := by
    have hf2 := (tr_mp t).quasiMeasurePreserving.ae hf
    filter_upwards [Lp.coeFn_sub (V t f - f) ((t:ℂ) • (Complex.I • y)), Lp.coeFn_sub (V t f) f,
      Lp.coeFn_smul (t:ℂ) (Complex.I • y), Lp.coeFn_smul Complex.I y, V_coe t f,
      hf, hy, hf2] with z h1 h2 h3 h4 h5 h6 h7 h8
    rw [h1]; simp only [Pi.sub_apply]
    rw [h2, h3]; simp only [Pi.sub_apply, Pi.smul_apply]
    rw [h4]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [h5, h6, h7, h8]
    have : (t:ℂ) * (Complex.I * (-Complex.I * g' z)) = t * g' z := by
      linear_combination (-(t:ℂ) * g' z) * Complex.I_mul_I
    rw [this]
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      have := taylor (g := fun y : ℝ => g (y : T)) (g' := fun y : ℝ => g' (y : T))
        (g'' := fun y : ℝ => g'' (y : T)) (fun x => hC _) hd hd' x t
      simpa using this
  have := Lp.norm_le_of_ae_bound (by positivity) key
  have h1 : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal]
  rw [h1] at this
  simpa using this

noncomputable def D : Submodule ℂ H where
  carrier := {f | ∃ g, S g ∧ f =ᵐ[μ] g}
  zero_mem' := ⟨fun _ => 0, ⟨contDiff_const, Eventually.of_forall fun _ => rfl⟩, Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro f k ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    refine ⟨_, hg.add hg', ?_⟩
    filter_upwards [h1, h2, Lp.coeFn_add f k] with z h1 h2 h3
    rw [h3, Pi.add_apply, h1, h2]
  smul_mem' := by
    rintro c f ⟨g, hg, h1⟩
    refine ⟨_, hg.smul c, ?_⟩
    filter_upwards [h1, Lp.coeFn_smul c f] with z h1 h3
    rw [h3, Pi.smul_apply, h1, smul_eq_mul]

lemma D_V {f : H} (hf : f ∈ D) : ∃ y ∈ D, Gen V f y := by
  obtain ⟨g, hg, h1⟩ := hf
  obtain ⟨g', hg', hd⟩ := hg.deriv
  have h2 := (hg'.smul (-Complex.I)).memLp.coeFn_toLp
  exact ⟨_, ⟨_, hg'.smul (-Complex.I), h2⟩, genV hg' hd h1 h2⟩

lemma R_coe {f : H} {g : T → ℂ} (h1 : f =ᵐ[μ] g) : R f =ᵐ[μ] fun z => (r z : ℂ) * g z := by
  filter_upwards [h1, mul_coe rc_meas rc_norm f] with z h1 h2
  rw [← h1]; exact h2

lemma D_U {f : H} (hf : f ∈ D) : ∃ y ∈ D, Gen U f y := by
  obtain ⟨g, hg, h1⟩ := hf
  obtain ⟨g', hg', hd⟩ := hg.deriv
  exact ⟨R f, ⟨_, (hg.rmul hg' hd).1, R_coe h1⟩, genU f⟩

lemma D_pow {G : H → H → Prop} (hG : ∀ {f : H}, f ∈ D → ∃ y ∈ D, G f y) (n : ℕ) :
    ∀ f ∈ D, ∃ y ∈ D, Pow G n f y := by
  induction n with
  | zero => exact fun f hf => ⟨f, hf, rfl⟩
  | succ n ih =>
    intro f hf
    obtain ⟨y, hy, h1⟩ := hG hf
    obtain ⟨z, hz, h2⟩ := ih y hy
    exact ⟨z, hz, y, h1, h2⟩

lemma ccr {f : H} (hf : f ∈ D) : ∃ p qp q pq, Gen V f p ∧ Gen U p qp ∧ Gen U f q ∧ Gen V q pq ∧
    qp - pq = Complex.I • f := by
  obtain ⟨g, hg, h1⟩ := hf
  obtain ⟨g', hg', hd⟩ := hg.deriv
  obtain ⟨hS, hd2⟩ := hg.rmul hg' hd
  obtain ⟨k, hk, hkd⟩ := hS.deriv
  have hkeq : ∀ z, k z = g z + r z * g' z := by
    intro z
    induction z using QuotientAddGroup.induction_on with
    | H x => exact (hkd x).unique (hd2 x)
  have h2 := (hg'.smul (-Complex.I)).memLp.coeFn_toLp
  have h3 := (hk.smul (-Complex.I)).memLp.coeFn_toLp
  refine ⟨_, _, _, _, genV hg' hd h1 h2, genU _, genU f, genV hk hkd (R_coe h1) h3, ?_⟩
  apply Lp.ext
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [h1, h3, R_coe h2, Lp.coeFn_smul Complex.I f] with z h1 h3 h4 h5
  rw [Pi.sub_apply, h3, h4, h5, Pi.smul_apply, h1, hkeq, smul_eq_mul]
  ring

/-! ### density -/
noncomputable def b (k : ℕ) (z : T) : ℝ :=
  Real.smoothTransition ((k:ℝ) * (1 - (fourier 1 z : ℂ).re) - 1)

lemma bS (k : ℕ) (n : ℤ) : S fun z => (b k z : ℂ) * fourier n z := by
  constructor
  · have hf : ∀ m : ℤ, ContDiff ℝ ∞ fun x : ℝ => (fourier m (x : T) : ℂ) := by
      intro m
      simp only [fourier_coe_apply]
      have : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
      fun_prop
    refine ContDiff.mul ?_ (hf n)
    refine Complex.ofRealCLM.contDiff.comp ?_
    refine Real.smoothTransition.contDiff.comp ?_
    refine ((contDiff_const.mul (contDiff_const.sub ?_)).sub contDiff_const)
    exact Complex.reCLM.contDiff.comp (hf 1)
  · have hc : Continuous fun z : T => (k:ℝ) * (1 - (fourier 1 z : ℂ).re) - 1 := by fun_prop
    have h0 : (k:ℝ) * (1 - (fourier 1 (0:T) : ℂ).re) - 1 < 0 := by simp
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h0] with z hz
    rw [b, Real.smoothTransition.zero_of_nonpos hz.le]; simp

lemma b_norm (k : ℕ) (n : ℤ) (z : T) : ‖(b k z : ℂ) * fourier n z‖ ≤ 1 := by
  have : ‖(fourier n z : ℂ)‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
  rw [norm_mul, this, mul_one, Complex.norm_real, Real.norm_eq_abs, b,
    abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma b_lim (n : ℤ) {z : T} (hz : z ≠ 0) :
    Tendsto (fun k : ℕ => (b k z : ℂ) * fourier n z) atTop (𝓝 (fourier n z)) := by
  have h1 : 0 < 1 - (fourier 1 z : ℂ).re := by
    have hn : ‖(fourier 1 z : ℂ)‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
    have hle := Complex.re_le_norm (fourier 1 z : ℂ)
    rw [hn] at hle
    rcases hle.lt_or_eq with h | h
    · linarith
    · exfalso; apply hz
      have h2 : (fourier 1 z : ℂ) = 1 := by
        have h3 := Complex.sq_norm (fourier 1 z : ℂ)
        rw [hn, Complex.normSq_apply, h] at h3
        apply Complex.ext
        · simpa using h
        · have : (fourier 1 z : ℂ).im * (fourier 1 z : ℂ).im = 0 := by linarith
          simpa using this
      apply AddCircle.injective_toCircle (T := (1:ℝ)) one_ne_zero
      rw [fourier_one] at h2
      apply Circle.ext
      rw [h2]; simp
  have h2 : Tendsto (fun k : ℕ => (k:ℝ) * (1 - (fourier 1 z : ℂ).re) - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const h1)
  apply tendsto_const_nhds.congr'
  filter_upwards [h2.eventually_ge_atTop 1] with k hk
  rw [b, Real.smoothTransition.one_of_one_le hk]; simp

lemma ne_bot : (𝓝[≠] (0:T)).NeBot := by
  have h : Tendsto (fun x : ℝ => (x : T)) (𝓝[≠] 0) (𝓝[≠] (0:T)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have := coe_cont.tendsto 0
      rw [AddCircle.coe_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · have h1 : ∀ᶠ x : ℝ in 𝓝[≠] 0, x ∈ Set.Ioo (-1:ℝ) 1 :=
        nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
      filter_upwards [h1, self_mem_nhdsWithin] with x hx hx0
      intro h2
      have h2' : (x : T) = 0 := h2
      rw [AddCircle.coe_eq_zero_iff] at h2'
      obtain ⟨n, hn⟩ := h2'
      rw [zsmul_eq_mul, mul_one] at hn
      rw [← hn] at hx
      have a1 : -1 < n := by exact_mod_cast hx.1
      have a2 : n < 1 := by exact_mod_cast hx.2
      have : n = 0 := by omega
      apply hx0
      rw [← hn, this]; simp
  exact h.neBot

lemma ae_ne : ∀ᵐ z ∂μ, z ≠ (0:T) := by
  rw [ae_iff]
  have : {z : T | ¬ z ≠ 0} = {0} := by ext; simp
  rw [this]
  have := ne_bot
  exact measure_singleton _

lemma D_dense : Dense (D : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← top_le_iff,
    ← span_fourierLp_closure_eq_top (T := 1) (p := 2) (by simp)]
  apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_topologicalClosure _)
  rw [Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  have hu : UnifIntegrable (fun (k : ℕ) (z : T) => (b k z : ℂ) * fourier n z) 2 μ := by
    apply unifIntegrable_of (by norm_num) (by simp) (fun k => (bS k n).cont.aestronglyMeasurable)
    intro ε hε
    refine ⟨2, fun k => ?_⟩
    have : {z : T | (2:NNReal) ≤ ‖(b k z : ℂ) * fourier n z‖₊} = ∅ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have := b_norm k n z
      rw [← NNReal.coe_lt_coe, coe_nnnorm]
      exact this.trans_lt (by norm_num)
    rw [this]; simp
  have hm : MemLp (fun z : T => (fourier n z : ℂ)) 2 μ :=
    MemLp.of_bound (fourier n).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun z => by rw [fourier_apply]; exact (Circle.norm_coe _).le)
  have h1 := tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp)
    (fun k => (bS k n).cont.aestronglyMeasurable) hm hu (by
      filter_upwards [ae_ne] with z hz using b_lim n hz)
  have h2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun k => (bS k n).memLp) _ hm).2 h1
  have h3 : fourierLp 2 n = hm.toLp := by
    apply Lp.ext
    exact (coeFn_fourierLp 2 n).trans hm.coeFn_toLp.symm
  rw [h3]
  exact mem_closure_of_tendsto h2 (Eventually.of_forall fun k => ⟨_, bS k n, (bS k n).memLp.coeFn_toLp⟩)

lemma groupU : IsGroup U :=
  ⟨M_add, fun x => cont_of_dense M_zero M_add (D := Set.univ) dense_univ
    (fun x _ => (genU x).continuousAt) x⟩

lemma groupV : IsGroup V :=
  ⟨L_add, fun x => cont_of_dense L_zero L_add D_dense
    (fun x hx => by obtain ⟨y, -, h⟩ := D_V hx; exact h.continuousAt) x⟩

end OMA.P_mo_368214_c2


namespace OMA.P_mo_368214_c2.G
open MeasureTheory OMA.S_mo_368214_c2 Filter Topology
open scoped ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- smooth and compactly supported -/
structure B (f : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ f
  supp : HasCompactSupport f

lemma B.smul {f : ℝ → ℂ} (h : B f) (c : ℂ) : B fun t => c * f t :=
  ⟨contDiff_const.mul h.smooth, h.supp.mul_left⟩

lemma B.tmul {f : ℝ → ℂ} (h : B f) : B fun t => (t : ℂ) * f t :=
  ⟨Complex.ofRealCLM.contDiff.mul h.smooth, h.supp.mul_left⟩

lemma B.deriv {f : ℝ → ℂ} (h : B f) : B (_root_.deriv f) :=
  ⟨(contDiff_infty_iff_deriv.1 h.smooth).2, h.supp.deriv⟩

lemma B.hasDeriv {f : ℝ → ℂ} (h : B f) (t : ℝ) : HasDerivAt f (_root_.deriv f t) t :=
  (h.smooth.differentiable (by simp) t).hasDerivAt

noncomputable def sm (W : ℝ → (H ≃ₗᵢ[ℂ] H)) (f : ℝ → ℂ) (x : H) : H := ∫ t, f t • W t x

lemma sm_int {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (hW : IsGroup W) {f : ℝ → ℂ} (h : B f) (x : H) :
    Integrable fun t => f t • W t x :=
  (h.smooth.continuous.smul (hW.cont x)).integrable_of_hasCompactSupport h.supp.smul_right

lemma W_zero {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (hW : IsGroup W) (x : H) : W 0 x = x := by
  have := hW.add 0 0 x
  rw [add_zero] at this
  exact ((W 0).injective this).symm

lemma sm_smul (W : ℝ → (H ≃ₗᵢ[ℂ] H)) (c : ℂ) (f : ℝ → ℂ) (x : H) :
    sm W (fun t => c * f t) x = c • sm W f x := by
  unfold sm
  rw [← integral_smul]
  simp only [smul_smul]

lemma comm_int (S : H ≃ₗᵢ[ℂ] H) {F : ℝ → H} (hF : Integrable F) :
    S (∫ t, F t) = ∫ t, S (F t) :=
  ((S.toContinuousLinearEquiv : H →L[ℂ] H).integral_comp_comm hF).symm

/-- the generator of the group used for smearing -/
lemma gen_self {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (hW : IsGroup W) {f : ℝ → ℂ} (h : B f) (x : H) :
    Gen W (sm W f x) (sm W (fun t => Complex.I * _root_.deriv f t) x) := by
  have e1 : (fun s => W s (sm W f x)) = fun s => ∫ t, f (t - s) • W t x := by
    funext s
    unfold sm
    rw [comm_int _ (sm_int hW h x), ← integral_sub_right_eq_self _ s]
    congr 1; funext t
    rw [map_smul, ← hW.add]; congr 3; ring
  have e2 : Complex.I • sm W (fun t => Complex.I * _root_.deriv f t) x
      = ∫ t, (-_root_.deriv f (t - 0)) • W t x := by
    rw [sm_smul, smul_smul, Complex.I_mul_I]
    unfold sm
    rw [← integral_smul]
    congr 1; funext t
    rw [smul_smul, sub_zero, neg_one_mul]
  unfold Gen
  rw [e1, e2]
  obtain ⟨C, hC⟩ := h.deriv.supp.exists_bound_of_continuous h.deriv.smooth.continuous
  obtain ⟨R, hR⟩ := h.deriv.supp.isCompact.isBounded.subset_closedBall 0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun s t => f (t - s) • W t x) (F' := fun s t => (-_root_.deriv f (t - s)) • W t x)
    (bound := (Metric.closedBall (0:ℝ) (R + 1)).indicator fun _ => C * ‖x‖)
    (Metric.ball_mem_nhds (0:ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
    exact (h.smooth.continuous.comp (continuous_id.sub continuous_const)).smul (hW.cont x)
  · simpa using sm_int hW h x
  · refine Continuous.aestronglyMeasurable ?_
    exact (h.deriv.smooth.continuous.comp (continuous_id.sub continuous_const)).neg.smul (hW.cont x)
  · refine Eventually.of_forall fun t s hs => ?_
    rw [norm_smul, norm_neg, (W t).norm_map]
    by_cases ht : t ∈ Metric.closedBall (0:ℝ) (R + 1)
    · rw [Set.indicator_of_mem ht]
      gcongr
      exact hC _
    · rw [Set.indicator_of_notMem ht]
      have : _root_.deriv f (t - s) = 0 := by
        by_contra h0
        apply ht
        have h1 := hR (subset_tsupport _ h0)
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1 ⊢
        rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
        have := abs_add_le (t - s) s
        rw [sub_add_cancel] at this
        linarith
      rw [this]; simp
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (measure_closedBall_lt_top.ne))
  · refine Eventually.of_forall fun t s _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => t - s) (-1) s := (hasDerivAt_id s).const_sub t
    have h2 := (h.hasDeriv (t - s)).scomp s h1
    have h3 := h2.smul_const (W t x)
    rw [neg_one_smul] at h3
    exact h3

lemma gen_at {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (hW : IsGroup W) {y p : H} (h : Gen W y p) (s : ℝ) :
    HasDerivAt (fun s => W s y) (W s (Complex.I • p)) s := by
  have h1 : HasDerivAt (fun k : ℝ => W (k - s) y) (Complex.I • p) s := by
    have h2 : HasDerivAt (fun t => W t y) (Complex.I • p) (s - s) := by rw [sub_self]; exact h
    exact h2.comp_sub_const s s
  have h3 := ((W s).toContinuousLinearEquiv : H →L[ℂ] H).hasFDerivAt.restrictScalars ℝ
    |>.comp_hasDerivAt s h1
  refine h3.congr_of_eventuallyEq (Eventually.of_forall fun k => ?_)
  change W k y = W s (W (k - s) y)
  rw [← hW.add]; congr 2; ring

/-- the generator of the other group -/
lemma gen_other {U V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsGroup U) (hV : IsGroup V) (hw : Weyl U V)
    {f : ℝ → ℂ} (h : B f) {y p : H} (hy : Gen V y p) :
    Gen V (sm U f y) (sm U (fun t => (t : ℂ) * f t) y + sm U f p) := by
  have e1 : (fun s : ℝ => V s (sm U f y))
      = fun s : ℝ => ∫ t, f t • Complex.exp (Complex.I * t * s) • U t (V s y) := by
    funext s
    unfold sm
    rw [comm_int _ (sm_int hU h y)]
    congr 1; funext t
    rw [map_smul, hw]
  have e2 : Complex.I • (sm U (fun t => (t : ℂ) * f t) y + sm U f p)
      = ∫ t, f t • ((Complex.exp (Complex.I * t * (0:ℝ)) • U t (V 0 (Complex.I • p)))
        + (Complex.I * t * Complex.exp (Complex.I * t * (0:ℝ))) • U t (V 0 y)) := by
    unfold sm
    rw [← integral_add (sm_int hU h.tmul y) (sm_int hU h p), ← integral_smul]
    congr 1; funext t
    simp only [W_zero hV, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, mul_one,
      map_smul]
    module
  have hn : ∀ t s : ℝ, ‖Complex.exp (Complex.I * t * s)‖ = 1 := by
    intro t s
    have : Complex.I * t * s = ((t * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this]; exact Complex.norm_exp_ofReal_mul_I _
  unfold Gen
  rw [e1, e2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ)
    (F := fun (s t : ℝ) => f t • Complex.exp (Complex.I * t * s) • U t (V s y))
    (F' := fun (s t : ℝ) => f t • ((Complex.exp (Complex.I * t * s) • U t (V s (Complex.I • p)))
        + (Complex.I * t * Complex.exp (Complex.I * t * s)) • U t (V s y)))
    (bound := fun t => ‖f t‖ * (‖p‖ + |t| * ‖y‖)) univ_mem ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun s => Continuous.aestronglyMeasurable ?_
    have := hU.cont (V s y)
    have := h.smooth.continuous
    fun_prop
  · have := sm_int hU h y
    simpa [W_zero hV] using this
  · refine Continuous.aestronglyMeasurable ?_
    have := hU.cont (V 0 y)
    have := hU.cont (V 0 (Complex.I • p))
    have := h.smooth.continuous
    fun_prop
  · refine Eventually.of_forall fun t s _ => ?_
    rw [norm_smul]
    gcongr
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, norm_mul, norm_mul, hn, (U t).norm_map, (V s).norm_map,
      (U t).norm_map, (V s).norm_map, norm_smul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    ring
  · refine Continuous.integrable_of_hasCompactSupport ?_ h.supp.norm.mul_right
    have := h.smooth.continuous
    fun_prop
  · refine Eventually.of_forall fun t s _ => ?_
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * t * s))
        (Complex.I * t * Complex.exp (Complex.I * t * s)) s := by
      have h2 : HasDerivAt (fun s : ℝ => Complex.I * t * (s : ℂ)) (Complex.I * t * ((1:ℝ):ℂ)) s :=
        ((hasDerivAt_id s).ofReal_comp).const_mul _
      have h3 := h2.cexp
      rw [Complex.ofReal_one, mul_one] at h3
      rw [mul_comm (Complex.I * (t : ℂ)) (Complex.exp _)]
      exact h3
    have h4 : HasDerivAt (fun s => U t (V s y)) (U t (V s (Complex.I • p))) s :=
      ((U t).toContinuousLinearEquiv : H →L[ℂ] H).hasFDerivAt.restrictScalars ℝ
        |>.comp_hasDerivAt s (gen_at hV hy s)
    exact (h1.smul h4).const_smul (f t)

lemma approx {W : ℝ → (H ≃ₗᵢ[ℂ] H)} (hW : IsGroup W) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, B f ∧ ‖sm W f x - x‖ ≤ ε := by
  have h1 := (hW.cont x).tendsto 0
  rw [W_zero hW, Metric.tendsto_nhds] at h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 (h1 ε hε)
  let b : ContDiffBump (0:ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let g : ℝ → ℝ := b.normed volume
  have hg : B fun t => (g t : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp b.contDiff_normed,
      b.hasCompactSupport_normed.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)⟩
  have hgi : Integrable g := b.integrable_normed
  refine ⟨_, hg, ?_⟩
  have hi : Integrable fun t => (g t : ℂ) • x := hgi.ofReal.smul_const x
  have h3 : sm W (fun t => (g t : ℂ)) x - x = ∫ t, (g t : ℂ) • (W t x - x) := by
    simp only [smul_sub]
    rw [integral_sub (sm_int hW hg x) hi, integral_smul_const,
      integral_complex_ofReal, b.integral_normed, Complex.ofReal_one, one_smul]
    rfl
  rw [h3]
  have h4 : ∫ t, g t * ε = ε := by rw [integral_mul_const, b.integral_normed, one_mul]
  rw [← h4]
  refine norm_integral_le_of_norm_le (hgi.mul_const ε) (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (b.nonneg_normed t)]
  by_cases ht : t ∈ Metric.ball (0:ℝ) δ
  · have := h2 t ht
    rw [dist_eq_norm] at this
    exact mul_le_mul_of_nonneg_left this.le (b.nonneg_normed t)
  · have : g t = 0 := by
      by_contra h0
      have : t ∈ Function.support (b.normed volume) := h0
      rw [b.support_normed_eq] at this
      exact ht this
    have h5 : b.normed volume t = 0 := this
    rw [h5, zero_mul, this, zero_mul]

lemma Gen.add {W : ℝ → (H ≃ₗᵢ[ℂ] H)} {x y x' y' : H} (h : Gen W x y) (h' : Gen W x' y') :
    Gen W (x + x') (y + y') := by
  unfold Gen at *
  simp only [map_add, smul_add]
  exact h.add h'

lemma Gen.smul {W : ℝ → (H ≃ₗᵢ[ℂ] H)} {x y : H} (h : Gen W x y) (c : ℂ) :
    Gen W (c • x) (c • y) := by
  unfold Gen at *
  simp only [map_smul]
  rw [smul_comm]
  exact h.const_smul c

lemma Gen.zero (W : ℝ → (H ≃ₗᵢ[ℂ] H)) : Gen W 0 0 := by
  unfold Gen
  simp only [map_zero, smul_zero]
  exact hasDerivAt_const _ _

def D (U V : ℝ → (H ≃ₗᵢ[ℂ] H)) : Submodule ℂ H :=
  Submodule.span ℂ {z | ∃ f g x, B f ∧ B g ∧ z = sm U f (sm V g x)}

lemma mem_D {U V : ℝ → (H ≃ₗᵢ[ℂ] H)} {f g : ℝ → ℂ} (hf : B f) (hg : B g) (x : H) :
    sm U f (sm V g x) ∈ D U V := Submodule.subset_span ⟨f, g, x, hf, hg, rfl⟩

lemma D_lift {U V W : ℝ → (H ≃ₗᵢ[ℂ] H)}
    (h : ∀ f g x, B f → B g → ∃ y ∈ D U V, Gen W (sm U f (sm V g x)) y) {z : H} (hz : z ∈ D U V) :
    ∃ y ∈ D U V, Gen W z y := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨f, g, x, hf, hg, rfl⟩ := hz; exact h f g x hf hg
  | zero => exact ⟨0, zero_mem _, Gen.zero W⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, h1⟩ := ha
    obtain ⟨y', hy', h1'⟩ := hb
    exact ⟨_, add_mem hy hy', Gen.add h1 h1'⟩
  | smul c a _ ha =>
    obtain ⟨y, hy, h1⟩ := ha
    exact ⟨_, Submodule.smul_mem _ c hy, Gen.smul h1 c⟩

lemma ccr_gen {U V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsGroup U) (hV : IsGroup V) (hw : Weyl U V)
    {f g : ℝ → ℂ} (hf : B f) (hg : B g) (x : H) :
    ∃ p qp q pq, Gen V (sm U f (sm V g x)) p ∧ Gen U p qp ∧ Gen U (sm U f (sm V g x)) q ∧
      Gen V q pq ∧ qp - pq = Complex.I • sm U f (sm V g x) := by
  have hy := gen_self hV hg x
  set y := sm V g x
  set p := sm V (fun t => Complex.I * _root_.deriv g t) x
  refine ⟨_, _, _, _, gen_other hU hV hw hf hy, Gen.add (gen_self hU hf.tmul y) (gen_self hU hf p),
    gen_self hU hf y, gen_other hU hV hw (hf.deriv.smul Complex.I) hy, ?_⟩
  rw [add_sub_add_right_eq_sub, ← sm_smul]
  have hd : ∀ t : ℝ, _root_.deriv (fun t : ℝ => (t : ℂ) * f t) t = f t + t * _root_.deriv f t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) ((1:ℝ):ℂ) t := (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.mul (hf.hasDeriv t)).deriv
    rw [Complex.ofReal_one, one_mul] at h2
    exact h2
  unfold sm
  rw [← integral_sub (sm_int hU (hf.tmul.deriv.smul Complex.I) y)
    (sm_int hU (hf.deriv.smul Complex.I).tmul y)]
  congr 1; funext t
  rw [hd, ← sub_smul]; congr 1; ring

lemma D_dense {U V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsGroup U) (hV : IsGroup V) :
    Dense (D U V : Set H) := by
  rw [Metric.dense_iff]
  intro x ε hε
  obtain ⟨g, hg, h1⟩ := approx hV x (ε := ε / 3) (by positivity)
  obtain ⟨f, hf, h2⟩ := approx hU (sm V g x) (ε := ε / 3) (by positivity)
  refine ⟨_, ?_, mem_D hf hg x⟩
  rw [mem_ball_iff_norm]
  have := norm_add_le (sm U f (sm V g x) - sm V g x) (sm V g x - x)
  rw [sub_add_sub_cancel] at this
  linarith

lemma D_pow {E : Submodule ℂ H} {G : H → H → Prop} (hG : ∀ {f : H}, f ∈ E → ∃ y ∈ E, G f y) (n : ℕ) :
    ∀ f ∈ E, ∃ y ∈ E, Pow G n f y := by
  induction n with
  | zero => exact fun f hf => ⟨f, hf, rfl⟩
  | succ n ih =>
    intro f hf
    obtain ⟨y, hy, h1⟩ := hG hf
    obtain ⟨z, hz, h2⟩ := ih y hy
    exact ⟨z, hz, y, h1, h2⟩

theorem weyl_ccr {U V : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsGroup U) (hV : IsGroup V) (hw : Weyl U V) :
    CCR U V := by
  have hDU : ∀ {z : H}, z ∈ D U V → ∃ y ∈ D U V, Gen U z y := fun hz =>
    D_lift (fun f g x hf hg => ⟨_, mem_D (hf.deriv.smul Complex.I) hg x, gen_self hU hf _⟩) hz
  have hDV : ∀ {z : H}, z ∈ D U V → ∃ y ∈ D U V, Gen V z y := fun hz =>
    D_lift (fun f g x hf hg => ⟨_, add_mem (mem_D hf.tmul hg x) (mem_D hf (hg.deriv.smul Complex.I) x),
      gen_other hU hV hw hf (gen_self hV hg x)⟩) hz
  refine ⟨D U V, D_dense hU hV, fun m n x hx => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy, h1⟩ := D_pow hDV n x hx
    obtain ⟨z, -, h2⟩ := D_pow hDU m y hy
    exact ⟨y, z, h1, h2⟩
  · unfold D at hz
    induction hz using Submodule.span_induction with
    | mem z hz => obtain ⟨f, g, x, hf, hg, rfl⟩ := hz; exact ccr_gen hU hV hw hf hg x
    | zero => exact ⟨0, 0, 0, 0, Gen.zero _, Gen.zero _, Gen.zero _, Gen.zero _, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨p, qp, q, pq, h1, h2, h3, h4, h5⟩ := ha
      obtain ⟨p', qp', q', pq', h1', h2', h3', h4', h5'⟩ := hb
      refine ⟨_, _, _, _, Gen.add h1 h1', Gen.add h2 h2', Gen.add h3 h3', Gen.add h4 h4', ?_⟩
      rw [smul_add, ← h5, ← h5']; abel
    | smul c a _ ha =>
      obtain ⟨p, qp, q, pq, h1, h2, h3, h4, h5⟩ := ha
      refine ⟨_, _, _, _, Gen.smul h1 c, Gen.smul h2 c, Gen.smul h3 c, Gen.smul h4 c, ?_⟩
      rw [← smul_sub, h5, smul_comm]

end OMA.P_mo_368214_c2.G

open OMA.P_mo_368214_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_368214_c2.main := by
  refine ⟨fun H _ _ _ U V hU hV hw => G.weyl_ccr hU hV hw, ?_⟩
  intro h
  have h1 := h H U V groupU groupV ⟨D, D_dense,
    (fun m n x hx => by
      obtain ⟨y, hy, h1⟩ := D_pow D_V n x hx
      obtain ⟨z, -, h2⟩ := D_pow D_U m y hy
      exact ⟨y, z, h1, h2⟩),
    (fun x hx => ccr hx)⟩
  have hone : ((1:ℝ) : AddCircle (1:ℝ)) = 0 := AddCircle.coe_period 1
  have h2 := h1 1 1 (fourierLp 2 0)
  have h3 : ∀ f : H, V 1 f = f := L_of 1 hone
  rw [h3, h3] at h2
  have hne : U 1 (fourierLp 2 0) ≠ 0 := by
    intro h0
    have h4 : ‖U 1 (fourierLp 2 0)‖ = ‖(fourierLp 2 0 : H)‖ := (U 1).norm_map _
    rw [h0, norm_zero] at h4
    have := orthonormal_fourier (T := (1:ℝ)).1 0
    exact absurd (h4.trans this) (by norm_num)
  have h5 : (Complex.exp (Complex.I * (1:ℝ) * (1:ℝ)) - 1) • U 1 (fourierLp 2 0) = 0 := by
    rw [sub_smul, one_smul, ← h2, sub_self]
  rcases smul_eq_zero.1 h5 with h6 | h6
  · have h7 : Complex.exp (((1:ℝ):ℂ) * Complex.I) = 1 := by
      rw [← sub_eq_zero, ← h6]; congr 2; push_cast; ring
    have h8 := congrArg Complex.im h7
    rw [Complex.exp_ofReal_mul_I_im] at h8
    have := Real.sin_pos_of_pos_of_le_one one_pos le_rfl
    simp at h8
    linarith
  · exact hne h6
