import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H1.R1.H1.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2_H2_R1

/-
A single local identity suffices for rapid cancellation.

Write f(w) = ∑ a(n) exp(i n w), and G(z) = f(-1/z) / z².
For a weight-two modular parametrization in the usual normalization
one expects the period N/(2π) for G at level N. Here we only ask
for coincidence with a single translate on a set accumulating at i.
There is no prescribed level, full transformation law, or growth
condition at the cusp in the second input.

The identity theorem propagates these coincidences. To prove that
the constant term vanishes, move horizontally into a fixed strip.
Once the imaginary part exceeds the strip width, each transformed
summand is bounded by four times the corresponding absolute term
of the Dirichlet series at 2. Each summand tends to zero on its own.
Dominated convergence and the removable singularity theorem at
the cusp therefore give exponential decay. The parent's tail
estimate then gives the requested finite-sum bound.
-/

open Filter Asymptotics Topology
open OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2 (exp_pow kernel weight truncation)

/-- The stronger convergence on Re(s) > 3/2 was proved by @eilamc14.
See https://github.com/lefttosolve2/open-math-agents/pull/115862. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 2

/-- Local coincidences for one horizontal translation of the reciprocal series. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let G := fun z : ℂ ↦
      (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.exp (-n * (Complex.I / z))) / z^2
    ∃ b : ℝ, 0 < b ∧ ∃ᶠ z in 𝓝[≠] Complex.I, G (z+b) = G z

lemma term_norm (a : ℕ → ℂ) (n : ℕ) (w : ℂ) :
    ‖a n * Complex.exp (-n * w)‖ = ‖a n * (Real.exp (-n * w.re) : ℂ)‖ := by
  simp [Complex.norm_exp, Complex.mul_re]

/-- Local uniform convergence on every smaller right half-plane. -/
lemma holo_sum (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {w : ℂ} (hw : 0 < w.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∑' n, a n * Complex.exp (-n * z)) w := by
  let U := {z : ℂ | w.re/2 < z.re}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hm : w ∈ U := by change w.re/2 < w.re; linarith
  refine DifferentiableOn.differentiableAt
    (Complex.differentiableOn_tsum_of_summable_norm
      (F := fun n z ↦ a n * Complex.exp (-n * z))
      (h.norm.mul_right (2 / (w.re / 2)^2)) ?_ op ?_) (op.mem_nhds hm)
  · intro n; fun_prop
  intro n z hz
  change w.re/2 < z.re at hz
  have hp : 0 < w.re/2 := half_pos hw
  rw [term_norm]
  apply weight a a0
  exact (kernel _ z.re (by positivity) (hp.trans hz)).trans (by gcongr)

lemma inv_im {z : ℂ} (hz : 0 < z.im) :
    (Complex.I / z).re = z.im / ‖z‖^2 ∧ 0 < (Complex.I / z).re := by
  have hn : z ≠ 0 := fun e ↦ by simp [e] at hz
  have he : (Complex.I / z).re = z.im / ‖z‖^2 := by
    simp [Complex.div_re, Complex.normSq_eq_norm_sq]
  exact ⟨he, he.symm ▸ div_pos hz (by positivity)⟩

/-- Extend the period to the upper half-plane and set the function to zero elsewhere. -/
lemma enforce_period (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (b : ℝ) :
    let G := fun z : ℂ ↦ (∑' n, a n * Complex.exp (-n * (Complex.I / z))) / z^2
    (∃ᶠ z in 𝓝[≠] Complex.I, G (z+b) = G z) →
    ∃ F : ℂ → ℂ, Function.Periodic F (b : ℂ) ∧
      (∀ z : ℂ, 0 < z.im → F z = G z) ∧
      ∀ᶠ z in comap Complex.im atTop, DifferentiableAt ℂ F z := by
  intro G ht
  let U := {z : ℂ | 0 < z.im}
  have op : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hd : ∀ z ∈ U, DifferentiableAt ℂ G z := by
    intro z hz
    change 0 < z.im at hz
    have hn : z ≠ 0 := fun e ↦ by simp [e] at hz
    have hu : DifferentiableAt ℂ (fun x : ℂ ↦ Complex.I / x) z := by fun_prop
    have hd2 : DifferentiableAt ℂ (fun x : ℂ ↦ x^2) z := by fun_prop
    exact ((holo_sum a a0 h (inv_im hz).2).comp z hu).div
      hd2 (pow_ne_zero _ hn)
  have hg : DifferentiableOn ℂ G U := fun z hz ↦ (hd z hz).differentiableWithinAt
  have hshift : DifferentiableOn ℂ (fun z ↦ G (z+b)) U := by
    refine hg.comp (show DifferentiableOn ℂ (fun z : ℂ ↦ z + b) U by fun_prop) ?_
    intro z hz
    simpa [U] using hz
  have heq := (hshift.analyticOnNhd op).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd op) (convex_halfSpace_im_gt 0).isPreconnected
    (show Complex.I ∈ U by simp [U]) ht
  let F := U.indicator G
  have hf : ∀ z : ℂ, 0 < z.im → F z = G z := fun z hz ↦ Set.indicator_of_mem (show z ∈ U from hz) G
  refine ⟨F, ?_, hf, ?_⟩
  · intro z
    by_cases hz : 0 < z.im
    · rw [hf z hz, hf (z+b) (by simpa using hz)]
      exact heq hz
    · simp [F, U, hz]
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (0 : ℝ))] with z hz
  have eq : F =ᶠ[𝓝 z] G := (op.eventually_mem hz).mono hf
  exact (hd z hz).congr_of_eventuallyEq eq

/-- Choose a representative in the strip of width b without changing height. -/
lemma reduce_strip {F : ℂ → ℂ} {b : ℝ} (hb : 0 < b)
    (hp : Function.Periodic F (b : ℂ)) :
    ∃ r : ℂ → ℂ, ∀ z, (r z).im = z.im ∧ 0 ≤ (r z).re ∧ (r z).re < b ∧ F (r z) = F z := by
  have aux (z : ℂ) : ∃ w : ℂ, w.im = z.im ∧ 0 ≤ w.re ∧ w.re < b ∧ F w = F z := by
    obtain ⟨m, hm, _⟩ := existsUnique_sub_zsmul_mem_Ico hb z.re 0
    refine ⟨z - m • (b : ℂ), by simp, ?_, ?_, hp.sub_zsmul_eq m⟩
    · simpa [zsmul_eq_mul] using hm.1
    · simpa [zsmul_eq_mul] using hm.2
  exact Classical.axiomOfChoice aux

/-- One summable majorant on the entire high part of the strip. -/
lemma strip_bound (a : ℕ → ℂ) (a0 : a 0 = 0) (n : ℕ) (z : ℂ)
    (hz : 0 < z.im) (hl : 0 ≤ z.re) (hu : z.re ≤ z.im) :
    ‖a n * Complex.exp (-n * (Complex.I / z)) / z^2‖ ≤ ‖LSeries.term a 2 n‖ * 4 := by
  have hne : z ≠ 0 := fun he ↦ by simp [he] at hz
  have hu' : ‖z‖^2 ≤ 2 * z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    nlinarith
  have hb : 2 / (Complex.I / z).re ^ 2 ≤ 4 * ‖z‖^2 := by
    rw [(inv_im hz).1]
    field_simp
    nlinarith
  rw [norm_div, norm_pow, term_norm, div_le_iff₀ (by positivity), mul_assoc]
  apply weight a a0
  exact (kernel _ _ (by positivity) (inv_im hz).2).trans hb

/-- No constant term survives at the second cusp. -/
lemma slash_zero (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    {b : ℝ} (hb : 0 < b) {F : ℂ → ℂ} (hp : Function.Periodic F (b : ℂ))
    (he : ∀ z : ℂ, 0 < z.im →
      F z = (∑' n, a n * Complex.exp (-n * (Complex.I / z))) / z^2) :
    ZeroAtFilter (comap Complex.im atTop) F := by
  obtain ⟨r, hr⟩ := reduce_strip hb hp
  let l := comap Complex.im atTop
  let f := fun (z : ℂ) (n : ℕ) ↦ a n * Complex.exp (-n * (Complex.I / r z)) / (r z)^2
  have hi : Tendsto (fun z ↦ (r z).im) l atTop := by
    simp_rw [(fun z ↦ (hr z).1 : ∀ z, (r z).im = z.im)]
    exact tendsto_comap
  have ht := hi.eventually (eventually_gt_atTop 0)
  have hab (n : ℕ) : Tendsto (fun z ↦ f z n) l (𝓝 0) := by
    have hc : Tendsto (fun z ↦ ‖a n‖ / (r z).im ^ 2) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp hi)
    apply squeeze_zero_norm' _ hc
    filter_upwards [ht] with z hz
    dsimp only [f]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_exp]
    have hh : Real.exp (-↑n * (Complex.I / r z)).re ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hpos := (inv_im hz).2
      simp only [Complex.mul_re, Complex.neg_re, Complex.natCast_re, Complex.neg_im,
        Complex.natCast_im, neg_zero, zero_mul, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (by simp) hpos.le
    have hle : (r z).im ≤ ‖r z‖ := le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
    calc
      _ ≤ ‖a n‖ / ‖r z‖ ^ 2 := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (norm_nonneg _) hh) (by positivity)
      _ ≤ _ := by gcongr
  have hbd : ∀ᶠ z in l, ∀ n, ‖f z n‖ ≤ ‖LSeries.term a 2 n‖ * 4 := by
    filter_upwards [hi.eventually (eventually_ge_atTop b)] with z hz n
    exact strip_bound a a0 n (r z) (hb.trans_le hz) (hr z).2.1 ((hr z).2.2.1.le.trans hz)
  have hs := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ (0 : ℂ))
    (h.norm.mul_right 4) hab hbd
  rw [tsum_zero] at hs
  apply hs.congr'
  filter_upwards [ht] with z hz
  rw [← (hr z).2.2.2, he (r z) hz, ← tsum_div_const]

/-- Convert the exponential bound to any prescribed power after undoing the weight. -/
lemma vertical_bound {c y : ℝ} (hc : 0 < c) (hy : 0 < y) (m : ℕ) :
    Real.exp (-(c/y)) * (1/y)^2 ≤ ((m+2).factorial / c^(m+2)) * y^m := by
  calc
    _ = ((c/y)^(m+2) * Real.exp (-(c/y))) / c^(m+2) * y^m := by
      rw [div_pow c y, pow_add y]
      field_simp
    _ ≤ _ := by
      have h := exp_pow (c/y) (by positivity) (m+2)
      gcongr

/-- Evaluate on z = i/y and undo the weight-two transformation. -/
lemma decay (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2)
    (b : ℝ) (hb : 0 < b) :
    let G := fun z : ℂ ↦ (∑' n, a n * Complex.exp (-n * (Complex.I / z))) / z^2
    (∃ᶠ z in 𝓝[≠] Complex.I, G (z+b) = G z) →
    ∀ m : ℕ, (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m := by
  intro G ht m
  obtain ⟨F, hp, he, hd⟩ := enforce_period a a0 h b ht
  have hv := slash_zero a a0 h hb hp he
  have hx := hp.exp_decay_of_zero_at_inf hb hd hv
  obtain ⟨C, hC, hc⟩ := hx.exists_pos
  let c := 2 * Real.pi / b
  have hc0 : 0 < c := by unfold c; positivity
  let z := fun y : ℝ ↦ Complex.I / (y : ℂ)
  have hi (y : ℝ) : (z y).im = 1 / y := by simp [z]
  have hz : Tendsto z (𝓝[>] 0) (comap Complex.im atTop) := by
    rw [tendsto_comap_iff]
    simpa only [Function.comp_def, hi, one_div] using tendsto_inv_nhdsGT_zero
  apply IsBigO.of_bound (C * ((m+2).factorial / c^(m+2)))
  filter_upwards [hz.eventually hc.bound, self_mem_nhdsWithin] with y hh hy
  have py : 0 < y := hy
  have ip : 0 < (z y).im := by rw [hi]; positivity
  have eq : (∑' n, a n * (Real.exp (-n*y) : ℂ)) = F (z y) * (z y)^2 := by
    have hn : z y ≠ 0 := by unfold z; exact div_ne_zero Complex.I_ne_zero (by exact_mod_cast py.ne')
    have iz : Complex.I / z y = (y : ℂ) := by
      unfold z
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ Complex.I_ne_zero]
    rw [he _ ip, div_mul_cancel₀ _ (pow_ne_zero _ hn), iz]
    simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_natCast]
  have hn : ‖z y‖ = 1/y := by
    simp [z, Complex.norm_real, Real.norm_eq_abs, abs_of_pos py]
  have hh' : ‖F (z y)‖ ≤ C * Real.exp (-(c/y)) := by
    change ‖F (z y)‖ ≤ C * ‖Real.exp (-2 * Real.pi * (z y).im / b)‖ at hh
    rwa [hi, Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * Real.pi * (1/y) / b = -(c/y) by unfold c; ring] at hh
  rw [eq, norm_mul, norm_pow, hn, Real.norm_of_nonneg (pow_pos py m).le]
  calc
    _ ≤ C * Real.exp (-(c/y)) * (1/y)^2 := by gcongr
    _ ≤ _ := by
      rw [mul_assoc, mul_assoc C (_ / _)]
      exact mul_le_mul_of_nonneg_left (vertical_bound hc0 py m) hC.le

/-- The tail after the prescribed cutoff is negligible to every order. -/
lemma cutoff (a : ℕ → ℂ) (a0 : a 0 = 0) (h : LSeriesSummable a 2) (m : ℕ)
    (hg : (fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m) :
    (fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊,
      a n * (Real.exp (-n*y) : ℂ)) =O[𝓝[>] 0] fun y ↦ y^m := by
  let g := fun y : ℝ ↦ ∑ n ∈ Finset.range ⌈1 / y^2⌉₊, a n * (Real.exp (-n*y) : ℂ)
  have er : ((fun y : ℝ ↦ ∑' n, a n * (Real.exp (-n*y) : ℂ)) - g) =O[𝓝[>] 0] fun y ↦ y^m := by
    refine IsBigO.of_bound ((∑' n, ‖LSeries.term a 2 n‖)*((m+4).factorial:ℝ)) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have py : 0 < y := hy
    dsimp only [Pi.sub_apply]
    rw [Real.norm_eq_abs,abs_of_pos (pow_pos py m),mul_assoc]
    refine truncation a a0 h m _ py ?_
    exact (div_le_iff₀ (by positivity : (0:ℝ)<y^2)).mp (Nat.le_ceil (1/y^2))
  simpa only [Pi.sub_apply, sub_sub_cancel] using hg.sub er

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2.H2 := by
  intro hconv hlocal E _ m
  obtain ⟨b, hb, ht⟩ := hlocal E
  have ha : (E.LFunction 0 : ℂ) = 0 := by simp
  exact cutoff _ ha (hconv E) m (decay _ ha (hconv E) b hb ht m)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H1_R1_H1_R2_H2_R1
