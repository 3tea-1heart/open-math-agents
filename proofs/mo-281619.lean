import OMAStatements.S_mo_281619

/-!
# Crossings of fractional exponentials with different bases

Source: https://mathoverflow.net/questions/281619
Credit: @Polymath45

Sheldon predicted a failure of separation in a comment on
https://mathoverflow.net/questions/283816 and discussed numerical evidence
for a periodic discrepancy and the conjectured nonanalyticity of a change
of base at https://www.tetrationforum.org/printthread.php?tid=1189.

We compare two logarithmic pullbacks on complex rectangles. The maximum
modulus principle transfers their small real errors toward the top edges.
The two approximations there are too far apart to admit a common analytic
germ. Thus the limiting shift between the real inverse heights is a
nonconstant periodic function. Two distinct increments and continuity
give crossings with the smaller positive order on the base e side.
-/

open OMA.S_mo_281619

namespace Tetra
open Set Complex Metric
open scoped Real

def rect (L : ℝ) : Set ℂ :=
  {z : ℂ | |z.re| ≤ π / 2 ∧ 0 ≤ z.im ∧ z.im ≤ L}

def openRect (L : ℝ) : Set ℂ := Ioo (-(π / 2)) (π / 2) ×ℂ Ioo 0 L

theorem closure_openRect {L : ℝ} (hL : 0 < L) :
    closure (openRect L) = rect L := by
  rw [openRect, closure_reProdIm, closure_Ioo (neg_lt_self Real.pi_div_two_pos).ne,
    closure_Ioo hL.ne]
  ext z
  simp only [mem_reProdIm, mem_Icc, rect, mem_ofPred_eq, abs_le]

private theorem barrier_sin_im (z : ℂ) :
    (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
  rw [Complex.sin_eq]
  simp [← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos]

private noncomputable def barrier (M L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((M : ℂ) * I * Complex.sin (z - I * L))

private theorem norm_barrier (M L : ℝ) (z : ℂ) :
    ‖barrier M L z‖ = Real.exp (M * Real.cos z.re * Real.sinh (L - z.im)) := by
  rw [barrier, Complex.norm_exp, mul_assoc, re_ofReal_mul, I_mul_re, barrier_sin_im]
  simp only [sub_re, I_mul_re, ofReal_im, neg_zero, sub_zero, sub_im, I_mul_im, ofReal_re]
  rw [show z.im - L = -(L - z.im) by ring, Real.sinh_neg]
  congr 1
  ring

/-- A barrier estimate in the rectangle of width π. On the lower edge the
    extra factor in the boundary estimate is cancelled by the exponential.
    On the other three edges the multiplier has norm one. -/
theorem rectangle_bound_boundary {f : ℂ → ℂ} {B M L y : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M)
    (hf : DiffContOnCl ℂ f (openRect L))
    (hb : ∀ z ∈ rect L, |z.re| = π / 2 ∨ z.im = L → ‖f z‖ ≤ B)
    (h0 : ∀ x : ℝ, |x| ≤ π / 2 → ‖f x‖ ≤ B * Real.exp (-M * Real.sinh L))
    (hy : 0 ≤ y) (hyL : y ≤ L) :
    ‖f (I * y)‖ ≤ B * Real.exp (-M * Real.sinh (L-y)) := by
  have hg : Differentiable ℂ (barrier M L) :=
    (((differentiable_id.sub_const _).csin).const_mul _).cexp
  have hd : DiffContOnCl ℂ (fun z => f z * barrier M L z) (openRect L) :=
    hf.smul hg.diffContOnCl
  have edge (z : ℂ) (hz : z ∈ frontier (openRect L)) :
      ‖f z * barrier M L z‖ ≤ B := by
    rw [norm_mul, norm_barrier]
    have hzr : z ∈ rect L := closure_openRect hL ▸ frontier_subset_closure hz
    by_cases hbottom : z.im = 0
    · have heq : (z.re : ℂ) = z := Complex.ext rfl (by simp [hbottom])
      have hbase := h0 z.re hzr.1
      rw [heq] at hbase
      rw [hbottom, sub_zero]
      calc
        _ ≤ ‖f z‖ * Real.exp (M * Real.sinh L) := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hM (Real.cos_le_one _)) (Real.sinh_nonneg_iff.mpr hL.le)
        _ ≤ B * Real.exp (-M * Real.sinh L) * Real.exp (M * Real.sinh L) :=
          mul_le_mul_of_nonneg_right hbase (Real.exp_pos _).le
        _ = B := by rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    · have hedge : |z.re| = π / 2 ∨ z.im = L := by
        rw [openRect, frontier_reProdIm, frontier_Ioo hL,
          frontier_Ioo (neg_lt_self Real.pi_div_two_pos)] at hz
        rcases hz with hh | hh
        · exact .inr (Or.resolve_left hh.2 hbottom)
        · exact .inl ((abs_eq Real.pi_div_two_pos.le).mpr (Or.symm hh.1))
      have zero : M * Real.cos z.re * Real.sinh (L - z.im) = 0 := by
        rcases hedge with hh | hh
        · rcases (abs_eq Real.pi_div_two_pos.le).mp hh with hh | hh <;> simp [hh]
        · simp [hh]
      rw [zero, Real.exp_zero, mul_one]
      exact hb z hzr hedge
  have hmem : I * (y : ℂ) ∈ closure (openRect L) := by
    rw [closure_openRect hL]
    exact ⟨by simpa using Real.pi_div_two_pos.le, by simpa using hy, by simpa using hyL⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo _ _).reProdIm (isBounded_Ioo _ _)) hd edge hmem
  rw [norm_mul, norm_barrier] at h
  rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀ (Real.exp_pos _)]
  simpa using h

theorem rectangle_bound {f : ℂ → ℂ} {B M L y : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (rect L)) (hb : ∀ z ∈ rect L, ‖f z‖ ≤ B)
    (h0 : ∀ x : ℝ, |x| ≤ π / 2 → ‖f x‖ ≤ B * Real.exp (-M * Real.sinh L))
    (hy : 0 ≤ y) (hyL : y ≤ L) :
    ‖f (I * y)‖ ≤ B * Real.exp (-M * Real.sinh (L-y)) := by
  rw [← closure_openRect hL] at hf
  exact rectangle_bound_boundary hL hM hf.diffContOnCl (fun z hz _ => hb z hz) h0 hy hyL

end Tetra

namespace Tetra
open Filter
open scoped Real Topology

/-- The lower-edge gains can absorb the loss in the forward iterates. -/
theorem high_threshold {B c : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    ∀ᶠ A : ℝ in Filter.atTop, 20 ≤ A ∧
      4 * A^4 * Real.sinh 2 ≤ Real.exp (A-2) ∧
      Real.exp A * A^4 * Real.sinh (π/2) ≤ Real.exp (Real.exp (A-2)) ∧
      Real.exp (A * (A+8)) * (2 * B * Real.exp (-(A^4))) < c * Real.exp (-1) / 2 := by
  have ht : Tendsto (fun A : ℝ => 2 * B * Real.exp (-A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (2 * B)
  filter_upwards [eventually_ge_atTop (20 : ℝ),
    (Real.tendsto_exp_div_pow_atTop 4).eventually
      (eventually_ge_atTop (4 * Real.sinh 2 * Real.exp 2)),
    ht.eventually (gt_mem_nhds (show 0 < c * Real.exp (-1) / 2 by positivity))]
      with A ha hpow hsmall
  have ha0 : 0 < A := by linarith
  have hp : 0 < A^4 := by positivity
  have h2 : 2 ≤ Real.sinh 2 := Real.self_le_sinh_iff.mpr (by norm_num)
  have h4 : 2*A^2 ≤ A^4 := by
    have hs : 2 ≤ A^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hs)]
  have hfirst : 4 * A^4 * Real.sinh 2 ≤ Real.exp (A-2) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
    exact le_trans (le_of_eq (by ring)) ((le_div_iff₀ hp).mp hpow)
  refine ⟨ha, hfirst, ?_, ?_⟩
  · have hhalf : Real.sinh (π / 2) ≤ Real.sinh 2 :=
      Real.sinh_le_sinh.mpr (by linarith [Real.pi_lt_four])
    have hfactor : A^4 * Real.sinh (π/2) ≤ Real.exp (A-2) := by
      apply le_trans _ hfirst
      rw [mul_comm (4 : ℝ), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      linarith
    have hsum : A + (A-2) ≤ Real.exp (A-2) :=
      le_trans (by nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]) hfirst
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hfactor (Real.exp_pos A).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum
  · have hex : A * (A+8) + -(A^4) ≤ -A := by nlinarith
    calc
      _ = 2 * B * Real.exp (A * (A+8) + -(A^4)) := by rw [Real.exp_add]; ring
      _ ≤ 2 * B * Real.exp (-A) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)
      _ < _ := hsmall

/-- A height just below π / 2 leaves both comparison functions small. -/
theorem top_bounds {A : ℝ} (ha : 20 ≤ A) :
    let y := π/2 - 1 / Real.exp A
    0 ≤ y ∧ y ≤ π/2 ∧ y ≤ 2 ∧ Real.exp A * Real.cos y ≤ 1 ∧
      A^4 ≤ 4 * A^4 * Real.sinh (2-y) ∧
      A^4 ≤ Real.exp A * A^4 * Real.sinh (π/2-y) := by
  let y := π/2 - 1 / Real.exp A
  have he : 0 < Real.exp A := Real.exp_pos _
  have hr : 0 < 1 / Real.exp A := by positivity
  have hle : 1 / Real.exp A ≤ 1 := by
    apply (div_le_iff₀ he).mpr
    linarith [Real.add_one_le_exp A]
  have h0 : 0 ≤ y := by unfold y; linarith [Real.pi_gt_three]
  have hy : y ≤ π / 2 := sub_le_self _ hr.le
  have h2 : 1 / 4 ≤ 2 - y := by linarith [Real.pi_lt_d2]
  have hd : π / 2 - y = 1 / Real.exp A := sub_sub_cancel _ _
  refine ⟨h0, hy, by change y ≤ 2; linarith, ?_, ?_, ?_⟩
  · rw [Real.cos_pi_div_two_sub]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le hr.le) he.le).trans_eq
      (mul_one_div_cancel he.ne')
  · have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ 2 - y by linarith)
    exact le_trans (show A^4 ≤ 4 * A^4 * (1/4) by linarith)
      (mul_le_mul_of_nonneg_left (h2.trans hs) (by positivity))
  · change A^4 ≤ Real.exp A * A^4 * Real.sinh (π/2-y)
    rw [hd, mul_comm (Real.exp A), mul_assoc]
    have h := mul_le_mul_of_nonneg_left (Real.self_le_sinh_iff.mpr hr.le) he.le
    rw [mul_one_div_cancel he.ne'] at h
    exact le_mul_of_one_le_right (by positivity) h

end Tetra

namespace Tetra
open Filter Complex
open scoped Real

private theorem barrier_cutoff {f : ℂ → ℂ} {B M L y U D : ℝ}
    (hb : 1 ≤ B) (hL : 0 < L) (hM : 0 ≤ M)
    (hf : DifferentiableOn ℂ f (rect L)) (hbound : ∀ z ∈ rect L, ‖f z‖ ≤ B)
    (h0 : ∀ x : ℝ, |x| ≤ π/2 → ‖f x‖ ≤ Real.exp (-U))
    (high : M * Real.sinh L ≤ U)
    (hy : 0 ≤ y) (hyL : y ≤ L) (hd : D ≤ M * Real.sinh (L-y)) :
    ‖f (I * y)‖ ≤ B * Real.exp (-D) := by
  have bottom (x : ℝ) (hx : |x| ≤ π/2) :
      ‖f x‖ ≤ B * Real.exp (-M * Real.sinh L) := by
    rw [neg_mul]
    exact (h0 x hx).trans ((Real.exp_le_exp.mpr (neg_le_neg high)).trans
      (le_mul_of_one_le_left (Real.exp_pos _).le hb))
  have h := rectangle_bound hL hM hf hbound bottom hy hyL
  rw [neg_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg hd)) (zero_le_one.trans hb))

/-- The small real-axis errors extend far enough into the two rectangles
    that the approximants cannot retain their prescribed separation. -/
theorem impossible {B c : ℝ} (hb : 1 ≤ B) (hc : 0 < c) :
    ∀ᶠ A : ℝ in Filter.atTop, ∀ f g : ℂ → ℂ,
      DifferentiableOn ℂ f (rect 2) → DifferentiableOn ℂ g (rect (π/2)) →
      (∀ z ∈ rect 2, ‖f z‖ ≤ B) → (∀ z ∈ rect (π/2), ‖g z‖ ≤ B) →
      (∀ x : ℝ, |x| ≤ π/2 → ‖f x‖ ≤ Real.exp (-Real.exp (A-2))) →
      (∀ x : ℝ, |x| ≤ π/2 → ‖g x‖ ≤ Real.exp (-Real.exp (Real.exp (A-2)))) →
      (∀ y : ℝ, 0 ≤ y → y ≤ π/2 → Real.exp A * Real.cos y ≤ 1 →
        c * Real.exp (-1) / 2 ≤ Real.exp (A * (A+8)) * ‖f (I * y) - g (I * y)‖) →
      False := by
  filter_upwards [high_threshold hb hc] with A hA
  intro f g hf hg hfB hgB hfb hgb sep
  obtain ⟨ha, hi₁, hi₂, hsmall⟩ := hA
  let y := π/2 - 1 / Real.exp A
  obtain ⟨hy, hyπ, hy₂, hcos, hd₁, hd₂⟩ := top_bounds ha
  have h₁ := barrier_cutoff hb (by norm_num : (0 : ℝ) < 2) (by positivity : 0 ≤ 4 * A^4)
    hf hfB hfb hi₁ hy hy₂ hd₁
  have h₂ := barrier_cutoff hb Real.pi_div_two_pos (by positivity : 0 ≤ Real.exp A * A^4)
    hg hgB hgb hi₂ hy hyπ hd₂
  have hdiff : ‖f (I * y) - g (I * y)‖ ≤ 2 * B * Real.exp (-(A^4)) := by
    rw [mul_assoc, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  exact hsmall.not_ge ((sep y hy hyπ hcos).trans
    (mul_le_mul_of_nonneg_left hdiff (Real.exp_pos _).le))

end Tetra

namespace Tetra
open Filter
open scoped Topology

/-- A real analytic germ extends to a bounded holomorphic function on a small disc. -/
lemma complex_germ {h : ℝ → ℝ} {X : ℝ} (hh : AnalyticAt ℝ h X) :
    ∃ (H : ℂ → ℂ) (r B : ℝ), 0 < r ∧ 1 ≤ B ∧
      DifferentiableOn ℂ H (Metric.ball (X : ℂ) r) ∧
      (∀ z ∈ Metric.ball (X : ℂ) r, ‖H z‖ ≤ B) ∧
      (∀ x : ℝ, |x-X| < r → H x = (h x : ℂ)) := by
  obtain ⟨p, ρ, hp⟩ := hh
  let q := FormalMultilinearSeries.ofScalars ℂ (fun i ↦ (p.coeff i : ℂ))
  have qr : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro i
    simp [q, FormalMultilinearSeries.coeff_ofScalars]
  let H := fun z : ℂ ↦ q.sum (z - X)
  have ha : AnalyticAt ℂ H (X : ℂ) := by
    have hq := (q.hasFPowerSeriesOnBall (hp.r_pos.trans_le (hp.r_le.trans qr))).analyticAt
    simpa only [zero_add, H] using hq.comp_sub (X : ℂ)
  have hem : ∀ᶠ x : ℝ in 𝓝 X, H x = (h x : ℂ) := by
    filter_upwards [hp.eventually_hasSum_sub] with x hx
    have hs : HasSum (fun n : ℕ ↦ q n (fun _ ↦ (x : ℂ) - X)) (h x : ℂ) := by
      simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, q,
        FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_sub] using Complex.hasSum_ofReal.mpr hx
    exact hs.tsum_eq
  let B := ‖H X‖ + 1
  have hB : ‖H X‖ < B := lt_add_one _
  have hv : ∀ᶠ z in 𝓝 (X : ℂ), ‖H z‖ < B :=
    ha.continuousAt.norm.eventually (gt_mem_nhds hB)
  obtain ⟨r, hr, hd⟩ := Metric.eventually_nhds_iff.mp (ha.eventually_analyticAt.and hv)
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff.mp hem
  refine ⟨H, min r s, B, lt_min hr hs, le_add_of_nonneg_left (norm_nonneg _), ?_, ?_, ?_⟩
  · intro z hz
    exact (hd (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))).1.differentiableAt.differentiableWithinAt
  · intro z hz
    exact (hd (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))).2.le
  · intro x hx
    exact he (by rw [Real.dist_eq]; exact hx.trans_le (min_le_right _ _))

end Tetra

namespace Tetra
open Complex Set
open scoped Real

noncomputable def climb (X : ℝ) (n : ℕ) := Real.exp^[n] X
noncomputable def pull (c : ℝ) (z : ℂ) := Complex.log z + c
noncomputable def pullN (c : ℝ) (n : ℕ) (z : ℂ) := (pull c)^[n] z

theorem climb_succ (X : ℝ) (n : ℕ) :
    climb X (n+1) = Real.exp (climb X n) :=
  Function.iterate_succ_apply' _ _ _

theorem climb_large (X : ℝ) (n : ℕ) : X + n ≤ climb X n := by
  induction n with
  | zero => simp [climb]
  | succ n ih =>
    rw [climb_succ, Nat.cast_succ]
    linarith [Real.add_one_le_exp (climb X n)]

theorem pullN_succ (c : ℝ) (n : ℕ) (z : ℂ) :
    pullN c (n+1) z = pullN c n (pull c z) :=
  Function.iterate_succ_apply _ _ _

theorem near_slit {A : ℝ} (ha : 20 ≤ A) {z : ℂ} (hz : ‖z - A‖ ≤ 8) :
    z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have h := (abs_le.mp ((Complex.abs_re_le_norm (z - A)).trans hz)).1
  rw [sub_re, ofReal_re] at h
  linarith

theorem small_slit {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    1 + z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [add_re, one_re]
  linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1]

theorem shift_contract {A c : ℝ} (ha : 20 ≤ A) (hc : 0 ≤ c) {z : ℂ}
    (hz : ‖z - A‖ ≤ 8) :
    ‖pull c z - (Real.log A:ℂ)‖ ≤ ‖z-A‖/2 + c := by
  have hp : 0 < A := by linarith
  let v := (z - A) / A
  have vn : ‖v‖ = ‖z - A‖ / A := by
    unfold v; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have vs : ‖v‖ ≤ 1/2 := by
    rw [vn, div_le_iff₀ hp]
    linarith
  have ve : (A:ℂ) * (1+v) = z := by
    unfold v
    have hA : (A:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    ring
  have ve' : Complex.log z = (Real.log A:ℂ) + Complex.log (1+v) := by
    rw [← ve, Complex.log_ofReal_mul hp (slitPlane_ne_zero (small_slit vs))]
  have vs' : 3/2 * ‖v‖ ≤ ‖z-A‖/2 := by
    rw [vn, ← mul_div_assoc, div_le_iff₀ hp]
    nlinarith [norm_nonneg (z-(A:ℂ))]
  rw [pull, ve', add_assoc, add_sub_cancel_left]
  exact norm_add_le_of_le
    ((Complex.norm_log_one_add_half_le_self vs).trans vs')
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc])

/-- A translated logarithm maps each disk in the chain into the next.
The radius in excess of 2c shrinks by a factor of at least two. -/
theorem pullN_est {X c : ℝ} (hx : 20 ≤ X) (hc : 0 ≤ c)
    (n : ℕ) {d : ℝ} (hd : 0 ≤ d) (hd' : 2*c+d ≤ 8) {z : ℂ}
    (hz : ‖z - (climb X n:ℂ)‖ ≤ 2*c+d) :
    ‖pullN c n z - X‖ ≤ 2*c + d / 2^n := by
  induction n generalizing d z with
  | zero => simpa [climb, pullN] using hz
  | succ n ih =>
    have ha : 20 ≤ climb X (n+1) := by linarith [climb_large X (n+1), Nat.cast_nonneg (α:=ℝ) (n+1)]
    have h := shift_contract ha hc (hz.trans hd')
    rw [climb_succ, Real.log_exp] at h
    rw [climb_succ] at hz
    rw [pullN_succ, pow_succ, mul_comm ((2:ℝ)^n), ← div_div]
    exact ih (d:=d/2) (by linarith) (by linarith) (by linarith)

theorem pullN_holo {X c : ℝ} (hx : 20 ≤ X) (hc : 0 ≤ c) (hc' : c < 1)
    (n : ℕ) {S : Set ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g S)
    (hz : ∀ z ∈ S, ‖g z - (climb X n:ℂ)‖ ≤ 8) :
    DifferentiableOn ℂ (fun z => pullN c n (g z)) S := by
  induction n generalizing g with
  | zero => exact hg
  | succ n ih =>
    have ha : 20 ≤ climb X (n+1) := by linarith [climb_large X (n+1), Nat.cast_nonneg (α:=ℝ) (n+1)]
    have hh := hg.clog (fun z hs => near_slit ha (hz z hs))
    simp only [pullN_succ]
    apply ih (g := fun z => pull c (g z)) (hh.add (differentiableOn_const _))
    intro z hzs
    have h := shift_contract ha hc (hz z hzs)
    have h' := hz z hzs
    rw [climb_succ, Real.log_exp] at h
    rw [climb_succ] at h'
    linarith

end Tetra

namespace Tetra
open Complex Set

theorem cexp_ball {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖Complex.exp z - Complex.exp w‖ ≤ Real.exp R * ‖z-w‖ := by
  apply Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := Complex.exp) (fun a _ => (Complex.hasDerivAt_exp a).hasDerivWithinAt)
    _ (convex_closedBall (0:ℂ) R) (by simpa using hw) (by simpa using hz)
  intro a ha
  rw [Complex.norm_exp]
  have h : ‖a‖ ≤ R := by simpa using ha
  exact Real.exp_le_exp.mpr ((le_abs_self a.re).trans ((Complex.abs_re_le_norm _).trans h))

theorem size_near {A : ℝ} {w : ℂ} {d : ℝ} (ha : 0 ≤ A)
    (hw : ‖w-A‖ ≤ d) : ‖w‖ ≤ A+d := by
  calc
    ‖w‖ = ‖(A:ℂ) + (w-A)‖ := by rw [add_sub_cancel]
    _ ≤ _ := norm_add_le_of_le (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha]) hw

theorem pullN_separate {X c : ℝ} (hx : 20 ≤ X) (hc : 0 ≤ c) (hc' : c < 1/2)
    (n : ℕ) {R : ℝ} (hr : climb X n ≤ R) {z w : ℂ}
    (hz : ‖z - (climb X n:ℂ)‖ ≤ 8) (hw : ‖w - (climb X n:ℂ)‖ ≤ 8) :
    ‖z-w‖ ≤ Real.exp (n * (R+8)) * ‖pullN c n z - pullN c n w‖ := by
  induction n generalizing z w with
  | zero => simp [pullN]
  | succ n ih =>
    let a := climb X n
    let b := climb X (n+1)
    have ha : 20 ≤ a := by unfold a; linarith [climb_large X n, Nat.cast_nonneg (α:=ℝ) n]
    have hb : 20 ≤ b := by unfold b; linarith [climb_large X (n+1), Nat.cast_nonneg (α:=ℝ) (n+1)]
    have har : a ≤ R := (le_trans (by linarith [Real.add_one_le_exp a] : a ≤ Real.exp a)
      (by rw [← climb_succ]; exact hr))
    have contract {u : ℂ} (hu : ‖u-(b:ℂ)‖ ≤ 8) : ‖pull c u - (a:ℂ)‖ ≤ 5 := by
      have hh := shift_contract hb hc hu
      rw [show Real.log b = a by unfold b a; rw [climb_succ, Real.log_exp]] at hh
      linarith
    have bound {u : ℂ} (hu : ‖u-(b:ℂ)‖ ≤ 8) : ‖pull c u - c‖ ≤ R+8 := by
      have h1 := size_near (show 0 ≤ a by linarith) (contract hu)
      have h2 : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
      linarith [norm_sub_le (pull c u) (c:ℂ)]
    have h := cexp_ball (bound hz) (bound hw)
    rw [sub_sub_sub_cancel_right, pull, pull, add_sub_cancel_right, add_sub_cancel_right,
      Complex.exp_log (slitPlane_ne_zero (near_slit hb hz)),
      Complex.exp_log (slitPlane_ne_zero (near_slit hb hw))] at h
    rw [pullN_succ, pullN_succ, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _),
      Real.exp_add, mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left
      (ih har ((contract hz).trans (by norm_num)) ((contract hw).trans (by norm_num)))
      (Real.exp_pos _).le)
end Tetra

namespace Tetra
open Complex Set
open scoped Real

noncomputable def highChart (A : ℝ) (u : ℂ) := Complex.exp ((A:ℂ)+u)
noncomputable def secondOffset (c A : ℝ) (u : ℂ) :=
  (c:ℂ) + Complex.log (1+(c:ℂ)*Complex.exp (-highChart A u))

/-- The first inverse step in a chart with a globally chosen logarithm. -/
noncomputable def entry (c A : ℝ) (u d : ℂ) :=
  (A:ℂ)+u + c + Complex.log (1+Complex.exp (-((A:ℂ)+u))*d)

noncomputable def sourceChart (X : ℝ) (n : ℕ) (u : ℂ) :=
  pullN 0 n ((climb X n:ℂ)+u)

noncomputable def modelChart (c X : ℝ) (n : ℕ) (d : ℂ → ℂ) (u : ℂ) :=
  pullN c n (entry c (climb X n) u (d u))

theorem rect_norm {L : ℝ} (hl : L ≤ 2) {u : ℂ} (hu : u ∈ rect L) : ‖u‖ ≤ 4 := by
  apply le_trans (Complex.norm_le_abs_re_add_abs_im _)
  rw [abs_of_nonneg hu.2.1]
  linarith [hu.1, hu.2.2, Real.pi_le_four]

theorem exp_small {A : ℝ} (ha : 20 ≤ A) {u d : ℂ} (hu : ‖u‖ ≤ 4) (hd : ‖d‖ ≤ 2) :
    ‖Complex.exp (-((A:ℂ)+u))*d‖ ≤ 1/2 := by
  have h : 4 ≤ Real.exp (A + u.re) := by
    linarith [Real.add_one_le_exp (A+u.re), (abs_le.mp ((Complex.abs_re_le_norm u).trans hu)).1]
  rw [norm_mul, Complex.norm_exp, neg_re, add_re, ofReal_re, Real.exp_neg, inv_mul_eq_div,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

theorem entry_close {c A : ℝ} (hc : 0 < c) (hc' : c < 1/2) (ha : 20 ≤ A)
    {u d : ℂ} (hu : ‖u‖ ≤ 4) (hd : ‖d‖ ≤ 2) :
    ‖entry c A u d - A‖ ≤ 6 := by
  have hs := exp_small ha hu hd
  have hl := Complex.norm_log_one_add_half_le_self hs
  have hn : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  rw [entry, add_assoc, add_assoc, add_sub_cancel_left]
  apply (norm_add_le _ _).trans
  apply (add_le_add hu (norm_add_le _ _)).trans
  linarith

theorem entry_value {c A : ℝ} (ha : 20 ≤ A)
    {u d : ℂ} (hu : ‖u‖ ≤ 4) (hd : ‖d‖ ≤ 2) :
    Complex.exp (entry c A u d - c) = highChart A u + d := by
  have hs := exp_small ha hu hd
  rw [entry, add_assoc, add_sub_assoc, add_sub_cancel_left, Complex.exp_add,
    Complex.exp_log (slitPlane_ne_zero (small_slit hs)), mul_add, mul_one,
    ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rfl

theorem sec_small {c A : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    {u : ℂ} (hu : u ∈ rect (π/2)) :
    ‖(c:ℂ)*Complex.exp (-highChart A u)‖ ≤ 1/2 := by
  have h : 0 ≤ (highChart A u).re := by
    rw [highChart, Complex.exp_re, add_im, ofReal_im, zero_add]
    exact mul_nonneg (Real.exp_pos _).le <|
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.2.1, Real.pi_pos], hu.2.2⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc, Complex.norm_exp, neg_re]
  exact (mul_le_of_le_one_right hc.le (Real.exp_le_one_iff.mpr (by linarith))).trans hc'.le

theorem sec_bound {c A : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    {u : ℂ} (hu : u ∈ rect (π/2)) : ‖secondOffset c A u‖ ≤ 2 := by
  have hs := sec_small (A:=A) hc hc' hu
  have h := Complex.norm_log_one_add_half_le_self hs
  rw [secondOffset]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
  linarith

theorem sec_holo {c A : ℝ} (hc : 0 < c) (hc' : c < 1/2) :
    DifferentiableOn ℂ (secondOffset c A) (rect (π/2)) := by
  have hh : DifferentiableOn ℂ (highChart A) (rect (π/2)) :=
    ((differentiableOn_const _).add differentiableOn_id).cexp
  exact (differentiableOn_const _).add
    (((differentiableOn_const _).add ((differentiableOn_const _).mul hh.neg.cexp)).clog
      (fun _ hu => small_slit (sec_small hc hc' hu)))

theorem source_holo {X : ℝ} (hx : 20 ≤ X) (n : ℕ) {L : ℝ} (hl : L ≤ 2) :
    DifferentiableOn ℂ (sourceChart X n) (rect L) := by
  apply pullN_holo hx (le_refl 0) (by norm_num : (0:ℝ)<1) n
    (g:=fun u => (climb X n:ℂ) + u) ((differentiableOn_const _).add differentiableOn_id)
  intro z hz
  rw [add_sub_cancel_left]
  exact (rect_norm hl hz).trans (by norm_num)

theorem source_close {X : ℝ} (hx : 20 ≤ X) (n : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 4) :
    ‖sourceChart X n u - X‖ ≤ 4 / 2^n := by
  have h := pullN_est hx (le_refl 0) n (by norm_num : (0:ℝ)≤4)
    (by norm_num) (z:=(climb X n:ℂ) + u) (by simpa using hu)
  simpa [sourceChart] using h

theorem model_holo {X c : ℝ} (hx : 20 ≤ X) (hc : 0 < c) (hc' : c < 1/2)
    (n : ℕ) {L : ℝ} (hl : L ≤ 2) {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (rect L))
    (hd' : ∀ u ∈ rect L, ‖d u‖ ≤ 2) :
    DifferentiableOn ℂ (modelChart c X n d) (rect L) := by
  have ha : 20 ≤ climb X n := by linarith [climb_large X n, Nat.cast_nonneg (α:=ℝ) n]
  have h1 : DifferentiableOn ℂ (fun u => (climb X n:ℂ)+u) (rect L) :=
    (differentiableOn_const _).add differentiableOn_id
  apply pullN_holo hx hc.le (by linarith) n (g:=fun z => entry c (climb X n) z (d z))
  · exact (h1.add (differentiableOn_const _)).add
      (((differentiableOn_const _).add (h1.neg.cexp.mul hd)).clog
        (fun u hu => small_slit (exp_small ha (rect_norm hl hu) (hd' u hu))))
  · intro z hz
    exact (entry_close hc hc' ha (rect_norm hl hz) (hd' _ hz)).trans (by norm_num)

theorem model_bound {X c : ℝ} (hx : 20 ≤ X) (hc : 0 < c) (hc' : c < 1/2)
    (n : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 4) {d : ℂ → ℂ} (hd : ‖d u‖ ≤ 2) :
    ‖modelChart c X n d u‖ ≤ X+8 := by
  have ha : 20 ≤ climb X n := by linarith [climb_large X n, Nat.cast_nonneg (α:=ℝ) n]
  have h := entry_close hc hc' ha hu hd
  apply size_near (by linarith : 0 ≤ X)
  apply le_trans (pullN_est hx hc.le n (by norm_num : (0:ℝ)≤6) (by linarith)
    (h.trans (by linarith)))
  have := one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=n)
  have h' : (6:ℝ)/2^n ≤ 6 := div_le_self (by norm_num) this
  linarith
end Tetra

namespace Tetra
open Complex Set
open scoped Real

theorem real_pull {X : ℝ} (hx : 20 ≤ X) (n : ℕ) (t : ℝ)
    (ht : |t - climb X n| ≤ 4) :
    ∃ s : ℝ, 10 ≤ s ∧ pullN 0 n (t : ℂ) = (s : ℂ) ∧ climb s n = t := by
  induction n generalizing t with
  | zero =>
    have hh : |t - X| ≤ 4 := by simpa [climb] using ht
    exact ⟨t, by linarith [(abs_le.mp hh).1], rfl, rfl⟩
  | succ n ih =>
    have ha : 20 ≤ climb X (n+1) := by
      linarith [climb_large X (n+1), Nat.cast_nonneg (α:=ℝ) (n+1)]
    have hp : 0 < t := by linarith [(abs_le.mp ht).1]
    have hp' : pull 0 t = (Real.log t : ℂ) := by
      rw [pull, Complex.ofReal_zero, add_zero, Complex.ofReal_log hp.le]
    have hs := shift_contract ha (le_refl 0) (z:=(t : ℂ))
      (by rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith)
    rw [hp', ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at hs
    rw [climb_succ, Real.log_exp] at hs
    rw [climb_succ] at ht
    obtain ⟨s, h, h', h''⟩ := ih (Real.log t) (by linarith)
    refine ⟨s, h, ?_, ?_⟩
    · rw [pullN_succ, hp', h']
    · rw [climb_succ, h'', Real.exp_log hp]

theorem real_entry_aux {c t d : ℝ} (hd : 0 ≤ d) :
    pull c ((Real.exp t + d : ℝ) : ℂ) =
      ((t + c + Real.log (1 + Real.exp (-t) * d) : ℝ) : ℂ) := by
  have hp : 0 < 1 + Real.exp (-t) * d := by positivity
  have h : Real.exp t + d = Real.exp t * (1 + Real.exp (-t) * d) := by
    rw [mul_add, mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [pull, ← Complex.ofReal_log (by positivity : 0 ≤ Real.exp t + d), ← Complex.ofReal_add,
    h, Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp, add_right_comm]

theorem real_entry {c A x d : ℝ} (hd : 0 ≤ d) :
    entry c A x d = pull c ((Real.exp (A+x) + d : ℝ) : ℂ) := by
  rw [real_entry_aux hd, entry, Complex.ofReal_add,
    Complex.ofReal_log (by positivity : 0 ≤ 1 + Real.exp (-(A+x)) * d)]
  push_cast
  rfl

theorem real_second {c A x : ℝ} (hc : 0 < c) :
    secondOffset c A x =
      ((c + Real.log (1 + Real.exp (-Real.exp (A+x)) * c) : ℝ) : ℂ) := by
  rw [secondOffset, highChart, mul_comm, Complex.ofReal_add,
    Complex.ofReal_log (by positivity : 0 ≤ 1 + Real.exp (-Real.exp (A+x)) * c)]
  push_cast
  rfl

theorem real_models {c X s x : ℝ} (hc : 0 < c) {n : ℕ} (ht : climb s n = climb X n + x) :
    modelChart c X n (fun _ => (c:ℂ)) x = pullN c (n+1) ((climb s (n+1) + c : ℝ):ℂ) ∧
    modelChart c X n (secondOffset c (climb X n)) x =
      pullN c (n+2) ((climb s (n+2) + c : ℝ):ℂ) := by
  constructor
  · rw [modelChart, pullN_succ, climb_succ, ht, real_entry hc.le]
  · have hlog := Real.log_nonneg (show 1 ≤ 1 + Real.exp (-Real.exp (climb X n + x)) * c by
      exact le_add_of_nonneg_right (by positivity))
    rw [modelChart, real_second hc, real_entry (add_nonneg hc.le hlog), pullN_succ, pullN_succ,
      climb_succ, climb_succ, ht, real_entry_aux hc.le, add_assoc]

end Tetra

namespace Tetra

private theorem logDiff {u v : ℝ} (hv : 0 < v) (hu : v ≤ u) :
    |Real.log u - Real.log v| ≤ (u - v) / v := by
  have hu' := hv.trans_le hu
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hv hu)),
    ← Real.log_div hu'.ne' hv.ne', sub_div, div_self hv.ne']
  exact Real.log_le_sub_one_of_pos (div_pos hu' hv)

private theorem logShrink {u v : ℝ} (hv : 1 ≤ v) (hu : 1 ≤ u) :
    |Real.log u - Real.log v| ≤ |u - v| := by
  rcases le_total v u with huv | huv
  · exact (logDiff (by linarith) huv).trans ((div_le_self (sub_nonneg.mpr huv) hv).trans
      (le_abs_self _))
  · rw [abs_sub_comm, abs_sub_comm u v]
    exact (logDiff (by linarith) huv).trans ((div_le_self (sub_nonneg.mpr huv) hu).trans
      (le_abs_self _))

theorem real_approx {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ)
    (hb : ∀ x : ℝ, 10 ≤ x → x ≤ h x ∧ h x ≤ x + 1)
    (he : ∀ x : ℝ, 10 ≤ x → h x = Real.log (h (Real.exp x)) + c)
    {s : ℝ} (hs : 10 ≤ s) (n : ℕ) :
    ‖(h s : ℂ) - pullN c n ((climb s n+c : ℝ) : ℂ)‖ ≤ Real.exp (-climb s n) := by
  have ht (k : ℕ) : 10 ≤ climb s k := by
    linarith [climb_large s k, Nat.cast_nonneg (α:=ℝ) k]
  have contract (k : ℕ) (u : ℝ) (hu : climb s k ≤ u) :
      ‖(h s : ℂ) - pullN c k (u : ℂ)‖ ≤ |h (climb s k) - u| := by
    induction k generalizing u with
    | zero =>
      change ‖(h s : ℂ) - (u : ℂ)‖ ≤ |h s - u|
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    | succ k ih =>
      have hu' : 10 ≤ u := (ht (k+1)).trans hu
      have hv : climb s k ≤ Real.log u + c := by
        rw [climb_succ] at hu
        have hlog := Real.log_le_log (Real.exp_pos _) hu
        rw [Real.log_exp] at hlog
        linarith
      rw [pullN_succ, pull, ← Complex.ofReal_log (by linarith : 0 ≤ u),
        ← Complex.ofReal_add]
      apply (ih _ hv).trans
      rw [he _ (ht k), add_sub_add_right_eq_sub, ← climb_succ]
      exact logShrink (by linarith) (by linarith [(hb _ (ht (k+1))).1, ht (k+1)])
  apply (contract n _ (le_add_of_nonneg_right hc.le)).trans
  rw [he _ (ht n), add_sub_add_right_eq_sub]
  have h1 : 10 ≤ Real.exp (climb s n) := by rw [← climb_succ]; exact ht _
  obtain ⟨lo,hi⟩ := hb _ h1
  have h2 := logDiff (Real.exp_pos _) lo
  rw [Real.log_exp] at h2
  apply h2.trans
  rw [Real.exp_neg, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos _).le

end Tetra

namespace Tetra
open Complex Set
open scoped Real

/-- Uniform comparison along the common lower edge. -/
theorem bottom_errors {X c : ℝ} (hx : 20 ≤ X) (hc : 0 < c) (h : ℝ → ℝ)
    (hb : ∀ x : ℝ, 10 ≤ x → x ≤ h x ∧ h x ≤ x + 1)
    (he : ∀ x : ℝ, 10 ≤ x → h x = Real.log (h (Real.exp x)) + c)
    {H : ℂ → ℂ} {r : ℝ} (hH : ∀ x : ℝ, |x-X| < r → H x = (h x : ℂ))
    {n : ℕ} (hn : 4 / 2^n < r) {x : ℝ} (hw : |x| ≤ π/2) :
    ‖H (sourceChart X n x) - modelChart c X n (fun _ => (c:ℂ)) x‖ ≤
      Real.exp (-Real.exp (climb X n - 2)) ∧
    ‖H (sourceChart X n x) - modelChart c X n (secondOffset c (climb X n)) x‖ ≤
      Real.exp (-Real.exp (Real.exp (climb X n - 2))) := by
  have hw' : |x| ≤ 4 := by linarith [Real.pi_le_four]
  obtain ⟨s, hs, hs', hs''⟩ :=
    real_pull hx n (climb X n + x) (by rwa [add_sub_cancel_left])
  have hsrc : sourceChart X n x = (s:ℂ) := by
    rw [sourceChart, ← Complex.ofReal_add, hs']
  have hclose : |s - X| < r := by
    have h1 := source_close hx n (u:=(x:ℂ)) (by rwa [Complex.norm_real, Real.norm_eq_abs])
    rw [hsrc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1.trans_lt hn
  have hlo : climb X n - 2 ≤ climb s n := by
    linarith [Real.pi_le_four, (abs_le.mp hw).1]
  obtain ⟨ha, ha'⟩ := real_models hc hs''
  rw [hsrc, hH s hclose, ha, ha']
  constructor
  · apply (real_approx hc h hb he hs (n+1)).trans
    rw [climb_succ, Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_exp]
    exact hlo
  · apply (real_approx hc h hb he hs (n+2)).trans
    rw [climb_succ, climb_succ, Real.exp_le_exp, neg_le_neg_iff, Real.exp_le_exp,
      Real.exp_le_exp]
    exact hlo

end Tetra

namespace Tetra
open Complex
open scoped Real

private theorem offset_lower {A c : ℝ} (hc : 0 < c) (hc' : c < 1/2)
    {u : ℂ} (hu : u ∈ rect (π/2)) (hr : (highChart A u).re ≤ 1) :
    c * Real.exp (-1) / 2 ≤ ‖secondOffset c A u - c‖ := by
  let v := (c:ℂ) * Complex.exp (-highChart A u)
  have hv : ‖v‖ ≤ 1/2 := sec_small hc hc' hu
  have hs : c * Real.exp (-1) ≤ ‖v‖ := by
    unfold v
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc,
      Complex.norm_exp, neg_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hr)) hc.le
  have hl : ‖Complex.log (1+v)‖ ≤ 1 := by
    linarith [Complex.norm_log_one_add_half_le_self hv]
  have h := Complex.norm_exp_sub_one_le hl
  rw [Complex.exp_log (slitPlane_ne_zero (small_slit hv)), add_sub_cancel_left] at h
  rw [secondOffset, add_sub_cancel_left, div_le_iff₀ (by norm_num : (0:ℝ)<2), mul_comm _ (2:ℝ)]
  exact hs.trans h

private theorem entry_separation {X c : ℝ} (hx : 20 ≤ X) (hc : 0 < c) (hc' : c < 1/2)
    (n : ℕ) {u d e : ℂ} (hu : ‖u‖ ≤ 4) (hd : ‖d‖ ≤ 2) (he : ‖e‖ ≤ 2) :
    ‖d-e‖ ≤ Real.exp (climb X n * (climb X n+8)) *
      ‖pullN c n (entry c (climb X n) u d) - pullN c n (entry c (climb X n) u e)‖ := by
  let A := climb X n
  have ha : 20 ≤ A := by
    unfold A
    linarith [climb_large X n, Nat.cast_nonneg (α := ℝ) n]
  have han : (n : ℝ) + 1 ≤ A := by unfold A; linarith [climb_large X n]
  have hbound {w : ℂ} (hw : ‖w‖ ≤ 2) : ‖entry c A u w - c‖ ≤ A+8 := by
    have hentry := size_near (show 0 ≤ A by linarith) (entry_close hc hc' ha hu hw)
    have hn : ‖(c:ℂ)‖ = c := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    linarith [norm_sub_le (entry c A u w) (c:ℂ)]
  have h := cexp_ball (hbound hd) (hbound he)
  rw [entry_value ha hu hd, entry_value ha hu he, add_sub_add_left_eq_sub,
    sub_sub_sub_cancel_right] at h
  have h' := pullN_separate hx hc.le hc' n (le_refl A)
    ((entry_close hc hc' ha hu hd).trans (by norm_num : (6:ℝ) ≤ 8))
    ((entry_close hc hc' ha hu he).trans (by norm_num : (6:ℝ) ≤ 8))
  have hh := h.trans (mul_le_mul_of_nonneg_left h' (Real.exp_pos _).le)
  rw [← mul_assoc, ← Real.exp_add] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
  change A+8 + (n:ℝ) * (A+8) ≤ A * (A+8)
  nlinarith [mul_le_mul_of_nonneg_right han (show 0 ≤ A+8 by linarith)]

/-- The two offsets remain distinguishable after applying the inverse chain. -/
theorem separation {X c : ℝ} (hx : 20 ≤ X) (hc : 0 < c) (hc' : c < 1/2)
    (n : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ π/2)
    (hy'' : Real.exp (climb X n) * Real.cos y ≤ 1) :
    c * Real.exp (-1) / 2 ≤ Real.exp (climb X n * (climb X n + 8)) *
      ‖modelChart c X n (secondOffset c (climb X n)) (I * y) -
        modelChart c X n (fun _ => (c:ℂ)) (I * y)‖ := by
  have hmem : I * (y:ℂ) ∈ rect (π/2) :=
    ⟨by simpa using Real.pi_div_two_pos.le, by simpa using hy, by simpa using hy'⟩
  have hr : (highChart (climb X n) (I * (y:ℂ))).re ≤ 1 := by
    rw [highChart, Complex.exp_re]
    simpa using hy''
  have hu := rect_norm (by linarith [Real.pi_le_four] : π/2 ≤ 2) hmem
  have hc2 : ‖(c:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    linarith
  exact (offset_lower hc hc' hmem hr).trans
    (entry_separation hx hc hc' n hu (sec_bound hc hc' hmem) hc2)

end Tetra

namespace Tetra
open Complex Filter Set
open scoped Real

private theorem error_control {c X L r B : ℝ} (hc : 0 < c) (hc' : c < 1/2) (hx : 20 ≤ X)
    {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (Metric.ball (X:ℂ) r))
    (hB : ∀ z ∈ Metric.ball (X:ℂ) r, ‖H z‖ ≤ B)
    {n : ℕ} (hn : 4 / 2^n < r) (hl : L ≤ 2) {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (rect L)) (hd' : ∀ u ∈ rect L, ‖d u‖ ≤ 2) :
    DifferentiableOn ℂ (fun u => H (sourceChart X n u) - modelChart c X n d u) (rect L) ∧
    ∀ u ∈ rect L, ‖H (sourceChart X n u) - modelChart c X n d u‖ ≤ B + (X + 8) := by
  have hmap : MapsTo (sourceChart X n) (rect L) (Metric.ball (X:ℂ) r) := by
    intro u hu
    rw [Metric.mem_ball, dist_eq_norm]
    exact (source_close hx n (rect_norm hl hu)).trans_lt hn
  exact ⟨(hH.comp (source_holo hx n hl) hmap).sub (model_holo hx hc hc' n hl hd hd'),
    fun u hu => norm_sub_le_of_le (hB _ (hmap hu))
      (model_bound hx hc hc' n (rect_norm hl hu) (d:=d) (hd' u hu))⟩

/-- The bounded-displacement conjugacy between exponential maps has no analytic
germ. Two successive approximants have incompatible estimates near the common
upper edge of the smaller chart. -/
theorem no_germ {c : ℝ} (hc : 0 < c) (hc' : c < 1/2) (h : ℝ → ℝ)
    (hb : ∀ x : ℝ, 10 ≤ x → x ≤ h x ∧ h x ≤ x + 1)
    (he : ∀ x : ℝ, 10 ≤ x → h x = Real.log (h (Real.exp x)) + c)
    {X : ℝ} (hX : 20 ≤ X) : ¬ AnalyticAt ℝ h X := by
  intro hh
  obtain ⟨H, r, B, hr, hB, hH, hB', hnear⟩ := complex_germ hh
  obtain ⟨T, hT⟩ := eventually_atTop.mp (impossible (by linarith : 1 ≤ B + (X + 8)) hc)
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4/r) T)
  obtain ⟨hn₀, hn₁⟩ := max_lt_iff.mp hn
  have hn' : 4 / 2^n < r := by
    rw [div_lt_comm₀ (by positivity) hr]
    exact hn₀.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=n)))
  have hf := error_control hc hc' hX hH hB' hn' (le_refl 2)
    (d:=fun _ => (c:ℂ)) (differentiableOn_const _) (by
      intro u _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      linarith)
  have hg := error_control hc hc' hX hH hB' hn' (by linarith [Real.pi_le_four] : π/2 ≤ 2)
    (d:=secondOffset c (climb X n)) (sec_holo hc hc') (fun _ hu => sec_bound hc hc' hu)
  apply hT (climb X n) (by linarith [climb_large X n]) _ _ hf.1 hg.1 hf.2 hg.2
  · exact fun x hw => (bottom_errors hX hc h hb he hnear hn' hw).1
  · exact fun x hw => (bottom_errors hX hc h hb he hnear hn' hw).2
  · intro y hy hy' hy''
    rw [sub_sub_sub_cancel_left]
    exact separation hX hc hc' n hy hy' hy''

end Tetra

namespace Tetra
open Set

/-- A bounded nonconstant periodic phase has a positive shift whose
    increments lie strictly on opposite sides of some positive value. -/
theorem pick_orders (P : ℝ → ℝ)
    (hp : ∀ t : ℝ, 44 ≤ t → P (t + 1) = P t)
    (hn : ¬ ∃ c : ℝ, ∀ t : ℝ, 44 ≤ t → P t = c)
    (hb : ∃ M : ℝ, ∀ t : ℝ, 44 ≤ t → P t ≤ M) :
    ∃ a b t s : ℝ, 0 < a ∧ a < b ∧ 44 ≤ t ∧ 44 ≤ s ∧
      b < P (t+a) - P t + a ∧ P (s+a) - P s + a < b := by
  obtain ⟨t,u,ht,hu,hinc⟩ : ∃ t u : ℝ, 44 ≤ t ∧ 44 ≤ u ∧ P t < P u := by
    by_contra! h
    exact hn ⟨P 44, fun t ht => le_antisymm (h 44 t le_rfl ht) (h t 44 ht le_rfl)⟩
  have shift (n : ℕ) : P (u + n) = P u := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc, hp _ (by linarith [Nat.cast_nonneg (α := ℝ) n]), ih]
  obtain ⟨n,hnat⟩ := exists_nat_gt (t-u)
  let a := u + (n : ℝ) - t
  have ha : 0 < a := by unfold a; linarith
  have heq : P (t+a) = P u := by rw [show t+a = u+n by unfold a; ring, shift]
  obtain ⟨b,hab,hb'⟩ := exists_between (show a < P (t+a) - P t + a by linarith)
  let S := P '' Ici 44
  have hne : S.Nonempty := ⟨P t, t, ht, rfl⟩
  have hbd : BddAbove S := by
    obtain ⟨M,hm⟩ := hb
    refine ⟨M, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact hm x hx
  obtain ⟨_,⟨s,hs,rfl⟩,hnear⟩ := exists_lt_of_lt_csSup hne
    (show sSup S - (b-a) < sSup S by linarith)
  have hs' : 44 ≤ s := hs
  have htop : P (s+a) ≤ sSup S := le_csSup hbd
    ⟨s+a, show 44 ≤ s+a by linarith, rfl⟩
  exact ⟨a,b,t,s,ha,hab,ht,hs',hb',by linarith⟩

end Tetra

open Set Filter Topology
noncomputable section
namespace Tetra
def Tetration (q : ℝ) (F : ℝ → ℝ) : Prop :=
  F 0 = 1 ∧ StrictMonoOn F (Set.Ici 0) ∧
  (∀ t : ℝ, 0 ≤ t → AnalyticAt ℝ F t) ∧
  ∀ t : ℝ, 0 ≤ t → F (t+1) = Real.exp (q * F t)

end Tetra
end

open Set Filter Topology
noncomputable section
namespace Tetra

def towerPull (c : ℝ) : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => Real.log (towerPull c n (Real.exp x)) + c

variable {c x : ℝ}

theorem exp_above (hx : 10 ≤ x) : 10 ≤ Real.exp x :=
  by linarith [Real.add_one_le_exp x]

theorem params : 0 < -Real.log (Real.log 2) ∧ -Real.log (Real.log 2) < 1/2 := by
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  have hp : 0 < Real.log 2 := by linarith
  have hq : (Real.log 2)⁻¹ < 3/2 := by
    rw [inv_eq_one_div, div_lt_iff₀ hp]; linarith
  constructor
  · linarith [Real.log_le_sub_one_of_pos hp]
  · rw [← Real.log_inv]
    linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hp)]

theorem pullB (hc : 0 < c) (hu : c < 1/2) (n : ℕ) {x : ℝ} (hx : 10 ≤ x) :
    x ≤ towerPull c n x ∧ towerPull c n x ≤ x+1 := by
  induction n generalizing x with
  | zero => simp [towerPull]
  | succ n ih =>
    rw [towerPull]
    obtain ⟨lo,hi⟩ := ih (exp_above hx)
    have pos := Real.exp_pos x
    have yp := pos.trans_le lo
    have lb := Real.log_le_log pos lo
    rw [Real.log_exp] at lb
    have ub := Real.log_le_sub_one_of_pos (div_pos yp pos)
    rw [Real.log_div yp.ne' pos.ne',Real.log_exp] at ub
    have hq : towerPull c n (Real.exp x) / Real.exp x ≤ 3/2 := by
      rw [div_le_iff₀ pos]; linarith [exp_above hx]
    constructor <;> linarith

theorem pullMono (hc : 0 < c) (hu : c < 1/2) (hx : 10 ≤ x) :
    Monotone fun n => towerPull c n x := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing x with
  | zero => simp [towerPull, hc.le]
  | succ n ih =>
    change towerPull c (n+1) x ≤ towerPull c (n+2) x
    simp only [towerPull]
    exact add_le_add_left (Real.log_le_log
      ((Real.exp_pos x).trans_le (pullB hc hu n (exp_above hx)).1)
      (ih (exp_above hx))) _

def coord (c x : ℝ) := ⨆ n, towerPull c n x

theorem pullLim (hc : 0 < c) (hu : c < 1/2) (hx : 10 ≤ x) :
    Tendsto (fun n => towerPull c n x) atTop (𝓝 (coord c x)) := by
  apply tendsto_atTop_ciSup (pullMono hc hu hx)
  refine ⟨x+1, ?_⟩
  rintro _ ⟨n,rfl⟩
  exact (pullB hc hu n hx).2

theorem coordBounds (hc : 0 < c) (hu : c < 1/2) (hx : 10 ≤ x) :
    x ≤ coord c x ∧ coord c x ≤ x+1 :=
  ⟨le_of_tendsto_of_tendsto tendsto_const_nhds (pullLim hc hu hx)
      (Eventually.of_forall fun n => (pullB hc hu n hx).1),
   le_of_tendsto (pullLim hc hu hx) (Eventually.of_forall fun n => (pullB hc hu n hx).2)⟩

theorem coordEq (hc : 0 < c) (hu : c < 1/2) (hx : 10 ≤ x) :
    coord c x = Real.log (coord c (Real.exp x)) + c := by
  have lt := (Real.exp_pos x).trans_le (coordBounds hc hu (exp_above hx)).1
  have t1 := (pullLim hc hu hx).comp (tendsto_add_atTop_nat 1)
  have t2 := ((Real.continuousAt_log lt.ne').tendsto.comp
    (pullLim hc hu (exp_above hx))).add_const c
  exact tendsto_nhds_unique t1 t2

end Tetra
end

open Set Filter Topology
noncomputable section
namespace Tetra

structure Tower (d : ℝ) (F : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ F 0
  small : F 0 ≤ 1
  step : d < 1 / 2
  inc : StrictMonoOn F (Ici 0)
  an : ∀ t, 0 ≤ t → AnalyticAt ℝ F t
  eqn : ∀ t, 0 ≤ t → F (t+1) = Real.exp (F t - d)

theorem standard {F : ℝ → ℝ} (h : Tetration 1 F) : Tower 0 F := by
  refine ⟨by rw [h.1]; norm_num, h.1.le, by norm_num, h.2.1, h.2.2.1, ?_⟩
  intro t ht
  simpa using h.2.2.2 t ht

theorem rescaled {J : ℝ → ℝ} (h : Tetration (Real.log 2) J) :
    Tower (-Real.log (Real.log 2)) (fun t => Real.log 2 * J t) := by
  have hp : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨?_,?_,params.2,?_,?_,?_⟩
  · simpa [h.1] using hp.le
  · simp only [h.1,mul_one]; linarith [Real.log_two_lt_d9]
  · intro x hx y hy hxy
    exact mul_lt_mul_of_pos_left (h.2.1 hx hy hxy) hp
  · intro x hx
    exact analyticAt_const.mul (h.2.2.1 _ hx)
  · intro x hx
    simp only [h.2.2.2 x hx, sub_neg_eq_add, Real.exp_add, Real.exp_log hp, mul_comm]

variable {d : ℝ} {F : ℝ → ℝ}

theorem Tower.rise (h : Tower d F) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    F t + (n : ℝ)/2 ≤ F (t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, h.eqn _ (by positivity)]
    linarith [h.step, Real.add_one_le_exp (F (t+n)-d)]

theorem Tower.large (h : Tower d F) {t : ℝ} (ht : 44 ≤ t) :
    20 ≤ F t := by
  have h1 : 0+(44:ℕ) ≤ t := by simpa using ht
  have h2 := h.inc.monotoneOn (show (0:ℝ)+(44:ℕ) ∈ Ici (0:ℝ) by norm_num)
    (show t ∈ Ici 0 by exact le_trans (by norm_num) ht) h1
  have h3 := h.rise le_rfl 44
  norm_num at h2 h3
  linarith [h.nonneg]

theorem Tower.reaches (h : Tower d F) {x : ℝ} (hx : F 0 ≤ x) :
    ∃ t, 0 ≤ t ∧ F t = x := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*x)
  have hh := h.rise le_rfl n
  rw [zero_add] at hh
  have hnx : x ≤ F n := by linarith [h.nonneg]
  have cn : ContinuousOn F (Icc 0 n) :=
    fun t ht => (h.an _ ht.1).continuousAt.continuousWithinAt
  obtain ⟨t,ht,hx'⟩ := intermediate_value_Icc (by positivity) cn ⟨hx,hnx⟩
  exact ⟨t,ht.1,hx'⟩

def height (F : ℝ → ℝ) (y : ℝ) := Function.invFunOn F (Ici 0) y

theorem Tower.back (h : Tower d F) {x : ℝ} (hx : F 0 ≤ x) :
    0 ≤ height F x ∧ F (height F x) = x := by
  have hm : x ∈ F '' Ici 0 := h.reaches hx
  exact ⟨Function.invFunOn_mem hm, Function.invFunOn_eq hm⟩

theorem Tower.front (h : Tower d F) {t : ℝ} (ht : 0 ≤ t) : height F (F t) = t := by
  have hm := h.back (h.inc.monotoneOn (Set.self_mem_Ici) ht ht)
  exact h.inc.injOn hm.1 ht hm.2

theorem Tower.invinc (h : Tower d F) : StrictMonoOn (height F) (Ici (F 0)) := by
  intro x hx y hy hxy
  have h1 := h.back hx
  have h2 := h.back hy
  apply (h.inc.lt_iff_lt h1.1 h2.1).mp
  rwa [h1.2,h2.2]

theorem Tower.invcont (h : Tower d F) {x : ℝ} (hx : F 0 < x) :
    ContinuousAt (height F) x := by
  apply h.invinc.continuousAt_of_image_mem_nhds (Ici_mem_nhds hx)
  have hh : 0 < height F x := by
    have k := h.invinc (Set.self_mem_Ici) hx.le hx
    rwa [h.front le_rfl] at k
  apply Filter.mem_of_superset (Ici_mem_nhds hh)
  intro t ht
  exact ⟨F t,h.inc.monotoneOn (Set.self_mem_Ici) ht ht,h.front ht⟩
end Tetra
end

open Set Filter Topology
noncomputable section
namespace Tetra
variable {F K : ℝ → ℝ} {c t a : ℝ}
def phase (F K : ℝ → ℝ) (c t : ℝ) := height K (coord c (F t)) - t

theorem fStep (f : Tower 0 F) (ht : 0 ≤ t) : F (t+1) = Real.exp (F t) := by
  rw [f.eqn _ ht,sub_zero]

theorem phase_back (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ht : 44 ≤ t) :
    0 ≤ t + phase F K c t ∧ K (t + phase F K c t) = coord c (F t) := by
  unfold phase
  rw [show t+(height K (coord c (F t))-t) = height K (coord c (F t)) by ring]
  exact g.back (le_trans g.small <| le_trans (show 1 ≤ F t by linarith [f.large ht]) <|
    (coordBounds hc g.step (show 10 ≤ F t by linarith [f.large ht])).1)

theorem phase_period (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ht : 44 ≤ t) :
    phase F K c (t+1) = phase F K c t := by
  obtain ⟨hp,hk⟩ := phase_back f g hc ht
  have hh := coordEq hc g.step (show 10 ≤ F t by linarith [f.large ht])
  have he := (coordBounds hc g.step (exp_above (show 10 ≤ F t by linarith [f.large ht]))).1
  have pos := (Real.exp_pos _).trans_le he
  have aux : K (t + phase F K c t + 1) = coord c (F (t+1)) := by
    rw [g.eqn _ hp,hk,hh,add_sub_cancel_right,Real.exp_log pos,fStep f (by linarith)]
  unfold phase at *
  rw [← aux,g.front (by linarith)]
  ring

theorem phase_nat (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ht : 44 ≤ t) (n : ℕ) :
    phase F K c (t+n) = phase F K c t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,phase_period f g hc (by linarith [Nat.cast_nonneg (α := ℝ) n]),ih]

theorem phase_bdd (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) :
    ∃ M : ℝ, ∀ t : ℝ, 44 ≤ t → phase F K c t ≤ M := by
  refine ⟨phase F K c 46 + 2,?_⟩
  intro t ht
  let n := ⌊t-44⌋₊
  have nl : (n : ℝ) ≤ t-44 := Nat.floor_le (by linarith)
  have nu : t-44 < (n : ℝ)+1 := Nat.lt_floor_add_one _
  have fs : F t + 1 ≤ F (46+n) := by
    apply le_trans (Real.add_one_le_exp _)
    rw [← fStep f (by linarith)]
    exact f.inc.monotoneOn (show t+1 ∈ Ici (0:ℝ) by exact (by linarith : 0 ≤ t+1))
      (show 46+(n:ℝ) ∈ Ici (0:ℝ) by exact (by positivity : 0 ≤ 46+(n:ℝ))) (by linarith)
  have hnt : 44 ≤ 46+(n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hp,hb⟩ := phase_back f g hc ht
  obtain ⟨hp',hb'⟩ := phase_back f g hc hnt
  have hl : K (t+phase F K c t) ≤ K (46+n+phase F K c (46+n)) := by
    rw [hb,hb']
    exact ((coordBounds hc g.step (show 10 ≤ F t by linarith [f.large ht])).2.trans fs).trans
      (coordBounds hc g.step (show 10 ≤ F (46+n) by linarith [f.large hnt])).1
  have fi := (g.inc.le_iff_le hp hp').mp hl
  rw [phase_nat f g hc (show (44:ℝ) ≤ 46 by norm_num) n] at fi
  linarith

theorem phase_not_const (f : Tower 0 F) (g : Tower c K) (hc : 0 < c)
    (bad : ∀ X : ℝ, 20 ≤ X → ¬ AnalyticAt ℝ (coord c) X) :
    ¬ ∃ p : ℝ, ∀ t : ℝ, 44 ≤ t → phase F K c t = p := by
  rintro ⟨p,eq⟩
  obtain ⟨x,⟨l,r⟩,hd⟩ := exists_deriv_eq_slope F (show (44 : ℝ)<45 by norm_num)
    (fun y hy => (f.an _ (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => (f.an _ (by linarith [hy.1])).differentiableAt.differentiableWithinAt)
  have hdx : deriv F x ≠ 0 := by
    rw [hd]
    exact div_ne_zero (sub_ne_zero.mpr (f.inc (show (44:ℝ) ∈ Ici 0 by norm_num)
      (show (45:ℝ) ∈ Ici 0 by norm_num) (by norm_num)).ne') (by norm_num)
  apply bad (F x) (f.large l.le)
  apply (analyticAt_comp_iff_of_deriv_ne_zero (f.an x (by linarith)) hdx).mp
  have hpx := (phase_back f g hc l.le).1
  rw [eq x l.le] at hpx
  have he : AnalyticAt ℝ (fun y : ℝ => y+p) x := analyticAt_id.add analyticAt_const
  have hK : AnalyticAt ℝ K ((fun y : ℝ => y+p) x) := g.an _ hpx
  apply (AnalyticAt.comp (f := fun y : ℝ => y+p) (x := x) hK he).congr
  filter_upwards [Ici_mem_nhds l] with y hy
  change K (y+p) = coord c (F y)
  rw [← eq y hy]
  exact (phase_back f g hc hy).2

end Tetra
end

open Set Filter Topology
noncomputable section
namespace Tetra
variable {F K : ℝ → ℝ} {c t a : ℝ}

theorem height_shift (g : Tower c K) {y : ℝ} (hy : 0 < y)
    (h1 : K 0 ≤ Real.log y + c) :
    height K y = height K (Real.log y + c) + 1 := by
  obtain ⟨hp,he⟩ := g.back h1
  have hu : K (height K (Real.log y + c) + 1) = y := by
    rw [g.eqn _ hp, he, add_sub_cancel_right, Real.exp_log hy]
  have hh := g.front (show 0 ≤ height K (Real.log y + c) + 1 by linarith)
  rwa [hu] at hh

theorem pull_eq (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ht : 44 ≤ t)
    (n : ℕ) : height K (F (t+n)) = height K (towerPull c n (F t)) + n := by
  induction n generalizing t with
  | zero => simp [towerPull]
  | succ n ih =>
    have ht1 : 44 ≤ t+1 := by linarith
    have h1 : 10 ≤ F t := by linarith [f.large ht]
    have hy : 0 < towerPull c n (Real.exp (F t)) :=
      (Real.exp_pos _).trans_le (pullB hc g.step n (exp_above h1)).1
    have hh : K 0 ≤ towerPull c (n+1) (F t) :=
      g.small.trans ((show 1 ≤ F t by linarith).trans (pullB hc g.step _ h1).1)
    rw [towerPull] at hh
    rw [Nat.cast_succ,show t + ((n:ℝ)+1) = t+1+n by ring, ih ht1,
      fStep f (by linarith), height_shift g hy hh, towerPull]
    ring

theorem phase_limit (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ht : 44 ≤ t) :
    Tendsto (fun n : ℕ => height K (F (t+n)) - n) atTop (𝓝 (phase F K c t + t)) := by
  have h1 : 10 ≤ F t := by linarith [f.large ht]
  have h2 : K 0 < coord c (F t) :=
    lt_of_lt_of_le (by linarith [g.small]) (coordBounds hc g.step h1).1
  rw [phase,sub_add_cancel]
  refine ((g.invcont h2).tendsto.comp (pullLim hc g.step h1)).congr' ?_
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply,pull_eq f g hc ht,add_sub_cancel_right]

def delay (F K : ℝ → ℝ) (a t : ℝ) := height K (F (t+a)) - height K (F t)

theorem delay_limit (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ha : 0 < a) (ht : 44 ≤ t) :
    Tendsto (fun n : ℕ => delay F K a (t+n)) atTop
      (𝓝 (phase F K c (t+a) - phase F K c t + a)) := by
  have h1 := phase_limit f g hc (show 44 ≤ t+a by linarith)
  have h2 := phase_limit f g hc ht
  have h := h1.sub h2
  rw [show phase F K c (t+a)+(t+a)-(phase F K c t+t) =
      phase F K c (t+a)-phase F K c t+a by ring] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [delay]
  rw [show t+a+(n:ℝ) = t+n+a by ring]
  ring

theorem delay_cont (f : Tower 0 F) (g : Tower c K) (ha : 0 < a) (ht : 44 ≤ t) :
    ContinuousAt (delay F K a) t := by
  have aux (x : ℝ) (hx : 44 ≤ x) : ContinuousAt (height K ∘ F) x :=
    (g.invcont (show K 0 < F x by linarith [f.large hx,g.small])).comp (f.an x (by linarith)).continuousAt
  have shift : ContinuousAt (fun y : ℝ => y+a) t := continuousAt_id.add continuousAt_const
  exact (ContinuousAt.comp (f := fun y : ℝ => y+a) (x := t) (aux (t+a) (by linarith)) shift).sub (aux t ht)

end Tetra
end

open Set Filter Topology
noncomputable section
namespace Tetra

theorem large_cross {F K : ℝ → ℝ} {c a b t s : ℝ}
    (f : Tower 0 F) (g : Tower c K) (hc : 0 < c) (ha : 0 < a)
    (ht : 44 ≤ t) (hs : 44 ≤ s)
    (hup : b < phase F K c (t+a) - phase F K c t + a)
    (hdn : phase F K c (s+a) - phase F K c s + a < b) (M : ℝ) :
    ∃ u : ℝ, 44 ≤ u ∧ M < F u ∧ delay F K a u = b := by
  have up := (delay_limit f g hc ha ht).eventually (lt_mem_nhds hup)
  have dn := (delay_limit f g hc ha hs).eventually (gt_mem_nhds hdn)
  obtain ⟨k,hk⟩ := exists_nat_gt (2*M)
  obtain ⟨n,⟨hn,hn'⟩,hkn⟩ := ((up.and dn).and (eventually_ge_atTop k)).exists
  have hboth (x : ℝ) (hx : x ∈ uIcc (t+n) (s+n)) : 44+(n:ℝ) ≤ x :=
    (le_min (by linarith : 44+(n:ℝ) ≤ t+n) (by linarith : 44+(n:ℝ) ≤ s+n)).trans hx.1
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have cont : ContinuousOn (delay F K a) (uIcc (t+n) (s+n)) :=
    fun x hx => (delay_cont f g ha (by linarith [hboth x hx])).continuousWithinAt
  obtain ⟨u,hu,e⟩ := intermediate_value_uIcc cont
    (show b ∈ uIcc (delay F K a (t+n)) (delay F K a (s+n)) from
     ⟨le_trans (min_le_right _ _) (le_of_lt hn'), le_trans (le_of_lt hn) (le_max_left _ _)⟩)
  have big := hboth _ hu
  have lo := f.rise le_rfl k
  rw [zero_add] at lo
  have kn : (k:ℝ) ≤ (n:ℝ) := by exact_mod_cast hkn
  have fu := f.inc.monotoneOn (show (k:ℝ) ∈ Ici 0 by exact Nat.cast_nonneg (α := ℝ) k)
     (show u ∈ Ici 0 by exact (by linarith : 0 ≤ u)) (by linarith)
  exact ⟨u,by linarith,by linarith [f.nonneg],e⟩

theorem crossing (F J : ℝ → ℝ) (hF : Tetration 1 F) (hJ : Tetration (Real.log 2) J) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ M : ℝ, ∃ u v : ℝ,
      0 ≤ u ∧ 0 ≤ v ∧ M < F u ∧ F u = J v ∧ F (u+a) = J (v+b) := by
  let c := -Real.log (Real.log 2)
  let K := fun x : ℝ => Real.log 2 * J x
  have f := standard hF
  have g : Tower c K := rescaled hJ
  have hc : 0 < c := params.1
  have no (x : ℝ) (hx : 20 ≤ x) : ¬ AnalyticAt ℝ (coord c) x :=
    no_germ hc g.step (coord c) (fun _ hp => coordBounds hc g.step hp)
      (fun _ hp => coordEq hc g.step hp) hx
  obtain ⟨a,b,t,s,ha,hab,ht,hs,hup,hdn⟩ := pick_orders (phase F K c)
    (fun _ h => phase_period f g hc h) (phase_not_const f g hc no) (phase_bdd f g hc)
  refine ⟨a,b,ha,hab,?_⟩
  intro M
  obtain ⟨u,hu,hm,hd⟩ := large_cross f g hc ha ht hs hup hdn M
  let v := height K (F u)
  obtain ⟨hv,hkv⟩ := g.back (show K 0 ≤ F u by linarith [g.small,f.large hu])
  have hv0 : 0 ≤ v := hv
  have hvb : height K (F (u+a)) = v+b := by
    change height K (F (u+a)) - v = b at hd
    linarith
  have hkvb := (g.back (show K 0 ≤ F (u+a) by
    linarith [g.small,f.large (show 44 ≤ u+a by linarith)])).2
  rw [hvb] at hkvb
  have e (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : K y = F x) :
      F (x+1) = J (y+1) := by
    rw [fStep f hx,hJ.2.2.2 y hy,← h]
  refine ⟨u+1,v+1,by linarith,by linarith,?_,e u v (by linarith) hv0 hkv,?_⟩
  · rw [fStep f (by linarith)]
    linarith [Real.add_one_le_exp (F u)]
  · rw [show u+1+a = u+a+1 by ring,show v+1+b = v+b+1 by ring]
    exact e (u+a) (v+b) (by linarith) (by linarith) hkvb

end Tetra
end

namespace TetraExact
open Complex Set

theorem real_values {q : ℝ} {F : ℂ → ℂ} (h : Standard q F) {t : ℝ} (ht : 0 ≤ t) :
    ((F t).re : ℂ) = F t := by
  have hm : (t:ℂ) ∈ domain := Or.inl (by rw [Complex.ofReal_re]; linarith)
  exact Complex.conj_eq_iff_re.mp ((h.2.2.1 _ hm).symm.trans
    (congrArg F (Complex.conj_ofReal t)))

theorem real_branch {q : ℝ} {F : ℂ → ℂ} {A : ℝ → ℝ} (hq : 0 < q) (h : Standard q F)
    (hi : InverseHeight F A) :
    Tetra.Tetration q (fun t : ℝ => (F t).re) := by
  let f := fun t : ℝ => (F t).re
  have h0 : f 0 = 1 := by simp [f, h.1]
  have ha (t : ℝ) (ht : 0 ≤ t) : AnalyticAt ℝ f t := by
    have hm : (t:ℂ) ∈ domain := Or.inl (by rw [Complex.ofReal_re]; linarith)
    have hh : AnalyticAt ℝ F (ofRealCLM t) := (h.2.1 _ hm).restrictScalars
    exact (reCLM.analyticAt _).comp (hh.comp (ofRealCLM.analyticAt t))
  have he (t : ℝ) (ht : 0 ≤ t) : f (t+1) = Real.exp (q * f t) := by
    have hm : (t:ℂ) ∈ domain := Or.inl (by rw [Complex.ofReal_re]; linarith)
    unfold f
    rw [Complex.ofReal_add, Complex.ofReal_one, h.2.2.2.1 _ hm,
      ← real_values h ht, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    simp
  refine ⟨h0, ?_, ha, he⟩
  intro x hx y hy hxy
  have hc : ContinuousOn f (Icc 0 (max y 1)) :=
    fun t ht => (ha t ht.1).continuousAt.continuousWithinAt
  have hinj : InjOn f (Icc 0 (max y 1)) := by
    intro t ht u hu eq
    exact (hi t ht.1).symm.trans ((congrArg A eq).trans (hi u hu.1))
  rcases hc.strictMonoOn_of_injOn_Icc' (by linarith [le_max_right y 1]) hinj with hmon|hanti
  · exact hmon ⟨hx,hxy.le.trans (le_max_left _ _)⟩ ⟨hy,le_max_left _ _⟩ hxy
  · have hlt := hanti (show (0:ℝ) ∈ Icc 0 (max y 1) from ⟨le_rfl, by linarith [le_max_right y 1]⟩)
      (show (1:ℝ) ∈ Icc 0 (max y 1) from ⟨zero_le_one, le_max_right _ _⟩) zero_lt_one
    have h1 := he 0 le_rfl
    rw [zero_add, h0, mul_one] at h1
    linarith [Real.add_one_le_exp q]

theorem crossing : ∀ (F G : ℂ → ℂ) (A B : ℝ → ℝ),
    Standard 1 F → Standard (Real.log 2) G → InverseHeight F A → InverseHeight G B →
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ ∀ M : ℝ, ∃ x : ℝ,
      M < x ∧ 1 ≤ x ∧ F ((A x + a : ℝ) : ℂ) = G ((B x + b : ℝ) : ℂ) := by
  intro F G A B hF hG hA hB
  have hf := real_branch zero_lt_one hF hA
  have hg := real_branch (Real.log_pos (by norm_num)) hG hB
  obtain ⟨a,b,ha,hab,h⟩ := Tetra.crossing _ _ hf hg
  refine ⟨a,b,ha,ha.trans hab,hab.ne,?_⟩
  intro M
  obtain ⟨u,v,hu,hv,hM,hx,hy⟩ := h (max M 1)
  have hb : B (F u).re = v := (congrArg B hx).trans (hB v hv)
  obtain ⟨hM,h1⟩ := max_lt_iff.mp hM
  refine ⟨(F u).re,hM,h1.le,?_⟩
  rw [hA u hu,hb]
  exact (real_values hF (show 0 ≤ u+a by linarith)).symm.trans
    ((congrArg Complex.ofReal hy).trans (real_values hG (show 0 ≤ v+b by linarith)))

end TetraExact

theorem OMA.solution : type_of% @OMA.S_mo_281619.main := by
  exact TetraExact.crossing
