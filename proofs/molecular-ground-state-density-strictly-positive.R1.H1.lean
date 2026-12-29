import OMAReductions.R_molecular_ground_state_density_strictly_positive_R1
import Mathlib

-- Step molecular-ground-state-density-strictly-positive.R1.H1: hypothesis H1 of reduction molecular-ground-state-density-strictly-positive.R1
-- Credit: @djinyus
-- The Coulomb form bound for smooth functions of compact support is copied from an accepted proof by @derek1403,
-- the mollifier lemmas from two others. New here: the bound for functions with weak derivatives in L2, by
-- mollification, a cutoff and Fatou's lemma.

section Attraction

open MeasureTheory Filter Topology
open OMA.S_molecular_ground_state_density_strictly_positive (E3)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/fewest-protons-nonconvex-electron-energies.R1.H2.R1.H1.lean#L14-L238 (via LTS Wiki)
namespace FewestProtonsLocal

variable {N : ℕ}

/-- Moving electron `i` in direction `a`. -/
noncomputable def dir (i : Fin N) (a : Fin 3) : Fin N → E3 :=
  Pi.single i (EuclideanSpace.single a (1 : ℝ))

noncomputable def w (i : Fin N) (c : (Fin N → E3) → E3) (d : ℝ) (x : Fin N → E3) : ℝ :=
  Real.sqrt (‖x i - c x‖ ^ 2 + d)

lemma w_pos (i : Fin N) (c : (Fin N → E3) → E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) : 0 < w i c d x :=
  Real.sqrt_pos.mpr (by positivity)

lemma w_sq (i : Fin N) (c : (Fin N → E3) → E3) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    w i c d x ^ 2 = ‖x i - c x‖ ^ 2 + d := Real.sq_sqrt (by positivity)

lemma w_cont (i : Fin N) {c : (Fin N → E3) → E3} (cc : Continuous c) (d : ℝ) : Continuous (w i c d) := by
  unfold w; fun_prop

lemma sum_coord (i : Fin N) (c : (Fin N → E3) → E3) (x : Fin N → E3) :
    ∑ a : Fin 3, (x i a - c x a) ^ 2 = ‖x i - c x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

lemma line_field (i : Fin N) (a : Fin 3) (c : (Fin N → E3) → E3)
    (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {d : ℝ} (hd : 0 < d) (x : Fin N → E3) :
    HasLineDerivAt ℝ (fun x : Fin N → E3 => (x i a - c x a) * (w i c d x)⁻¹)
      ((w i c d x)⁻¹ - (x i a - c x a) ^ 2 * (w i c d x)⁻¹ ^ 3) x (dir i a) := by
  have line (t : ℝ) : ‖(x + t • dir i a) i - c (x + t • dir i a)‖ ^ 2 =
      ‖x i - c x‖ ^ 2 + (2 * (x i a - c x a) * t + t ^ 2) := by
    rw [ci, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    fin_cases a <;> simp [dir, Fin.sum_univ_three] <;> ring
  have coord (t : ℝ) : (x + t • dir i a) i a - c (x + t • dir i a) a = (x i a - c x a) + t := by
    rw [ci]; simp [dir]; ring
  unfold HasLineDerivAt w
  simp only [line, coord]
  set p := x i a - c x a
  set q := ‖x i - c x‖ ^ 2
  have q0 : 0 < q + d := by positivity
  have h1 : HasDerivAt (fun t : ℝ => q + (2 * p * t + t ^ 2) + d) (2 * p) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (2 * p)).add
      ((hasDerivAt_id (0 : ℝ)).pow 2)).const_add q).add_const d
    refine h.congr_deriv ?_
    simp
  have h2 := h1.sqrt (by simpa using q0.ne')
  have s0 : Real.sqrt (q + d) ≠ 0 := (Real.sqrt_pos.mpr q0).ne'
  have h3 := h2.inv (by simpa using s0)
  have h4 := ((hasDerivAt_id (0 : ℝ)).const_add p).mul h3
  refine h4.congr_deriv ?_
  simp only [Pi.inv_apply, id, mul_zero, zero_pow two_ne_zero, add_zero]
  field_simp
  ring

section
variable {f : (Fin N → E3) → ℂ}

lemma grad_cont (hf : ContDiff ℝ 1 f) (v : Fin N → E3) : Continuous fun x => fderiv ℝ f x v :=
  (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

lemma int_sq (hf : Continuous f) (hc : HasCompactSupport f) : Integrable fun x => ‖f x‖ ^ 2 := by
  have h1 : Continuous fun x => ‖f x‖ ^ 2 := hf.norm.pow 2
  have h2 : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact h1.integrable_of_hasCompactSupport h2

lemma int_grad (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) :
    Integrable fun x => ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 :=
  integrable_finsetSum _ fun a _ => int_sq (grad_cont hf _) (hc.fderiv_apply (𝕜 := ℝ) _)

/-- The bound with regularised distance. -/
lemma regular (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    ∫ x, 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹) ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  have wi : Continuous fun x => (w i c d x)⁻¹ :=
    (w_cont i cc d).inv₀ fun x => (w_pos i c hd x).ne'
  have xc (a : Fin 3) : Continuous fun x : Fin N → E3 => x i a - c x a := by fun_prop
  have gc : Continuous fun x => ‖f x‖ ^ 2 := hf.continuous.norm.pow 2
  have gs : HasCompactSupport fun x => ‖f x‖ ^ 2 :=
    hc.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  let G (a : Fin 3) (x : Fin N → E3) : ℝ := (x i a - c x a) * (w i c d x)⁻¹
  let G' (a : Fin 3) (x : Fin N → E3) : ℝ :=
    (w i c d x)⁻¹ - (x i a - c x a) ^ 2 * (w i c d x)⁻¹ ^ 3
  let g' (a : Fin 3) (x : Fin N → E3) : ℝ := 2 * inner ℝ (f x) (fderiv ℝ f x (dir i a))
  have Gc a : Continuous (G a) := (xc a).mul wi
  have Gc' a : Continuous (G' a) := wi.sub (((xc a).pow 2).mul (wi.pow 3))
  have gc' a : Continuous (g' a) :=
    continuous_const.mul (hf.continuous.inner (grad_cont hf _))
  have gs' a : HasCompactSupport (g' a) := by
    refine hc.mono fun x hx h => hx ?_
    simp [g', h]
  have I1 a : Integrable fun x => G' a x * ‖f x‖ ^ 2 :=
    ((Gc' a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have I2 a : Integrable fun x => G a x * g' a x :=
    ((Gc a).mul (gc' a)).integrable_of_hasCompactSupport (gs' a).mul_left
  have I2n a : Integrable fun x => -(G a x * g' a x) := (I2 a).neg
  have I3 a : Integrable fun x => G a x * ‖f x‖ ^ 2 :=
    ((Gc a).mul gc).integrable_of_hasCompactSupport gs.mul_left
  have parts a : ∫ x, G a x * g' a x = -∫ x, G' a x * ‖f x‖ ^ 2 := by
    refine integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (v := dir i a)
      (B := ContinuousLinearMap.mul ℝ ℝ) (I1 a) (I2 a) (I3 a)
      (fun x _ => line_field i a c ci hd x) (fun x _ => ?_)
    have h := ((hf.differentiable (by norm_num) x).hasFDerivAt.norm_sq).hasLineDerivAt (dir i a)
    convert h using 1
    simp [g']
    ring
  have Iw : Integrable fun x => 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹) :=
    ((gc.mul wi).integrable_of_hasCompactSupport gs.mul_right).const_mul 2
  calc ∫ x, 2 * (‖f x‖ ^ 2 * (w i c d x)⁻¹)
      ≤ ∫ x, ∑ a : Fin 3, G' a x * ‖f x‖ ^ 2 := by
        refine integral_mono Iw (integrable_finsetSum _ fun a _ => I1 a) fun x => ?_
        have wp := w_pos i c hd x
        have ws := w_sq i c hd x
        have sc := sum_coord i c x
        have key : 2 * (w i c d x)⁻¹ ≤ ∑ a : Fin 3, G' a x := by
          simp only [G', Finset.sum_sub_distrib, ← Finset.sum_mul, sc]
          have : ‖x i - c x‖ ^ 2 * (w i c d x)⁻¹ ^ 3 ≤ (w i c d x)⁻¹ := by
            have h : ‖x i - c x‖ ^ 2 ≤ w i c d x ^ 2 := by linarith
            calc _ ≤ w i c d x ^ 2 * (w i c d x)⁻¹ ^ 3 := by gcongr
              _ = _ := by field_simp
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          linarith
        dsimp only
        rw [← Finset.sum_mul]
        nlinarith [mul_le_mul_of_nonneg_right key (sq_nonneg ‖f x‖)]
    _ = ∫ x, ∑ a : Fin 3, -(G a x * g' a x) := by
        rw [integral_finsetSum _ fun a _ => I1 a, integral_finsetSum _ fun a _ => I2n a]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [integral_neg, parts a, neg_neg]
    _ ≤ ∫ x, (e * (∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ‖f x‖ ^ 2) := by
        refine integral_mono (integrable_finsetSum _ fun a _ => I2n a)
          (((int_grad hf hc i).const_mul e).add ((int_sq hf.continuous hc).const_mul e⁻¹))
          fun x => ?_
        have wp := w_pos i c hd x
        have ws := w_sq i c hd x
        have sc := sum_coord i c x
        have each (a : Fin 3) : -(G a x * g' a x) ≤
            e * ‖fderiv ℝ f x (dir i a)‖ ^ 2 + e⁻¹ * ‖f x‖ ^ 2 * G a x ^ 2 := by
          have cs := abs_real_inner_le_norm (f x) (fderiv ℝ f x (dir i a))
          set A := ‖f x‖
          set B := ‖fderiv ℝ f x (dir i a)‖
          have h1 : -(G a x * g' a x) ≤ 2 * (|G a x| * (A * B)) := by
            calc _ ≤ |G a x * g' a x| := neg_le_abs _
              _ = 2 * (|G a x| * |inner ℝ (f x) (fderiv ℝ f x (dir i a))|) := by
                simp only [g', abs_mul, abs_two]; ring
              _ ≤ _ := by gcongr
          have h2 : 0 ≤ e⁻¹ * (e * B - |G a x| * A) ^ 2 := by positivity
          have h3 : e⁻¹ * (e * B - |G a x| * A) ^ 2 =
              e * B ^ 2 - 2 * (|G a x| * (A * B)) + e⁻¹ * A ^ 2 * |G a x| ^ 2 := by
            field_simp; ring
          rw [sq_abs] at h3
          linarith
        have total : ∑ a : Fin 3, G a x ^ 2 ≤ 1 := by
          simp only [G, mul_pow, ← Finset.sum_mul, sc]
          rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
        calc _ ≤ ∑ a : Fin 3, (e * ‖fderiv ℝ f x (dir i a)‖ ^ 2 + e⁻¹ * ‖f x‖ ^ 2 * G a x ^ 2) :=
              Finset.sum_le_sum fun a _ => each a
          _ = e * (∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) +
              e⁻¹ * ‖f x‖ ^ 2 * ∑ a : Fin 3, G a x ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          _ ≤ _ := by
            have := mul_le_mul_of_nonneg_left total (show 0 ≤ e⁻¹ * ‖f x‖ ^ 2 by positivity)
            linarith
    _ = _ := by
        rw [integral_add ((int_grad hf hc i).const_mul e)
          ((int_sq hf.continuous hc).const_mul e⁻¹), integral_const_mul, integral_const_mul]

/-- The attraction to one nucleus is integrable and controlled by the kinetic energy. -/
lemma attraction (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (i : Fin N) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) {e : ℝ} (he : 0 < e) :
    (Integrable fun x => ‖f x‖ ^ 2 / dist (x i) (c x)) ∧
    2 * ∫ x, ‖f x‖ ^ 2 / dist (x i) (c x) ≤
      e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2 := by
  set K := e * (∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2) + e⁻¹ * ∫ x, ‖f x‖ ^ 2
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have dp n : 0 < d n := by positivity
  let F (n : ℕ) (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 * (w i c (d n) x)⁻¹)
  let L (x : Fin N → E3) : ℝ := 2 * (‖f x‖ ^ 2 / dist (x i) (c x))
  have Fn n x : 0 ≤ F n x := by
    have := w_pos i c (dp n) x
    positivity
  have Ln x : 0 ≤ L x := by positivity
  have Fc n : Continuous (F n) := continuous_const.mul ((hf.continuous.norm.pow 2).mul
    ((w_cont i cc (d n)).inv₀ fun x => (w_pos i c (dp n) x).ne'))
  have Fi n : Integrable (F n) := (Fc n).integrable_of_hasCompactSupport
    (hc.mono fun x hx h => hx (by simp [F, h]))
  have K0 : 0 ≤ K := (integral_nonneg (Fn 0)).trans (regular hf hc i c cc ci (dp 0) he)
  have Lm : Measurable L := by
    have h1 : Measurable fun x => ‖f x‖ ^ 2 := (hf.continuous.norm.pow 2).measurable
    have h2 : Measurable fun x : Fin N → E3 => dist (x i) (c x) :=
      ((continuous_apply i).dist cc).measurable
    exact (h1.div h2).const_mul 2
  have bound : ∫⁻ x, ENNReal.ofReal (L x) ≤ ENNReal.ofReal K := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop := by
          refine lintegral_mono fun x => ?_
          by_cases h0 : dist (x i) (c x) = 0
          · simp [L, h0]
          · refine (Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)).ge
            have h1 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have h2 : Tendsto (fun n => w i c (d n) x) atTop (𝓝 (dist (x i) (c x))) := by
              have h3 := (h1.const_add (‖x i - c x‖ ^ 2)).sqrt
              rw [add_zero, Real.sqrt_sq (norm_nonneg _), ← dist_eq_norm] at h3
              exact h3
            exact ((h2.inv₀ h0).const_mul _).const_mul _
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x)) atTop :=
          lintegral_liminf_le fun n => (Fc n).measurable.ennreal_ofReal
      _ ≤ liminf (fun _ : ℕ => ENNReal.ofReal K) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (Fi n) (Eventually.of_forall (Fn n))]
          exact ENNReal.ofReal_le_ofReal (regular hf hc i c cc ci (dp n) he)
      _ = _ := liminf_const _
  have Li : Integrable L := ⟨Lm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall Ln)).mpr
      (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  constructor
  · have := Li.const_mul (1 / 2)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [L]; ring
  · rw [← integral_const_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal Li (Eventually.of_forall Ln)] at bound
    exact (ENNReal.ofReal_le_ofReal_iff K0).mp bound

end
end FewestProtonsLocal
end Attraction

open OMA.S_molecular_ground_state_density_strictly_positive (E3)

namespace SobolevStep

open MeasureTheory Filter Topology Set Metric ContinuousLinearMap Module
open scoped ENNReal NNReal ContDiff Convolution

section WeakDeriv

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/arxiv-2003.10731.lean#L903-L986 (via LTS Wiki)
/-- `g` is the weak derivative of `f` in the direction `v` on the set `U`. -/
def IsWeakDerivOn (μ : Measure V) (U : Set V) (v : V) (f g : V → ℝ) : Prop :=
  ∀ φ : V → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ z, f z * fderiv ℝ φ z v ∂μ = -∫ z, g z * φ z ∂μ

theorem IsWeakDerivOn.mono {U U' : Set V} {v : V} {f g : V → ℝ} (h : IsWeakDerivOn μ U v f g)
    (hU : U' ⊆ U) : IsWeakDerivOn μ U' v f g :=
  fun φ hφ hφc hφU => h φ hφ hφc (hφU.trans hU)

theorem contDiff_one_of_top {f : V → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ 1 f := by
  exact h.of_le (by simp)

/-!  The reflected bump `t ↦ ρ (x - t)` as a test function -/

theorem contDiff_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    ContDiff ℝ ∞ (fun t => φ.normed μ (x - t)) :=
  (φ.contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)

theorem support_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    Function.support (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut := by
  intro t ht
  have h1 : x - t ∈ Function.support (φ.normed μ) := ht
  rw [φ.support_normed_eq, mem_ball_zero_iff] at h1
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
  exact h1.le

theorem tsupport_reflect_normed_subset (φ : ContDiffBump (0 : V)) (x : V) :
    tsupport (fun t => φ.normed μ (x - t)) ⊆ closedBall x φ.rOut :=
  closure_minimal (support_reflect_normed_subset φ x) isClosed_closedBall

theorem hasCompactSupport_reflect_normed (φ : ContDiffBump (0 : V)) (x : V) :
    HasCompactSupport (fun t => φ.normed μ (x - t)) :=
  (isCompact_closedBall x φ.rOut).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_reflect_normed_subset φ x)

theorem fderiv_reflect_normed (φ : ContDiffBump (0 : V)) (x z v : V) :
    fderiv ℝ (fun t => φ.normed μ (x - t)) z v = -(fderiv ℝ (φ.normed μ) (x - z) v) := by
  have hρ : HasFDerivAt (φ.normed μ) (fderiv ℝ (φ.normed μ) (x - z)) (x - z) :=
    ((contDiff_one_of_top (φ.contDiff_normed (n := ⊤))).differentiable_one (x - z)).hasFDerivAt
  have hs : HasFDerivAt (fun t : V => x - t) (-(ContinuousLinearMap.id ℝ V)) z :=
    (hasFDerivAt_id z).const_sub x
  have hc := hρ.comp z hs
  have he : fderiv ℝ (fun t => φ.normed μ (x - t)) z
      = (fderiv ℝ (φ.normed μ) (x - z)).comp (-(ContinuousLinearMap.id ℝ V)) := hc.fderiv
  rw [he]
  simp

/-!  Derivative of a mollification -/

theorem fderiv_normed_convolution_apply (φ : ContDiffBump (0 : V)) {f : V → ℝ}
    (hf : LocallyIntegrable f μ) (x v : V) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v
      = ∫ t, fderiv ℝ (φ.normed μ) (x - t) v * f t ∂μ := by
  have hc1 : ContDiff ℝ 1 (φ.normed μ) := contDiff_one_of_top (φ.contDiff_normed (n := ⊤))
  have h := φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf hc1 x
  have e : (f ⋆[(lsmul ℝ ℝ).flip, μ] φ.normed μ) = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) := by
    rw [convolution_flip]
  rw [e] at h
  rw [h.fderiv, convolution_precompR_apply _ hf (φ.hasCompactSupport_normed.fderiv ℝ)
    (hc1.continuous_fderiv one_ne_zero)]
  rfl

/-- The derivative of the mollification of `f` is the mollification of the weak derivative. -/
theorem fderiv_normed_convolution_eq_of_weakDeriv (φ : ContDiffBump (0 : V)) {U : Set V} {v : V}
    {f g : V → ℝ} (hf : LocallyIntegrable f μ) (hw : IsWeakDerivOn μ U v f g) {x : V}
    (hx : closedBall x φ.rOut ⊆ U) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] f) x v = (φ.normed μ ⋆[lsmul ℝ ℝ, μ] g) x := by
  have hψ : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, g z * φ.normed μ (x - z) ∂μ :=
    hw (fun t => φ.normed μ (x - t)) (contDiff_reflect_normed φ x)
      (hasCompactSupport_reflect_normed φ x) ((tsupport_reflect_normed_subset φ x).trans hx)
  have q1 : ∀ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v
      = -(fderiv ℝ (φ.normed μ) (x - z) v * f z) := fun z => by
    rw [fderiv_reflect_normed φ x z v]
    ring
  have e1 : ∫ z, f z * fderiv ℝ (fun t => φ.normed μ (x - t)) z v ∂μ
      = -∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ :=
    (integral_congr_ae (Eventually.of_forall q1)).trans (integral_neg _)
  have e2 : ∫ z, fderiv ℝ (φ.normed μ) (x - z) v * f z ∂μ
      = ∫ z, g z * φ.normed μ (x - z) ∂μ := neg_inj.mp (e1.symm.trans hψ)
  have q2 : ∀ z, g z * φ.normed μ (x - z) = φ.normed μ (x - z) • g z := fun z => mul_comm _ _
  rw [fderiv_normed_convolution_apply φ hf x v, convolution_lsmul_swap, e2]
  exact integral_congr_ae (Eventually.of_forall q2)

end WeakDeriv

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V]
  [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure] [(volume : Measure V).IsNegInvariant]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55d76a17593f3d8b183d9bef67218a78d8fb6c55/proofs/mo-152672.lean#L183-L296 (via LTS Wiki)
private lemma lintegral_enorm_normed (φ : ContDiffBump (0 : V)) :
    ∫⁻ x, ‖φ.normed volume x‖ₑ = 1 := by
  have heq : (fun x => ‖φ.normed volume x‖ₑ) = fun x => ENNReal.ofReal (φ.normed volume x) := by
    funext x
    rw [Real.enorm_eq_ofReal (φ.nonneg_normed x)]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal φ.integrable_normed
    (Eventually.of_forall φ.nonneg_normed), φ.integral_normed, ENNReal.ofReal_one]

private lemma eLpNorm_normed_convolution_le (φ : ContDiffBump (0 : V))
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤) {h : V → ℝ} (hh : MemLp h p volume) :
    eLpNorm (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) p volume ≤
      eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hpR_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hpR_ge : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hp_top hp1
  let h0 : V → ℝ := hh.aestronglyMeasurable.mk h
  have hh0_ae : h =ᵐ[volume] h0 := hh.aestronglyMeasurable.ae_eq_mk
  have hh0_meas : Measurable h0 := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hconv_eq : ∀ x : V,
      (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x =
        (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x := by
    intro x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae ?_
    have hshift : (fun y => h (x - y)) =ᵐ[volume] fun y => h0 (x - y) :=
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae_eq_comp hh0_ae
    filter_upwards [hshift] with y hy
    rw [hy]
  rw [eLpNorm_congr_ae (Eventually.of_forall hconv_eq), eLpNorm_congr_ae hh0_ae]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp_top]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hφ_meas : Measurable (φ.normed volume) := φ.continuous_normed.measurable
  have hφ_lint : ∫⁻ y, ‖φ.normed volume y‖ₑ = 1 := lintegral_enorm_normed φ
  have hpt : ∀ x : V,
      ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
    intro x
    have h1 : ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ≤
        ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ := by
      simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      refine lintegral_congr fun y => ?_
      rw [enorm_mul]
    calc ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
        ≤ (∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ) ^ p.toReal := by gcongr
      _ ≤ ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
          rcases eq_or_lt_of_le hpR_ge with hp_eq | hp_gt
          · simp [← hp_eq]
          · have hconj : p.toReal.HolderConjugate p.toReal.conjExponent :=
              Real.HolderConjugate.conjExponent hp_gt
            set q := p.toReal.conjExponent
            have hq_pos : 0 < q := hconj.symm.pos
            have hinv_add : 1 / p.toReal + 1 / q = 1 := by
              simpa [one_div] using hconj.inv_add_inv_eq_one
            have hsplit : ∀ y,
                ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ =
                  (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    (‖φ.normed volume y‖ₑ ^ (1 / q)) := by
              intro y
              rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg (1 / p.toReal) (1 / q)
                (by positivity) (by positivity), hinv_add, ENNReal.rpow_one]
            simp_rw [hsplit]
            have hf_meas : AEMeasurable
                (fun y => ‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) volume :=
              ((hφ_meas.enorm.pow_const _).mul
                ((hh0_meas.comp (measurable_const.sub measurable_id)).enorm)).aemeasurable
            have hg_meas : AEMeasurable (fun y => ‖φ.normed volume y‖ₑ ^ (1 / q)) volume :=
              (hφ_meas.enorm.pow_const _).aemeasurable
            have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj hf_meas hg_meas
            have hq_term : (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q) ^ (1 / q) = 1 := by
              have hpow : ∀ y, (‖φ.normed volume y‖ₑ ^ (1 / q)) ^ q = ‖φ.normed volume y‖ₑ := by
                intro y
                rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hq_pos), ENNReal.rpow_one]
              simp_rw [hpow]
              rw [hφ_lint, ENNReal.one_rpow]
            have hp_term : ∀ y,
                (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) ^ p.toReal =
                  ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
              intro y
              rw [ENNReal.mul_rpow_of_nonneg _ _ hpR_pos.le, ← ENNReal.rpow_mul,
                one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
            simp_rw [hp_term] at hhol
            rw [hq_term, mul_one] at hhol
            calc (∫⁻ y, (‖φ.normed volume y‖ₑ ^ (1 / p.toReal) * ‖h0 (x - y)‖ₑ) *
                    ‖φ.normed volume y‖ₑ ^ (1 / q)) ^ p.toReal
                ≤ ((∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal) ^
                    (1 / p.toReal)) ^ p.toReal :=
                  ENNReal.rpow_le_rpow hhol hpR_pos.le
              _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal := by
                  rw [← ENNReal.rpow_mul, one_div_mul_cancel (ne_of_gt hpR_pos), ENNReal.rpow_one]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x y : V => ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal)
      (volume.prod volume) := by
    refine Measurable.aemeasurable ?_
    exact (hφ_meas.comp measurable_snd).enorm.mul
      (((hh0_meas.comp (measurable_fst.sub measurable_snd)).enorm).pow_const _)
  calc ∫⁻ x, ‖(φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h0) x‖ₑ ^ p.toReal
      ≤ ∫⁻ x, ∫⁻ y, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_mono hpt
    _ = ∫⁻ y, ∫⁻ x, ‖φ.normed volume y‖ₑ * ‖h0 (x - y)‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hmeas_prod
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 (x - y)‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => lintegral_const_mul _ ?_
        exact ((hh0_meas.comp (measurable_id.sub measurable_const)).enorm).pow_const _
    _ = ∫⁻ y, ‖φ.normed volume y‖ₑ * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by
        refine lintegral_congr fun y => ?_
        congr 1
        exact lintegral_sub_right_eq_self (fun x => ‖h0 x‖ₑ ^ p.toReal) y
    _ = (∫⁻ y, ‖φ.normed volume y‖ₑ) * ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal :=
        lintegral_mul_const _ hφ_meas.enorm
    _ = ∫⁻ x, ‖h0 x‖ₑ ^ p.toReal := by rw [hφ_lint, one_mul]

lemma sq_int_le {f g : V → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (h : eLpNorm f 2 volume ≤ eLpNorm g 2 volume) : ∫ x, f x ^ 2 ≤ ∫ x, g x ^ 2 := by
  have e : ∀ {k : V → ℝ}, MemLp k 2 volume → eLpNorm k 2 volume = ENNReal.ofReal ((∫ x, k x ^ 2) ^ (2⁻¹ : ℝ)) := by
    intro k hk
    rw [hk.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp [Real.rpow_two]
  rw [e hf, e hg] at h
  have a0 : 0 ≤ ∫ x, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have b0 : 0 ≤ ∫ x, g x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  exact (Real.rpow_le_rpow_iff a0 b0 (by norm_num)).mp ((ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg b0 _)).mp h)

end General

instance instNegInvariantConfig (N : ℕ) : (volume : Measure (Fin N → E3)).IsNegInvariant := Measure.pi.isNegInvariant _

open FewestProtonsLocal in
/-- The Coulomb singularity is integrable against the square of a function with weak derivatives in `L²`. -/
theorem coulomb_sq {N : ℕ} {u : (Fin N → E3) → ℝ} {i : Fin N} {G : Fin 3 → (Fin N → E3) → ℝ}
    (hu : MemLp u 2 volume) (hG : ∀ a, MemLp (G a) 2 volume)
    (hw : ∀ a, IsWeakDerivOn volume univ (dir i a) u (G a)) (c : (Fin N → E3) → E3)
    (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • dir i a) = c x) :
    Integrable (fun x => u x ^ 2 / dist (x i) (c x)) volume := by
  have hul : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  let φ : ℕ → ContDiffBump (0 : Fin N → E3) := fun n =>
    ⟨1 / ((n : ℝ) + 1), 2 / ((n : ℝ) + 1), by positivity, by gcongr; norm_num⟩
  let χ : ContDiffBump (0 : Fin N → E3) := ⟨1, 2, one_pos, by norm_num⟩
  have hχ1 : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, ‖fderiv ℝ χ x‖ ≤ C :=
    (hχ1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let w : ℕ → (Fin N → E3) → ℝ := fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] u
  let r : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have r0 : ∀ n, 0 ≤ r n := fun n => by positivity
  have r1 : ∀ n, r n ≤ 1 := fun n => inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let v : ℕ → (Fin N → E3) → ℝ := fun n x => χ (r n • x) * w n x
  have hw1 : ∀ n, ContDiff ℝ 1 (w n) := fun n =>
    ((φ n).hasCompactSupport_normed).contDiff_convolution_left (lsmul ℝ ℝ) ((φ n).contDiff_normed (n := 1)) hul
  have hc1 : ∀ n, ContDiff ℝ 1 fun x : Fin N → E3 => χ (r n • x) := fun n => hχ1.comp (contDiff_const_smul (r n))
  have hv1 : ∀ n, ContDiff ℝ 1 (v n) := fun n => (hc1 n).mul (hw1 n)
  have rpos : ∀ n, r n ≠ 0 := fun n => by positivity
  have hvc : ∀ n, HasCompactSupport (v n) := fun n =>
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero (r n) (rpos n))).mul_right
  have hwn : ∀ n, eLpNorm (w n) 2 volume ≤ eLpNorm u 2 volume := fun n =>
    eLpNorm_normed_convolution_le (φ n) (by norm_num) (by norm_num) hu
  have hwm : ∀ n, MemLp (w n) 2 volume := fun n =>
    ⟨(hw1 n).continuous.aestronglyMeasurable, (hwn n).trans_lt hu.2⟩
  have hd1 : ∀ n a x, fderiv ℝ (w n) x (dir i a) = ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G a) x := fun n a x =>
    fderiv_normed_convolution_eq_of_weakDeriv (φ n) hul (hw a) (subset_univ _)
  have hdn : ∀ n a, eLpNorm (fun x => fderiv ℝ (w n) x (dir i a)) 2 volume ≤ eLpNorm (G a) 2 volume := by
    intro n a
    rw [show (fun x => fderiv ℝ (w n) x (dir i a)) = ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] G a) from
      funext (hd1 n a)]
    exact eLpNorm_normed_convolution_le (φ n) (by norm_num) (by norm_num) (hG a)
  have hdm : ∀ n a, MemLp (fun x => fderiv ℝ (w n) x (dir i a)) 2 volume := fun n a =>
    ⟨(((hw1 n).continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable, (hdn n a).trans_lt (hG a).2⟩
  let D : ℝ := ∑ a : Fin 3, ‖dir i a‖
  have hD : ∀ a, ‖dir i a‖ ≤ D := fun a =>
    Finset.single_le_sum (f := fun a : Fin 3 => ‖dir i a‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  have hχ01 : ∀ y, ‖χ y‖ ≤ 1 := fun y => by rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hdv : ∀ n a x, fderiv ℝ (v n) x (dir i a) ^ 2 ≤ 2 * fderiv ℝ (w n) x (dir i a) ^ 2 + 2 * (C * D) ^ 2 * w n x ^ 2 := by
    intro n a x
    have d1 : HasFDerivAt (fun x : Fin N → E3 => χ (r n • x)) (r n • fderiv ℝ χ (r n • x)) x := by
      have h := ((hχ1.differentiable one_ne_zero (r n • x)).hasFDerivAt).comp x ((hasFDerivAt_id x).const_smul (r n))
      have e : r n • fderiv ℝ χ (r n • x) =
          (fderiv ℝ χ (r n • x)).comp (r n • ContinuousLinearMap.id ℝ (Fin N → E3)) := by
        rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
      rw [e]
      exact h
    have d2 : HasFDerivAt (w n) (fderiv ℝ (w n) x) x := ((hw1 n).differentiable one_ne_zero x).hasFDerivAt
    have d3 : HasFDerivAt (v n) (χ (r n • x) • fderiv ℝ (w n) x + w n x • (r n • fderiv ℝ χ (r n • x))) x := d1.mul d2
    rw [d3.fderiv]
    change (χ (r n • x) * fderiv ℝ (w n) x (dir i a) + w n x * (r n * fderiv ℝ χ (r n • x) (dir i a))) ^ 2 ≤ _
    have k1 : (χ (r n • x)) ^ 2 ≤ 1 := by
      have := hχ01 (r n • x)
      rw [Real.norm_eq_abs] at this
      exact (sq_le_one_iff_abs_le_one _).mpr this
    have k2 : (r n * fderiv ℝ χ (r n • x) (dir i a)) ^ 2 ≤ (C * D) ^ 2 := by
      refine sq_le_sq' ?_ ?_ <;>
      · have h3 : |r n * fderiv ℝ χ (r n • x) (dir i a)| ≤ C * D := by
          rw [abs_mul, abs_of_nonneg (r0 n)]
          calc r n * |fderiv ℝ χ (r n • x) (dir i a)| ≤ 1 * (C * D) := by
                refine mul_le_mul (r1 n) ?_ (abs_nonneg _) zero_le_one
                rw [← Real.norm_eq_abs]
                exact ((fderiv ℝ χ (r n • x)).le_opNorm _).trans (mul_le_mul (hC _) (hD a) (norm_nonneg _) hC0)
            _ = C * D := one_mul _
        have h4 := abs_le.mp h3
        linarith [h4.1, h4.2]
    set A := fderiv ℝ (w n) x (dir i a)
    set P := χ (r n • x)
    set Q := r n * fderiv ℝ χ (r n • x) (dir i a)
    have h5 : P ^ 2 * A ^ 2 ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right k1 (sq_nonneg _)
    have h6 : Q ^ 2 * w n x ^ 2 ≤ (C * D) ^ 2 * w n x ^ 2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg _)
    nlinarith [sq_nonneg (P * A - w n x * Q)]
  let B : ℝ := (∑ a : Fin 3, (2 * (∫ x, G a x ^ 2) + 2 * (C * D) ^ 2 * ∫ x, u x ^ 2)) + ∫ x, u x ^ 2
  have hB : ∀ n, Integrable (fun x => v n x ^ 2 / dist (x i) (c x)) volume ∧ ∫ x, v n x ^ 2 / dist (x i) (c x) ≤ B := by
    intro n
    let f : (Fin N → E3) → ℂ := fun x => (v n x : ℂ)
    have hf : ContDiff ℝ 1 f := Complex.ofRealCLM.contDiff.comp (hv1 n)
    have hfc : HasCompactSupport f := (hvc n).comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)
    have hfd : ∀ x a, ‖fderiv ℝ f x (dir i a)‖ ^ 2 = fderiv ℝ (v n) x (dir i a) ^ 2 := by
      intro x a
      have h : HasFDerivAt f (Complex.ofRealCLM.comp (fderiv ℝ (v n) x)) x :=
        Complex.ofRealCLM.hasFDerivAt.comp x ((hv1 n).differentiable one_ne_zero x).hasFDerivAt
      rw [h.fderiv]
      change ‖((fderiv ℝ (v n) x (dir i a) : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hfn : ∀ x, ‖f x‖ ^ 2 = v n x ^ 2 := fun x => by
      change ‖((v n x : ℝ) : ℂ)‖ ^ 2 = _
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    obtain ⟨h1, h2⟩ := attraction hf hfc i c cc ci one_pos
    simp only [hfn] at h1 h2
    refine ⟨h1, ?_⟩
    have i1 : ∀ a, Integrable (fun x => fderiv ℝ (w n) x (dir i a) ^ 2) volume := fun a => (hdm n a).integrable_sq
    have i2 : Integrable (fun x => w n x ^ 2) volume := (hwm n).integrable_sq
    have ii : ∀ a : Fin 3, Integrable (fun x => 2 * fderiv ℝ (w n) x (dir i a) ^ 2 + 2 * (C * D) ^ 2 * w n x ^ 2) volume :=
      fun a => ((i1 a).const_mul 2).add (i2.const_mul _)
    have s1 : ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2 ≤
        ∑ a : Fin 3, (2 * (∫ x, G a x ^ 2) + 2 * (C * D) ^ 2 * ∫ x, u x ^ 2) := by
      calc ∫ x, ∑ a : Fin 3, ‖fderiv ℝ f x (dir i a)‖ ^ 2
          ≤ ∫ x, ∑ a : Fin 3, (2 * fderiv ℝ (w n) x (dir i a) ^ 2 + 2 * (C * D) ^ 2 * w n x ^ 2) := by
            refine integral_mono (int_grad hf hfc i) (integrable_finsetSum _ fun a _ => ii a) fun x => ?_
            refine Finset.sum_le_sum fun a _ => ?_
            rw [hfd]; exact hdv n a x
        _ = ∑ a : Fin 3, (2 * (∫ x, fderiv ℝ (w n) x (dir i a) ^ 2) + 2 * (C * D) ^ 2 * ∫ x, w n x ^ 2) := by
            rw [integral_finsetSum _ fun a _ => ii a]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [integral_add ((i1 a).const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul]
        _ ≤ _ := by
            refine Finset.sum_le_sum fun a _ => add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left (sq_int_le (hdm n a) (hG a) (hdn n a)) (by norm_num)
            · exact mul_le_mul_of_nonneg_left (sq_int_le (hwm n) hu (hwn n)) (by positivity)
    have s2 : ∫ x, v n x ^ 2 ≤ ∫ x, u x ^ 2 := by
      refine le_trans (integral_mono ?_ i2 fun x => ?_) (sq_int_le (hwm n) hu (hwn n))
      · have := int_sq hf.continuous hfc
        simpa only [hfn] using this
      · change (χ (r n • x) * w n x) ^ 2 ≤ w n x ^ 2
        rw [mul_pow]
        have := hχ01 (r n • x)
        rw [Real.norm_eq_abs] at this
        exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr this)
    have p0 : 0 ≤ ∫ x, v n x ^ 2 / dist (x i) (c x) := integral_nonneg fun x => by positivity
    rw [one_mul, inv_one, one_mul] at h2
    change _ ≤ (∑ a : Fin 3, (2 * (∫ x, G a x ^ 2) + 2 * (C * D) ^ 2 * ∫ x, u x ^ 2)) + ∫ x, u x ^ 2
    linarith
  have hlim : ∀ᵐ x ∂(volume : Measure (Fin N → E3)), Tendsto (fun n => v n x) atTop (𝓝 (u x)) := by
    have ho : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
      have : (fun n => (φ n).rOut) = fun n => 2 * r n := by
        funext n; change 2 / ((n : ℝ) + 1) = _; rw [div_eq_mul_inv]
      rw [this]; simpa using hrt.const_mul 2
    have ha := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure (Fin N → E3)))
      (φ := φ) (K := 2) ho (Eventually.of_forall fun n => by
        change 2 / ((n : ℝ) + 1) ≤ 2 * (1 / ((n : ℝ) + 1)); rw [mul_one_div]) hul
    filter_upwards [ha] with x hx
    have hc : Tendsto (fun n => χ (r n • x)) atTop (𝓝 1) := by
      have h0 : χ ((0 : ℝ) • x) = 1 := by
        rw [zero_smul]; exact χ.one_of_mem_closedBall (by simp [χ])
      rw [← h0]
      exact (χ.continuous.tendsto _).comp (hrt.smul_const x)
    simpa using hc.mul hx
  have hdc : Continuous fun x : Fin N → E3 => dist (x i) (c x) := (continuous_apply i).dist cc
  have hm : AEStronglyMeasurable (fun x => u x ^ 2 / dist (x i) (c x)) volume :=
    ((hu.1.pow 2).aemeasurable.div hdc.measurable.aemeasurable).aestronglyMeasurable
  refine (lintegral_ofReal_ne_top_iff_integrable hm (Eventually.of_forall fun x => by positivity)).mp ?_
  have hF : ∫⁻ x, ENNReal.ofReal (u x ^ 2 / dist (x i) (c x)) ≤ ENNReal.ofReal B := by
    calc ∫⁻ x, ENNReal.ofReal (u x ^ 2 / dist (x i) (c x))
        = ∫⁻ x, liminf (fun n => ENNReal.ofReal (v n x ^ 2 / dist (x i) (c x))) atTop := by
          refine lintegral_congr_ae ?_
          filter_upwards [hlim] with x hx
          exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hx.pow 2).div_const _)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (v n x ^ 2 / dist (x i) (c x))) atTop :=
          lintegral_liminf_le' fun n => (hB n).1.1.aemeasurable.ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine (liminf_le_liminf (v := fun _ => ENNReal.ofReal B) (Eventually.of_forall fun n => ?_)).trans (by simp)
          rw [← ofReal_integral_eq_lintegral_ofReal (hB n).1 (Eventually.of_forall fun x => by positivity)]
          exact ENNReal.ofReal_le_ofReal (hB n).2
  exact (hF.trans_lt ENNReal.ofReal_lt_top).ne

end SobolevStep

open MeasureTheory SobolevStep in
/-- The same for a complex function with a complex weak gradient. -/
theorem coulomb_complex {N : ℕ} {f : (Fin N → E3) → ℂ} {i : Fin N} {g : Fin 3 → (Fin N → E3) → ℂ}
    (hf : MemLp f 2 volume) (hg : ∀ a, MemLp (g a) 2 volume)
    (hw : ∀ φ : (Fin N → E3) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a,
      ∫ x, f x * (fderiv ℝ φ x (FewestProtonsLocal.dir i a) : ℂ) = -∫ x, g a x * (φ x : ℂ))
    (c : (Fin N → E3) → E3) (cc : Continuous c) (ci : ∀ x a (t : ℝ), c (x + t • FewestProtonsLocal.dir i a) = c x) :
    Integrable (fun x => ‖f x‖ ^ 2 / dist (x i) (c x)) volume := by
  have key : ∀ (φ : (Fin N → E3) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ∀ a,
      Integrable (fun x => f x * (fderiv ℝ φ x (FewestProtonsLocal.dir i a) : ℂ)) volume ∧
      Integrable (fun x => g a x * (φ x : ℂ)) volume := by
    intro φ hφ hc a
    have m1 : MemLp (fun x => ((fderiv ℝ φ x (FewestProtonsLocal.dir i a) : ℝ) : ℂ)) 2 volume :=
      ((((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
        (hc.fderiv_apply (𝕜 := ℝ) _)).ofReal)
    have m2 : MemLp (fun x => (φ x : ℂ)) 2 volume := (hφ.continuous.memLp_of_hasCompactSupport hc).ofReal
    exact ⟨hf.integrable_mul m1, (hg a).integrable_mul m2⟩
  have hre := coulomb_sq (i := i) (G := fun a x => (g a x).re) hf.re (fun a => (hg a).re) (fun a φ hφ hc _ => by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := congrArg Complex.re (hw φ hφ1 hc a)
    obtain ⟨k1, k2⟩ := key φ hφ1 hc a
    have e1 := integral_re k1
    have e2 := integral_re k2
    simp only [RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at e1 e2
    rw [Complex.neg_re, ← e1, ← e2] at h
    exact h) c cc ci
  have him := coulomb_sq (i := i) (G := fun a x => (g a x).im) hf.im (fun a => (hg a).im) (fun a φ hφ hc _ => by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have h := congrArg Complex.im (hw φ hφ1 hc a)
    obtain ⟨k1, k2⟩ := key φ hφ1 hc a
    have e1 := integral_im k1
    have e2 := integral_im k2
    simp only [RCLike.im_eq_complex_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at e1 e2
    rw [Complex.neg_im, ← e1, ← e2] at h
    exact h) c cc ci
  refine (hre.add him).congr (Filter.Eventually.of_forall fun x => ?_)
  change (f x).re ^ 2 / dist (x i) (c x) + (f x).im ^ 2 / dist (x i) (c x) = ‖f x‖ ^ 2 / dist (x i) (c x)
  rw [← add_div, Complex.sq_norm, Complex.normSq_apply]
  ring

open MeasureTheory OMA.S_molecular_ground_state_density_strictly_positive in
theorem OMA.solution : OMA.R_molecular_ground_state_density_strictly_positive_R1.H1 := by
  intro M Z R n _ _ _ _ v φ hφ s
  obtain ⟨⟨hm, g, hg, hw⟩, -, -⟩ := hφ
  have base : ∀ (i : Fin (n + 1)) (c : (Fin (n + 1) → E3) → E3), Continuous c →
      (∀ x a (t : ℝ), c (x + t • FewestProtonsLocal.dir i a) = c x) →
      Integrable (fun x => ‖φ s x‖ ^ 2 / dist (x i) (c x)) volume := fun i c cc ci =>
    coulomb_complex (hm s) (fun a => hg s i a) (fun ζ h1 h2 a => hw ζ h1 h2 s i a) c cc ci
  have h1 : Integrable (fun x => ∑ i, ∑ k, -((Z k : ℝ) * (‖φ s x‖ ^ 2 / dist (x i) (R k)))) volume :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ =>
      ((base i (fun _ => R k) continuous_const fun _ _ _ => rfl).const_mul _).neg
  have h2 : Integrable (fun x => ∑ i, ∑ j, if i < j then ‖φ s x‖ ^ 2 / dist (x i) (x j) else 0) volume := by
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, if_true]
      refine base i (fun x => x j) (continuous_apply j) fun x a t => ?_
      simp [FewestProtonsLocal.dir, Pi.single_eq_of_ne hij.ne']
    · simp only [hij, if_false]
      exact integrable_zero _ _ _
  refine (h1.add h2).congr (Filter.Eventually.of_forall fun x => ?_)
  change (∑ i, ∑ k, -((Z k : ℝ) * (‖φ s x‖ ^ 2 / dist (x i) (R k)))) +
    (∑ i, ∑ j, if i < j then ‖φ s x‖ ^ 2 / dist (x i) (x j) else 0) =
    ((∑ i, -∑ k, (Z k : ℝ) / dist (x i) (R k)) + ∑ i, ∑ j, if i < j then 1 / dist (x i) (x j) else 0) * ‖φ s x‖ ^ 2
  rw [add_mul, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · ring
    · ring
