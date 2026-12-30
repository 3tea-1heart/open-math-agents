import OMAStatements.S_finite_second_moment_wannier_basis_chern_trivial
import Mathlib

noncomputable section
open OMA.S_finite_second_moment_wannier_basis_chern_trivial
open MeasureTheory Filter Topology Complex
open scoped Real
open scoped ComplexConjugate
namespace Landau

/- 复高斯积分。对两个独立参数求导，得到计算核乘积所需的矩。 -/
section

def Z (x : E) : ℂ := x 0 + (x 1 : ℂ) * I

lemma contZ : Continuous Z := by unfold Z; fun_prop

lemma nsq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma normZ (x : E) : ‖Z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [nsq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Z, sq]

def g (a b : ℂ) (x : E) := cexp (- (‖x‖ : ℂ)^2 + a * conj (Z x) + b * Z x)

set_option maxHeartbeats 1000000 in
lemma ig (a b : ℂ) : (∫ x, g a b x) = π * cexp (a*b) := by
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  let c : Fin 2 → ℂ := ![a+b,(b-a)*I]
  have he : (fun x : Fin 2 → ℝ => g a b (WithLp.toLp 2 x)) = fun v : Fin 2 → ℝ =>
      cexp (- (1:ℂ) * ∑ i, (v i : ℂ)^2 + ∑ i, c i * v i) := by
    funext v
    simp only [Function.comp_apply, g, ← ofReal_pow, nsq, Z, c, Fin.sum_univ_two]
    simp
    <;> ring
  rw [he, GaussianFourier.integral_cexp_neg_mul_sum_add (by simp : (0:ℝ) < (1:ℂ).re)]
  have hc : (∑ i, c i ^ 2) / (4 * 1) = a*b := by
    simp [Fin.sum_univ_two,c,mul_pow]
    ring
  rw [hc]
  norm_num

lemma gi {r : ℝ} (hr : 0 < r) : Integrable (fun x : E => Real.exp (-r * ‖x‖ ^ 2)) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (b := (r:ℂ))
    (by simpa using hr) 0 (0:E)).norm
  simpa [Complex.norm_exp, ← ofReal_pow, ← ofReal_neg, ← ofReal_mul] using h

lemma gInt (a b : ℂ) : Integrable (g a b) := by
  by_contra h
  have hz := ig a b
  rw [integral_undef h] at hz
  exact (mul_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) (Complex.exp_ne_zero _)) hz.symm

lemma leExp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

set_option maxHeartbeats 1000000 in
lemma diffG (a b : ℂ) (f u : E → ℂ) (hf : Continuous f) (hu : Continuous u)
    (nf : ∀ x, ‖f x‖ ≤ Real.exp ‖x‖) (nu : ∀ x, ‖u x‖ = ‖x‖)
    (hi : Integrable (fun x => f x * g a b x)) :
    Integrable (fun x => f x * g a b x * u x) ∧
    HasDerivAt (fun t : ℂ => ∫ x, f x * g a b x * cexp (t * u x))
      (∫ x, f x * g a b x * u x) 0 := by
  let C := ‖a‖ + ‖b‖ + 3
  let F (t : ℂ) (x : E) := f x * g a b x * cexp (t * u x)
  let D (t : ℂ) (x : E) := F t x * u x
  suffices Integrable (D 0) ∧ HasDerivAt (fun t => ∫ x, F t x) (∫ x, D 0 x) 0 by
    simpa [D, F] using this
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds _ zero_lt_one)
    (.of_forall fun t => Continuous.aestronglyMeasurable (by unfold F g Z; fun_prop))
    (by simpa [F] using hi)
    (Continuous.aestronglyMeasurable (by unfold D F g Z; fun_prop))
    (.of_forall fun x t ht => ?_)
    ((gi (by norm_num : (0:ℝ) < 1/2)).const_mul (Real.exp (C^2))) (.of_forall fun x t _ => ?_)
  · have ht' : ‖t‖ ≤ 1 := le_of_lt (by simpa using ht)
    have h1 := (a * conj (Z x)).re_le_norm
    have h2 := (b * Z x).re_le_norm
    have h3 := (t * u x).re_le_norm
    simp only [norm_mul, norm_conj, normZ, nu] at h1 h2 h3
    simp only [D, F, g, norm_mul, norm_exp, nu]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (nf x)
      (Real.exp_pos _).le) (Real.exp_pos _).le) (leExp _)
      (norm_nonneg _) (by positivity)).trans ?_
    simp only [← Real.exp_add, Real.exp_le_exp, add_re, neg_re, ← ofReal_pow, ofReal_re]
    have h4 := mul_le_mul_of_nonneg_right ht' (norm_nonneg x)
    unfold C
    nlinarith [sq_nonneg (‖a‖ + ‖b‖ + 3 - ‖x‖)]
  · simpa [F,D,mul_assoc] using
      ((((hasDerivAt_id' t).mul_const (u x)).cexp).const_mul (f x * g a b x))

lemma zle (x : E) : ‖Z x‖ ≤ Real.exp ‖x‖ := (normZ _).le.trans (leExp _)

set_option maxHeartbeats 1000000 in
lemma gm (a b : ℂ) :
    (∫ x, g a b x * Z x) = (π * cexp (a*b)) * a ∧
    (∫ x, g a b x * conj (Z x)) = (π * cexp (a*b)) * b ∧
    (∫ x, Z x * g a b x * conj (Z x)) = (π * cexp (a*b)) * (1 + a*b) := by
  have ae (x : E) (t : ℂ) : g a b x * cexp (t * conj (Z x)) = g (a+t) b x := by
    rw [g, g, ← Complex.exp_add]; congr 1; ring
  have be (x : E) (t : ℂ) : g a b x * cexp (t * Z x) = g a (b+t) x := by
    rw [g, g, ← Complex.exp_add]; congr 1; ring
  have h0 : ∀ x : E, ‖(1:ℂ)‖ ≤ Real.exp ‖x‖ := by
    intro x; rw [norm_one]; exact Real.one_le_exp (norm_nonneg x)
  have nc : ∀ x, ‖conj (Z x)‖ = ‖x‖ := by simp [normZ]
  have d1 (p : ℂ) := diffG p b (fun _ => 1) Z continuous_const contZ h0 normZ (by simpa using gInt p b)
  simp only [one_mul, be] at d1
  have hz (p : ℂ) : (∫ x, g p b x * Z x) = (π * cexp (p*b)) * p := by
    have h := (d1 p).2
    simp only [show ∀ x t, g p b x * cexp (t * Z x) = g p (b+t) x by
      intro x t; rw [g, g, ← Complex.exp_add]; congr 1; ring, ig] at h
    simpa [mul_assoc] using h.unique
      (((((hasDerivAt_id' (0:ℂ)).const_add b).const_mul p).cexp).const_mul (π:ℂ))
  refine ⟨hz a, ?_, ?_⟩
  · have h := (diffG a b (fun _ => 1) (fun x => conj (Z x)) continuous_const
      (by unfold Z; fun_prop) h0 nc (by simpa using gInt a b)).2
    simp only [one_mul, ae, ig] at h
    simpa [mul_assoc] using h.unique
      (((((hasDerivAt_id' (0:ℂ)).const_add a).mul_const b).cexp).const_mul (π:ℂ))
  · have h := (diffG a b Z (fun x => conj (Z x)) contZ (by unfold Z; fun_prop) zle nc
      (by simpa only [mul_comm] using (d1 a).1)).2
    have hx (t : ℂ) : (∫ x, Z x * g a b x * cexp (t * conj (Z x))) =
        (π * cexp ((a+t)*b)) * (a+t) := by
      simp_rw [mul_assoc, ae, mul_comm (Z _), hz]; ring
    simp only [hx] at h
    rw [h.unique ((((((hasDerivAt_id' (0:ℂ)).const_add a).mul_const b).cexp).const_mul
      (π:ℂ)).mul ((hasDerivAt_id' (0:ℂ)).const_add a))]
    simp; ring

set_option maxHeartbeats 1000000 in
lemma gmi (a b : ℂ) : Integrable (fun x => g a b x * Z x) ∧
    Integrable (fun x => g a b x * conj (Z x)) ∧
    Integrable (fun x => Z x * g a b x * conj (Z x)) := by
  have h0 : ∀ x : E, ‖(1:ℂ)‖ ≤ Real.exp ‖x‖ := by
    intro x; rw [norm_one]; exact Real.one_le_exp (norm_nonneg x)
  have nc : ∀ x, ‖conj (Z x)‖ = ‖x‖ := by simp [normZ]
  have h := (diffG a b (fun _ => 1) Z continuous_const contZ h0 normZ (by simpa using gInt a b)).1
  simp only [one_mul] at h
  exact ⟨h, by simpa using (diffG a b (fun _ => 1) (fun x => conj (Z x)) continuous_const
      (by unfold Z; fun_prop) h0 nc (by simpa using gInt a b)).1,
    (diffG a b Z (fun x => conj (Z x)) contZ (by unfold Z; fun_prop) zle nc
      (by simpa only [mul_comm] using h)).1⟩

end

/- 最低 Landau 能级的核。先对 w 积分，再对 z、y 积分，得到对每个 L > 0 都等于 1 的 marker。 -/
section

def k (x y : E) : ℂ :=
  (π:ℂ)⁻¹ * cexp (- (‖x‖:ℂ)^2/2 - (‖y‖:ℂ)^2/2 + Z x * conj (Z y))

lemma kxx (x : E) : k x x = (π:ℂ)⁻¹ := by
  rw [k, Complex.mul_conj, normSq_eq_norm_sq, normZ, ofReal_pow]
  ring_nf
  simp

lemma ksym (x y : E) : conj (k x y) = k y x := by
  norm_num [k, ← Complex.exp_conj, show conj (2:ℂ) = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  all_goals ring

set_option maxHeartbeats 1000000 in
lemma kn (x y : E) : ‖k x y‖ = π⁻¹ * Real.exp (-(dist x y)^2 / 2) := by
  rw [k, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, norm_exp]
  congr 2
  simp [← ofReal_pow, ← ofReal_div, ← ofReal_neg, Z, dist_eq_norm,nsq]
  <;> ring

lemma kl : ExpLocalized k := by
  refine ⟨Continuous.aestronglyMeasurable (by unfold k Z; fun_prop), π⁻¹ * Real.exp 1, 1,
    by positivity, by norm_num, .of_forall fun ⟨x,y⟩ => ?_⟩
  rw [kn, mul_assoc, ← Real.exp_add]
  gcongr
  nlinarith [sq_nonneg (dist x y - 1)]

set_option maxHeartbeats 1000000 in
lemma quad (x z : E) (A B C D : ℂ) :
    (∫ y, k x y * k y z * (A + B * Z y + C * conj (Z y) + D * Z y * conj (Z y))) =
      k x z * (A + B * Z x + C * conj (Z z) + D * (1 + Z x * conj (Z z))) := by
  let a := Z x
  let b := conj (Z z)
  let t := (π:ℂ)⁻¹ ^ 2 * cexp (- (‖x‖:ℂ)^2/2 - (‖z‖:ℂ)^2/2)
  have e (y : E) : k x y * k y z = t * g a b y := by
    unfold k t g a b
    rw [mul_mul_mul_comm, ← sq, ← Complex.exp_add, mul_assoc _ (cexp _) (cexp _), ← Complex.exp_add]
    congr 2
    ring
  have e' : k x z = t * (π * cexp (a*b)) := by
    unfold k t a b
    rw [Complex.exp_add]
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
  have ee (y : E) : k x y * k y z * (A + B * Z y + C * conj (Z y) + D * Z y * conj (Z y)) =
      t * (A * g a b y + B * (g a b y * Z y) + C * (g a b y * conj (Z y)) +
        D * (Z y * g a b y * conj (Z y))) := by rw [e]; ring
  obtain ⟨h1,h2,h3⟩ := gmi a b
  obtain ⟨r,s,u⟩ := gm a b
  have h := (gInt a b).const_mul A
  simp_rw [ee]
  erw [integral_const_mul, integral_add ((h.add (h1.const_mul B)).add (h2.const_mul C))
    (h3.const_mul D), integral_add (h.add (h1.const_mul B)) (h2.const_mul C),
    integral_add h (h1.const_mul B)]
  simp only [integral_const_mul, r, s, u, ig, e']
  unfold a b
  ring

lemma kk (x z : E) : (∫ y, k x y * k y z) = k x z := by
  simpa using quad x z 1 0 0 0

set_option maxHeartbeats 1000000 in
lemma step1 (x y z : E) : (∫ w, traceIntegrand k x y z w) =
    (I/2 * k x y) * (k y z * k z x *
    (-(Z y * conj (Z x)) + conj (Z x) * Z z + Z y * conj (Z z) + (-1) * Z z * conj (Z z))) := by
  let a := Z y - Z z
  let b := conj (Z y) - conj (Z z)
  have e (w : E) : traceIntegrand k x y z w =
      (I/2 * k x y * k y z) * (k z w * k w x *
        (a * conj (Z z) - b * Z z + b * Z w + (-a) * conj (Z w) + 0 * Z w * conj (Z w))) := by
    have h : (↑(y 0 - z 0 : ℝ) : ℂ) * ↑(z 1 - w 1 : ℝ) -
        ↑(y 1 - z 1 : ℝ) * ↑(z 0 - w 0 : ℝ) =
        I/2 * (a * conj (Z z) - b * Z z + b * Z w + (-a) * conj (Z w)) := by
      simp [a,b,Z]
      ring_nf
      simp [Complex.I_sq]
      <;> ring
    unfold traceIntegrand coordComm
    push_cast at h ⊢
    linear_combination k x y * k y z * k z w * k w x * h
  simp_rw [e]
  rw [integral_const_mul, quad]
  unfold a b
  ring

lemma step2 (x y : E) : (∫ z, ∫ w, traceIntegrand k x y z w) =
    (-I/2) * (k x y * k y x) := by
  simp_rw [step1]
  rw [integral_const_mul, quad]
  ring

lemma step3 (x : E) : (∫ y, ∫ z, ∫ w, traceIntegrand k x y z w) =
    (-I/2) * (π:ℂ)⁻¹ := by
  simp_rw [step2]
  rw [integral_const_mul, kk, kxx]

set_option maxHeartbeats 1000000 in
lemma wrong : ¬ Tendsto (marker k) atTop (𝓝 0) := by
  intro h
  have h' : marker k =ᶠ[atTop] fun _ => 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    let s := Set.univ.pi (fun _ : Fin 2 => Set.Ico (-L) L)
    have hs : box L = WithLp.ofLp ⁻¹' s := by
      ext x
      simp [s, box, Set.mem_pi, Set.mem_Ico]
    have hv : volume.real (box L) = 4 * L^2 := by
      rw [Measure.real, hs, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
        (MeasurableSet.univ_pi (fun _ => measurableSet_Ico)).nullMeasurableSet]
      rw [Real.volume_pi_Ico (a := fun _ => -L) (b := fun _ => L)]
      simp [Fin.prod_univ_two, ENNReal.toReal_ofReal, hL.le]
      <;> ring
    unfold marker
    simp_rw [step3]
    rw [setIntegral_const, hv, Complex.real_smul]
    push_cast
    have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hl : (L:ℂ) ≠ 0 := ofReal_ne_zero.mpr hL.ne'
    field_simp
    <;> ring_nf
    <;> simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (h.congr' h'))

end

/- 在核截面的闭线性张成空间上作正交投影。用几乎处处收敛的子列把再生公式延拓到闭包。 -/
section

lemma km (x : E) : MemLp (fun y => k y x) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by unfold k Z; fun_prop))]
  simp_rw [kn,mul_pow, ← Real.exp_nat_mul, dist_eq_norm]
  have e (r : ℝ) : (2:ℕ) * (-(r^2)/2) = -1 * r^2 := by push_cast; ring
  simp_rw [e]
  exact ((measurePreserving_sub_right volume x).integrable_comp_of_integrable
    (gi zero_lt_one)).const_mul _

def q (x : E) : H := (km x).toLp _

lemma qa (x : E) : ∀ᵐ y ∂volume, q x y = k y x := (km x).coeFn_toLp

lemma qi (x y : E) : inner ℂ (q x) (q y) = k x y := by
  rw [L2.inner_def, ← kk]
  apply integral_congr_ae
  filter_upwards [qa x, qa y] with z hx hy
  rw [RCLike.inner_apply, hx, hy, ksym, mul_comm]

def T := Submodule.span ℂ (Set.range q)

lemma qt (x : E) : q x ∈ T := Submodule.subset_span (Set.mem_range_self x)

lemma reprT (v : H) (hv : v ∈ T) : ∀ᵐ x ∂volume, v x = inner ℂ (q x) v := by
  induction hv using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨y,rfl⟩ := hf
    simp_rw [qi]
    exact qa _
  | zero =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
    simp [hx]
  | add f h _ _ hf hh =>
    filter_upwards [hf, hh, Lp.coeFn_add f h] with x hx hy he
    rw [he, Pi.add_apply, hx, hy, inner_add_right]
  | smul a f _ hf =>
    filter_upwards [hf, Lp.coeFn_smul a f] with x hx he
    simp [he,hx,inner_smul_right]

set_option maxHeartbeats 1000000 in
lemma reprCl (v : H) (hv : v ∈ T.topologicalClosure) : ∀ᵐ x ∂volume, v x = inner ℂ (q x) v := by
  obtain ⟨u,hu,lim⟩ := mem_closure_iff_seq_limit.mp (show v ∈ closure (T : Set H) from hv)
  obtain ⟨m,hm,ha⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  filter_upwards [ha, ae_all_iff.mpr (fun i => reprT (u (m i)) (hu _))] with x hx he
  apply tendsto_nhds_unique hx
  simp_rw [he]
  exact tendsto_const_nhds.inner (lim.comp hm.tendsto_atTop)

def proj : H →L[ℂ] H := T.topologicalClosure.starProjection

lemma kp : KernelProjection k proj := by
  refine ⟨fun f => Submodule.starProjection_eq_self_iff.mpr
    (T.topologicalClosure.starProjection_apply_mem f),
    T.topologicalClosure.inner_starProjection_left_eq_right, fun f => ?_⟩
  filter_upwards [reprCl (proj f) (T.topologicalClosure.starProjection_apply_mem f)] with x hx
  rw [hx,proj, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (T.le_topologicalClosure (qt x)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [qa x] with y hy
  rw [RCLike.inner_apply, hy, ksym, mul_comm]

lemma prange : proj.toLinearMap.range = T.topologicalClosure := by
  ext f
  exact ⟨by rintro ⟨x,rfl⟩; exact T.topologicalClosure.starProjection_apply_mem x,
    fun h => ⟨f, Submodule.starProjection_eq_self_iff.mpr h⟩⟩

def v (x : E) : H := (↑(Real.sqrt π) : ℂ) • q x

lemma vt (x : E) : v x ∈ T := T.smul_mem _ (qt x)

lemma vi (x y : E) : ‖inner ℂ (v x) (v y)‖ = Real.exp (-dist x y ^ 2 / 2) := by
  simp only [v,inner_smul_left,inner_smul_right,norm_mul,norm_conj,qi,kn,norm_real,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_assoc, ← sq, Real.sq_sqrt Real.pi_pos.le, ← mul_assoc,
    mul_inv_cancel₀ Real.pi_ne_zero,one_mul]

lemma vn (x : E) : ‖v x‖ = 1 := by
  have h := vi x x
  rw [inner_self_eq_norm_sq_to_K,norm_pow] at h
  simp at h
  rcases h with h|h <;> linarith [norm_nonneg (v x)]

lemma si (f : H) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm (Lp.memLp f).1).mp (Lp.memLp f)

lemma sn (f : H) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  apply Complex.ofReal_injective
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f
  rw [L2.inner_def] at h
  simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow,
    integral_complex_ofReal] using h

set_option maxHeartbeats 1000000 in
lemma cq : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e (y : E) : ‖q y - q x‖ = Real.sqrt (k y y - k y x - (k x y - k x x)).re := by
    rw [← qi, ← qi, ← qi, ← qi, ← inner_sub_right, ← inner_sub_right, ← inner_sub_left,
      inner_self_eq_norm_sq_to_K]
    simp [← ofReal_pow]
  simp_rw [e]
  have h : Continuous (fun y => Real.sqrt (k y y - k y x - (k x y - k x x)).re) := by
    unfold k Z
    fun_prop
  simpa using h.tendsto x

end

/- 用复坐标乘子 Z(x) − Z(c) 表示关于 c 的二阶矩。有限线性组合的远处重叠指数衰减。 -/
section

lemma zd (x y : E) : ‖Z x - Z y‖ = dist x y := by
  rw [dist_eq_norm, ← normZ]
  congr 1
  simp [Z]
  <;> ring

def W (c : E) (f u : H) := ∀ᵐ x ∂volume, u x = (Z x - Z c) * f x

def Loc (c : E) (f : H) (A : ℝ) := ∃ u, W c f u ∧ ‖u‖ ≤ A

variable {c d : E} {f h u w : H} {A B : ℝ}

lemma W.add (hf : W c f u) (hh : W c h w) : W c (f+h) (u+w) := by
  filter_upwards [hf,hh,Lp.coeFn_add f h,Lp.coeFn_add u w] with x hx hy hs ht
  rw [ht,hs,Pi.add_apply,Pi.add_apply,hx,hy,mul_add]

lemma W.sub (hf : W c f u) (hh : W c h w) : W c (f-h) (u-w) := by
  filter_upwards [hf,hh,Lp.coeFn_sub f h,Lp.coeFn_sub u w] with x hx hy hs ht
  rw [ht,hs,Pi.sub_apply,Pi.sub_apply,hx,hy,mul_sub]

lemma W.smul (hf : W c f u) (a : ℂ) : W c (a • f) (a • u) := by
  filter_upwards [hf,Lp.coeFn_smul a f,Lp.coeFn_smul a u] with x hx hs ht
  rw [ht,hs,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,hx]
  ring

lemma W.move (hf : W c f u) (d : E) : W d f (u + (Z c - Z d) • f) := by
  filter_upwards [hf,Lp.coeFn_add u ((Z c - Z d) • f),Lp.coeFn_smul (Z c - Z d) f] with x hx hs ht
  rw [hs,Pi.add_apply,ht,Pi.smul_apply,smul_eq_mul,hx]
  ring

lemma W.zero (c : E) : W c 0 0 := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx
  rw [hx,Pi.zero_apply,mul_zero]

lemma W.sum {ι : Type} (s : Finset ι) {f u : ι → H} (hf : ∀ i ∈ s, W c (f i) (u i)) :
    W c (∑ i ∈ s, f i) (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W.zero c
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

lemma Loc.mono (hf : Loc c f A) (ha : A ≤ B) : Loc c f B := by
  obtain ⟨u,h,t⟩ := hf
  exact ⟨u,h,t.trans ha⟩

lemma Loc.add (hf : Loc c f A) (hh : Loc c h B) : Loc c (f+h) (A+B) := by
  obtain ⟨u,h1,t⟩ := hf
  obtain ⟨v,h2,s⟩ := hh
  exact ⟨_,h1.add h2,(norm_add_le _ _).trans (add_le_add t s)⟩

lemma Loc.sub (hf : Loc c f A) (hh : Loc c h B) : Loc c (f-h) (A+B) := by
  obtain ⟨u,h1,t⟩ := hf
  obtain ⟨v,h2,s⟩ := hh
  exact ⟨_,h1.sub h2,(norm_sub_le _ _).trans (add_le_add t s)⟩

lemma Loc.smul (hf : Loc c f A) (a : ℂ) : Loc c (a • f) (‖a‖ * A) := by
  obtain ⟨u,h,t⟩ := hf
  exact ⟨_,h.smul a,by rw [norm_smul]; gcongr⟩

lemma Loc.move (hf : Loc c f A) (d : E) : Loc d f (A + dist c d * ‖f‖) := by
  obtain ⟨u,h,t⟩ := hf
  exact ⟨_,h.move d,(norm_add_le _ _).trans (by rw [norm_smul,zd]; gcongr)⟩

lemma Loc.sum {ι : Type} (s : Finset ι) {f : ι → H} {a : ι → ℝ} (hf : ∀ i ∈ s, Loc c (f i) (a i)) :
    Loc c (∑ i ∈ s, f i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨_, W.zero _, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (hf i (by simp)).add (ih fun j hj => hf j (by simp [hj]))

lemma Loc.endpt (hf : Loc c f A) (hn : ‖f‖ = 1) :
    Integrable (fun x => (1 + dist x c ^ 2) * ‖f x‖ ^ 2) ∧
    (∫ x, (1 + dist x c ^ 2) * ‖f x‖ ^ 2) ≤ 1 + A^2 := by
  obtain ⟨u,h,t⟩ := hf
  have e : (fun x => (1 + dist x c ^ 2) * ‖f x‖ ^ 2) =ᵐ[volume]
      (fun x => ‖f x‖^2 + ‖u x‖^2) := by
    filter_upwards [h] with x hx
    simp only [hx,norm_mul,zd,mul_pow,add_mul,one_mul]
  refine ⟨((si f).add (si u)).congr e.symm, ?_⟩
  rw [integral_congr_ae e,integral_add (si f) (si u),sn,sn,hn,one_pow]
  gcongr

def rho (x : E) := ‖x‖^2 * (π⁻¹ * Real.exp (-‖x‖^2/2))^2

set_option maxHeartbeats 1000000 in
lemma rhoi : Integrable rho := by
  refine ((gi (by norm_num : (0:ℝ) < 1/2)).const_mul (2 * (π⁻¹)^2)).mono'
    (Continuous.aestronglyMeasurable (by unfold rho; fun_prop)) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by unfold rho; positivity)]
  have h := mul_le_mul_of_nonneg_right (leExp (‖x‖^2/2))
    (show 0 ≤ 2 * (π⁻¹)^2 * Real.exp (-‖x‖^2/2)^2 by positivity)
  unfold rho
  refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
  · ring
  · rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    push_cast
    ring_nf

lemma qloc : ∃ A, ∀ x, Loc x (q x) A := by
  refine ⟨Real.sqrt (∫ y, rho y), fun x => ?_⟩
  let F (y : E) := (Z y - Z x) * k y x
  have h (y : E) : ‖F y‖ ^ 2 = rho (y-x) := by
    simp [F,norm_mul,zd,kn,rho,dist_eq_norm,mul_pow]
  have hm : MemLp F 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (Continuous.aestronglyMeasurable (by unfold F k Z; fun_prop))]
    simp_rw [h]
    exact (measurePreserving_sub_right volume x).integrable_comp_of_integrable rhoi
  refine ⟨hm.toLp F, ?_, ?_⟩
  · filter_upwards [hm.coeFn_toLp, qa x] with y hy hq
    rw [hy,hq]
  · have he : (∫ y, ‖hm.toLp F y‖^2) = ∫ y, rho (y-x) := by
      apply integral_congr_ae
      filter_upwards [hm.coeFn_toLp] with y hy
      rw [hy,h]
    rw [sn,integral_sub_right_eq_self] at he
    rw [← he,Real.sqrt_sq (norm_nonneg _)]

lemma vloc : ∃ A : ℝ, 1 ≤ A ∧ ∀ x, Loc x (v x) A := by
  obtain ⟨a,h⟩ := qloc
  exact ⟨max 1 (‖(↑(Real.sqrt π) : ℂ)‖ * a), le_max_left _ _,
    fun x => ((h x).smul _).mono (le_max_right _ _)⟩

lemma tloc (hf : f ∈ T) : ∃ A, Loc 0 f A := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    obtain ⟨a,h⟩ := qloc
    exact ⟨_,(h x).move 0⟩
  | zero => exact ⟨_,_,W.zero _,le_rfl⟩
  | add f h _ _ hf hh => obtain ⟨_,u⟩ := hf; obtain ⟨_,w⟩ := hh; exact ⟨_,u.add w⟩
  | smul a f _ hf => obtain ⟨_,u⟩ := hf; exact ⟨_,u.smul a⟩

set_option maxHeartbeats 1000000 in
lemma decay (hf : f ∈ T) : ∃ C : ℝ, ∀ x, ‖inner ℂ f (v x)‖ ≤ C * Real.exp (-‖x‖) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨y,rfl⟩ := hf
    refine ⟨‖(↑(Real.sqrt π) : ℂ)‖ * (π⁻¹ * Real.exp (‖y‖+1)), fun x => ?_⟩
    rw [v, inner_smul_right, norm_mul, qi, kn,mul_assoc,mul_assoc, ← Real.exp_add]
    gcongr
    have h := dist_triangle 0 y x
    simp only [dist_zero_left] at h
    nlinarith [sq_nonneg (dist y x - 1)]
  | zero => exact ⟨0,by simp⟩
  | add f h _ _ hf hh =>
    obtain ⟨a,u⟩ := hf; obtain ⟨b,w⟩ := hh
    refine ⟨a+b, fun x => ?_⟩
    rw [inner_add_left,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (u x) (w x))
  | smul a f _ hf =>
    obtain ⟨b,u⟩ := hf
    refine ⟨‖a‖ * b, fun x => ?_⟩
    rw [inner_smul_left,norm_mul,norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_left (u x) (norm_nonneg _)

end

/- 加权 Gram 矩阵估计。把新向量投影到先前向量的张成空间时，控制投影系数的加权绝对值之和。 -/
section

open Finset

def unit (f : H) : H := ((‖f‖:ℂ)⁻¹) • f

lemma un {f : H} (hf : f ≠ 0) : ‖unit f‖ = 1 := by
  rw [unit,norm_smul,norm_inv,norm_real,Real.norm_eq_abs,abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf)]

section GS
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def err (b : ι → H) (j l : ι) := ‖inner ℂ (b j) (b l) - if j=l then 1 else 0‖

def Small (b : ι → H) (w : ι → ℝ) :=
  ∀ l, ∑ j, w j * err b j l ≤ w l / 4

set_option maxHeartbeats 1000000 in
lemma coeff {b : ι → H} {w : ι → ℝ} (hw : ∀ j, 1 ≤ w j) (hs : Small b w)
    {s : Finset ι} {i : ι} (hi : i ∉ s) (u : ι → ℂ)
    (ho : ∀ j ∈ s, inner ℂ (b j) (b i - ∑ l ∈ s, u l • b l) = 0) :
    ∑ j ∈ s, w j * ‖u j‖ ≤ w i / 2 := by
  have hp (j : ι) : 0 ≤ w j := zero_le_one.trans (hw j)
  have hsum (l : ι) : ∑ j ∈ s, w j * err b j l ≤ w l / 4 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun j _ _ => mul_nonneg (hp j) (norm_nonneg _))).trans (hs l)
  have h (j : ι) (hj : j ∈ s) : w j * ‖u j‖ ≤ w j * err b j i +
      ∑ l ∈ s, w j * err b j l * ‖u l‖ := by
    have hji : j ≠ i := by rintro rfl; contradiction
    have he := ho j hj
    simp only [inner_sub_right,inner_sum,inner_smul_right,sub_eq_zero] at he
    have hh : u j = inner ℂ (b j) (b i) -
        ∑ l ∈ s, (inner ℂ (b j) (b l) - if j=l then 1 else 0) * u l := by
      rw [he]
      simp [sub_mul,mul_sub,sum_sub_distrib,hj,mul_comm]
    have hh' := norm_sub_le (inner ℂ (b j) (b i))
      (∑ l ∈ s, (inner ℂ (b j) (b l) - if j=l then 1 else 0) * u l)
    rw [← hh] at hh'
    have hh'' := hh'.trans (add_le_add le_rfl (norm_sum_le _ _))
    simpa only [err,if_neg hji,sub_zero,norm_mul,mul_add,mul_sum,mul_assoc] using
      mul_le_mul_of_nonneg_left hh'' (hp j)
  have hh := sum_le_sum h
  rw [sum_add_distrib,sum_comm (s := s) (t := s)] at hh
  have hb : (∑ l ∈ s, ∑ j ∈ s, w j * err b j l * ‖u l‖) ≤
      (∑ l ∈ s, w l * ‖u l‖) / 4 := by
    rw [sum_div]
    apply sum_le_sum
    intro l _
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (hsum l) (norm_nonneg _)).trans (by apply le_of_eq; ring)
  linarith [hsum i,hp i]

set_option maxHeartbeats 1000000 in
lemma orthStep {b : ι → H} {w : ι → ℝ} {c : E} {A : ℝ}
    (ha : 1 ≤ A) (hw : ∀ j, 1 ≤ w j) (hs : Small b w)
    (hn : ∀ j, ‖b j‖ = 1) (hl : ∀ j, Loc c (b j) (A * w j))
    {s : Finset ι} {i : ι} (hi : i ∉ s) (hwi : w i = 1) :
    ∃ f : H, ‖f‖ = 1 ∧ Loc c f (4*A) ∧
      f ∈ Submodule.span ℂ (b '' (↑(insert i s) : Set ι)) ∧
      ∀ j ∈ s, inner ℂ (b j) f = 0 := by
  let U := Submodule.span ℂ (b '' (↑s : Set ι))
  letI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ (s.finite_toSet.image b)
  let p := U.starProjection (b i)
  obtain ⟨u,he⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp
    (show p ∈ Submodule.span ℂ (b '' (↑s : Set ι)) from U.starProjection_apply_mem _)
  have ho (j : ι) (hj : j ∈ s) : inner ℂ (b j) (b i - p) = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal (K := U) _)
      _ (Submodule.subset_span (Set.mem_image_of_mem _ hj))
  have hc := coeff hw hs hi u (by rw [he]; exact ho)
  rw [hwi] at hc
  have hp : ‖p‖ ≤ 1/2 := by
    rw [← he]
    refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hc)
    intro j _
    rw [norm_smul,hn,mul_one]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw j)
  have hL : Loc c p (A * (1/2)) := by
    rw [← he]
    apply (Loc.sum s (fun j _ => (hl j).smul (u j))).mono
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ A))
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  have hd : 1/2 ≤ ‖b i - p‖ := by linarith [norm_sub_norm_le (b i) p,hn i]
  have hd' : 0 < ‖b i - p‖ := by linarith
  refine ⟨unit (b i - p),un (norm_pos_iff.mp hd'),?_,?_,?_⟩
  · apply (((hl i).sub hL).smul _).mono
    rw [norm_inv,norm_real,Real.norm_eq_abs,abs_norm,hwi]
    have hu : ‖b i - p‖⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ hd']; linarith
    nlinarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ A)]
  · apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.subset_span (Set.mem_image_of_mem _ (mem_insert_self _ _))
    · exact (Submodule.span_mono (Set.image_mono (show (↑s : Set ι) ⊆ ↑(insert i s)
        from coe_subset.mpr (subset_insert _ _)))) (U.starProjection_apply_mem _)
  · intro j hj
    rw [unit,inner_smul_right,ho j hj,mul_zero]

end GS

end

/- 边长为 n 个点的正方形点阵。用可求和的几何级数控制各行，界与 n 无关。 -/
section

open Finset
abbrev Grid (n : ℕ) := Fin n × Fin n
variable {n : ℕ}
def pt (i : Grid n) : E := !₂[(n:ℝ) + 32 * (i.1.val : ℝ),32 * (i.2.val : ℝ)]

set_option maxHeartbeats 1000000 in
lemma pts (i : Grid n) : (n:ℝ) ≤ ‖pt i‖ ∧ ‖pt i‖ ≤ 65 * n := by
  have h1 : (i.1.val:ℝ) ≤ n := by exact_mod_cast i.1.isLt.le
  have h2 : (i.2.val:ℝ) ≤ n := by exact_mod_cast i.2.isLt.le
  have h := nsq (pt i)
  simp [pt] at h; change ‖pt i‖^2 = _ at h
  have e : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ b → a^2 ≤ b^2 :=
    fun _ _ _ _ hab => by gcongr
  have hl := e n ((n:ℝ) + 32 * i.1.val) (by positivity) (by positivity) (by simp)
  have hu := e ((n:ℝ) + 32 * i.1.val) (33*n) (by positivity) (by positivity) (by linarith)
  have hv := e (32 * i.2.val) (32*n) (by positivity) (by positivity) (by linarith)
  constructor <;> nlinarith [norm_nonneg (pt i),sq_nonneg (32 * (i.2.val : ℝ))]

def code (i j : Fin n) : ℕ :=
  if i.val ≤ j.val then 2 * (j.val - i.val) else 2 * (i.val - j.val) - 1

lemma codeInj (i : Fin n) : Function.Injective (code i) := by
  intro j k h
  apply Fin.ext
  unfold code at h
  split_ifs at h <;> omega

lemma codeBound (i j : Fin n) :
    (code i j : ℝ) ≤ 2 * |(i.val : ℝ) - j.val| := by
  unfold code
  split
  · rename_i h
    rw [Nat.cast_mul,Nat.cast_sub h,abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    push_cast
    linarith
  · rename_i h
    have h' : j.val ≤ i.val := by omega
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_sub h',
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h'))]
    push_cast
    linarith

lemma codes (i : Fin n) : ∑ j, (1/2:ℝ)^code i j ≤ 2 := by
  rw [← sum_image (f := fun k => (1/2:ℝ)^k) (codeInj i).injOn]
  have hs := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  exact (hs.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq tsum_geometric_two

def idx (i j : Grid n) := code i.1 j.1 + code i.2 j.2

set_option maxHeartbeats 1000000 in
lemma idx_dist (i j : Grid n) : 8 * (idx i j : ℝ) ≤ dist (pt i) (pt j) := by
  have h1 := PiLp.norm_apply_le (pt i - pt j) 0
  have h2 := PiLp.norm_apply_le (pt i - pt j) 1
  simp [pt,Real.norm_eq_abs] at h1 h2
  simp only [idx,Nat.cast_add,dist_eq_norm,pt]
  have h3 := codeBound i.1 j.1
  have h4 := codeBound i.2 j.2
  rw [abs_le] at h1 h2
  have aux (a b r : ℝ) (hr : a - b ≤ r) (hr' : -(a-b) ≤ r) : |a-b| ≤ r := abs_le.mpr ⟨by linarith,hr⟩
  have b1 := aux i.1.val j.1.val (‖pt i - pt j‖/32) (by unfold pt; linarith) (by unfold pt; linarith)
  have b2 := aux i.2.val j.2.val (‖pt i - pt j‖/32) (by unfold pt; linarith) (by unfold pt; linarith)
  unfold pt at b1 b2; linarith

lemma exp_le_pow (m : ℕ) : Real.exp (-(m:ℝ)) ≤ (1/2:ℝ)^m := by
  rw [show -(m:ℝ) = (m:ℝ) * (-1) by ring,Real.exp_nat_mul]
  gcongr
  rw [Real.exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2) <;> linarith [Real.add_one_le_exp 1]

set_option maxHeartbeats 1000000 in
lemma pairBound {i j : Grid n} (h : i ≠ j) :
    (1 + dist (pt j) (pt i)) * ‖inner ℂ (v (pt j)) (v (pt i))‖ ≤
      (1/64:ℝ) * (1/2:ℝ)^idx i j := by
  have hi : 1 ≤ idx i j := by
    by_contra! h'
    apply h
    unfold idx at h'
    have he (k : Fin n) : code k k = 0 := by simp [code]
    exact Prod.ext (codeInj i.1 (by rw [he]; omega)) (codeInj i.2 (by rw [he]; omega))
  have hid := idx_dist i j
  rw [dist_comm] at hid
  have h' : (1:ℝ) ≤ idx i j := by exact_mod_cast hi
  rw [vi]
  have he := Real.add_one_le_exp (dist (pt j) (pt i))
  refine le_trans (mul_le_mul_of_nonneg_right (by linarith : 1 + dist (pt j) (pt i) ≤ Real.exp (dist (pt j) (pt i)))
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add]
  refine le_trans ?_ (show Real.exp (-((6 + idx i j : ℕ):ℝ)) ≤ _ from
    (exp_le_pow _).trans_eq (by rw [pow_add]; norm_num))
  rw [Real.exp_le_exp]
  push_cast
  nlinarith [sq_nonneg (dist (pt j) (pt i) - 8)]

lemma rows (i : Grid n) : (∑ j, (1/64:ℝ) * (1/2:ℝ)^idx i j) ≤ 1/8 := by
  simp only [idx,Fintype.sum_prod_type,pow_add,← mul_sum,← sum_mul]
  have h := mul_le_mul (codes i.1) (codes i.2) (by positivity) (by norm_num)
  nlinarith

end

/- 把任意有限正交组和远处点阵一起考虑。先固定有限组，再取足够大的 n。 -/
section

open Finset
variable {n : ℕ} {ι : Type} [Fintype ι] {a : ι → H}

structure Ready (a : ι → H) (n : ℕ) : Prop where
  big : (1:ℝ) ≤ n
  num : Fintype.card ι ≤ n^2
  ort : Orthonormal ℂ a
  mem : ∀ i, a i ∈ T
  loc : ∀ i, Loc 0 (a i) n
  dec : ∀ i x, ‖inner ℂ (a i) (v x)‖ ≤ n * Real.exp (-‖x‖)
  low : 200 * (n:ℝ)^4 * Real.exp (-n) ≤ 1/8

set_option maxHeartbeats 1000000 in
lemma ready (ho : Orthonormal ℂ a) (hm : ∀ i, a i ∈ T) : ∃ n : ℕ, Ready a n := by
  have h1 (i : ι) : ∀ᶠ n : ℕ in atTop, Loc 0 (a i) n := by
    obtain ⟨A,h⟩ := tloc (hm i)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with n hn
    exact h.mono hn
  have h2 (i : ι) : ∀ᶠ n : ℕ in atTop, ∀ x, ‖inner ℂ (a i) (v x)‖ ≤ n * Real.exp (-‖x‖) := by
    obtain ⟨C,h⟩ := decay (hm i)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn x
    exact (h x).trans (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le)
  have h3 : Tendsto (fun n : ℕ => 200 * (n:ℝ)^4 * Real.exp (-n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,mul_assoc] using
      (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 200)
  suffices ∀ᶠ n : ℕ in atTop, Ready a n from this.exists
  filter_upwards [eventually_all.mpr h1,eventually_all.mpr h2,
    h3.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),eventually_ge_atTop 1,
    eventually_ge_atTop (Fintype.card ι)] with n hl hd he hn hc
  exact ⟨by exact_mod_cast hn,hc.trans (Nat.le_self_pow (by decide) n),ho,hm,hl,hd,he⟩

def fam (a : ι → H) (n : ℕ) : ι ⊕ Grid n → H := Sum.elim a (fun i => v (pt i))
def wt (ι : Type) (t : Grid n) : ι ⊕ Grid n → ℝ :=
  Sum.elim (fun _ => 200 * (n:ℝ)) (fun j => 1 + dist (pt j) (pt t))

lemma widths (h : Ready a n) (t : Grid n) (j : ι ⊕ Grid n) :
    1 ≤ wt ι t j ∧ wt ι t j ≤ 200 * (n:ℝ) := by
  cases j with
  | inl l => simp only [wt,Sum.elim_inl]; constructor <;> linarith [h.big]
  | inr l =>
    simp only [wt,Sum.elim_inr]
    constructor
    · simp
    · linarith [dist_le_norm_add_norm (pt l) (pt t), (pts l).2, (pts t).2,h.big]

lemma crossSum {β : Type} [Fintype β] (h : Ready a n) (hc : Fintype.card β ≤ n^2)
    (f : β → ℝ) (hf : ∀ i, f i ≤ 200 * n * (n * Real.exp (-n))) :
    ∑ i, f i ≤ 1/8 := by
  refine (sum_le_sum (s := univ) (fun i _ => hf i)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hh : (Fintype.card β:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hc
  apply (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 200 * (n:ℝ) * (n * Real.exp (-n)))).trans
  exact le_trans (le_of_eq (by ring)) h.low

set_option maxHeartbeats 1000000 in
lemma sm [DecidableEq ι] (h : Ready a n) (t : Grid n) :
    Small (fam a n) (wt ι t) := by
  have hd (i : ι) (j : Grid n) : ‖inner ℂ (a i) (v (pt j))‖ ≤ n * Real.exp (-n) :=
    (h.dec i (pt j)).trans (by gcongr; exact (pts j).1)
  intro l
  rw [Fintype.sum_sum_type]
  have hl := (widths h t l).1
  cases l with
  | inl i =>
    have he (j : ι) : err (fam a n) (Sum.inl j) (Sum.inl i) = 0 := by
      simp [err,fam,orthonormal_iff_ite.mp h.ort]
    simp only [he,mul_zero,sum_const_zero,zero_add]
    refine le_trans (crossSum h (β := Grid n) (by simp [Grid,pow_two]) _ ?_) (by linarith)
    intro j
    have hh : err (fam a n) (Sum.inr j) (Sum.inl i) = ‖inner ℂ (a i) (v (pt j))‖ := by
      simp [err,fam, norm_inner_symm (v (pt j)) (a i)]
    rw [hh]
    exact mul_le_mul (widths h t _).2 (hd i j) (norm_nonneg _) (by positivity)
  | inr i =>
    refine le_trans (add_le_add (crossSum h h.num _ ?_) ?_)
      (show 1/8 + wt ι t (Sum.inr i) * (1/8) ≤ _ by linarith)
    · intro j
      have hh : err (fam a n) (Sum.inl j) (Sum.inr i) = ‖inner ℂ (a j) (v (pt i))‖ := by
        simp [err,fam]
      rw [hh]
      exact mul_le_mul (widths h t _).2 (hd j i) (norm_nonneg _) (by positivity)
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (rows i) (by linarith : 0 ≤ wt ι t (Sum.inr i)))
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      by_cases e : i=j
      · subst j
        simp [err,fam,inner_self_eq_norm_sq_to_K,vn]
        <;> positivity
      · have hh : err (fam a n) (Sum.inr j) (Sum.inr i) =
            ‖inner ℂ (v (pt j)) (v (pt i))‖ := by simp [err,fam,Ne.symm e]
        rw [hh]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairBound e) (by linarith : 0 ≤ wt ι t (Sum.inr i)))
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        simp only [wt,Sum.elim_inr]
        nlinarith [dist_triangle (pt j) (pt i) (pt t), dist_nonneg (x := pt i) (y := pt t),
          dist_nonneg (x := pt j) (y := pt i)]

lemma floc {A : ℝ} (ha : 1 ≤ A) (hv : ∀ x, Loc x (v x) A)
    (h : Ready a n) (t : Grid n) (j : ι ⊕ Grid n) :
    Loc (pt t) (fam a n j) (A * wt ι t j) := by
  cases j with
  | inl i =>
    apply ((h.loc i).move (pt t)).mono
    simp only [wt,Sum.elim_inl,dist_zero_left,h.ort.1 i]
    nlinarith [(pts t).2,h.big]
  | inr i =>
    apply ((hv (pt i)).move (pt t)).mono
    simp only [wt,Sum.elim_inr,vn]
    nlinarith [dist_nonneg (x := pt i) (y := pt t)]

end

/- 将点阵正交化，再将其归一化平均向量替换为 r。每个新向量中 r 的系数为 1/n，抵消了距离的线性增长。 -/
section

open Finset
variable {n : ℕ} {ι : Type} [Fintype ι] {a : ι → H} {A : ℝ}

lemma span_zero {b : ι → H} {s : Finset ι} {u w : H}
    (hu : u ∈ Submodule.span ℂ (b '' (↑s : Set ι)))
    (hw : ∀ j ∈ s, inner ℂ (b j) w = 0) : inner ℂ u w = 0 := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hu
  rw [sum_inner]
  exact sum_eq_zero (fun j hj => by rw [inner_smul_left,hw j hj,mul_zero])

set_option maxHeartbeats 1000000 in
lemma grid (ha : 1 ≤ A) (hv : ∀ x, Loc x (v x) A) (h : Ready a n) :
    ∃ u : Grid n → H, Orthonormal ℂ u ∧ (∀ i, u i ∈ T) ∧ (∀ i, Loc (pt i) (u i) (4*A)) ∧
      ∀ j i, inner ℂ (a j) (u i) = 0 := by
  classical
  let e := Fintype.equivFin (Grid n)
  let s (i : Grid n) := univ.filter (Sum.elim (fun _ : ι => True) (fun j => e j < e i))
  have hn : ∀ j, ‖fam a n j‖ = 1 := by
    rintro (j|j)
    · exact h.ort.1 j
    · exact vn _
  have step (i : Grid n) := orthStep ha (fun j => (widths h i j).1) (sm h i)
    hn (floc ha hv h i) (s := s i) (i := Sum.inr i) (by simp [s]) (by simp [wt])
  choose u un ul um uo using step
  have cross (i j : Grid n) (hij : e i < e j) : inner ℂ (u i) (u j) = 0 := by
    apply span_zero (um i)
    intro l hl
    apply uo j
    rcases mem_insert.mp hl with rfl|hl
    · simp [s,hij]
    · cases l with
      | inl k => simp [s]
      | inr k => simp [s] at hl ⊢; exact hl.trans hij
  refine ⟨u,⟨un,?_⟩,?_,ul,fun j i => uo i (Sum.inl j) (by simp [s])⟩
  · intro i j hij
    rcases lt_or_gt_of_ne (e.injective.ne hij) with hlt|hgt
    · exact cross _ _ hlt
    · exact inner_eq_zero_symm.mp (cross _ _ hgt)
  · intro i
    apply (Submodule.span_le.mpr ?_) (um i)
    rintro _ ⟨j,_,rfl⟩
    cases j with
    | inl k => exact h.mem k
    | inr k => exact vt _

lemma onsq {b : ι → H} (hb : Orthonormal ℂ b) (c : ι → ℂ) :
    ‖∑ i, c i • b i‖ ^ 2 = ∑ i, ‖c i‖^2 := by
  have h := hb.inner_sum c c univ
  rw [inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.ofReal_eq_complex_ofReal,← ofReal_pow,mul_comm (conj _) _,Complex.mul_conj,
    normSq_eq_norm_sq,← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

lemma gsCard : (Fintype.card (Grid n):ℝ) = (n:ℝ)^2 := by
  simp [Grid,pow_two]

set_option maxHeartbeats 1000000 in
lemma sumLoc {u : Grid n → H} (hu : Orthonormal ℂ u) (hl : ∀ i, Loc (pt i) (u i) (4*A))
    (t : Grid n) : Loc (pt t) (∑ i, u i) ((n:ℝ)^2 * (4*A + 130)) := by
  choose w hw hb using hl
  let c (i : Grid n) := Z (pt i) - Z (pt t)
  have hw' := W.sum univ (fun i _ => (hw i).move (pt t))
  refine ⟨_,hw',?_⟩
  rw [sum_add_distrib]
  have h1 : ‖∑ i, w i‖ ≤ (n:ℝ)^2 * (4*A) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hb i)).trans ?_)
    rw [sum_const, card_univ,nsmul_eq_mul,gsCard]
  have h2 : ‖∑ i, c i • u i‖ ≤ (n:ℝ)^2 * 130 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [onsq hu]
    have h3 (i : Grid n) : ‖c i‖^2 ≤ (130 * (n:ℝ))^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      unfold c
      rw [zd]
      linarith [dist_le_norm_add_norm (pt i) (pt t),(pts i).2,(pts t).2]
    refine (sum_le_sum (fun i _ => h3 i)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul,gsCard]
    apply le_of_eq; ring
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

def mean (u : Grid n → H) : H := (n:ℂ)⁻¹ • ∑ i, u i

lemma cardC : (Fintype.card (Grid n):ℂ) = (n:ℂ)^2 := by simp [Grid,pow_two]

lemma ortMean {u : Grid n → H} (hu : Orthonormal ℂ u) (hn : (n:ℂ) ≠ 0) (i : Grid n) :
    inner ℂ (u i) (mean u) = (n:ℂ)⁻¹ := by
  simp [mean,inner_smul_right,inner_sum,orthonormal_iff_ite.mp hu]

lemma meanOr {u : Grid n → H} (hu : Orthonormal ℂ u) (hn : (n:ℂ) ≠ 0) :
    inner ℂ (mean u) (mean u) = 1 := by
  have e (z : H) : inner ℂ (mean u) z = (n:ℂ)⁻¹ * ∑ i, inner ℂ (u i) z := by
    simp [mean,inner_smul_left,sum_inner]
  rw [e]
  simp_rw [ortMean hu hn]
  rw [sum_const,card_univ,nsmul_eq_mul,cardC]
  field_simp

def mix (r : H) (u : Grid n → H) (i : Grid n) := u i + (n:ℂ)⁻¹ • (r - mean u)

set_option maxHeartbeats 1000000 in
lemma mixOrth {u : Grid n → H} (hu : Orthonormal ℂ u) (hn : (n:ℂ) ≠ 0)
    {r : H} (hr : ‖r‖ = 1) (ho : ∀ i, inner ℂ r (u i) = 0) :
    Orthonormal ℂ (mix r u) := by
  have h1 (i : Grid n) : inner ℂ (mean u) (u i) = (n:ℂ)⁻¹ := by
    rw [← inner_conj_symm,ortMean hu hn]; simp
  have h2 : inner ℂ r (mean u) = 0 := by simp [mean,inner_smul_right,inner_sum,ho]
  have h3 : inner ℂ (mean u) r = 0 := inner_eq_zero_symm.mp h2
  have h4 (i : Grid n) : inner ℂ (u i) r = 0 := inner_eq_zero_symm.mp (ho _)
  have h5 : inner ℂ r r = 1 := by simp [inner_self_eq_norm_sq_to_K,hr]
  rw [orthonormal_iff_ite]
  intro i j
  simp only [mix,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    inner_sub_left,inner_sub_right,h1,h2,h3,h4,h5,ho,meanOr hu hn,ortMean hu hn,
    orthonormal_iff_ite.mp hu,map_inv₀,map_natCast]
  ring

lemma mixSpan (u : Grid n → H) (hn : (n:ℂ) ≠ 0) (r : H) :
    r ∈ Submodule.span ℂ (Set.range (mix r u)) := by
  have he : (n:ℂ)⁻¹ • (∑ i, mix r u i) = r := by
    unfold mix
    rw [sum_add_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℂ,cardC,
      smul_add,smul_smul,smul_smul, show (n:ℂ)⁻¹ * (n:ℂ)^2 * (n:ℂ)⁻¹ = 1 by field_simp,
      one_smul]
    change mean u + (r - mean u) = r
    abel
  have h : (n:ℂ)⁻¹ • (∑ i, mix r u i) ∈ Submodule.span ℂ (Set.range (mix r u)) := by
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro i _
    exact Submodule.subset_span (Set.mem_range_self i)
  rwa [he] at h

set_option maxHeartbeats 1000000 in
lemma mixLoc {u : Grid n → H} (hu : Orthonormal ℂ u) (hn : (1:ℝ) ≤ n)
    (hl : ∀ i, Loc (pt i) (u i) (4*A))
    {r : H} (hr : ‖r‖ = 1) (hrl : Loc 0 r n) (i : Grid n) :
    Loc (pt i) (mix r u i) (8*A + 196) := by
  have hl' := (sumLoc hu hl i).smul (n:ℂ)⁻¹
  apply ((hl i).add (((hrl.move (pt i)).sub hl').smul (n:ℂ)⁻¹)).mono
  rw [dist_zero_left,hr,norm_inv,Complex.norm_natCast]
  have hn' : 0 < (n:ℝ) := by linarith
  have he : ‖pt i‖ ≤ 65 * (n:ℝ) := (pts i).2
  have hle : 4*A + (n:ℝ)⁻¹ * ((n + ‖pt i‖ * 1) + (n:ℝ)⁻¹ * ((n:ℝ)^2 * (4*A+130))) ≤
      4*A + (n:ℝ)⁻¹ * ((n + 65 * n * 1) + (n:ℝ)⁻¹ * ((n:ℝ)^2 * (4*A+130))) := by gcongr
  exact hle.trans (by apply le_of_eq; field_simp; ring)

end

/- 扩张有限正交组。把目标向量在旧组正交补中的归一化残差作为 r，确保目标属于新组的线性张成空间。 -/
section

abbrev On (s : Set H) := Orthonormal ℂ (Subtype.val : s → H)

variable {s t : Set H} {A : ℝ} {r : H}

lemma onUnion (hs : On s) (ht : On t) (ho : ∀ x ∈ s, ∀ y ∈ t, inner ℂ x y = 0) :
    On (s ∪ t) := by
  constructor
  · rintro ⟨x,hx|hx⟩
    · exact hs.1 ⟨x,hx⟩
    · exact ht.1 ⟨x,hx⟩
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ hne
    have h : x ≠ y := fun e => hne (Subtype.ext e)
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact hs.2 (show (⟨x,hx⟩ : s) ≠ ⟨y,hy⟩ from fun e => h (congrArg Subtype.val e))
    · exact ho _ hx _ hy
    · exact inner_eq_zero_symm.mp (ho _ hy _ hx)
    · exact ht.2 (show (⟨x,hx⟩ : t) ≠ ⟨y,hy⟩ from fun e => h (congrArg Subtype.val e))

structure Good (A : ℝ) (s : Set H) : Prop where
  fin : s.Finite
  ort : On s
  mem : ∀ f ∈ s, f ∈ T
  loc : ∀ f ∈ s, ∃ c, Loc c f (8*A + 196)

set_option maxHeartbeats 1000000 in
lemma fill (ha : 1 ≤ A) (hv : ∀ x, Loc x (v x) A)
    (hs : Good A s) (hr : r ∈ T) (hn : ‖r‖ = 1)
    (ho : ∀ x ∈ s, inner ℂ x r = 0) :
    ∃ t : Set H, Good A t ∧ s ⊆ t ∧ r ∈ Submodule.span ℂ t := by
  classical
  let b := s ∪ {r}
  have hfin : b.Finite := hs.fin.union (Set.finite_singleton _)
  letI := hfin.fintype
  have hb : On b := by
    apply onUnion hs.ort
    · constructor
      · rintro ⟨x,hx⟩; change x = r at hx; exact hx.symm ▸ hn
      · intro i j hij
        exact (hij (Subtype.ext ((show i.val = r from i.property).trans
          (show j.val = r from j.property).symm))).elim
    · rintro x hx y (hy : y = r)
      rw [hy]
      exact ho x hx
  have hm : ∀ i : b, i.val ∈ T := by
    rintro ⟨x,hx|hx⟩
    · exact hs.mem _ hx
    · change x = r at hx; subst x; exact hr
  obtain ⟨n,h⟩ := ready hb hm
  obtain ⟨u,hu,ut,ul,uo⟩ := grid ha hv h
  have nz : (n:ℂ) ≠ 0 := by
    have hn' : 1 ≤ n := by exact_mod_cast h.big
    exact_mod_cast (show n ≠ 0 by omega)
  let ir : b := ⟨r,Or.inr rfl⟩
  have hon := mixOrth hu nz hn (uo ir)
  have ht : ∀ i, mix r u i ∈ T := by
    intro i
    exact T.add_mem (ut i) (T.smul_mem _ (T.sub_mem hr (T.smul_mem _ (T.sum_mem fun j _ => ut j))))
  have hx : ∀ x ∈ s, ∀ y ∈ Set.range (mix r u), inner ℂ x y = 0 := by
    rintro x hx _ ⟨i,rfl⟩
    have ho' : ∀ j, inner ℂ x (u j) = 0 := uo ⟨x,Or.inl hx⟩
    simp [mix,mean,inner_add_right,inner_sub_right,inner_smul_right,inner_sum,ho x hx,ho']
  refine ⟨s ∪ Set.range (mix r u), ⟨hs.fin.union (Set.finite_range _),
    onUnion hs.ort hon.toSubtypeRange hx, ?_, ?_⟩, Set.subset_union_left,
    Submodule.span_mono Set.subset_union_right (mixSpan u nz r)⟩
  · rintro x (hx|⟨i,rfl⟩)
    · exact hs.mem _ hx
    · exact ht i
  · rintro x (hx|⟨i,rfl⟩)
    · exact hs.loc _ hx
    · exact ⟨_,mixLoc hu h.big ul hn (h.loc ir) i⟩

set_option maxHeartbeats 1000000 in
lemma advance (ha : 1 ≤ A) (hv : ∀ x, Loc x (v x) A)
    (hs : Good A s) (y : H) (hy : y ∈ T) :
    ∃ t : Set H, Good A t ∧ s ⊆ t ∧ y ∈ Submodule.span ℂ t := by
  classical
  let U := Submodule.span ℂ s
  letI : FiniteDimensional ℂ U := FiniteDimensional.span_of_finite ℂ hs.fin
  let p := U.starProjection y
  have hp : p ∈ U := U.starProjection_apply_mem _
  by_cases he : y - p = 0
  · exact ⟨s,hs,Set.Subset.rfl, (sub_eq_zero.mp he).symm ▸ hp⟩
  have le : U ≤ T := Submodule.span_le.mpr fun x hx => hs.mem x hx
  have hr : unit (y-p) ∈ T := T.smul_mem _ (T.sub_mem hy (le hp))
  have ho (x : H) (hx : x ∈ s) : inner ℂ x (unit (y-p)) = 0 := by
    have h1 : inner ℂ x (y-p) = 0 :=
      (Submodule.mem_orthogonal U _).mp (Submodule.sub_starProjection_mem_orthogonal y)
        _ (Submodule.subset_span hx)
    rw [unit,inner_smul_right,h1,mul_zero]
  obtain ⟨t,ht,hst,hu⟩ := fill ha hv hs hr (un he) ho
  have hb := (Submodule.span ℂ t).smul_mem (‖y-p‖:ℂ) hu
  rw [unit,smul_inv_smul₀ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr he))] at hb
  have h' := (Submodule.span ℂ t).add_mem hb (Submodule.span_mono hst hp)
  rw [sub_add_cancel] at h'
  exact ⟨t,ht,hst,h'⟩

end

/- 逐次纳入稠密点集上的核截面。所有阶段共用同一个二阶矩上界。 -/
open TopologicalSpace

set_option maxHeartbeats 1000000 in
lemma basisExists :
    ∃ (ι : Type) (ψ : ι → H) (μ : ι → E), WannierBasis proj ψ μ := by
  classical
  obtain ⟨A,ha,hv⟩ := vloc
  let S := {s : Set H // Good A s}
  have h0 : Good A ∅ :=
    ⟨Set.finite_empty,orthonormal_empty ℂ H, by simp, by simp⟩
  let y (n : ℕ) := q (denseSeq E n)
  have hnext (n : ℕ) (s : S) : ∃ t : S, s.val ⊆ t.val ∧ y n ∈ Submodule.span ℂ t.val := by
    obtain ⟨t,ht,hs,hy⟩ := advance ha hv s.property (y n) (qt _)
    exact ⟨⟨t,ht⟩,hs,hy⟩
  choose next hsub hmem using hnext
  let z : ℕ → S := Nat.rec (motive := fun _ => S) ⟨∅,h0⟩ next
  let s (n : ℕ) := (z n).val
  have hs (n : ℕ) : Good A (s n) := (z n).property
  have hm : Monotone s := monotone_nat_of_le_succ (fun n => hsub n (z n))
  let b := ⋃ i, s i
  have hb : On b := orthonormal_iUnion_of_directed hm.directed_le (fun i => (hs i).ort)
  have hl (i : b) : ∃ c, Loc c i.val (8*A+196) := by
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp i.property
    exact (hs j).loc i.val hj
  choose μ hμ using hl
  refine ⟨b,Subtype.val,μ,hb,?_, 1+(8*A+196)^2, by positivity,
    fun i => (hμ i).endpt (hb.1 i)⟩
  rw [Subtype.range_val,prange]
  apply le_antisymm
  · apply Submodule.topologicalClosure_minimal _ _ T.isClosed_topologicalClosure
    apply Submodule.span_le.mpr
    intro f hf
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hf
    exact T.le_topologicalClosure ((hs j).mem f hj)
  · apply Submodule.topologicalClosure_minimal _ _ (Submodule.span ℂ b).isClosed_topologicalClosure
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    apply (denseRange_denseSeq E).induction_on (p := fun x => q x ∈ (Submodule.span ℂ b).topologicalClosure) x
    · exact (Submodule.span ℂ b).isClosed_topologicalClosure.preimage cq
    · intro n
      apply (Submodule.span ℂ b).le_topologicalClosure
      exact Submodule.span_mono (show s (n+1) ⊆ b from Set.subset_iUnion s (n+1)) (hmem n (z n))

end Landau

theorem OMA.disproof : ¬ (type_of% @OMA.S_finite_second_moment_wannier_basis_chern_trivial.main) := by
  intro h
  obtain ⟨ι,ψ,μ,hw⟩ := Landau.basisExists
  exact Landau.wrong (h Landau.k Landau.proj ι ψ μ Landau.kp Landau.kl hw)

end
