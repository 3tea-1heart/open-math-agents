import OMAStatements.S_arxiv_2002_05309_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace

namespace OMA.P_arxiv_2002_05309_c2

section det
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subgradient of a strongly convex function gives a quadratic lower bound. -/
lemma sc_sub {K : Set E} {m : ℝ} {φ : E → ℝ} (hφ : StrongConvexOn K m φ) {u g : E} (hu : u ∈ K)
    (hg : ∀ x' ∈ K, φ u + ⟪g, x' - u⟫_ℝ ≤ φ x') :
    ∀ x' ∈ K, φ u + ⟪g, x' - u⟫_ℝ + m / 2 * ‖x' - u‖ ^ 2 ≤ φ x' := by
  intro x' hx'
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 →
      φ u + ⟪g, x' - u⟫_ℝ + m / 2 * ‖x' - u‖ ^ 2 - φ x' ≤ θ * (m / 2 * ‖x' - u‖ ^ 2) := by
    intro θ h0 h1
    have h2 := hφ.2 hu hx' (show (0 : ℝ) ≤ 1 - θ by linarith) h0.le (by ring)
    have hmem : (1 - θ) • u + θ • x' ∈ K := hφ.1 hu hx' (by linarith) h0.le (by ring)
    have h3 := hg _ hmem
    have h4 : (1 - θ) • u + θ • x' - u = θ • (x' - u) := by
      simp only [smul_sub, sub_smul, one_smul]; abel
    rw [h4, inner_smul_right] at h3
    simp only [smul_eq_mul] at h2
    rw [norm_sub_rev u x'] at h2
    have h5 : θ * (φ u + ⟪g, x' - u⟫_ℝ + m / 2 * ‖x' - u‖ ^ 2 - φ x') ≤
        θ * (θ * (m / 2 * ‖x' - u‖ ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left h5 h0
  by_contra hcon
  push Not at hcon
  set A := φ u + ⟪g, x' - u⟫_ℝ + m / 2 * ‖x' - u‖ ^ 2 - φ x' with hA
  have hApos : 0 < A := by linarith
  set c := m / 2 * ‖x' - u‖ ^ 2 with hc
  have hk := key (min (1/2) (A / (2 * (|c| + 1)))) (by positivity)
    (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
  have h6 : min (1/2) (A / (2 * (|c| + 1))) * c ≤ A / (2 * (|c| + 1)) * |c| := by
    have q : (0 : ℝ) ≤ min (1/2) (A / (2 * (|c| + 1))) := by positivity
    exact (mul_le_mul_of_nonneg_left (le_abs_self c) q).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg c))
  have h7 : A / (2 * (|c| + 1)) * |c| ≤ A / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg c]
  linarith

/-- Projection onto a nonempty closed convex set. -/
lemma exists_proj [CompleteSpace E] {K : Set E} (hc : IsClosed K) (hv : Convex ℝ K)
    (hn : K.Nonempty) :
    ∃ π : E → E, Continuous π ∧ (∀ x, π x ∈ K) ∧ ∀ x, ∀ u ∈ K, ‖π x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 := by
  choose π hπ hmin using fun x ↦ exists_norm_eq_iInf_of_complete_convex hn hc.isComplete hv x
  have hin : ∀ x, ∀ w ∈ K, ⟪x - π x, w - π x⟫_ℝ ≤ 0 := fun x ↦
    (norm_eq_iInf_iff_real_inner_le_zero hv (hπ x)).1 (hmin x)
  refine ⟨π, ?_, hπ, ?_⟩
  · have : LipschitzWith 1 π := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]
      have h1 := hin x _ (hπ y)
      have h2 := hin y _ (hπ x)
      have h3 : ‖π x - π y‖ ^ 2 ≤ ⟪x - y, π x - π y⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right] at *
        linarith
      have h4 := real_inner_le_norm (x - y) (π x - π y)
      by_contra hlt
      push Not at hlt
      nlinarith [norm_nonneg (x - y), norm_nonneg (π x - π y)]
    exact this.continuous
  · intro x u hu
    have h1 := hin x u hu
    have h2 : x - u = (x - π x) - (u - π x) := by abel
    rw [h2, @norm_sub_sq_real _ _ _ (x - π x), norm_sub_rev u (π x)]
    nlinarith [sq_nonneg ‖x - π x‖]

/-- One projected step. -/
lemma proj_step {K : Set E} {π : E → E} (hπ : ∀ x, ∀ u ∈ K, ‖π x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2)
    (x g : E) (η : ℝ) {u : E} (hu : u ∈ K) :
    ‖π (x - η • g) - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * η * ⟪g, x - u⟫_ℝ + η ^ 2 * ‖g‖ ^ 2 := by
  refine (hπ _ u hu).trans (le_of_eq ?_)
  have h2 : x - η • g - u = (x - u) - η • g := by abel
  rw [h2, @norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm, mul_pow,
    Real.norm_eq_abs, sq_abs]
  ring

lemma telescope {m : ℝ} (hm : 0 < m) {x g : ℕ → E} {u : E}
    (hstep : ∀ t : ℕ, ‖x (t + 1) - u‖ ^ 2 ≤ ‖x t - u‖ ^ 2
      - 2 * (4 / (m * (t + 1))) * ⟪g t, x t - u⟫_ℝ + (4 / (m * (t + 1))) ^ 2 * ‖g t‖ ^ 2) (T : ℕ) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ⟪g t, x t - u⟫_ℝ + m / 8 * T ^ 2 * ‖x T - u‖ ^ 2 ≤
      2 / m * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2 +
        m / 8 * ∑ t ∈ Finset.range T, (2 * (t : ℝ) + 1) * ‖x t - u‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hT : (0 : ℝ) < T + 1 := by positivity
    have h := mul_le_mul_of_nonneg_left (hstep T) (show 0 ≤ m / 8 * ((T : ℝ) + 1) ^ 2 by positivity)
    have e : m / 8 * ((T : ℝ) + 1) ^ 2 * (‖x T - u‖ ^ 2
      - 2 * (4 / (m * (T + 1))) * ⟪g T, x T - u⟫_ℝ + (4 / (m * (T + 1))) ^ 2 * ‖g T‖ ^ 2) =
        m / 8 * ((T : ℝ) + 1) ^ 2 * ‖x T - u‖ ^ 2 - (T + 1) * ⟪g T, x T - u⟫_ℝ
          + 2 / m * ‖g T‖ ^ 2 := by
      field_simp
      ring
    rw [e] at h
    push_cast
    linarith

/-- The pathwise bound for one of the two players. -/
lemma pathwise {m : ℝ} (hm : 0 < m) {x g p : ℕ → E} {u us : E}
    (hstep : ∀ t : ℕ, ‖x (t + 1) - u‖ ^ 2 ≤ ‖x t - u‖ ^ 2
      - 2 * (4 / (m * (t + 1))) * ⟪g t, x t - u⟫_ℝ + (4 / (m * (t + 1))) ^ 2 * ‖g t‖ ^ 2)
    (T : ℕ) {W : ℝ} (hW : W = ∑ t ∈ Finset.range T, ((t : ℝ) + 1)) (hWpos : 0 < W) :
    ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (⟪p t, x t - u⟫_ℝ - m / 2 * ‖x t - u‖ ^ 2) ≤
      2 / m * ∑ t ∈ Finset.range T, ‖g t‖ ^ 2
      + ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ⟪x t - us, p t - g t⟫_ℝ
      + 2 / (m * W) * ‖∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t - g t)‖ ^ 2
      + m / 4 * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ‖x t - us‖ ^ 2 := by
  have h1 := telescope hm hstep T
  set Sg := ∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t - g t) with hS
  have h2 : 0 ≤ m / 8 * T ^ 2 * ‖x T - u‖ ^ 2 := by positivity
  have h3 : ⟪Sg, us - u⟫_ℝ = ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ⟪p t - g t, us - u⟫_ℝ := by
    rw [hS, sum_inner]; simp only [real_inner_smul_left]
  have h4 : ⟪Sg, us - u⟫_ℝ ≤ m / 8 * W * ‖us - u‖ ^ 2 + 2 / (m * W) * ‖Sg‖ ^ 2 := by
    have h5 := real_inner_le_norm Sg (us - u)
    have h6 : m / 8 * W * ‖us - u‖ ^ 2 + 2 / (m * W) * ‖Sg‖ ^ 2 - ‖Sg‖ * ‖us - u‖ =
        (m * W * ‖us - u‖ - 4 * ‖Sg‖) ^ 2 / (8 * (m * W)) := by
      field_simp
      ring
    have h7 : 0 ≤ (m * W * ‖us - u‖ - 4 * ‖Sg‖) ^ 2 / (8 * (m * W)) := by positivity
    linarith
  have h8 : m / 8 * W * ‖us - u‖ ^ 2 =
      ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (m / 8 * ‖us - u‖ ^ 2) := by
    rw [hW, ← Finset.sum_mul]; ring
  have h9 : ∀ t ∈ Finset.range T,
      ((t : ℝ) + 1) * (⟪p t, x t - u⟫_ℝ - m / 2 * ‖x t - u‖ ^ 2) ≤
      ((t : ℝ) + 1) * ⟪g t, x t - u⟫_ℝ - m / 8 * ((2 * (t : ℝ) + 1) * ‖x t - u‖ ^ 2)
      + ((t : ℝ) + 1) * ⟪x t - us, p t - g t⟫_ℝ + ((t : ℝ) + 1) * ⟪p t - g t, us - u⟫_ℝ
      - ((t : ℝ) + 1) * (m / 8 * ‖us - u‖ ^ 2) + m / 4 * (((t : ℝ) + 1) * ‖x t - us‖ ^ 2) := by
    intro t _
    have a1 : ⟪p t, x t - u⟫_ℝ =
        ⟪g t, x t - u⟫_ℝ + ⟪x t - us, p t - g t⟫_ℝ + ⟪p t - g t, us - u⟫_ℝ := by
      rw [real_inner_comm (p t - g t) (x t - us)]
      simp only [inner_sub_left, inner_sub_right]; ring
    have a2 : ‖us - u‖ ^ 2 ≤ 2 * ‖x t - u‖ ^ 2 + 2 * ‖x t - us‖ ^ 2 := by
      have b1 : us - u = (x t - u) - (x t - us) := by abel
      have b2 := norm_sub_le (x t - u) (x t - us)
      rw [← b1] at b2
      nlinarith [norm_nonneg (us - u), sq_nonneg (‖x t - u‖ - ‖x t - us‖)]
    have ht : (0 : ℝ) ≤ t := by positivity
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ ((t : ℝ) + 1) * (m / 8) by positivity)
    have a4 : 0 ≤ m * ‖x t - u‖ ^ 2 := by positivity
    rw [a1]
    linarith [mul_nonneg ht a4]
  have h10 := Finset.sum_le_sum h9
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h10
  linarith

end det


section prob
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma iadd {F Ω : Type*} [NormedAddCommGroup F] [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → F}
    (hf : Integrable f Q) (hg : Integrable g Q) : Integrable (fun ω ↦ f ω + g ω) Q := hf.add hg

lemma isub {F Ω : Type*} [NormedAddCommGroup F] [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → F}
    (hf : Integrable f Q) (hg : Integrable g Q) : Integrable (fun ω ↦ f ω - g ω) Q := hf.sub hg

lemma integrable_inner' {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f g : Ω → E}
    (hf : MemLp f 2 Q) (hg : MemLp g 2 Q) : Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) Q := by
  have h1 : Integrable (fun ω ↦ ‖f ω‖ * ‖g ω‖) Q := hf.norm.integrable_mul hg.norm
  refine h1.mono (hf.1.inner hg.1) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖f ω‖ * ‖g ω‖)]
  exact abs_real_inner_le_norm _ _

omit [InnerProductSpace ℝ E] in
lemma sq_int {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f : Ω → E}
    (hf : MemLp f 2 Q) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) Q :=
  (memLp_two_iff_integrable_sq_norm hf.1).1 hf

omit [InnerProductSpace ℝ E] in
lemma memLp_of_moment {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {f : Ω → E}
    (hf : AEStronglyMeasurable f Q) {B : ℝ}
    (h : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal (B ^ 2)) :
    MemLp f 2 Q ∧ ∫ ω, ‖f ω‖ ^ 2 ∂Q ≤ B ^ 2 := by
  have e : ∀ ω, ‖f ω‖ₑ ^ 2 = ENNReal.ofReal (‖f ω‖ ^ 2) := fun ω ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hm : AEStronglyMeasurable (fun ω ↦ ‖f ω‖ ^ 2) Q := hf.norm.pow 2
  constructor
  · rw [memLp_two_iff_integrable_sq_norm hf]
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ by positivity)]
    simp only [← e]
    exact h.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω ↦ by positivity) hm]
    simp only [← e]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) h

lemma norm_mean_sq [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {f : Ω → E} (hf : MemLp f 2 Q) {B : ℝ}
    (h : ∫ ω, ‖f ω‖ ^ 2 ∂Q ≤ B ^ 2) : ‖∫ ω, f ω ∂Q‖ ^ 2 ≤ B ^ 2 := by
  set c := ∫ ω, f ω ∂Q with hc
  have hi : Integrable f Q := hf.integrable (by norm_num)
  have h1 : ‖c‖ ^ 2 = ∫ ω, ⟪c, f ω⟫_ℝ ∂Q := by
    rw [integral_inner hi, ← hc, real_inner_self_eq_norm_sq]
  have h2 : ∫ ω, ⟪c, f ω⟫_ℝ ∂Q ≤ ∫ ω, (‖c‖ ^ 2 / 2 + ‖f ω‖ ^ 2 / 2) ∂Q := by
    refine integral_mono (hi.const_inner c) ((integrable_const _).add ((sq_int hf).div_const 2)) ?_
    intro ω
    have := real_inner_le_norm c (f ω)
    dsimp only
    nlinarith [sq_nonneg (‖c‖ - ‖f ω‖)]
  rw [integral_add (integrable_const _) ((sq_int hf).div_const 2), ← h1] at h2
  have h3 : ∫ ω, ‖f ω‖ ^ 2 / 2 ∂Q = (∫ ω, ‖f ω‖ ^ 2 ∂Q) / 2 := integral_div _ _
  simp only [integral_const, probReal_univ, one_smul] at h2
  linarith

/-- The answer at a point chosen from the past has the mean of the oracle at that point. -/
lemma orth [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {α Ω Ξ : Type*} {mα : MeasurableSpace α} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {Q : Measure Ω} [IsProbabilityMeasure Q] {P : Measure Ξ} [IsProbabilityMeasure P]
    {A : Ω → α} {b : Ω → Ξ} (hA : Measurable A) (hb : Measurable b) (hind : IndepFun A b Q)
    (hP : Q.map b = P) {H : α × Ξ → E} (hH : Measurable H) {B : ℝ}
    (hB : ∀ a, ∫⁻ ξ, ‖H (a, ξ)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) :
    (∫⁻ ω, ‖H (A ω, b ω)‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal (B ^ 2)) ∧
    ∀ h : α → E, Measurable h → MemLp (fun ω ↦ h (A ω)) 2 Q →
      ∫ ω, ⟪h (A ω), (∫ ξ, H (A ω, ξ) ∂P) - H (A ω, b ω)⟫_ℝ ∂Q = 0 := by
  have hmap : Q.map (fun ω ↦ (A ω, b ω)) = (Q.map A).prod P := by
    rw [← hP]; exact hind.map_prod_eq_prod_map_map hA.aemeasurable hb.aemeasurable
  have hAb : Measurable (fun ω ↦ (A ω, b ω)) := hA.prodMk hb
  have : IsProbabilityMeasure (Q.map A) := Measure.isProbabilityMeasure_map hA.aemeasurable
  have hM : ∫⁻ ω, ‖H (A ω, b ω)‖ₑ ^ 2 ∂Q ≤ ENNReal.ofReal (B ^ 2) := by
    have h1 : ∫⁻ ω, ‖H (A ω, b ω)‖ₑ ^ 2 ∂Q = ∫⁻ z, ‖H z‖ₑ ^ 2 ∂((Q.map A).prod P) := by
      rw [← hmap, lintegral_map (hH.enorm.pow_const 2) hAb]
    rw [h1, lintegral_prod _ (hH.enorm.pow_const 2).aemeasurable]
    calc _ ≤ ∫⁻ a, ENNReal.ofReal (B ^ 2) ∂(Q.map A) := lintegral_mono fun a ↦ hB a
      _ = _ := by simp
  refine ⟨hM, fun h hh hL ↦ ?_⟩
  have hsec : ∀ a, MemLp (fun ξ ↦ H (a, ξ)) 2 P ∧ ∫ ξ, ‖H (a, ξ)‖ ^ 2 ∂P ≤ B ^ 2 := fun a ↦
    memLp_of_moment (hH.comp measurable_prodMk_left).aestronglyMeasurable (hB a)
  have hqm : Measurable (fun a ↦ ∫ ξ, H (a, ξ) ∂P) :=
    (hH.stronglyMeasurable.integral_prod_right').measurable
  have hq : MemLp (fun ω ↦ ∫ ξ, H (A ω, ξ) ∂P) 2 Q := by
    refine MemLp.of_bound (hqm.comp hA).aestronglyMeasurable |B| ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    exact abs_le_of_sq_le_sq' (by
      rw [sq_abs]; exact norm_mean_sq (hsec (A ω)).1 (hsec (A ω)).2) (abs_nonneg _) |>.2
  have hg : MemLp (fun ω ↦ H (A ω, b ω)) 2 Q :=
    (memLp_of_moment (hH.comp hAb).aestronglyMeasurable hM).1
  have hint := integrable_inner' hL (hq.sub hg)
  have hΦm : Measurable (fun z : α × Ξ ↦ ⟪h z.1, (∫ ξ, H (z.1, ξ) ∂P) - H z⟫_ℝ) :=
    (hh.comp measurable_fst).inner ((hqm.comp measurable_fst).sub hH)
  have h2 : ∫ ω, ⟪h (A ω), (∫ ξ, H (A ω, ξ) ∂P) - H (A ω, b ω)⟫_ℝ ∂Q =
      ∫ z, ⟪h z.1, (∫ ξ, H (z.1, ξ) ∂P) - H z⟫_ℝ ∂((Q.map A).prod P) := by
    rw [← hmap, integral_map hAb.aemeasurable hΦm.aestronglyMeasurable]
  have h3 : Integrable (fun z : α × Ξ ↦ ⟪h z.1, (∫ ξ, H (z.1, ξ) ∂P) - H z⟫_ℝ)
      ((Q.map A).prod P) := by
    rw [← hmap, integrable_map_measure hΦm.aestronglyMeasurable hAb.aemeasurable]
    exact hint
  rw [h2, integral_prod _ h3]
  have h4 : ∀ a, ∫ ξ, ⟪h a, (∫ ξ, H (a, ξ) ∂P) - H (a, ξ)⟫_ℝ ∂P = 0 := by
    intro a
    have hi : Integrable (fun ξ ↦ H (a, ξ)) P := (hsec a).1.integrable (by norm_num)
    rw [integral_inner (isub (integrable_const _) hi), integral_sub (integrable_const _) hi]
    simp
  simp [h4]

/-- What the analysis needs to know about the run of one player. -/
structure Side [MeasurableSpace E] {Ω : Type*} [m0 : MeasurableSpace Ω] (Q : Measure Ω)
    (Fl : ℕ → MeasurableSpace Ω) (x g p : ℕ → Ω → E) (B : ℝ) : Prop where
  le : ∀ t, Fl t ≤ m0
  mono : ∀ t, Fl t ≤ Fl (t + 1)
  hx : ∀ t, Measurable[Fl t] (x t)
  hg : ∀ t, Measurable[Fl (t + 1)] (g t)
  hp : ∀ t, Measurable[Fl t] (p t)
  xL : ∀ t, MemLp (x t) 2 Q
  gL : ∀ t, MemLp (g t) 2 Q
  pL : ∀ t, MemLp (p t) 2 Q
  gB : ∀ t, ∫ ω, ‖g t ω‖ ^ 2 ∂Q ≤ B ^ 2
  pB : ∀ t, ∫ ω, ‖p t ω‖ ^ 2 ∂Q ≤ B ^ 2
  orth : ∀ t (h : Ω → E), Measurable[Fl t] h → MemLp h 2 Q → ∫ ω, ⟪h ω, p t ω - g t ω⟫_ℝ ∂Q = 0

lemma Side.sum [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {Q : Measure Ω}
    {Fl : ℕ → MeasurableSpace Ω} {x g p : ℕ → Ω → E} {B : ℝ} (S : Side Q Fl x g p B) (T : ℕ) :
    Measurable[Fl T] (fun ω ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω)) ∧
    MemLp (fun ω ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω)) 2 Q ∧
    ∫ ω, ‖∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω)‖ ^ 2 ∂Q ≤
      4 * B ^ 2 * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hD : MemLp (fun ω ↦ p T ω - g T ω) 2 Q := (S.pL T).sub (S.gL T)
    simp only [Finset.sum_range_succ]
    refine ⟨?_, h2.add (hD.const_smul _), ?_⟩
    · exact (h1.mono (S.mono T) le_rfl).add
        ((((S.hp T).mono (S.mono T) le_rfl).sub (S.hg T)).const_smul _)
    · set U := fun ω ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω) with hU
      have e : ∀ ω, ‖U ω + ((T : ℝ) + 1) • (p T ω - g T ω)‖ ^ 2 =
          ‖U ω‖ ^ 2 + 2 * ((T : ℝ) + 1) * ⟪U ω, p T ω - g T ω⟫_ℝ
            + ((T : ℝ) + 1) ^ 2 * ‖p T ω - g T ω‖ ^ 2 := by
        intro ω
        rw [@norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        ring
      have hbd : ∫ ω, ‖p T ω - g T ω‖ ^ 2 ∂Q ≤ 4 * B ^ 2 := by
        calc _ ≤ ∫ ω, (2 * ‖p T ω‖ ^ 2 + 2 * ‖g T ω‖ ^ 2) ∂Q := by
              refine integral_mono (sq_int hD)
                (((sq_int (S.pL T)).const_mul 2).add ((sq_int (S.gL T)).const_mul 2)) fun ω ↦ ?_
              have := norm_sub_le (p T ω) (g T ω)
              dsimp only
              nlinarith [norm_nonneg (p T ω - g T ω), sq_nonneg (‖p T ω‖ - ‖g T ω‖)]
          _ ≤ _ := by
              rw [integral_add ((sq_int (S.pL T)).const_mul 2) ((sq_int (S.gL T)).const_mul 2),
                integral_const_mul, integral_const_mul]
              linarith [S.gB T, S.pB T]
      have hi1 := sq_int h2
      have hi2 := (integrable_inner' h2 hD).const_mul (2 * ((T : ℝ) + 1))
      have hi3 := (sq_int hD).const_mul (((T : ℝ) + 1) ^ 2)
      have hz := S.orth T U h1 h2
      change ∫ ω, ‖U ω + ((T : ℝ) + 1) • (p T ω - g T ω)‖ ^ 2 ∂Q ≤ _
      simp only [e]
      rw [integral_add (iadd hi1 hi2) hi3, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul, hz]
      have := mul_le_mul_of_nonneg_left hbd (sq_nonneg ((T : ℝ) + 1))
      nlinarith

/-- Expected distance recursion for one player. -/
lemma Side.dist [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Fl : ℕ → MeasurableSpace Ω} {x g p : ℕ → Ω → E} {B : ℝ} (S : Side Q Fl x g p B)
    {m : ℝ} (hm : 0 < m) (us : E) (t : ℕ)
    (hstep : ∀ ω, ‖x (t + 1) ω - us‖ ^ 2 ≤ ‖x t ω - us‖ ^ 2
      - 2 * (4 / (m * (t + 1))) * ⟪g t ω, x t ω - us⟫_ℝ
      + (4 / (m * (t + 1))) ^ 2 * ‖g t ω‖ ^ 2) :
    m * ∫ ω, ‖x (t + 1) ω - us‖ ^ 2 ∂Q ≤ m * ∫ ω, ‖x t ω - us‖ ^ 2 ∂Q
      - 8 / (t + 1) * ∫ ω, ⟪p t ω, x t ω - us⟫_ℝ ∂Q + 16 / (t + 1) ^ 2 * (B ^ 2 / m) := by
  have hd : ∀ t, MemLp (fun ω ↦ x t ω - us) 2 Q := fun t ↦ (S.xL t).sub (memLp_const us)
  have hz := S.orth t (fun ω ↦ x t ω - us) ((S.hx t).sub_const us) (hd t)
  have hz' : ∫ ω, ⟪g t ω, x t ω - us⟫_ℝ ∂Q = ∫ ω, ⟪p t ω, x t ω - us⟫_ℝ ∂Q := by
    have e : ∀ ω, ⟪x t ω - us, p t ω - g t ω⟫_ℝ =
        ⟪p t ω, x t ω - us⟫_ℝ - ⟪g t ω, x t ω - us⟫_ℝ := fun ω ↦ by
      rw [real_inner_comm, inner_sub_left]
    simp only [e] at hz
    rw [integral_sub (integrable_inner' (S.pL t) (hd t)) (integrable_inner' (S.gL t) (hd t))] at hz
    linarith
  have i1 := sq_int (hd t)
  have i2 := (integrable_inner' (S.gL t) (hd t)).const_mul (2 * (4 / (m * (t + 1))))
  have i3 := (sq_int (S.gL t)).const_mul ((4 / (m * ((t : ℝ) + 1))) ^ 2)
  have h := integral_mono (sq_int (hd (t + 1))) (iadd (isub i1 i2) i3) hstep
  rw [integral_add (isub i1 i2) i3, integral_sub i1 i2, integral_const_mul,
    integral_const_mul, hz'] at h
  have h4 := mul_le_mul_of_nonneg_left (S.gB t)
    (show 0 ≤ (4 / (m * ((t : ℝ) + 1))) ^ 2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left (h.trans (add_le_add_right h4 _)) hm.le
  refine h5.trans (le_of_eq ?_)
  have : (0 : ℝ) < t + 1 := by positivity
  field_simp
  ring

/-- The right-hand side of the pathwise bound. -/
noncomputable def rhs {Ω : Type*} (m : ℝ) (x g p : ℕ → Ω → E) (us : E) (T : ℕ) (W : ℝ) (ω : Ω) : ℝ :=
  2 / m * ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2
      + ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ⟪x t ω - us, p t ω - g t ω⟫_ℝ
      + 2 / (m * W) * ‖∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω)‖ ^ 2
      + m / 4 * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ‖x t ω - us‖ ^ 2

lemma Side.rhs_le [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Type*} [m0 : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Fl : ℕ → MeasurableSpace Ω} {x g p : ℕ → Ω → E} {B : ℝ} (S : Side Q Fl x g p B)
    {m : ℝ} (hm : 0 < m) (us : E) (T : ℕ) {W : ℝ}
    (hW : W = ∑ t ∈ Finset.range T, ((t : ℝ) + 1)) (hWpos : 0 < W) :
    Integrable (rhs m x g p us T W) Q ∧
    ∫ ω, rhs m x g p us T W ω ∂Q ≤ 10 * T * (B ^ 2 / m)
      + 1 / 4 * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (m * ∫ ω, ‖x t ω - us‖ ^ 2 ∂Q) := by
  have hd : ∀ t, MemLp (fun ω ↦ x t ω - us) 2 Q := fun t ↦ (S.xL t).sub (memLp_const us)
  obtain ⟨_, s2, s3⟩ := S.sum T
  have i1 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ‖g t ω‖ ^ 2) Q :=
    integrable_finsetSum _ fun t _ ↦ sq_int (S.gL t)
  have j2 : ∀ t : ℕ, Integrable (fun ω ↦ ((t : ℝ) + 1) * ⟪x t ω - us, p t ω - g t ω⟫_ℝ) Q := fun t ↦
    (integrable_inner' (hd t) ((S.pL t).sub (S.gL t))).const_mul _
  have i2 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T,
      ((t : ℝ) + 1) * ⟪x t ω - us, p t ω - g t ω⟫_ℝ) Q :=
    integrable_finsetSum _ fun t _ ↦ j2 t
  have i3 := sq_int s2
  have j4 : ∀ t : ℕ, Integrable (fun ω ↦ ((t : ℝ) + 1) * ‖x t ω - us‖ ^ 2) Q := fun t ↦
    (sq_int (hd t)).const_mul _
  have i4 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * ‖x t ω - us‖ ^ 2) Q :=
    integrable_finsetSum _ fun t _ ↦ j4 t
  have k1 := i1.const_mul (2 / m)
  have k3 := i3.const_mul (2 / (m * W))
  have k4 := i4.const_mul (m / 4)
  refine ⟨iadd (iadd (iadd k1 i2) k3) k4, ?_⟩
  unfold rhs
  rw [integral_add (iadd (iadd k1 i2) k3) k4, integral_add (iadd k1 i2) k3, integral_add k1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_finsetSum _ (fun t _ ↦ sq_int (S.gL t)), integral_finsetSum _ (fun t _ ↦ j2 t),
    integral_finsetSum _ (fun t _ ↦ j4 t)]
  have a1 : ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂Q ≤ T * B ^ 2 := by
    calc _ ≤ ∑ t ∈ Finset.range T, B ^ 2 := Finset.sum_le_sum fun t _ ↦ S.gB t
      _ = _ := by simp
  have a2 : ∑ t ∈ Finset.range T, ∫ ω, ((t : ℝ) + 1) * ⟪x t ω - us, p t ω - g t ω⟫_ℝ ∂Q = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [integral_const_mul, S.orth t (fun ω ↦ x t ω - us) ((S.hx t).sub_const us) (hd t), mul_zero]
  have a3 : ∑ t ∈ Finset.range T, ((t : ℝ) + 1) ^ 2 ≤ T * W := by
    rw [hW, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have : ((t : ℝ) + 1) ≤ T := by exact_mod_cast Finset.mem_range.1 ht
    rw [sq]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have a4 : 2 / (m * W) * ∫ ω, ‖∑ t ∈ Finset.range T, ((t : ℝ) + 1) • (p t ω - g t ω)‖ ^ 2 ∂Q ≤
      8 * T * (B ^ 2 / m) := by
    have b1 := s3.trans (mul_le_mul_of_nonneg_left a3 (show 0 ≤ 4 * B ^ 2 by positivity))
    refine (mul_le_mul_of_nonneg_left b1 (by positivity)).trans (le_of_eq ?_)
    field_simp
    ring
  have a5 : 2 / m * ∑ t ∈ Finset.range T, ∫ ω, ‖g t ω‖ ^ 2 ∂Q ≤ 2 * T * (B ^ 2 / m) := by
    refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq ?_)
    ring
  have a6 : m / 4 * ∑ t ∈ Finset.range T, ∫ ω, ((t : ℝ) + 1) * ‖x t ω - us‖ ^ 2 ∂Q =
      1 / 4 * ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * (m * ∫ ω, ‖x t ω - us‖ ^ 2 ∂Q) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_const_mul]; ring
  rw [a2, a6]
  linarith

/-- The scalar recursion. -/
lemma recursion {D : ℕ → ℝ} {G : ℝ} (hG : 0 ≤ G) (h0 : ∀ t, 0 ≤ D t)
    (h : ∀ t : ℕ, D (t + 1) ≤ (1 - 8 / ((t : ℝ) + 1)) * D t + 16 / ((t : ℝ) + 1) ^ 2 * G) (t : ℕ) :
    ((t : ℝ) + 1) * D t ≤ 32 * G := by
  have key : ∀ t : ℕ, ((t : ℝ) + 1) * D (t + 1) ≤ 16 * G := by
    intro t
    induction t with
    | zero =>
      have := h 0
      norm_num at this ⊢
      linarith [h0 0]
    | succ t ih =>
      have h1 := h (t + 1)
      push_cast at h1 ⊢
      have ht : (0 : ℝ) ≤ t := by positivity
      set s : ℝ := (t : ℝ) + 1 with hs
      have hs1 : 1 ≤ s := by linarith
      have hD := h0 (t + 1)
      have h2 : (s + 1) * D (t + 1 + 1) ≤ (s - 7) * D (t + 1) + 16 / (s + 1) * G := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s + 1 by linarith)
        refine this.trans (le_of_eq ?_)
        field_simp
        ring
      have h3 : 16 / (s + 1) * G ≤ 16 / s * G := by gcongr; linarith
      have h4 : D (t + 1) ≤ 16 / s * G := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; linarith
      have h5 : 16 / s * G * s = 16 * G := by field_simp
      have h6 : 0 ≤ 16 / s * G := by positivity
      by_cases h7 : s ≤ 7
      · nlinarith [mul_nonneg (show 0 ≤ 7 - s by linarith) hD]
      · push Not at h7
        nlinarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ s - 7 by linarith)]
  cases t with
  | zero =>
    have := h 0
    norm_num at this ⊢
    linarith [h0 0, h0 1]
  | succ t =>
    have h1 := key t
    have h2 := h0 (t + 1)
    push_cast
    have ht : (0 : ℝ) ≤ t := by positivity
    nlinarith [mul_nonneg ht h2]

end prob

section run

/-- Measurability from lower semicontinuity on a subset. -/
lemma measurable_of_lsc {Z α : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MeasurableSpace α] {D : Set Z} {g : Z → ℝ≥0∞}
    (h : LowerSemicontinuous (fun z : D ↦ g z.1)) {o : α → Z} (ho : Measurable o)
    (hm : ∀ a, o a ∈ D) : Measurable (fun a ↦ g (o a)) := by
  have h1 : Measurable (fun z : D ↦ g z.1) := h.measurable
  exact h1.comp (ho.subtype_mk (h := hm))

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The iterates of projected gradient descent ascent for a given sequence of answers. -/
noncomputable def iter (πX : E → E) (πY : F → F) (μ lam : ℝ) (z0 : E × F) (a : ℕ → E × F) :
    ℕ → E × F
  | 0 => z0
  | t + 1 => (πX ((iter πX πY μ lam z0 a t).1 - (4 / (μ * ((t : ℝ) + 1))) • (a t).1),
      πY ((iter πX πY μ lam z0 a t).2 - (4 / (lam * ((t : ℝ) + 1))) • (-(a t).2)))

lemma iter_congr (πX : E → E) (πY : F → F) (μ lam : ℝ) (z0 : E × F) {a b : ℕ → E × F} (t : ℕ)
    (h : ∀ i < t, a i = b i) : iter πX πY μ lam z0 a t = iter πX πY μ lam z0 b t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iter, ih fun i hi ↦ h i (by omega), h t (by omega)]

/-- Extend a finite history by zero. -/
def ext (t : ℕ) (h : Fin t → E × F) (i : ℕ) : E × F := if hi : i < t then h ⟨i, hi⟩ else 0

/-- The averaged iterate. -/
noncomputable def avg (z : ℕ → E × F) (T : ℕ) : E × F :=
  ∑ i ∈ Finset.range T, (((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) • z i

lemma weights {T : ℕ} (hT : 1 ≤ T) : 0 < ∑ j ∈ Finset.range T, ((j : ℝ) + 1) :=
  Finset.sum_pos (fun i _ ↦ by positivity) ⟨0, by simp; omega⟩

lemma weights_sum {T : ℕ} (hT : 1 ≤ T) :
    ∑ i ∈ Finset.range T, (((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) = 1 := by
  rw [← Finset.sum_div, div_self (weights hT).ne']

lemma iter_mem {X : Set E} {Y : Set F} {πX : E → E} {πY : F → F} (hX : ∀ x, πX x ∈ X)
    (hY : ∀ y, πY y ∈ Y) (μ lam : ℝ) {z0 : E × F} (h0 : z0 ∈ X ×ˢ Y) (a : ℕ → E × F) (t : ℕ) :
    iter πX πY μ lam z0 a t ∈ X ×ˢ Y := by
  cases t with
  | zero => exact h0
  | succ t => exact ⟨hX _, hY _⟩

lemma avg_mem {X : Set E} {Y : Set F} (hX : Convex ℝ X) (hY : Convex ℝ Y) {z : ℕ → E × F}
    (hz : ∀ t, z t ∈ X ×ˢ Y) {T : ℕ} (hT : 1 ≤ T) : avg z T ∈ X ×ˢ Y :=
  (hX.prod hY).sum_mem (fun i _ ↦ by have := weights hT; positivity) (weights_sum hT)
    fun i _ ↦ hz i

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

lemma measurable_iter {πX : E → E} {πY : F → F} (hX : Continuous πX) (hY : Continuous πY)
    (μ lam : ℝ) (z0 : E × F) (t : ℕ) : Measurable (fun a ↦ iter πX πY μ lam z0 a t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have ha : Measurable (fun a : ℕ → E × F ↦ a t) := measurable_pi_apply t
    exact (hX.measurable.comp (ih.fst.sub (ha.fst.const_smul _))).prodMk
      (hY.measurable.comp (ih.snd.sub (ha.snd.neg.const_smul _)))

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [BorelSpace E] [SecondCountableTopology E]
  [BorelSpace F] [SecondCountableTopology F] in
lemma measurable_ext (t : ℕ) : Measurable (ext t : (Fin t → E × F) → ℕ → E × F) := by
  refine measurable_pi_iff.2 fun i ↦ ?_
  unfold ext
  by_cases hi : i < t
  · simp only [hi, dite_true]; exact measurable_pi_apply _
  · simp only [hi, dite_false]; exact measurable_const

lemma measurable_avg {α : Type*} [MeasurableSpace α] {z : α → ℕ → E × F}
    (hz : ∀ t, Measurable (fun a ↦ z a t)) (T : ℕ) : Measurable (fun a ↦ avg (z a) T) := by
  unfold avg
  exact Finset.measurable_fun_sum _ fun i _ ↦ Measurable.fun_const_smul (hz i) _

open OMA.S_arxiv_2002_05309_c2

/-- Projected stochastic gradient descent ascent with linearly weighted averaging. -/
noncomputable def sgda {X : Set E} {Y : Set F} (hXc : Convex ℝ X) (hYc : Convex ℝ Y)
    {πX : E → E} {πY : F → F} (cX : Continuous πX) (cY : Continuous πY)
    (hX : ∀ x, πX x ∈ X) (hY : ∀ y, πY y ∈ Y) (μ lam : ℝ) {z0 : E × F} (h0 : z0 ∈ X ×ˢ Y) :
    Method X Y where
  query t h := iter πX πY μ lam z0 (ext t h) t
  output T h := if T = 0 then z0 else avg (iter πX πY μ lam z0 (ext T h)) T
  query_mem t h := iter_mem hX hY μ lam h0 _ t
  output_mem T h := by
    split_ifs with hT
    · exact h0
    · exact avg_mem hXc hYc (iter_mem hX hY μ lam h0 _) (by omega)
  measurable_query t := (measurable_iter cX cY μ lam z0 t).comp (measurable_ext t)
  measurable_output T := by
    split_ifs with hT
    · exact measurable_const
    · exact measurable_avg (fun t ↦ (measurable_iter cX cY μ lam z0 t).comp (measurable_ext T)) T

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [BorelSpace E] [SecondCountableTopology E]
  [BorelSpace F] [SecondCountableTopology F] in
lemma answers_apply {Ξ : Type*} {X : Set E} {Y : Set F} (M : Method X Y) (G : E × F → Ξ → E × F)
    (s : ℕ → Ξ) (t i : ℕ) (hi : i < t) :
    M.answers G s t ⟨i, hi⟩ = G (M.query i (M.answers G s i)) (s i) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Method.answers]
    by_cases h : i < t
    · have e : (⟨i, hi⟩ : Fin (t + 1)) = Fin.castSucc ⟨i, h⟩ := rfl
      rw [e, Fin.snoc_castSucc, ih h]
    · obtain rfl : i = t := by omega
      have e : (⟨i, hi⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [e, Fin.snoc_last]

/-- The run of the method: iterates driven by the oracle. -/
lemma run_spec {Ξ : Type*} {X : Set E} {Y : Set F} (hXc : Convex ℝ X) (hYc : Convex ℝ Y)
    {πX : E → E} {πY : F → F} (cX : Continuous πX) (cY : Continuous πY)
    (hX : ∀ x, πX x ∈ X) (hY : ∀ y, πY y ∈ Y) (μ lam : ℝ) {z0 : E × F} (h0 : z0 ∈ X ×ˢ Y)
    (G : E × F → Ξ → E × F) (s : ℕ → Ξ) :
    ∃ z : ℕ → E × F, z 0 = z0 ∧ (∀ t, z t ∈ X ×ˢ Y) ∧
      (∀ t : ℕ, z (t + 1) = (πX ((z t).1 - (4 / (μ * ((t : ℝ) + 1))) • (G (z t) (s t)).1),
        πY ((z t).2 - (4 / (lam * ((t : ℝ) + 1))) • (-(G (z t) (s t)).2)))) ∧
      ∀ T, 1 ≤ T → (sgda hXc hYc cX cY hX hY μ lam h0).output T
        ((sgda hXc hYc cX cY hX hY μ lam h0).answers G s T) = avg z T := by
  set M := sgda hXc hYc cX cY hX hY μ lam h0 with hM
  let a : ℕ → E × F := fun i ↦ G (M.query i (M.answers G s i)) (s i)
  have he : ∀ t i, i < t → ext t (M.answers G s t) i = a i := fun t i hi ↦ by
    simp only [ext, hi, dite_true]; exact answers_apply M G s t i hi
  have hq : ∀ t, M.query t (M.answers G s t) = iter πX πY μ lam z0 a t := fun t ↦
    iter_congr πX πY μ lam z0 t (he t)
  have ha : ∀ t, a t = G (iter πX πY μ lam z0 a t) (s t) := fun t ↦ by rw [← hq t]
  refine ⟨iter πX πY μ lam z0 a, rfl, iter_mem hX hY μ lam h0 _, fun t ↦ ?_, fun T hT ↦ ?_⟩
  · rw [← ha t]; rfl
  · change (if T = 0 then z0 else avg (iter πX πY μ lam z0 (ext T (M.answers G s T))) T) = _
    rw [if_neg (by omega)]
    unfold avg
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [iter_congr πX πY μ lam z0 i fun j hj ↦ he T j (hj.trans (Finset.mem_range.1 hi))]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
lemma measurable_gap {α : Type*} [MeasurableSpace α] {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y)) {o : α → E × F} (ho : Measurable o)
    (hm : ∀ a, o a ∈ X ×ˢ Y) : Measurable (fun a ↦ dualityGap X Y f (o a)) := by
  refine measurable_of_lsc (D := X ×ˢ Y) (g := dualityGap X Y f) ?_ ho hm
  unfold dualityGap
  refine lowerSemicontinuous_biSup fun x' hx' ↦ lowerSemicontinuous_biSup fun y' hy' ↦ ?_
  have c1 : Continuous (fun z : (X ×ˢ Y : Set (E × F)) ↦ f z.1.1 y') :=
    hf.comp_continuous (f := fun z : (X ×ˢ Y : Set (E × F)) ↦ (z.1.1, y'))
      (continuous_subtype_val.fst.prodMk continuous_const) fun z ↦ ⟨z.2.1, hy'⟩
  have c2 : Continuous (fun z : (X ×ˢ Y : Set (E × F)) ↦ f x' z.1.2) :=
    hf.comp_continuous (f := fun z : (X ×ˢ Y : Set (E × F)) ↦ (x', z.1.2))
      (continuous_const.prodMk continuous_subtype_val.snd) fun z ↦ ⟨hx', z.2.2⟩
  exact (ENNReal.continuous_ofReal.comp (c1.sub c2)).lowerSemicontinuous

end run

section final
open OMA.S_arxiv_2002_05309_c2

/-- The information available before time `t`. -/
abbrev Fl {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (t : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Set.Iio t, MeasurableSpace.comap (ξ i) inferInstance

lemma Fl_le {Ω Ξ : Type*} [MeasurableSpace Ξ] [m0 : MeasurableSpace Ω] {ξ : ℕ → Ω → Ξ}
    (hξ : ∀ t, Measurable (ξ t)) (t : ℕ) : Fl ξ t ≤ m0 :=
  iSup₂_le fun i _ ↦ (hξ i).comap_le

lemma Fl_mono {Ω Ξ : Type*} [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Fl ξ t ≤ Fl ξ (t + 1) :=
  biSup_mono fun i hi ↦ by simp only [Set.mem_Iio] at *; omega

lemma measurable_Fl {Ω Ξ : Type*} [mΞ : MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (t : ℕ) :
    Measurable[Fl ξ (t + 1)] (ξ t) := by
  have h : MeasurableSpace.comap (ξ t) mΞ ≤ Fl ξ (t + 1) :=
    le_iSup₂_of_le (f := fun i (_ : i ∈ Set.Iio (t + 1)) ↦ MeasurableSpace.comap (ξ i) mΞ) t
      (by simp) le_rfl
  exact measurable_iff_comap_le.2 h

lemma indep_Fl {Ω Ξ : Type*} [mΞ : MeasurableSpace Ξ] [m0 : MeasurableSpace Ω] {Q : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t)) (hind : iIndepFun ξ Q) (t : ℕ) :
    @IndepFun Ω Ω Ξ m0 (Fl ξ t) mΞ id (ξ t) Q := by
  have h := indep_iSup_of_disjoint (fun i ↦ (hξ i).comap_le) hind.iIndep
    (S := Set.Iio t) (T := {t}) (by simp)
  rw [@IndepFun_iff_Indep Ω Ω Ξ m0 (Fl ξ t) mΞ, MeasurableSpace.comap_id]
  simpa [Fl] using h

lemma mkSide {E Z Ω Ξ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Z]
    [MeasurableSpace Ξ] [m0 : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {P : Measure Ξ} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ} (hξ : ∀ t, Measurable (ξ t))
    (hind : iIndepFun ξ Q) (hP : ∀ t, Q.map (ξ t) = P) {z : ℕ → Ω → Z}
    (hz : ∀ t, Measurable[Fl ξ t] (z t)) {c : Z → E} (hc : Measurable c) {R : ℝ}
    (hR : ∀ t ω, ‖c (z t ω)‖ ≤ R) {K : Z × Ξ → E} (hK : Measurable K) {B : ℝ}
    (hB : ∀ t ω, ∫⁻ s, ‖K (z t ω, s)‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B ^ 2)) :
    Side Q (Fl ξ) (fun t ω ↦ c (z t ω)) (fun t ω ↦ K (z t ω, ξ t ω))
      (fun t ω ↦ ∫ s, K (z t ω, s) ∂P) B := by
  have hz' : ∀ t, Measurable (z t) := fun t ↦ (hz t).mono (Fl_le hξ t) le_rfl
  have hq : Measurable (fun a : Z ↦ ∫ s, K (a, s) ∂P) :=
    (hK.stronglyMeasurable.integral_prod_right').measurable
  have hpb : ∀ t ω, ‖∫ s, K (z t ω, s) ∂P‖ ^ 2 ≤ B ^ 2 := fun t ω ↦ by
    have h := memLp_of_moment (hK.comp measurable_prodMk_left).aestronglyMeasurable (hB t ω)
    exact norm_mean_sq h.1 h.2
  have ho := fun t ↦ @orth E _ _ _ _ _ _ Ω Ω Ξ (Fl ξ t) m0 _ Q _ P _ id (ξ t)
    (measurable_id'' (Fl_le hξ t)) (hξ t) (indep_Fl hξ hind t) (hP t)
    (fun q ↦ K (z t q.1, q.2))
    (hK.comp (((hz t).comp measurable_fst).prodMk measurable_snd)) B (hB t)
  have hgm : ∀ t, Measurable (fun ω ↦ K (z t ω, ξ t ω)) := fun t ↦
    hK.comp ((hz' t).prodMk (hξ t))
  have hgL := fun t ↦ memLp_of_moment (hgm t).aestronglyMeasurable (ho t).1
  have hpL : ∀ t, MemLp (fun ω ↦ ∫ s, K (z t ω, s) ∂P) 2 Q := fun t ↦ by
    refine MemLp.of_bound (hq.comp (hz' t)).aestronglyMeasurable |B|
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have := sq_le_sq.1 (hpb t ω)
    rwa [abs_norm] at this
  exact
    { le := Fl_le hξ
      mono := Fl_mono ξ
      hx := fun t ↦ hc.comp (hz t)
      hg := fun t ↦ hK.comp (((hz t).mono (Fl_mono ξ t) le_rfl).prodMk (measurable_Fl ξ t))
      hp := fun t ↦ hq.comp (hz t)
      xL := fun t ↦ MemLp.of_bound (hc.comp (hz' t)).aestronglyMeasurable R
        (Filter.Eventually.of_forall (hR t))
      gL := fun t ↦ (hgL t).1
      pL := hpL
      gB := fun t ↦ (hgL t).2
      pB := fun t ↦ by
        calc _ ≤ ∫ _ω, B ^ 2 ∂Q := integral_mono (sq_int (hpL t)) (integrable_const _) (hpb t)
          _ = _ := by simp
      orth := fun t h hh hL ↦ (ho t).2 h hh hL }

/-- Bounded subgradients and strong convexity force a bounded domain. -/
lemma diam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {m : ℝ}
    (hm : 0 < m) {φ : E → ℝ} (hφ : StrongConvexOn K m φ) {p : E → E} {B : ℝ}
    (hp : ∀ u ∈ K, ∀ x' ∈ K, φ u + ⟪p u, x' - u⟫_ℝ ≤ φ x') (hB : ∀ u ∈ K, ‖p u‖ ^ 2 ≤ B ^ 2) :
    ∀ u ∈ K, ∀ v ∈ K, ‖u - v‖ ≤ 2 * |B| / m := by
  intro u hu v hv
  have h1 := sc_sub hφ hu (hp u hu) v hv
  have h2 := sc_sub hφ hv (hp v hv) u hu
  have b1 : ‖p u‖ ≤ |B| := by have := sq_le_sq.1 (hB u hu); rwa [abs_norm] at this
  have b2 : ‖p v‖ ≤ |B| := by have := sq_le_sq.1 (hB v hv); rwa [abs_norm] at this
  have c1 := neg_le_of_abs_le (abs_real_inner_le_norm (p u) (v - u))
  have c2 := neg_le_of_abs_le (abs_real_inner_le_norm (p v) (u - v))
  rw [norm_sub_rev v u] at h1 c1
  have d1 := mul_le_mul_of_nonneg_right b1 (norm_nonneg (u - v))
  have d2 := mul_le_mul_of_nonneg_right b2 (norm_nonneg (u - v))
  rw [le_div_iff₀ hm]
  by_contra hcon
  push Not at hcon
  have hpos : 0 < ‖u - v‖ := by
    rcases (norm_nonneg (u - v)).eq_or_lt with h | h
    · rw [← h] at hcon; nlinarith [abs_nonneg B]
    · exact h
  nlinarith [mul_lt_mul_of_pos_right hcon hpos]

lemma two_weights (T : ℕ) : 2 * ∑ j ∈ Finset.range T, ((j : ℝ) + 1) = T * (T + 1) := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A saddle point exists. -/
lemma saddle {X : Set E} {Y : Set F} (hXcl : IsClosed X) (hXc : Convex ℝ X) (hXn : X.Nonempty)
    (hYcl : IsClosed Y) (hYc : Convex ℝ Y) (hYn : Y.Nonempty) {R₁ R₂ : ℝ}
    (hR₁ : ∀ u ∈ X, ∀ v ∈ X, ‖u - v‖ ≤ R₁) (hR₂ : ∀ u ∈ Y, ∀ v ∈ Y, ‖u - v‖ ≤ R₂)
    {f : E → F → ℝ} (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (h1 : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (h2 : ∀ x ∈ X, ConcaveOn ℝ Y (f x)) :
    ∃ xs ∈ X, ∃ ys ∈ Y, ∀ x ∈ X, ∀ y ∈ Y, f xs y ≤ f x ys := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : ProperSpace F := FiniteDimensional.proper_real F
  have kX : IsCompact X := Metric.isCompact_of_isClosed_isBounded hXcl
    (Metric.isBounded_iff.2 ⟨R₁, fun u hu v hv ↦ by rw [dist_eq_norm]; exact hR₁ u hu v hv⟩)
  have kY : IsCompact Y := Metric.isCompact_of_isClosed_isBounded hYcl
    (Metric.isBounded_iff.2 ⟨R₂, fun u hu v hv ↦ by rw [dist_eq_norm]; exact hR₂ u hu v hv⟩)
  have c1 : ∀ y ∈ Y, ContinuousOn (fun x ↦ f x y) X := fun y hy ↦
    hf.comp (f := fun x ↦ (x, y)) (by fun_prop) fun x hx ↦ ⟨hx, hy⟩
  have c2 : ∀ x ∈ X, ContinuousOn (fun y ↦ f x y) Y := fun x hx ↦
    hf.comp (f := fun y ↦ (x, y)) (by fun_prop) fun y hy ↦ ⟨hx, hy⟩
  exact Sion.exists_isSaddlePointOn hXn hXc kX (fun y hy ↦ (c1 y hy).lowerSemicontinuousOn)
    (fun y hy ↦ (h1 y hy).quasiconvexOn) hYc hYn kY
    (fun x hx ↦ (c2 x hx).upperSemicontinuousOn) (fun x hx ↦ (h2 x hx).quasiconcaveOn)

/-- Averaging bounds the gap by the weighted linearized regret. -/
lemma jensen {X : Set E} {Y : Set F} {f : E → F → ℝ}
    (h1 : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) (h2 : ∀ x ∈ X, ConcaveOn ℝ Y (f x))
    {z : ℕ → E × F} (hz : ∀ t, z t ∈ X ×ˢ Y) {T : ℕ} (hT : 1 ≤ T) {x' : E} {y' : F}
    (hx' : x' ∈ X) (hy' : y' ∈ Y) {r : ℕ → ℝ} (hr : ∀ t, f (z t).1 y' - f x' (z t).2 ≤ r t) :
    f (avg z T).1 y' - f x' (avg z T).2 ≤
      (∑ t ∈ Finset.range T, ((t : ℝ) + 1) * r t) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1) := by
  have hW := weights hT
  have e1 : (avg z T).1 = ∑ i ∈ Finset.range T,
      (((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) • (z i).1 := by
    simp [avg, Prod.fst_sum]
  have e2 : (avg z T).2 = ∑ i ∈ Finset.range T,
      (((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) • (z i).2 := by
    simp [avg, Prod.snd_sum]
  have j1 := (h1 y' hy').map_sum_le (t := Finset.range T)
    (w := fun i ↦ ((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) (p := fun i ↦ (z i).1)
    (fun i _ ↦ by positivity) (weights_sum hT) (fun i _ ↦ (hz i).1)
  have j2 := (h2 x' hx').le_map_sum (t := Finset.range T)
    (w := fun i ↦ ((i : ℝ) + 1) / ∑ j ∈ Finset.range T, ((j : ℝ) + 1)) (p := fun i ↦ (z i).2)
    (fun i _ ↦ by positivity) (weights_sum hT) (fun i _ ↦ (hz i).2)
  rw [e1, e2, Finset.sum_div]
  refine (sub_le_sub j1 j2).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (hr i) (by positivity)

end final

section core
open OMA.S_arxiv_2002_05309_c2
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem core {X : Set E} {Y : Set F} (hXcl : IsClosed X) (hXc : Convex ℝ X)
    (hYcl : IsClosed Y) (hYc : Convex ℝ Y) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    {πX : E → E} {πY : F → F} (cX : Continuous πX) (cY : Continuous πY)
    (hX : ∀ x, πX x ∈ X) (hY : ∀ y, πY y ∈ Y)
    (pX : ∀ x, ∀ u ∈ X, ‖πX x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2)
    (pY : ∀ x, ∀ u ∈ Y, ‖πY x - u‖ ^ 2 ≤ ‖x - u‖ ^ 2) {z0 : E × F} (h0 : z0 ∈ X ×ˢ Y)
    {f : E → F → ℝ} (hf : ContinuousOn (Function.uncurry f) (X ×ˢ Y))
    (hsc : ∀ y ∈ Y, StrongConvexOn X μ (fun x ↦ f x y))
    (hscc : ∀ x ∈ X, StrongConcaveOn Y lam (f x))
    {Ξ Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] (P : Measure Ξ) (Q : Measure Ω)
    [IsProbabilityMeasure Q] (G : E × F → Ξ → E × F) (B₁ B₂ : ℝ) (ξ : ℕ → Ω → Ξ)
    (hO : IsOracle X Y f P G B₁ B₂) (hξ : ∀ t, Measurable (ξ t)) (hind : iIndepFun ξ Q)
    (hP : ∀ t, Q.map (ξ t) = P) (T : ℕ) (hT : 1 ≤ T) :
    Measurable (fun ω ↦ dualityGap X Y f ((sgda hXc hYc cX cY hX hY μ lam h0).output T
      ((sgda hXc hYc cX cY hX hY μ lam h0).answers G (fun t ↦ ξ t ω) T))) ∧
    ∫⁻ ω, dualityGap X Y f ((sgda hXc hYc cX cY hX hY μ lam h0).output T
      ((sgda hXc hYc cX cY hX hY μ lam h0).answers G (fun t ↦ ξ t ω) T)) ∂Q ≤
      ENNReal.ofReal (36 * (B₁ ^ 2 / μ + B₂ ^ 2 / lam) / T) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hPp : IsProbabilityMeasure P := by
    rw [← hP 0]; exact Measure.isProbabilityMeasure_map (hξ 0).aemeasurable
  have hGm : Measurable (fun q : (E × F) × Ξ ↦ G q.1 q.2) := hO.measurable
  -- mean subgradients
  let px : E × F → E := fun z ↦ ∫ s, (G z s).1 ∂P
  let py : E × F → F := fun z ↦ ∫ s, -(G z s).2 ∂P
  have hpy : ∀ z, py z = -∫ s, (G z s).2 ∂P := fun z ↦ integral_neg _
  have hneg : ∀ x ∈ X, StrongConvexOn Y lam (fun y ↦ -f x y) := fun x hx ↦
    UniformConcaveOn.neg (hscc x hx)
  have mx : ∀ z ∈ X ×ˢ Y, ∫⁻ s, ‖(G z s).1‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B₁ ^ 2) := fun z hz ↦
    hO.moment_fst z.1 hz.1 z.2 hz.2
  have my : ∀ z ∈ X ×ˢ Y, ∫⁻ s, ‖-(G z s).2‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (B₂ ^ 2) := fun z hz ↦ by
    simpa only [enorm_neg] using hO.moment_snd z.1 hz.1 z.2 hz.2
  have sx : ∀ x ∈ X, ∀ y ∈ Y, ∀ x' ∈ X, f x y + ⟪px (x, y), x' - x⟫_ℝ ≤ f x' y := hO.subgradient
  have sy : ∀ x ∈ X, ∀ y ∈ Y, ∀ y' ∈ Y, -f x y + ⟪py (x, y), y' - y⟫_ℝ ≤ -f x y' := by
    intro x hx y hy y' hy'
    have := hO.supergradient x hx y hy y' hy'
    rw [hpy, inner_neg_left]; linarith
  have bx : ∀ z ∈ X ×ˢ Y, ‖px z‖ ^ 2 ≤ B₁ ^ 2 := fun z hz ↦ by
    have h := memLp_of_moment
      ((hGm.comp (measurable_prodMk_left (x := z))).fst).aestronglyMeasurable (mx z hz)
    exact norm_mean_sq h.1 h.2
  have by' : ∀ z ∈ X ×ˢ Y, ‖py z‖ ^ 2 ≤ B₂ ^ 2 := fun z hz ↦ by
    have h := memLp_of_moment
      ((hGm.comp (measurable_prodMk_left (x := z))).snd.neg).aestronglyMeasurable (my z hz)
    exact norm_mean_sq h.1 h.2
  have dX := diam hμ (hsc z0.2 h0.2) (p := fun x ↦ px (x, z0.2)) (B := B₁)
    (fun u hu x' hx' ↦ sx u hu z0.2 h0.2 x' hx') (fun u hu ↦ bx _ ⟨hu, h0.2⟩)
  have dY := diam hlam (hneg z0.1 h0.1) (p := fun y ↦ py (z0.1, y)) (B := B₂)
    (fun u hu x' hx' ↦ sy z0.1 h0.1 u hu x' hx') (fun u hu ↦ by' _ ⟨h0.1, hu⟩)
  have cvx : ∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y) := fun y hy ↦
    ((hsc y hy).strictConvexOn hμ).convexOn
  have ccv : ∀ x ∈ X, ConcaveOn ℝ Y (f x) := fun x hx ↦
    ((hscc x hx).strictConcaveOn hlam).concaveOn
  obtain ⟨xs, hxs, ys, hys, hsad⟩ :=
    saddle hXcl hXc ⟨_, h0.1⟩ hYcl hYc ⟨_, h0.2⟩ dX dY hf cvx ccv
  -- the run
  choose z hz0 hzm hzs hzo using fun ω ↦
    run_spec hXc hYc cX cY hX hY μ lam h0 G (fun t ↦ ξ t ω)
  have hzmeas : ∀ t, Measurable[Fl ξ t] (fun ω ↦ z ω t) := by
    intro t
    induction t with
    | zero => simp only [hz0]; exact measurable_const
    | succ t ih =>
      simp only [hzs]
      have i1 : Measurable[Fl ξ (t + 1)] (fun ω ↦ z ω t) := ih.mono (Fl_mono ξ t) le_rfl
      have i2 : Measurable[Fl ξ (t + 1)] (fun ω ↦ G (z ω t) (ξ t ω)) :=
        hGm.comp (i1.prodMk (measurable_Fl ξ t))
      exact (cX.measurable.comp (i1.fst.sub (i2.fst.const_smul _))).prodMk
        (cY.measurable.comp (i1.snd.sub (i2.snd.neg.const_smul _)))
  have Rx : ∀ x ∈ X, ‖x‖ ≤ 2 * |B₁| / μ + ‖z0.1‖ := fun x hx ↦ by
    have h1 := dX x hx _ h0.1
    have h2 := norm_add_le (x - z0.1) z0.1
    rw [sub_add_cancel] at h2; linarith
  have Ry : ∀ x ∈ Y, ‖x‖ ≤ 2 * |B₂| / lam + ‖z0.2‖ := fun x hx ↦ by
    have h1 := dY x hx _ h0.2
    have h2 := norm_add_le (x - z0.2) z0.2
    rw [sub_add_cancel] at h2; linarith
  have Sx := mkSide hξ hind hP hzmeas (c := Prod.fst) measurable_fst
    (fun t ω ↦ Rx _ (hzm ω t).1) (K := fun q ↦ (G q.1 q.2).1) hGm.fst
    (fun t ω ↦ mx _ (hzm ω t))
  have Sy := mkSide hξ hind hP hzmeas (c := Prod.snd) measurable_snd
    (fun t ω ↦ Ry _ (hzm ω t).2) (K := fun q ↦ -(G q.1 q.2).2) hGm.snd.neg
    (fun t ω ↦ my _ (hzm ω t))
  -- one step
  have stx : ∀ ω (t : ℕ), ∀ u ∈ X, ‖(z ω (t + 1)).1 - u‖ ^ 2 ≤ ‖(z ω t).1 - u‖ ^ 2
      - 2 * (4 / (μ * (t + 1))) * ⟪(G (z ω t) (ξ t ω)).1, (z ω t).1 - u⟫_ℝ
      + (4 / (μ * (t + 1))) ^ 2 * ‖(G (z ω t) (ξ t ω)).1‖ ^ 2 := fun ω t u hu ↦ by
    rw [hzs]; exact proj_step pX _ _ _ hu
  have sty : ∀ ω (t : ℕ), ∀ u ∈ Y, ‖(z ω (t + 1)).2 - u‖ ^ 2 ≤ ‖(z ω t).2 - u‖ ^ 2
      - 2 * (4 / (lam * (t + 1))) * ⟪-(G (z ω t) (ξ t ω)).2, (z ω t).2 - u⟫_ℝ
      + (4 / (lam * (t + 1))) ^ 2 * ‖-(G (z ω t) (ξ t ω)).2‖ ^ 2 := fun ω t u hu ↦ by
    rw [hzs]; exact proj_step pY _ _ _ hu
  -- first-order inequalities
  have fx : ∀ w ∈ X ×ˢ Y, ∀ x' ∈ X,
      f w.1 w.2 + ⟪px w, x' - w.1⟫_ℝ + μ / 2 * ‖x' - w.1‖ ^ 2 ≤ f x' w.2 := fun w hw x' hx' ↦
    sc_sub (hsc w.2 hw.2) hw.1 (fun x' hx' ↦ sx w.1 hw.1 w.2 hw.2 x' hx') x' hx'
  have fy : ∀ w ∈ X ×ˢ Y, ∀ y' ∈ Y,
      -f w.1 w.2 + ⟪py w, y' - w.2⟫_ℝ + lam / 2 * ‖y' - w.2‖ ^ 2 ≤ -f w.1 y' := fun w hw y' hy' ↦
    sc_sub (hneg w.1 hw.1) hw.2 (fun y' hy' ↦ sy w.1 hw.1 w.2 hw.2 y' hy') y' hy'
  have ox : ∀ x ∈ X, f xs ys + μ / 2 * ‖x - xs‖ ^ 2 ≤ f x ys := fun x hx ↦ by
    have := sc_sub (hsc ys hys) hxs (g := 0)
      (fun x' hx' ↦ by simpa using hsad x' hx' ys hys) x hx
    simpa using this
  have oy : ∀ y ∈ Y, -f xs ys + lam / 2 * ‖y - ys‖ ^ 2 ≤ -f xs y := fun y hy ↦ by
    have := sc_sub (hneg xs hxs) hys (g := 0)
      (fun y' hy' ↦ by simpa using hsad xs hxs y' hy') y hy
    simpa using this
  have mono : ∀ w ∈ X ×ˢ Y, μ * ‖w.1 - xs‖ ^ 2 + lam * ‖w.2 - ys‖ ^ 2 ≤
      ⟪px w, w.1 - xs⟫_ℝ + ⟪py w, w.2 - ys⟫_ℝ := fun w hw ↦ by
    have a1 := fx w hw xs hxs
    have a2 := fy w hw ys hys
    have a3 := ox w.1 hw.1
    have a4 := oy w.2 hw.2
    rw [norm_sub_rev xs w.1, ← neg_sub w.1 xs, inner_neg_right] at a1
    rw [norm_sub_rev ys w.2, ← neg_sub w.2 ys, inner_neg_right] at a2
    linarith
  -- expected distance to the saddle point
  set A : ℝ := B₁ ^ 2 / μ + B₂ ^ 2 / lam with hA
  have hApos : 0 ≤ A := by positivity
  let D : ℕ → ℝ := fun t ↦ μ * ∫ ω, ‖(z ω t).1 - xs‖ ^ 2 ∂Q + lam * ∫ ω, ‖(z ω t).2 - ys‖ ^ 2 ∂Q
  have ldx : ∀ t, MemLp (fun ω ↦ (z ω t).1 - xs) 2 Q := fun t ↦ (Sx.xL t).sub (memLp_const xs)
  have ldy : ∀ t, MemLp (fun ω ↦ (z ω t).2 - ys) 2 Q := fun t ↦ (Sy.xL t).sub (memLp_const ys)
  have hD0 : ∀ t, 0 ≤ D t := fun t ↦ by
    have a1 : 0 ≤ ∫ ω, ‖(z ω t).1 - xs‖ ^ 2 ∂Q := integral_nonneg fun ω ↦ by positivity
    have a2 : 0 ≤ ∫ ω, ‖(z ω t).2 - ys‖ ^ 2 ∂Q := integral_nonneg fun ω ↦ by positivity
    positivity
  have hDs : ∀ t : ℕ, D (t + 1) ≤ (1 - 8 / ((t : ℝ) + 1)) * D t + 16 / ((t : ℝ) + 1) ^ 2 * A := by
    intro t
    have a1 := Sx.dist hμ xs t (fun ω ↦ stx ω t xs hxs)
    have a2 := Sy.dist hlam ys t (fun ω ↦ sty ω t ys hys)
    have i1 := integrable_inner' (Sx.pL t) (ldx t)
    have i2 := integrable_inner' (Sy.pL t) (ldy t)
    have i3 := (sq_int (ldx t)).const_mul μ
    have i4 := (sq_int (ldy t)).const_mul lam
    have a3 := integral_mono (iadd i3 i4) (iadd i1 i2) (fun ω ↦ mono _ (hzm ω t))
    rw [integral_add i3 i4, integral_add i1 i2, integral_const_mul, integral_const_mul] at a3
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 8 / ((t : ℝ) + 1) by positivity)
    simp only [D, hA]
    linarith
  have hDb := recursion hApos hD0 hDs
  -- the final bound
  set W : ℝ := ∑ j ∈ Finset.range T, ((j : ℝ) + 1) with hW
  have hWpos : 0 < W := weights hT
  obtain ⟨ix, ex⟩ := Sx.rhs_le hμ xs T hW hWpos
  obtain ⟨iy, ey⟩ := Sy.rhs_le hlam ys T hW hWpos
  set rx := rhs μ (fun t ω ↦ (z ω t).1) (fun t ω ↦ (G (z ω t) (ξ t ω)).1)
    (fun t ω ↦ ∫ s, (G (z ω t) s).1 ∂P) xs T W with hrx
  set ry := rhs lam (fun t ω ↦ (z ω t).2) (fun t ω ↦ -(G (z ω t) (ξ t ω)).2)
    (fun t ω ↦ ∫ s, -(G (z ω t) s).2 ∂P) ys T W with hry
  have hgap : ∀ ω, ∀ x' ∈ X, ∀ y' ∈ Y,
      f (avg (z ω) T).1 y' - f x' (avg (z ω) T).2 ≤ (rx ω + ry ω) / W := by
    intro ω x' hx' y' hy'
    have j := jensen cvx ccv (hzm ω) hT hx' hy'
      (r := fun t ↦ (⟪px (z ω t), (z ω t).1 - x'⟫_ℝ - μ / 2 * ‖(z ω t).1 - x'‖ ^ 2) +
        (⟪py (z ω t), (z ω t).2 - y'⟫_ℝ - lam / 2 * ‖(z ω t).2 - y'‖ ^ 2)) (fun t ↦ by
        have a1 := fx _ (hzm ω t) x' hx'
        have a2 := fy _ (hzm ω t) y' hy'
        rw [norm_sub_rev x', ← neg_sub (z ω t).1 x', inner_neg_right] at a1
        rw [norm_sub_rev y', ← neg_sub (z ω t).2 y', inner_neg_right] at a2
        linarith)
    refine j.trans (div_le_div_of_nonneg_right ?_ hWpos.le)
    simp only [mul_add ((_ : ℕ) + 1 : ℝ), Finset.sum_add_distrib]
    exact add_le_add
      (pathwise hμ (us := xs) (fun t ↦ stx ω t x' hx') T hW hWpos)
      (pathwise hlam (us := ys) (fun t ↦ sty ω t y' hy') T hW hWpos)
  constructor
  · refine measurable_gap hf ?_ fun ω ↦ Method.output_mem _ _ _
    simp only [fun ω ↦ hzo ω T hT]
    exact measurable_avg (fun t ↦ (hzmeas t).mono (Fl_le hξ t) le_rfl) T
  · simp only [fun ω ↦ hzo ω T hT]
    have hnn : ∀ ω, 0 ≤ (rx ω + ry ω) / W := fun ω ↦ by
      have hm := avg_mem hXc hYc (hzm ω) hT
      simpa using hgap ω _ hm.1 _ hm.2
    have hi : Integrable (fun ω ↦ (rx ω + ry ω) / W) Q := (iadd ix iy).div_const W
    calc ∫⁻ ω, dualityGap X Y f (avg (z ω) T) ∂Q
        ≤ ∫⁻ ω, ENNReal.ofReal ((rx ω + ry ω) / W) ∂Q := lintegral_mono fun ω ↦
          iSup₂_le fun x' hx' ↦ iSup₂_le fun y' hy' ↦
            ENNReal.ofReal_le_ofReal (hgap ω x' hx' y' hy')
      _ = ENNReal.ofReal (∫ ω, (rx ω + ry ω) / W ∂Q) :=
          (ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hnn)).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal ?_
    rw [integral_div, integral_add ix iy]
    have hsum : ∑ t ∈ Finset.range T, ((t : ℝ) + 1) * D t ≤ T * (32 * A) := by
      calc _ ≤ ∑ _t ∈ Finset.range T, 32 * A := Finset.sum_le_sum fun t _ ↦ hDb t
        _ = _ := by simp
    simp only [D, mul_add ((_ : ℕ) + 1 : ℝ), Finset.sum_add_distrib] at hsum
    have htot : ∫ ω, rx ω ∂Q + ∫ ω, ry ω ∂Q ≤ 18 * T * A := by
      rw [hA] at hsum ⊢
      linarith
    have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
    have hW2 := two_weights T
    rw [← hW] at hW2
    refine (div_le_div_of_nonneg_right htot hWpos.le).trans ?_
    rw [div_le_div_iff₀ hWpos hTpos]
    have : 0 ≤ T * A := by positivity
    nlinarith

end core

end OMA.P_arxiv_2002_05309_c2

open OMA.P_arxiv_2002_05309_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05309_c2.main := by
  refine ⟨36, fun d n X Y μ lam hXcl hXc hXn hYcl hYc hYn hμ hlam ↦ ?_⟩
  obtain ⟨πX, cX, hX, pX⟩ := exists_proj hXcl hXc hXn
  obtain ⟨πY, cY, hY, pY⟩ := exists_proj hYcl hYc hYn
  obtain ⟨x0, hx0⟩ := hXn
  obtain ⟨y0, hy0⟩ := hYn
  refine ⟨sgda hXc hYc cX cY hX hY μ lam (z0 := (x0, y0)) ⟨hx0, hy0⟩, ?_⟩
  intro f hf hsc hscc Ξ Ω _ _ P Q _ G B₁ B₂ ξ hO hξ hind hP T hT
  exact core hXcl hXc hYcl hYc hμ hlam cX cY hX hY pX pY ⟨hx0, hy0⟩ hf hsc hscc P Q G B₁ B₂ ξ hO
    hξ hind hP T hT
