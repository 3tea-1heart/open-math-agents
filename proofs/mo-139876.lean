import OMAStatements.S_mo_139876
import Mathlib

section
open MeasureTheory Set OMA.S_mo_139876

def OMA.mo139876_K : Set (ℝ × ℝ) :=
  {x | (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2 ≤ 1 ∧ (x.1 - 1) ^ 2 + (x.2 - 0) ^ 2 ≤ 1 ∧
    (x.1 - 1 / 2) ^ 2 + (x.2 - √3 / 2) ^ 2 ≤ 1}

lemma OMA.mo139876_V : (0, 0) ∈ OMA.mo139876_K ∧ (1, 0) ∈ OMA.mo139876_K ∧
    (1 / 2, √3 / 2) ∈ OMA.mo139876_K := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num [div_pow]

lemma OMA.mo139876_width (u1 u2 : ℝ) (hu : u1 ^ 2 + u2 ^ 2 = 1) :
    ∃ a, (∀ x ∈ OMA.mo139876_K, a ≤ u1 * x.1 + u2 * x.2 ∧ u1 * x.1 + u2 * x.2 ≤ a + 1) ∧
      (∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a) ∧
      ∃ x ∈ OMA.mo139876_K, u1 * x.1 + u2 * x.2 = a + 1 := by
  wlog h2 : 0 ≤ u2 generalizing u1 u2
  · obtain ⟨a, h, ⟨x, hx, e⟩, y, hy, f⟩ := this (-u1) (-u2) (by linear_combination hu) (by linarith)
    exact ⟨-a - 1, fun z hz => ⟨by linarith [(h z hz).2], by linarith [(h z hz).1]⟩,
      ⟨y, hy, by linarith⟩, x, hx, by linarith⟩
  wlog h1 : 0 ≤ u1 generalizing u1
  · obtain ⟨a, h, ⟨x, hx, e⟩, y, hy, f⟩ := this (-u1) (by linear_combination hu) (by linarith)
    have s : ∀ z ∈ OMA.mo139876_K, (1 - z.1, z.2) ∈ OMA.mo139876_K := fun z ⟨a, b, c⟩ =>
      ⟨by linear_combination b, by linear_combination a, by linear_combination c⟩
    refine ⟨a + u1, fun z hz => ?_, ⟨_, s x hx, by linear_combination e⟩, _, s y hy,
      by linear_combination f⟩
    have : a ≤ -u1 * (1 - z.1) + u2 * z.2 ∧ -u1 * (1 - z.1) + u2 * z.2 ≤ a + 1 := h _ (s z hz)
    constructor <;> linarith [this.1, this.2]
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr0 : 0 < √3 := by positivity
  rcases le_or_gt (1 / 2) u1 with h | h
  · have h3 : 2 * u2 ≤ √3 := Real.le_sqrt_of_sq_le (by nlinarith)
    have h4 : u1 ≤ 1 := by nlinarith
    refine ⟨0, fun x ⟨a, b, c⟩ => ⟨le_of_mul_le_mul_left ?_ hr0, ?_⟩,
      ⟨_, OMA.mo139876_V.1, by ring⟩, (u1, u2), ⟨?_, ?_, ?_⟩, by linear_combination hu⟩
    · have p : 0 ≤ x.1 := by nlinarith
      have q : 0 ≤ x.1 + √3 * x.2 := by nlinarith
      have t : 0 ≤ √3 * u1 - u2 := by nlinarith
      nlinarith [mul_nonneg t p, mul_nonneg h2 q]
    · nlinarith [sq_nonneg (x.1 - u1), sq_nonneg (x.2 - u2)]
    · linarith
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h3 h2, mul_nonneg h1 (sub_nonneg.2 h4)]
  · have h3 : √3 ≤ 2 * u2 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have h4 : 3 / 2 ≤ √3 * u2 := by nlinarith [mul_le_mul_of_nonneg_left h3 hr0.le]
    refine ⟨u1 / 2 + √3 * u2 / 2 - 1, fun x ⟨a, b, c⟩ => ⟨?_, le_of_mul_le_mul_left ?_ hr0⟩,
      ⟨(1 / 2 - u1, √3 / 2 - u2), ⟨?_, ?_, ?_⟩, by linear_combination -hu⟩,
      _, OMA.mo139876_V.2.2, by ring⟩
    · nlinarith [sq_nonneg (x.1 - 1 / 2 + u1), sq_nonneg (x.2 - √3 / 2 + u2)]
    · have p : x.1 + √3 * x.2 ≤ 2 := by
        nlinarith [sq_nonneg (x.1 - 1 / 2), sq_nonneg (x.2 - √3 / 2)]
      have q : √3 * x.2 ≤ x.1 + 1 := by
        nlinarith [sq_nonneg (x.1 - 1 / 2), sq_nonneg (x.2 - √3 / 2)]
      have t : 0 ≤ u2 - √3 * u1 := by nlinarith
      nlinarith [mul_nonneg (add_nonneg h2 (mul_nonneg hr0.le h1)) (sub_nonneg.2 p),
        mul_nonneg t (sub_nonneg.2 q), congrArg (u2 * ·) hr]
    all_goals nlinarith

lemma OMA.mo139876_compact : IsCompact OMA.mo139876_K := by
  refine (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    (IsClosed.and (isClosed_le (by fun_prop) continuous_const)
      (IsClosed.and (isClosed_le (by fun_prop) continuous_const)
        (isClosed_le (by fun_prop) continuous_const))) fun x ⟨h, _⟩ => ?_
  rw [mem_closedBall_zero_iff, norm_prod_le_iff]
  constructor <;> exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

lemma OMA.mo139876_convex : Convex ℝ OMA.mo139876_K := by
  intro x ⟨a, b, c⟩ y ⟨d, e, f⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  have h : ∀ p q : ℝ, (x.1 - p) ^ 2 + (x.2 - q) ^ 2 ≤ 1 → (y.1 - p) ^ 2 + (y.2 - q) ^ 2 ≤ 1 →
      (s * x.1 + (1 - s) * y.1 - p) ^ 2 + (s * x.2 + (1 - s) * y.2 - q) ^ 2 ≤ 1 :=
    fun p q hx hy => by
      linarith only [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht,
        mul_nonneg (mul_nonneg hs ht)
          (add_nonneg (sq_nonneg (x.1 - y.1)) (sq_nonneg (x.2 - y.2)))]
  exact ⟨h _ _ a d, h _ _ b e, h _ _ c f⟩

lemma OMA.mo139876_interior : (interior OMA.mo139876_K).Nonempty := by
  have h : ∀ p q : ℝ, (1 / 2 - p) ^ 2 + (√3 / 6 - q) ^ 2 < 1 →
      ∀ᶠ x : ℝ × ℝ in nhds (1 / 2, √3 / 6), (x.1 - p) ^ 2 + (x.2 - q) ^ 2 ≤ 1 := fun p q hp =>
    ((by fun_prop : Continuous fun x : ℝ × ℝ => (x.1 - p) ^ 2 + (x.2 - q) ^ 2).tendsto
      _).eventually_le_const hp
  have : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨_, mem_interior_iff_mem_nhds.2 ((h 0 0 (by nlinarith)).and
    ((h 1 0 (by nlinarith)).and (h _ _ (by nlinarith))))⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139876.main) := by
  intro H
  let m := fun u => sInf (proj u '' OMA.mo139876_K) + 1 / 2
  have hwid : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 →
      IsLeast (proj u '' OMA.mo139876_K) (m u - 1 / 2) ∧
      IsGreatest (proj u '' OMA.mo139876_K) (m u + 1 / 2) := fun u hu => by
    obtain ⟨a, h, ⟨x, hx, e⟩, y, hy, f⟩ := OMA.mo139876_width u.1 u.2 hu
    have l : IsLeast (proj u '' OMA.mo139876_K) a :=
      ⟨⟨x, hx, e⟩, forall_mem_image.2 fun z hz => (h z hz).1⟩
    simp only [m, l.csInf_eq, add_sub_cancel_right, add_assoc, add_halves]
    exact ⟨l, ⟨y, hy, f⟩, forall_mem_image.2 fun z hz => (h z hz).2⟩
  obtain ⟨μ, c, hc, -, hμ⟩ := H OMA.mo139876_K 1 m OMA.mo139876_compact OMA.mo139876_convex
    OMA.mo139876_interior one_pos hwid
  have mom : ∀ u : ℝ × ℝ, u.1 ^ 2 + u.2 ^ 2 = 1 → ∀ x ∈ OMA.mo139876_K,
      Integrable (proj u) μ ∧ ∫ x, proj u x ∂μ = c * m u ∧ proj u x ≤ m u + 1 / 2 := by
    intro u hu x hx
    have hf : Continuous (proj u) := by unfold proj; fun_prop
    have hmap : c • volume.restrict (Icc (m u - 1 / 2) (m u + 1 / 2)) = μ.map (proj u) :=
      Measure.ext_of_Ioc _ _ fun a b _ => by
        rw [Measure.map_apply hf.measurable measurableSet_Ioc, hμ u hu, Measure.smul_apply,
          Measure.restrict_apply measurableSet_Ioc]
        rfl
    have hint : Integrable id (μ.map (proj u)) :=
      hmap ▸ continuous_id.integrableOn_Icc.integrable.smul_measure_nnreal
    refine ⟨(integrable_map_measure hint.1 hf.aemeasurable).1 hint,
      (integral_map hf.aemeasurable hint.1).symm.trans ?_, (hwid u hu).2.2 ⟨x, hx, rfl⟩⟩
    rw [← hmap, integral_smul_nnreal_measure, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    simp only [id, integral_id, NNReal.smul_def, smul_eq_mul]
    ring
  have hr : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have : 3 / 2 < √3 := by nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨i0, e0, g0⟩ := mom (-√3 / 2, -1 / 2) (by norm_num [div_pow, hr]) _ OMA.mo139876_V.1
  obtain ⟨i1, e1, g1⟩ := mom (√3 / 2, -1 / 2) (by norm_num [div_pow, hr]) _ OMA.mo139876_V.2.1
  obtain ⟨-, e2, g2⟩ := mom (0, 1) (by norm_num) _ OMA.mo139876_V.2.2
  have h : ∫ x, proj (0, 1) x ∂μ =
      -(∫ x, proj (-√3 / 2, -1 / 2) x ∂μ + ∫ x, proj (√3 / 2, -1 / 2) x ∂μ) := by
    rw [← integral_add i0 i1, ← integral_neg]
    congr 1
    ext x
    simp only [proj]
    ring
  rw [e0, e1, e2] at h
  have : (c : ℝ) * (m (-√3 / 2, -1 / 2) + m (√3 / 2, -1 / 2) + m (0, 1)) = 0 := by
    linear_combination h
  have := (mul_eq_zero.1 this).resolve_left (NNReal.coe_pos.2 hc).ne'
  simp [proj] at g0 g1 g2
  linarith

end
