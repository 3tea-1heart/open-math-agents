import OMAStatements.S_mo_446903
import Mathlib

/-! Same counterexample as the previous proof: `g x = e^(a x) - e^(a²/2)` with `a = 2 K + 1`, and `D v = a e^(a ℓ v) • ℓ`, where `ℓ` is the mean.
All integrals are reduced to one formula, `∫ e^(s ℓ v) = e^(s²/2)` (`M`, from the moment generating function of the standard normal). Since it
is nonzero, it also gives the integrability (`I`), and linearity gives the rest. The dual norm of `b • ℓ` is `|b|` (`D`), because
`(ℓ w)² ≤ sizeSq w` by the nonnegativity of the variance. With `c = e^(a²/2)` the inequality becomes `(K a c)² < c⁴ - c²`,
that is `(K a)² + 1 < c²`. -/

open OMA.S_mo_446903 MeasureTheory ProbabilityTheory Real ContinuousLinearMap ContinuousMap AddCircle
theorem OMA.solution : type_of% @OMA.S_mo_446903.main := by
  let i := toSpanSingleton ℝ oneJet
  have g : IsGaussian gauss := isGaussian_map_of_measurable (L := i) (by fun_prop)
  have J {φ : V → ℝ} (c : Continuous φ) : ∫ v, φ v ∂gauss = ∫ x, φ (i x) ∂gaussianReal 0 1 := integral_map i.continuous.aemeasurable c.aestronglyMeasurable
  refine ⟨g, fun L ↦ ?_, ?_⟩
  · simp [J L.continuous, i, integral_mul_const]
  obtain ⟨l, f⟩ : ∃ l : V →L[ℝ] ℝ, ∀ v, l v = mean v := ⟨((L1.integralCLM (μ := haarAddCircle)).comp (toLp 1 _ ℝ)).comp ((proj 0).comp smoothJets.subtypeL), fun v ↦ (L1.integral_eq _).symm.trans ((L1.integral_eq_integral _).trans (integral_congr_ae (coeFn_toLp _ _)))⟩
  have o : l oneJet = 1 := by simp [f, mean, oneJet]
  have M s : ∫ v, exp (s * l v) ∂gauss = exp (s ^ 2 / 2) := by
    rw [J (by fun_prop)]
    simpa [i, o, mgf] using congrFun (@mgf_id_gaussianReal 0 1) s
  have I s : Integrable (fun v ↦ exp (s * l v)) gauss := .of_integral_ne_zero (by simp [M])
  have D (a : ℝ) : dualSize (a • l) = |a| := by
    refine IsGreatest.csSup_eq ⟨⟨⟨oneJet, by simp [sizeSq, oneJet]⟩, by simp [o]⟩, ?_⟩
    rintro _ ⟨⟨w, h⟩, rfl⟩
    have := (variance_nonneg _ _).trans_eq (variance_eq_sub (memLp haarAddCircle ℝ (w.val 0)))
    have : |l w| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (f w ▸ (sub_nonneg.1 this).trans h)
    simp [abs_mul]
    grw [this, mul_one]
  refine ⟨l, f, fun K k ↦ ?_⟩
  obtain ⟨a, c, p, b, u, w⟩ : ∃ a c, 0 < a ∧ (K * a) ^ 2 + 1 < c ^ 2 ∧ ∫ v, exp (a * l v) ∂gauss = c ∧ ∫ v, exp (2 * a * l v) ∂gauss = c ^ 4 := by
    refine ⟨2 * K + 1, _, by positivity, ?_, M _, (M _).trans (by rw [← exp_nat_mul]; ring_nf)⟩
    grw [← add_one_le_exp]
    nlinarith [mul_nonneg k k, mul_nonneg k (mul_nonneg k k)]
  have q v : (exp (a * l v) - c) ^ 2 = exp (2 * a * l v) - 2 * c * exp (a * l v) + c ^ 2 := by
    rw [mul_assoc, two_mul, exp_add]
    ring
  refine ⟨fun x ↦ exp (a * x) - c, fun v ↦ (a * exp (a * l v)) • l, by fun_prop, fun v w ↦ ?_, ?_⟩
  · simpa [mul_comm, mul_left_comm, mul_assoc] using ((((hasDerivAt_id (0 : ℝ)).mul_const (l w)).const_add (l v)).const_mul a).exp.sub_const c
  simp only [q, ContinuousLinearMap.coe_smul', D, abs_mul, abs_exp, abs_of_pos p]
  refine ⟨by fun_prop, ?_, by fun_prop, by fun_prop, ?_⟩
  · simp (disch := fun_prop) [integral_sub, u]
  apply lt_sqrt_of_sq_lt
  simp (disch := fun_prop) [integral_sub, integral_add, integral_const_mul, u, w]
  nlinarith [sq_nonneg (K * a)]
