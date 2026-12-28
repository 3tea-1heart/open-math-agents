import OMAStatements.S_mo_427647
import Mathlib

/-! Same plan as the previous proof: rotate to an eigenvector basis, where the density becomes a mixture of the `z i ^ 2`, with shorter steps.
The main change is `X`: the product measure with one factor weighted by `x ^ 2` is the Gaussian product with density `z i ^ 2`. It is checked on
boxes (`Measure.pi_eq`): restricted to a box, the integral of `z i ^ 2` only sees the image of the measure under the `i`-th coordinate
(`Measure.pi_map_eval`), so no splitting of the product space is needed.
The mixture then follows by evaluating both sides on a measurable set and pulling back along the rotation. -/

open MeasureTheory ProbabilityTheory OMA.S_mo_427647 Real Finset Measure ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_427647.main := by
  have B : IsProbabilityMeasure biased := by
    have h := @variance_id_gaussianReal 0 1
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at h
    have := ofReal_integral_eq_lintegral_ofReal (@memLp_id_gaussianReal 0 1 2).integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
    exact ⟨by simp_all [biased]⟩
  unfold accept acceptanceRate
  refine ⟨B, fun x ↦ ⟨by positivity, ?_⟩, by simp; positivity, ?_, fun n A h t ↦ ?_⟩
  · grw [show x ^ 2 / 4 ≤ exp (x ^ 2 / 4 - 1) by linarith [add_one_le_exp (x ^ 2 / 4 - 1)]]
    simp [← exp_add]
  · rw [biased, gaussianReal, gaussianReal, if_neg two_ne_zero, if_neg one_ne_zero]
    iterate 2 rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
    rw [← withDensity_smul' _ _ (by simp)]
    congr 1
    ext x
    simp (disch := positivity) [gaussianPDF, gaussianPDFReal, ← ofReal_mul]
    field_simp
    rw [mul_assoc, ← exp_add]
    ring_nf
  have X i : axes n i = (Measure.pi fun _ ↦ gaussianReal 0 1).withDensity fun z ↦ .ofReal (z i ^ 2) := by
    have I j : SigmaFinite (if j = i then biased else gaussianReal 0 1) := by split_ifs <;> infer_instance
    refine pi_eq fun s h ↦ ?_
    rw [withDensity_apply _ (.univ_pi h), restrict_pi_pi, ← lintegral_map (f := fun x ↦ .ofReal (x ^ 2)) (by fun_prop) (measurable_pi_apply i), pi_map_eval, ← prod_erase_mul _ _ (mem_univ i)]
    simp [biased, h]
    congr! 2 with j k
    simp [ne_of_mem_erase k]
  obtain ⟨b, l, p, r, a⟩ : ∃ (b : OrthonormalBasis (Fin (n + 1)) ℝ (Vec n)) (l : _ → ℝ), (∀ i, 0 ≤ l i / A.trace) ∧ ∑ i, l i = A.trace ∧ ∀ i, A.toEuclideanLin (b i) = l i • b i :=
    ⟨h.1.eigenvectorBasis, h.1.eigenvalues, fun i ↦ div_nonneg (h.eigenvalues_nonneg i) t.le, by simpa using h.1.trace_eq_sum_eigenvalues.symm, fun i ↦ WithLp.ofLp_injective _ (h.1.mulVec_eigenvectorBasis i)⟩
  refine ⟨b, fun i ↦ .ofReal (l i / A.trace), ?_, ?_⟩
  · simp [← ofReal_sum_of_nonneg, p, ← sum_div, r, t.ne']
  have m : Measurable (rotate b) := by unfold rotate; fun_prop
  have q z : ENNReal.ofReal (inner ℝ (rotate b z) (A.toEuclideanLin (rotate b z)) / A.trace) = ∑ i, .ofReal (l i / A.trace) * .ofReal (z i ^ 2) := by
    simp [← ofReal_mul, ← ofReal_sum_of_nonneg, mul_nonneg, p, sq_nonneg, rotate, a, sum_inner, inner_sum, inner_smul_left, inner_smul_right, b.inner_eq_ite, sum_div]
    congr! 2
    ring
  have c := A.toEuclideanLin.continuous_of_finiteDimensional
  ext s k
  rw [target, show stdGaussian (Vec n) = map (rotate b) _ from stdGaussian_eq_map_pi_orthonormalBasis b, withDensity_apply _ k, setLIntegral_map k (by fun_prop) m]
  simp (disch := fun_prop) [q, X, Measure.map_apply m k, withDensity_apply _ (m k), lintegral_finsetSum, lintegral_const_mul]
