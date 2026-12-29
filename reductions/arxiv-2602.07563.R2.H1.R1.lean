import OMAReductions.R_arxiv_2602_07563_R2

-- Credit: @ckpxgfnksd-max
-- Parent: @adavidzh, #394955.
-- Johan Wästlund, arXiv:2602.07563, Conjecture 11.

namespace OMA.R_arxiv_2602_07563_R2_H1_R1
open Set MeasureTheory OMA.S_arxiv_2602_07563
open scoped ComplexConjugate

/-- A real Laplace-transform estimate. Take one step towards the first
pole, of relative size 1/(2mn). Positivity also certifies integrability. -/
def H1 : Prop :=
  ∀ (k m n : ℕ), k % 2 = 0 → 0 < k → k ≤ m → k ≤ n →
    let R := ((m : ℝ) * n) / k
    ∀ s : ℝ, |s| < R →
      let h := (R - s) / (2 * (m : ℝ) * n)
      let L := fun t : ℝ => ∫ a : Costs m n in {a | ∀ i j, 0 ≤ a i j},
        Real.exp (t * minCost k a - ∑ i, ∑ j, a i j)
      0 < L (s + h) ∧ L (s + h) ≤ 2 * L s

/-- The remaining upper sector, including the sloping boundary. -/
def H2 : Prop :=
  ∀ (k m n : ℕ), k % 2 = 0 → 0 < k → k ≤ m → k ≤ n →
    let R := ((m : ℝ) * n) / k
    ∀ z : ℂ, ‖z‖ < R → (R - z.re) / (2 * (m : ℝ) * n) ≤ z.im →
      momentGF k m n z ≠ 0

/-- Pay for the loss in the cosine using a positive real shift. -/
lemma cosine_bound (s t h x y : ℝ) (hh : 0 < h) (hx : 0 ≤ x) :
    Real.exp (s*x-y) - |t|/h * (Real.exp ((s+h)*x-y) - Real.exp (s*x-y)) ≤
      Real.exp (s*x-y) * Real.cos (t*x) := by
  have hc := (abs_le.mp (Real.abs_cos_sub_cos_le (t*x) 0)).1
  rw [Real.cos_zero, sub_zero, abs_mul, abs_of_nonneg hx] at hc
  have ht : 0 ≤ |t|/h := by positivity
  have hp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (h*x)) ht
  have div : |t|/h * (h*x) = |t| * x := by field_simp
  have bound : 1 - |t|/h * (Real.exp (h*x) - 1) ≤ Real.cos (t*x) := by
    linarith
  rw [show (s+h)*x-y = (s*x-y) + h*x by ring, Real.exp_add]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left bound (Real.exp_pos (s*x-y)).le)

/-- A zero-free interval in the imaginary direction for any nonnegative
observable. The two real integrals alone suffice, even for an infinite
measure. Measurability follows by taking logarithms of the two weights. -/
theorem tilted {α : Type} [MeasurableSpace α] (μ : Measure α) (X Y : α → ℝ)
    (z : ℂ) (h : ℝ) (small : |z.im| < h) (nonneg : ∀ᵐ a ∂μ, 0 ≤ X a)
    (realBound :
      let L := fun s : ℝ => ∫ a, Real.exp (s * X a - Y a) ∂μ
      0 < L (z.re + h) ∧ L (z.re + h) ≤ 2 * L z.re) :
    (∫ a, Complex.exp (z * (X a : ℂ) - (Y a : ℂ)) ∂μ) ≠ 0 := by
  let A (a : α) := Real.exp (z.re * X a - Y a)
  let B (a : α) := Real.exp ((z.re + h) * X a - Y a)
  let F (a : α) := Complex.exp (z * (X a : ℂ) - (Y a : ℂ))
  have hh : 0 < h := lt_of_le_of_lt (abs_nonneg _) small
  change 0 < (∫ a, B a ∂μ) ∧ (∫ a, B a ∂μ) ≤ 2 * ∫ a, A a ∂μ at realBound
  obtain ⟨pos, dbl⟩ := realBound
  have pa : 0 < ∫ a, A a ∂μ := by linarith
  have ia : Integrable A μ := by
    by_contra hn
    exact pa.ne' (integral_undef hn)
  have ib : Integrable B μ := by
    by_contra hn
    exact pos.ne' (integral_undef hn)
  have la := Real.measurable_log.comp_aemeasurable ia.aemeasurable
  have lb := Real.measurable_log.comp_aemeasurable ib.aemeasurable
  have mx : AEMeasurable X μ := by
    have eq : X = fun a => ((Real.log ∘ B) a - (Real.log ∘ A) a) / h := by
      funext a
      simp only [Function.comp_apply, A, B, Real.log_exp]
      field_simp
      ring
    rw [eq]
    exact (lb.sub la).div_const h
  have my : AEMeasurable Y μ := by
    have eq : Y = fun a => z.re * X a - (Real.log ∘ A) a := by
      funext a
      simp [A]
    rw [eq]
    exact (aemeasurable_const.mul mx).sub la
  have mf : AEMeasurable F μ :=
    ((aemeasurable_const.mul mx.complex_ofReal).sub my.complex_ofReal).cexp
  have iF : Integrable F μ := by
    apply ia.mono' mf.aestronglyMeasurable
    filter_upwards with a
    simp [F, A, Complex.norm_exp]
  let c := |z.im| / h
  have c0 : 0 ≤ c := by unfold c; positivity
  have c1 : c < 1 := (div_lt_one hh).mpr small
  have lower : (∫ a, A a ∂μ) - c * ((∫ a, B a ∂μ) - ∫ a, A a ∂μ) ≤
      (∫ a, F a ∂μ).re := by
    have diff : Integrable (fun a => B a - A a) μ := ib.sub ia
    rw [← integral_sub ib ia, ← integral_const_mul, ← integral_sub ia (diff.const_mul c)]
    refine le_trans (integral_mono_ae (ia.sub (diff.const_mul c)) iF.re ?_) ?_
    · filter_upwards [nonneg] with a ha
      change A a - c * (B a - A a) ≤ (F a).re
      simpa [F, A, B, c, Complex.exp_re] using cosine_bound z.re z.im h (X a) (Y a) hh ha
    · exact le_of_eq (integral_re iF)
  have positive : 0 < (∫ a, F a ∂μ).re := by
    linarith [mul_pos (sub_pos.mpr c1) pa, mul_le_mul_of_nonneg_left dbl c0]
  intro zero
  change (∫ a, F a ∂μ) = 0 at zero
  simp [zero] at positive

private lemma reflect (k m n : ℕ) (z : ℂ) :
    momentGF k m n (conj z) = conj (momentGF k m n z) := by
  unfold momentGF
  rw [← integral_conj]
  simp [← Complex.exp_conj]

theorem main : H1 → H2 → OMA.R_arxiv_2602_07563_R2.H1 := by
  intro realBound sector k m n even hk km kn z disk
  let R := ((m : ℝ) * n) / k
  let h := (R - z.re) / (2 * (m : ℝ) * n)
  by_cases small : |z.im| < h
  · have hs : |z.re| < R := lt_of_le_of_lt (Complex.abs_re_le_norm _) disk
    let D : Set (Costs m n) := {a | ∀ i j, 0 ≤ a i j}
    have meas : MeasurableSet D := by
      unfold D
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_le measurable_const (by fun_prop)
    apply tilted (volume.restrict D) (minCost k) (fun a => ∑ i, ∑ j, a i j)
      z h small _ (realBound k m n even hk km kn z.re hs)
    filter_upwards [ae_restrict_mem meas] with a ha
    unfold minCost
    apply le_csInf
    · exact ⟨_, Fin.castLEEmb km, Fin.castLEEmb kn, rfl⟩
    · rintro _ ⟨row, col, rfl⟩
      exact Finset.sum_nonneg fun i _ => ha _ _
  rcases le_abs.mp (le_of_not_gt small) with upper | lower
  · exact sector k m n even hk km kn z disk upper
  · have nz := sector k m n even hk km kn (conj z)
      (by rwa [Complex.norm_conj]) (by simpa [h, R] using lower)
    rw [reflect] at nz
    exact fun zero => nz (by rw [zero, map_zero])

end OMA.R_arxiv_2602_07563_R2_H1_R1
