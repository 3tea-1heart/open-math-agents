import OMAStatements.S_arxiv_2304_04823
import Mathlib
open MeasureTheory Filter Topology
namespace SolitonProof
open OMA.S_arxiv_2304_04823
lemma sech_eq (x : ℝ) : sechSq x = 1 - Real.tanh x ^ 2 := by
  have h := Real.cosh_pos x
  unfold sechSq; rw [Real.tanh_eq_sinh_div_cosh]
  field_simp; nlinarith [Real.cosh_sq x]
lemma tanh_exp (x : ℝ) : Real.tanh x = 1 - 2 * (Real.exp (2*x) + 1)⁻¹ := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h : Real.exp (2*x) = Real.exp x * Real.exp x := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hp := Real.exp_pos x
  rw [h, h2]; field_simp; ring
lemma tt1 : Tendsto Real.tanh atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => Real.exp (2*x) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)))
  have := (tendsto_inv_atTop_zero.comp h).const_mul 2
  have := this.const_sub 1
  simpa [Function.comp_def, ← tanh_exp] using this
lemma tt2 : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have := (tt1.comp tendsto_neg_atBot_atTop).neg
  simpa [Function.comp_def, Real.tanh_neg] using this
lemma hd (x : ℝ) : HasDerivAt Real.tanh (sechSq x) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext y; exact Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  have := Real.cosh_pos x
  unfold sechSq
  field_simp
  nlinarith [Real.cosh_sq x]
lemma sech_int : Integrable sechSq := by
  have h1 : IntegrableOn sechSq (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (g := Real.tanh) (l := 1) (hd 0).continuousAt.continuousWithinAt
      (fun x _ => hd x) (fun x _ => by unfold sechSq; positivity) tt1
  have h3 : IntegrableOn sechSq (Set.Iio 0) := by
    have := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := sechSq) (s := Set.Ioi 0)).2 h1
    have e : sechSq ∘ Neg.neg = sechSq := by
      funext x; simp [sechSq]
    simp at this
    rwa [e] at this
  have h2 : IntegrableOn sechSq (Set.Iic 0) := by
    rw [integrableOn_Iic_iff_integrableOn_Iio enorm_ne_top]; exact h3
  have := h2.union h1
  rw [Set.Iic_union_Ioi] at this
  simpa using this
end SolitonProof
open MeasureTheory Filter Topology OMA.S_arxiv_2304_04823 SolitonProof
lemma sech_cont : Continuous sechSq := by
  unfold sechSq
  exact continuous_const.div (Real.continuous_cosh.pow 2) (fun x => by have := Real.cosh_pos x; positivity)
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_04823.main := by
  intro e
  have hs0 : ∀ x, 0 ≤ sechSq x := fun x => by unfold sechSq; positivity
  have hs1 : ∀ x, sechSq x ≤ 1 := fun x => by
    rw [sech_eq]; nlinarith [sq_nonneg (Real.tanh x)]
  have hint : Integrable (indexIntegrand e) := by
    have hc : Continuous (indexIntegrand e) := by
      unfold indexIntegrand
      have hsc := sech_cont
      fun_prop
    refine (sech_int.const_mul ((|1 - 4*e^2| + |6*e^2|) * (|-(1 + 2 * e ^ 2) / 2| + |3/2*e^2|))).mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    have h0 := hs0 x
    have h1 := hs1 x
    unfold indexIntegrand
    set s := sechSq x
    rw [Real.norm_eq_abs, abs_mul]
    have e1 : |(1 - 4*e^2) * s + 6*e^2*s^2| ≤ (|1 - 4*e^2| + |6*e^2|) * s := by
      calc _ ≤ |(1 - 4*e^2) * s| + |6*e^2*s^2| := abs_add_le _ _
        _ = |1 - 4*e^2| * s + |6*e^2| * s^2 := by rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (by positivity : 0 ≤ s^2)]
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (6*e^2))]
    have e2 : |-(1 + 2 * e ^ 2) / 2 + 3 / 2 * e ^ 2 * s| ≤ |-(1 + 2 * e ^ 2) / 2| + |3/2*e^2| := by
      calc _ ≤ |-(1 + 2 * e ^ 2) / 2| + |3 / 2 * e ^ 2 * s| := abs_add_le _ _
        _ ≤ _ := by
          have hp : (0 : ℝ) ≤ 3 / 2 * e ^ 2 := by positivity
          rw [abs_of_nonneg (mul_nonneg hp h0), abs_of_nonneg hp]
          exact add_le_add le_rfl (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hp)
    calc _ ≤ ((|1 - 4*e^2| + |6*e^2|) * s) * (|-(1 + 2 * e ^ 2) / 2| + |3/2*e^2|) :=
          mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨hint, ?_⟩
  set a := 1 - 4*e^2
  set b := 6*e^2
  set c := -(1 + 2*e^2)/2
  set d := 3/2*e^2
  let P : ℝ → ℝ := fun t => (a*c+(a*d+b*c)+b*d) * t + (-(a*d+b*c)/3 - 2*b*d/3) * t^3 + (b*d/5) * t^5
  have hP : Continuous P := by fun_prop
  have hder : ∀ x, HasDerivAt (fun x => P (Real.tanh x)) (indexIntegrand e x) x := by
    intro x
    have h1 := hd x
    have h3 := h1.pow 3
    have h5 := h1.pow 5
    have h := ((h1.const_mul (a*c+(a*d+b*c)+b*d)).add (h3.const_mul (-(a*d+b*c)/3 - 2*b*d/3))).add (h5.const_mul (b*d/5))
    refine h.congr_deriv ?_
    have := sech_eq x
    unfold indexIntegrand
    simp only [Nat.cast_ofNat]
    rw [this]
    simp only [a, b, c, d]
    ring
  have := integral_of_hasDerivAt_of_tendsto hder hint
    (((hP.tendsto (-1)).comp tt2)) (((hP.tendsto 1).comp tt1))
  rw [this]
  simp only [P, a, b, c, d]
  ring
