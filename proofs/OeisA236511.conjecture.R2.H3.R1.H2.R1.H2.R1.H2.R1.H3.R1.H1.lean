import OMAReductions.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-!
Cesàro–Perron inversion up to Re s = 1.
Credit: @mjkang-estrella.
Original prime quadruplet question https://oeis.org/A236511
This is the analytic step of @Pampasgras's reduction
https://github.com/lefttosolve2/open-math-agents/blob/ad758a4f24f68c46a63370b4f246c6e420652d80/reductions/OeisA236511.conjecture.R2.H3.R1.H2.R1.H2.R1.H2.R1.H3.R1.lean
The same general nonprincipal-character theorem handles both that family and its sibling
(modulo 5 vs. large moduli). These submissions share the proof below.

The point of the proof is to justify the integral on the boundary itself.
For height T, the difference in x^(-s) across a unit interval beginning at
n is bounded both by 2/n and by T/n². Interpolation gives a summable
majorant, also with a logarithmic weight. Use this with Abel summation
for centered periodic coefficients and with the elementary sum-integral
comparison for the mean. It gives T^(1/16) bounds on both L'(χ) and
L(χ²) when χ is nonprincipal. The standard 3-4-1 product inequality
(Mathlib.NumberTheory.LSeries.Nonvanishing) a short distance to the
right then gives a uniform O(T^(1/2)) bound for L'/L, more than enough
for dominated convergence.

For Re s > 1 apply Fourier inversion to the difference of two exponential
pulses. The two integrable tails of the resulting transform let us sum
the Dirichlet series term by term, before passage to the boundary.
-/

noncomputable section
namespace Cesaro
open Complex MeasureTheory Set Filter Topology
open scoped BigOperators Real FourierTransform
open Finset (range)

private def powAt (s : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(-s)

private lemma pow_bound {s : ℂ} (hs : 1 < s.re) {a x : ℝ} (ha : 1 ≤ a) (hx : a ≤ x) :
    ‖powAt s x‖ ≤ a⁻¹ := by
  unfold powAt
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x),Complex.neg_re]
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
    (show -s.re ≤ -1 by linarith)).trans ?_
  rw [Real.rpow_neg_one]
  simpa only [one_div] using one_div_le_one_div_of_le (by linarith : 0 < a) hx

private lemma pow_diff {s : ℂ} (hs : 1 < s.re) {T a : ℝ} (ht : 1 ≤ T) (st : ‖s‖ ≤ T)
    (ha : 1 ≤ a) (x : ℝ) (hx : x ∈ Icc a (a+1)) :
    ‖powAt s x - powAt s a‖ ≤ 2*T^((1:ℝ)/16) * a^((-17:ℝ)/16) := by
  have ha0 : 0 < a := by linarith
  have ht0 : 0 < T := by linarith
  have hz : s ≠ 0 := fun e => by simp [e] at hs;linarith
  by_cases h : a ≤ T
  · refine (norm_sub_le _ _).trans ((add_le_add (pow_bound hs ha hx.1)
      (pow_bound hs ha le_rfl)).trans ?_)
    calc
      _ = 2 * a^((1:ℝ)/16) * a^((-17:ℝ)/16) := by
        rw [mul_assoc,← Real.rpow_add ha0,show (1:ℝ)/16 + -17/16 = -1 by norm_num,
          Real.rpow_neg_one,two_mul]
      _ ≤ _ := by gcongr
  have h' : T ≤ a := le_of_not_ge h
  have d (y : ℝ) (hy : y ∈ Icc a (a+1)) :
      HasDerivWithinAt (powAt s) (-s * (y:ℂ)^(-s-1)) (Icc a (a+1)) y :=
    (hasDerivAt_ofReal_cpow_const (by linarith [hy.1] : y ≠ 0) (neg_ne_zero.mpr hz)).hasDerivWithinAt
  have b (y : ℝ) (hy : y ∈ Ico a (a+1)) :
      ‖-s * (y:ℂ)^(-s-1)‖ ≤ T*a^(-2:ℝ) := by
    rw [norm_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.1] : 0 < y)]
    have yp : 0 < y := by linarith [hy.1]
    refine mul_le_mul st ?_ (by positivity) ht0.le
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [hy.1] : 1 ≤ y)
      (show (-s-1).re ≤ -2 by simp; linarith)).trans ?_
    exact Real.rpow_le_rpow_of_nonpos ha0 hy.1 (by norm_num)
  refine (norm_image_sub_le_of_norm_deriv_le_segment' d b x hx).trans ?_
  calc
    _ ≤ T * a^(-2:ℝ) := mul_le_of_le_one_right (by positivity) (by linarith [hx.2])
    _ = T^((1:ℝ)/16) * T^((15:ℝ)/16) * a^(-2:ℝ) := by
      rw [← Real.rpow_add ht0,show (1:ℝ)/16+15/16=1 by norm_num,Real.rpow_one]
    _ ≤ 2*T^((1:ℝ)/16) * a^((15:ℝ)/16) * a^(-2:ℝ) := by
      gcongr
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
    _ = _ := by rw [mul_assoc (2*_),← Real.rpow_add ha0];norm_num

private def H (i : ℕ) : ℝ := ((i:ℝ)+1)^((-33:ℝ)/32)
private lemma Hsum : Summable H := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-33:ℝ)/32 < -1))
  unfold H
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private def U (s : ℂ) (i : ℕ) := powAt s (i+1)

private lemma zetaBound {s : ℂ} (hs : 1 < s.re) {T : ℝ} (ht : 1 ≤ T) (st : ‖s‖ ≤ T)
    (hsi : 1 ≤ ‖s-1‖) (n : ℕ) :
    ‖∑ i ∈ range n, U s i‖ ≤ 2 + (2 * T^((1:ℝ)/16)) * (∑' i, H i) := by
  let F := fun x : ℝ => (x : ℂ)^(-s+1)/(-s+1)
  let D := fun i : ℕ => F ((i:ℝ)+2) - F (i+1)
  have hz : -s ≠ -1 := fun e => by simp only [neg_inj] at e; simp [e] at hs
  have fd (x : ℝ) (hx : 1 ≤ x) : ‖F x‖ ≤ 1 := by
    unfold F
    rw [norm_div,show -s+1=-(s-1) by ring,norm_neg (s-1)]
    refine div_le_one_of_le₀ (le_trans ?_ hsi) (norm_nonneg _)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x)]
    exact Real.rpow_le_one_of_one_le_of_nonpos hx (by simp;linarith)
  have sumD : ‖∑ i ∈ range n, D i‖ ≤ 2 := by
    have e (i : ℕ) : D i = F ((↑(i+1:ℕ):ℝ)+1) - F (i+1) := by
      simp [D,add_assoc,one_add_one_eq_two]
    simp only [e,Finset.sum_range_sub (fun i : ℕ => F (i+1)),Nat.cast_zero,zero_add]
    exact (norm_sub_le _ _).trans (by linarith [fd 1 le_rfl,fd (n+1) (by simp)])
  have e (i : ℕ) : ‖U s i - D i‖ ≤ (2*T^((1:ℝ)/16))*H i := by
    let a : ℝ := (i:ℝ)+1
    have ha : 1 ≤ a := by unfold a; simp
    have hh : 0 < a := by linarith
    have eD : D i = ∫ x in a..a+1, powAt s x := by
      have h0 : (0:ℝ) ∉ uIcc a (a+1) := by
        rw [uIcc_of_le (by linarith)]; exact fun h => not_le.mpr hh h.1
      unfold powAt D F
      rw [integral_cpow (Or.inr ⟨hz,h0⟩),sub_div,show (i:ℝ)+2=a+1 by unfold a;ring]
    rw [eD,norm_sub_rev]
    have hi : IntervalIntegrable (powAt s) volume a (a+1) := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [uIcc_of_le (by linarith)] at hx
      exact (hasDerivAt_ofReal_cpow_const (by linarith [hx.1] : x ≠ 0)
        (show -s ≠ 0 from fun he => by simp at he; simp [he] at hs;linarith)).continuousAt.continuousWithinAt
    have hc : (∫ _x : ℝ in a..a+1, U s i) = U s i := by
      rw [intervalIntegral.integral_const];simp
    rw [←hc,←intervalIntegral.integral_sub hi intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=2*T^((1:ℝ)/16) * a^((-17:ℝ)/16)) ?_).trans ?_
    · intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      exact pow_diff hs ht st ha x ⟨hx.1.le,hx.2⟩
    · simp only [add_sub_cancel_left,abs_one,mul_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (by norm_num :
        (-17:ℝ)/16 ≤ -33/32)) (by positivity)
  rw [show (∑ i ∈ range n, U s i) = (∑ i ∈ range n, D i) + ∑ i ∈ range n, (U s i-D i)
    by rw [Finset.sum_sub_distrib (f:=U s) (g:=D)];abel]
  refine (norm_add_le _ _).trans (add_le_add sumD ((norm_sum_le _ _).trans ?_))
  refine (Finset.sum_le_sum (fun i _ => e i)).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Hsum.sum_le_tsum _ (fun _ _ => by unfold H; positivity)) (by positivity)

private lemma Hpos : 0 ≤ ∑' i, H i := tsum_nonneg (fun i => by unfold H; positivity)

private lemma meanZero {s : ℂ} (hs : 1 < s.re) {T : ℝ} (ht : 1 ≤ T) (st : ‖s‖ ≤ T)
    {g : ℕ → ℂ} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ n : ℕ, ‖∑ i ∈ range (n+1), g i‖ ≤ C * ((n:ℝ)+1)^((1:ℝ)/32)) (n : ℕ) :
    ‖∑ i ∈ range (n+1), g i * U s i‖ ≤
      C + 2*T^((1:ℝ)/16)*C*(∑' i, H i) := by
  have e := Finset.sum_range_by_parts (U s) g (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at e
  simp_rw [mul_comm (g _) (U s _)]
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_mul (pow_bound hs (by simp : 1 ≤ (n:ℝ)+1) le_rfl)
      (h n) (norm_nonneg _) (by positivity)).trans ?_
    have hb : ((n:ℝ)+1)^((1:ℝ)/32) ≤ (n:ℝ)+1 :=
      Real.rpow_le_self_of_one_le (by simp) (by norm_num)
    calc
      _ ≤ ((n:ℝ)+1)⁻¹ * (C * ((n:ℝ)+1)) := by gcongr
      _ = C := by field_simp
  · refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Hsum.sum_le_tsum (range n) (fun _ _ => by unfold H; positivity)) (by positivity) :
      2*T^((1:ℝ)/16)*C*(∑ i ∈ range n, H i) ≤ _)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [norm_mul]
    have hi := pow_diff hs ht st (by simp : 1 ≤ (i:ℝ)+1) ((↑(i+1:ℕ):ℝ)+1) (by simp)
    refine (mul_le_mul hi (h i) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold H
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : 0 < (i:ℝ)+1)]
    norm_num

private lemma summation {s : ℂ} (hs : 1 < s.re) {T : ℝ} (ht : 1 ≤ T) (st : ‖s‖ ≤ T)
    (hsi : 1 ≤ ‖s-1‖) {C : ℝ} (hc : 0 ≤ C)
    {f : ℕ → ℂ} (hfs : LSeriesSummable f s) {c : ℂ}
    (h : ∀ n : ℕ, ‖∑ i ∈ range (n+1), (f (i+1)-c)‖ ≤ C * ((n:ℝ)+1)^((1:ℝ)/32)) :
    ‖LSeries f s‖ ≤ ((C + 2*‖c‖) * (1 + 2*(∑' i, H i))) * T^((1:ℝ)/16) := by
  have hlim : Tendsto (fun n : ℕ => ‖∑ i ∈ range (n+1), f (i+1)* U s i‖)
      atTop (𝓝 ‖LSeries f s‖) := by
    have e := hfs.LSeriesHasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    apply Tendsto.norm
    convert e using 1
    ext1 n
    simp only [Function.comp_apply,show n+2=n+1+1 by rfl,
      Finset.sum_range_succ',LSeries.term_zero,add_zero]
    simp [LSeries.term_of_ne_zero,U,powAt,Complex.cpow_neg,div_eq_mul_inv]
  refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  have E : (∑ i ∈ range (n+1), f (i+1) * U s i) =
      (∑ i ∈ range (n+1), (f (i+1)-c) * U s i) + c * ∑ i ∈ range (n+1), U s i := by
    simp only [sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,sub_add_cancel]
  rw [E]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (meanZero hs ht st hc h n) (mul_le_mul_of_nonneg_left
    (zetaBound hs ht st hsi (n+1)) (norm_nonneg c))).trans ?_
  · have hp := Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/16)
    have ht' := Hpos
    nlinarith only [mul_le_mul_of_nonneg_left hp hc,
      mul_le_mul_of_nonneg_left hp (norm_nonneg c),
      mul_nonneg (mul_nonneg (norm_nonneg c) ht') (zero_le_one.trans hp)]

variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)

private lemma period_zero (hχ : χ ≠ 1) :
    ∑ i ∈ range q, χ (↑(i+1:ℕ)) = 0 := by
  have e : (∑ i ∈ range q, χ (↑i)) = ∑ z : ZMod q, χ z := by
    refine Finset.sum_bij' (fun i _ => ↑i) (fun z _ => z.val) (by simp)
      (fun z _ => Finset.mem_range.mpr (ZMod.val_lt _)) ?_ (by simp) (by simp)
    intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  rw [χ.sum_eq_zero_of_ne_one hχ] at e
  have h := Finset.sum_range_succ' (fun i : ℕ => χ (↑i)) q
  rw [Finset.sum_range_succ,e,zero_add,ZMod.natCast_self,Nat.cast_zero] at h
  exact add_right_cancel (h.symm.trans (zero_add _).symm)

private lemma period_bound (c : ℂ) (hc : ∑ i ∈ range q, (χ (↑(i+1:ℕ))-c) = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖∑ i ∈ range n, (χ (↑(i+1:ℕ))-c)‖ ≤ B := by
  let f := fun i : ℕ => χ (↑(i+1:ℕ))-c
  have hq0 := Nat.pos_of_neZero q
  refine ⟨(q:ℝ)*(1+‖c‖),by positivity,?_⟩
  intro n
  change ‖∑ i ∈ range n, f i‖ ≤ _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < q
    · refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum (fun i (_ : i ∈ range n) => (norm_sub_le _ _).trans
        (add_le_add (χ.norm_le_one (↑(i+1:ℕ))) (le_refl ‖c‖)))).trans ?_
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      gcongr
    have hq := Nat.pos_of_neZero q
    have e (i : ℕ) : f (q+i) = f i := by simp [f]
    have hh := Finset.sum_range_add f q (n-q)
    rw [Nat.add_sub_of_le (by omega)] at hh
    rw [hh,show (∑ i ∈ range q, f i) = 0 from hc,zero_add]
    simp only [e]
    exact ih _ (by omega)

private lemma log_partial (hχ : χ ≠ 1) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    ‖∑ i ∈ range (n+1), (LSeries.logMul (fun k => χ k) (i+1)-0)‖ ≤
    C * ((n:ℝ)+1)^((1:ℝ)/32) := by
  obtain ⟨B,hB,hb⟩ := period_bound χ 0 (by simp only [sub_zero,period_zero χ hχ])
  simp only [sub_zero] at hb
  let f := fun i : ℕ => Real.log ((i:ℝ)+1)
  let g := fun i : ℕ => χ (↑(i+1:ℕ))
  have hmono : Monotone f := by
    intro i j hij
    exact Real.log_le_log (by positivity) (by gcongr)
  have f0 : f 0 = 0 := by simp [f]
  refine ⟨64*B,by positivity,?_⟩
  intro n
  have E : (∑ i ∈ range (n+1), (LSeries.logMul (fun k => χ k) (i+1)-0)) =
      ∑ i ∈ range (n+1), f i • g i := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [LSeries.logMul,sub_zero,Complex.ofReal_log (by positivity : 0 ≤ (i:ℝ)+1),Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one,Complex.real_smul,g,f,
      Nat.cast_add,Nat.cast_one]
  rw [E, Finset.sum_range_by_parts,Nat.add_sub_cancel]
  have hfn : 0 ≤ f n := f0.symm.le.trans (hmono (Nat.zero_le _))
  have b : ‖f n • ∑ i ∈ range (n+1),g i‖ ≤ f n * B := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hfn]
    exact mul_le_mul_of_nonneg_left (hb _) hfn
  have b' : ‖∑ i ∈ range n, (f (i+1)-f i) • ∑ j ∈ range (i+1), g j‖ ≤ f n * B := by
    refine (norm_sum_le _ _).trans ?_
    have h (i : ℕ) : ‖(f (i+1)-f i) • ∑ j ∈ range (i+1), g j‖ ≤ (f (i+1)-f i)*B := by
      have hi := sub_nonneg.mpr (hmono (Nat.le_succ i))
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hi]
      exact mul_le_mul_of_nonneg_left (hb _) hi
    refine (Finset.sum_le_sum (fun i _ => h i)).trans_eq ?_
    rw [← Finset.sum_mul, Finset.sum_range_sub,f0,sub_zero]
  refine (norm_sub_le _ _).trans ((add_le_add b b').trans ?_)
  have ht := Real.log_le_rpow_div (by positivity : (0:ℝ) ≤ n+1) (by norm_num : (0:ℝ) < 1/32)
  unfold f
  nlinarith only [mul_le_mul_of_nonneg_right ht hB.le]

private lemma growth {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (s : ℂ) (T : ℝ), 1 < s.re → 1 ≤ T → ‖s‖ ≤ T → 1 ≤ ‖s-1‖ →
    ‖deriv χ.LFunction s‖ ≤ B*T^((1:ℝ)/16) ∧ ‖(χ^2).LFunction s‖ ≤ B*T^((1:ℝ)/16) := by
  obtain ⟨C,hC,hc⟩ := log_partial χ hχ
  let ψ := χ^2
  let c := (∑ i ∈ range q, ψ (↑(i+1:ℕ))) / (q:ℂ)
  have hq : (q:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  obtain ⟨D,hD,hd⟩ := period_bound ψ c (by
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    unfold c
    rw [mul_div_cancel₀ _ hq,sub_self])
  have hd' (n : ℕ) : ‖∑ i ∈ range (n+1), (ψ (↑(i+1:ℕ))-c)‖ ≤ D * ((n:ℝ)+1)^((1:ℝ)/32) :=
    (hd _).trans <| le_mul_of_one_le_right hD.le (Real.one_le_rpow (by simp) (by norm_num))
  let X := 1 + 2*(∑' i, H i)
  have hx : 0 < X := by unfold X;linarith [Hpos]
  refine ⟨max 1 (max ((C+2*‖(0:ℂ)‖)*X) ((D+2*‖c‖)*X)),le_max_left _ _,?_⟩
  intro s T hs ht st hsi
  have hσ : LSeries.abscissaOfAbsConv (fun n : ℕ => χ n) < s.re := by
    rw [DirichletCharacter.absicssaOfAbsConv_eq_one (NeZero.ne q),← EReal.coe_one,
      EReal.coe_lt_coe_iff]
    exact hs
  rw [χ.deriv_LFunction_eq_deriv_LSeries hs,LSeries_deriv hσ,norm_neg,
    DirichletCharacter.LFunction_eq_LSeries _ hs]
  constructor
  · refine (summation hs ht st hsi hC.le (LSeriesSummable_logMul_of_lt_re hσ) hc).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · have hfs := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) ψ).mpr hs
    refine (summation hs ht st hsi hD.le hfs hd').trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

private def z (u t : ℝ) := (1:ℂ) + u + I * t
private def height (t : ℝ) := 4*(1+‖t‖)
private def R (t : ℝ) := height t ^ ((1:ℝ)/16)
private def ld (u t : ℝ) := -deriv χ.LFunction (z u t) / χ.LFunction (z u t)

private lemma height_one (t : ℝ) : 1 ≤ height t := by unfold height; linarith [norm_nonneg t]
private lemma R_one (t : ℝ) : 1 ≤ R t := Real.one_le_rpow (height_one t) (by norm_num)

private lemma z_re (u t : ℝ) : (z u t).re = 1+u := by simp [z]
private lemma z_im (u t : ℝ) : (z u t).im = t := by simp [z]

private lemma z_norm {u t y : ℝ} (hu : u ∈ Ioc 0 1) (hy : 1 ≤ ‖y‖)
    (hyt : ‖y‖ ≤ 2*‖t‖) :
    1 < (z u y).re ∧ ‖z u y‖ ≤ height t ∧ 1 ≤ ‖z u y-1‖ := by
  refine ⟨by rw [z_re];linarith [hu.1],?_,?_⟩
  · refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [z_re,z_im,abs_of_pos (by linarith [hu.1] : 0 < 1+u),←Real.norm_eq_abs]
    unfold height; linarith [hu.2,norm_nonneg t]
  · refine le_trans ?_ (Complex.abs_im_le_norm _)
    simpa only [sub_im,z_im,one_im,sub_zero,Real.norm_eq_abs] using hy

private lemma differentiable (hχ : χ ≠ 1) : Differentiable ℂ χ.LFunction :=
  fun _ => χ.differentiableAt_LFunction _ (Or.inr hχ)

private lemma ld_cont (hχ : χ ≠ 1) {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ContinuousAt (fun v : ℝ × ℝ => ld χ v.1 v.2) (u,t) := by
  have hd := differentiable χ hχ
  have hz : Continuous (fun v : ℝ × ℝ => z v.1 v.2) := by unfold z; fun_prop
  exact ((hd.deriv.continuous.comp hz).continuousAt.neg).div
    (hd.continuous.comp hz).continuousAt (χ.LFunction_ne_zero_of_one_le_re
      (s:=z u t) (Or.inl hχ) (by rw [z_re];linarith))

private lemma horizontal (hχ : χ ≠ 1) {B u d t : ℝ} (_hu : 0 < u)
    (hd : 0 < d) (hb : ∀ x ∈ Icc u (u+d), ‖deriv χ.LFunction (z x t)‖ ≤ B) :
    ‖χ.LFunction (z (u+d) t) - χ.LFunction (z u t)‖ ≤ B*d := by
  have H (x : ℝ) (_ : x ∈ Icc u (u+d)) :
      HasDerivWithinAt (fun v => χ.LFunction (z v t))
        (deriv χ.LFunction (z x t)) (Icc u (u+d)) x := by
    apply HasDerivAt.hasDerivWithinAt
    have D := (differentiable χ hχ (z x t)).hasDerivAt
    have E : HasDerivAt (fun w : ℂ => 1+w+I*t) 1 (x:ℂ) :=
      ((hasDerivAt_id' _).const_add 1).add_const _
    have F := D.comp (x:ℂ) E
    rw [mul_one] at F
    exact F.comp_ofReal
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' H
    (fun x hx => hb x (Ico_subset_Icc_self hx)) (u+d) (by constructor <;> linarith)

open DirichletCharacter in
private lemma large_ld {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ u ∈ Ioc 0 η, ∀ t : ℝ, 1 ≤ ‖t‖ →
      ‖ld χ u t‖ ≤ C * R t ^ 8 := by
  obtain ⟨B,hB,hg⟩ := growth hχ
  have bp : 0 < B := by linarith
  obtain ⟨C,hC,hc⟩ := (LFunctionTrivChar_isBigO_near_one_horizontal (N:=q)).exists_pos
  obtain ⟨v,hv,hb⟩ := (nhdsGT_basis_Ioc (0:ℝ)).mem_iff.mp hc.bound
  let η := min (1/2) (v/2)
  let K := C^3*(B+1)^4*B
  let b := min η (1/(2*K))
  have hη : 0 < η := by unfold η; positivity
  have hK : 0 < K := by unfold K; positivity
  have hb0 : 0 < b := by unfold b; positivity
  have hb1 : K*b < 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*K)).mp
      (show b ≤ 1/(2*K) from min_le_right _ _)
    nlinarith
  refine ⟨η,B/b,hη,by positivity,?_⟩
  intro u hu t ht
  let r := R t
  let d := b/r^6
  have hr : 1 ≤ r := R_one _
  have hr0 : 0 < r := by linarith
  have hd : 0 < d := by unfold d; positivity
  have he : d*r^6=b := div_mul_cancel₀ _ (by positivity)
  have hde : d ≤ η := (div_le_self hb0.le (one_le_pow₀ hr)).trans (min_le_left _ _)
  have hu' : 0 < u := hu.1
  have hu1 : u+d ≤ 1 := by linarith [hu.2,show η ≤ 1/2 from min_le_left _ _]
  have huv : u+d ≤ v := by linarith [hu.2,show η ≤ v/2 from min_le_right _ _]
  have hder (x : ℝ) (hx : x ∈ Icc u (u+d)) : ‖deriv χ.LFunction (z x t)‖ ≤ B*r := by
    obtain ⟨h1,h2,h3⟩ := z_norm (u:=x) (t:=t) ⟨hu'.trans_le hx.1,hx.2.trans hu1⟩ ht (by linarith)
    exact (hg _ _ h1 (height_one _) h2 h3).1
  have hlow : d ≤ ‖χ.LFunction (z u t)‖ := by
    by_contra! h
    have h₁ : ‖LFunctionTrivChar q (1+((u+d:ℝ):ℂ))‖ ≤ C/d := by
      have e := hb (show u+d ∈ Ioc 0 v from ⟨by linarith,huv⟩)
      change ‖LFunctionTrivChar q (1+((u+d:ℝ):ℂ))‖ ≤ C * ‖(1:ℂ)/↑(u+d)‖ at e
      rw [norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < u+d),
        ← mul_div_assoc,mul_one] at e
      exact e.trans (by gcongr; linarith)
    have h₂ : ‖χ.LFunction (z (u+d) t)‖ ≤ (B+1)*r*d := by
      have E := horizontal χ hχ hu' hd hder
      have E' := norm_sub_norm_le (χ.LFunction (z (u+d) t)) (χ.LFunction (z u t))
      nlinarith [mul_le_mul_of_nonneg_right hr hd.le]
    have ht' : ‖2*t‖ = 2*‖t‖ := by rw [norm_mul];norm_num
    obtain ⟨h1,h2,h3⟩ := z_norm (u:=u+d) (t:=t) (y:=2*t)
      ⟨by linarith,hu1⟩ (by linarith) ht'.le
    have h₃ : ‖(χ^2).LFunction (z (u+d) (2*t))‖ ≤ B*r :=
      (hg _ _ h1 (height_one _) h2 h3).2
    have E := χ.norm_LFunction_product_ge_one (show 0 < u+d by linarith) t
    rw [norm_mul,norm_mul,norm_pow,norm_pow,show (1:ℂ) + ↑(u+d) + 2*I*t =
      z (u+d) (2*t) by unfold z;push_cast;ring] at E
    change 1 ≤ _ * ‖χ.LFunction (z (u+d) t)‖^4 * _ at E
    apply not_le.mpr hb1
    refine E.trans ?_
    calc
      _ ≤ (C/d)^3*((B+1)*r*d)^4*(B*r) := by gcongr
      _ = K*d*r^5 := by unfold K;field_simp
      _ ≤ K*d*r^6 := by gcongr; norm_num
      _ = K*b := by rw [mul_assoc,he]
  unfold ld
  rw [norm_div,norm_neg]
  calc
    _ ≤ B*r/d := by gcongr;exact hder u ⟨le_rfl,by linarith⟩
    _ = B/b*r^7 := by unfold d;field_simp
    _ ≤ B/b*R t^8 := by change _ ≤ B/b*r^8;gcongr;norm_num

private lemma ld_growth {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    ∃ η C : ℝ, 0 < η ∧ 0 < C ∧ ∀ u ∈ Icc 0 η, ∀ t : ℝ,
      ‖ld χ u t‖ ≤ C * R t ^ 8 := by
  obtain ⟨η,C,hη,hC,h⟩ := large_ld hχ
  let X := Icc (0:ℝ) η ×ˢ Icc (-1:ℝ) 1
  have hct : ContinuousOn (fun v : ℝ × ℝ => ld χ v.1 v.2) X :=
    fun v hv => (ld_cont χ hχ hv.1.1 v.2).continuousWithinAt
  obtain ⟨B,hb⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hct
  refine ⟨η,max C B,hη,hC.trans_le (le_max_left _ _),?_⟩
  intro u hu t
  rcases le_or_gt ‖t‖ 1 with ht|ht
  · have h' : (u,t) ∈ X := ⟨hu,abs_le.mp (by rwa [Real.norm_eq_abs] at ht)⟩
    exact (hb _ h').trans ((le_max_right C B).trans (le_mul_of_one_le_right
      (le_trans hC.le (le_max_left _ _)) (one_le_pow₀ (R_one _))))
  have he (x : ℝ) (hx : x ∈ Ioc 0 η) : ‖ld χ x t‖ ≤ max C B * R t ^ 8 :=
    (h x hx t ht.le).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rcases hu.1.eq_or_lt with e|e
  · subst u
    have hc : ContinuousAt (fun x : ℝ => ld χ x t) 0 :=
      (ld_cont χ hχ le_rfl t).comp (f:=fun x => (x,t)) (by fun_prop)
    exact le_of_tendsto (hc.norm.continuousWithinAt (s:=Ioi 0))
      ((nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mpr ⟨η,hη,he⟩)
  exact he u ⟨e,hu.2⟩

private def K (u t : ℝ) : ℂ := (z u t * (z u t + 1))⁻¹

private lemma znz {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    z u t ≠ 0 ∧ z u t + 1 ≠ 0 := by
  constructor <;> intro h <;> apply_fun Complex.re at h <;>
    simp only [Complex.add_re,z_re,Complex.one_re,Complex.zero_re] at h <;> linarith

private lemma Kcont {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ContinuousAt (fun v : ℝ × ℝ => K v.1 v.2) (u,t) := by
  have hn := znz hu t
  exact ContinuousAt.inv₀ (f:=fun v : ℝ × ℝ => z v.1 v.2 * (z v.1 v.2+1))
    (by unfold z;fun_prop) (mul_ne_zero hn.1 hn.2)

private lemma Knorm {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    ‖K u t‖ ≤ 4 * (1+‖t‖)^(-(2:ℝ)) := by
  have ha : 1 + ‖t‖ ≤ 2 * ‖z u t‖ := by
    have hre := Complex.re_le_norm (z u t)
    have him := Complex.abs_im_le_norm (z u t)
    rw [z_re] at hre
    rw [z_im,←Real.norm_eq_abs] at him
    linarith
  have hb : 1 + ‖t‖ ≤ 2 * ‖z u t+1‖ := by
    have hre := Complex.re_le_norm (z u t+1)
    have him := Complex.abs_im_le_norm (z u t+1)
    rw [add_re,z_re,one_re] at hre
    rw [add_im,z_im,one_im,add_zero,←Real.norm_eq_abs] at him
    linarith
  rw [K,norm_inv,norm_mul,Real.rpow_neg (by positivity),Real.rpow_two,← div_eq_mul_inv,
    ←one_div,div_le_div_iff₀ (mul_pos (norm_pos_iff.mpr (znz hu t).1) (norm_pos_iff.mpr (znz hu t).2)) (by positivity)]
  nlinarith only [mul_le_mul ha hb (by positivity) (by positivity)]

private lemma Kint {u : ℝ} (hu : 0 ≤ u) : Integrable (K u) := by
  have h : Continuous (K u) := continuous_iff_continuousAt.mpr fun t =>
    (Kcont hu t).comp (f:=fun t => (u,t)) (by fun_prop)
  exact ((integrable_one_add_norm (E:=ℝ) (μ:=volume) (r:=2) (by simp)).const_mul 4).mono'
    h.aestronglyMeasurable (Eventually.of_forall (Knorm hu))

private def phase (M : ℕ) (t : ℝ) : ℂ := (M : ℂ)^((t:ℂ)*I)
private lemma phase_norm {M : ℕ} (hM : 0 < M) (t : ℝ) : ‖phase M t‖ = 1 := by
  rw [phase,←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  simp

private def J (M : ℕ) (u t : ℝ) := ld χ u t * (phase M t * K u t)

private lemma Jlim {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {M : ℕ} (hM : 0 < M) :
    Integrable (J χ M 0) ∧ Tendsto (fun u => ∫ t, J χ M u t) (𝓝[>] 0) (𝓝 (∫ t, J χ M 0 t)) := by
  obtain ⟨η,C,hη,hC,h⟩ := ld_growth hχ
  have hc {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
      ContinuousAt (fun v : ℝ × ℝ => J χ M v.1 v.2) (u,t) := by
    have ph : Continuous (phase M) := by
      unfold phase
      exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hM))
    exact (ld_cont χ hχ hu t).mul ((ph.comp continuous_snd).continuousAt.mul (Kcont hu t))
  have hmeas {u : ℝ} (hu : 0 ≤ u) : AEStronglyMeasurable (J χ M u) volume := by
    apply Continuous.aestronglyMeasurable
    exact continuous_iff_continuousAt.mpr fun t =>
      (hc hu t).comp (f:=fun x => (u,x)) (by fun_prop)
  let w := fun t : ℝ => 8*C*(1+‖t‖)^(-(3/2:ℝ))
  have hw : Integrable w volume :=
    (integrable_one_add_norm (r:=3/2) (by norm_num)).const_mul _
  have bound (u : ℝ) (hu : u ∈ Icc 0 η) (t : ℝ) : ‖J χ M u t‖ ≤ w t := by
    rw [J,norm_mul,norm_mul,phase_norm hM,one_mul]
    refine (mul_le_mul (h u hu t) (Knorm hu.1 t) (norm_nonneg _) (by positivity)).trans_eq ?_
    have hr : R t ^ 8 = 2*(1+‖t‖)^((1:ℝ)/2) := by
      unfold R
      rw [←Real.rpow_mul_natCast (by unfold height; positivity),height,
        show ((1:ℝ)/16)*(↑(8:ℕ))=1/2 by norm_num,Real.mul_rpow (by norm_num) (by positivity),
        ← Real.sqrt_eq_rpow,show Real.sqrt 4 = 2 by norm_num]
    rw [hr]
    unfold w
    rw [show -(3/2:ℝ) = (1:ℝ)/2 + -(2:ℝ) by norm_num,Real.rpow_add (by positivity)]
    ring
  have hu : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Icc 0 η :=
    (nhdsGT_basis_Ioc _).eventually_iff.mpr ⟨η,hη,fun _ h => ⟨h.1.le,h.2⟩⟩
  refine ⟨hw.mono' (hmeas le_rfl) (Eventually.of_forall (bound _ ⟨le_rfl,hη.le⟩)),?_⟩
  refine tendsto_integral_filter_of_dominated_convergence w
    (hu.mono fun u h => hmeas h.1)
    (hu.mono fun u h => Eventually.of_forall (bound u h)) hw (Eventually.of_forall ?_)
  intro t
  have h0 : ContinuousAt (fun u : ℝ => J χ M u t) 0 :=
    (hc le_rfl t).comp (f:=fun u => (u,t)) (by fun_prop)
  exact h0.continuousWithinAt

private def tau : ℝ := 2 * Real.pi
private lemma taupos : 0 < tau := by unfold tau;positivity
private lemma taunz : (tau:ℂ) ≠ 0 := ofReal_ne_zero.mpr taupos.ne'

private def pulse (u x : ℝ) : ℂ :=
  Complex.exp (-↑tau * (1 + (u:ℂ)) * ↑(max x 0)) -
  Complex.exp (-↑tau * (2 + (u:ℂ)) * ↑(max x 0))

private lemma pulse_half (u x : ℝ) : pulse u x =
    (Ioi (0:ℝ)).indicator (fun v : ℝ =>
      Complex.exp (-↑tau * (1 + (u:ℂ)) * ↑v) -
      Complex.exp (-↑tau * (2 + (u:ℂ)) * ↑v)) x := by
  unfold pulse
  rcases le_or_gt x 0 with hx|hx
  · rw [indicator_of_notMem (by simpa using hx : x ∉ Ioi (0:ℝ)),max_eq_right hx]
    simp
  · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx),max_eq_left hx.le]

set_option maxHeartbeats 800000 in
private lemma pulse_int {u : ℝ} (hu : 0 ≤ u) : Integrable (pulse u) := by
  simp_rw [show pulse u = _ from funext (pulse_half u)]
  rw [integrable_indicator_iff measurableSet_Ioi]
  have ht := taupos
  have h₁ : (-(tau:ℂ) * (1 + (u:ℂ))).re < 0 := by simp; nlinarith
  have h₂ : (-(tau:ℂ) * (2 + (u:ℂ))).re < 0 := by simp; nlinarith
  exact (integrableOn_exp_mul_complex_Ioi h₁ 0).sub (integrableOn_exp_mul_complex_Ioi h₂ 0)

private lemma pulse_ft {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    𝓕 (pulse u) t = (tau:ℂ)⁻¹ * K u t := by
  have h₁ : (-(tau:ℂ)*z u t).re < 0 := by simp [z]; nlinarith [taupos]
  have h₂ : (-(tau:ℂ)*(z u t+1)).re < 0 := by simp [z]; nlinarith [taupos]
  rw [Real.fourier_real_eq_integral_exp_smul]
  have e (x : ℝ) : Complex.exp (↑(-2 * Real.pi * x * t) * I) • pulse u x =
      (Ioi (0:ℝ)).indicator (fun v : ℝ =>
        Complex.exp (-↑tau * z u t * v) - Complex.exp (-↑tau * (z u t+1) * v)) x := by
    rw [pulse_half,smul_eq_mul]
    by_cases hx : x ∈ Ioi (0:ℝ)
    · rw [indicator_of_mem hx,indicator_of_mem hx,mul_sub,←Complex.exp_add,←Complex.exp_add]
      congr 2 <;> unfold tau z <;> push_cast <;> ring
    · simp [hx]
  simp_rw [e]
  rw [integral_indicator measurableSet_Ioi,
    integral_sub (integrableOn_exp_mul_complex_Ioi h₁ 0) (integrableOn_exp_mul_complex_Ioi h₂ 0),
    integral_exp_mul_complex_Ioi h₁,integral_exp_mul_complex_Ioi h₂,
    Complex.ofReal_zero,mul_zero,mul_zero,Complex.exp_zero,K]
  obtain ⟨ha,hb⟩ := znz hu t
  have h := taunz
  field_simp
  ring

private lemma pulse_eq {u : ℝ} (hu : 0 ≤ u) (x : ℝ) :
    (tau:ℂ)⁻¹ * (∫ t : ℝ, Complex.exp (↑x * t * I) * K u t) =
    pulse u (x/tau) := by
  have hf : Integrable (𝓕 (pulse u)) := by
    rw [show 𝓕 (pulse u) = _ from funext (pulse_ft hu)]
    exact (Kint hu).const_mul _
  rw [←(pulse_int hu).fourierInv_fourier_eq hf (v:=x/tau) (by unfold pulse; fun_prop),
    Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  have et : -2 * Real.pi * t * -(x/tau) = x*t := by
    rw [neg_mul,show 2 * Real.pi = tau from rfl]
    have ht := taupos
    field_simp
  rw [smul_eq_mul,pulse_ft hu,et,Complex.ofReal_mul]
  ring

private def logratio (M n : ℕ) := Real.log M - Real.log n
private def val (M : ℕ) (u : ℝ) (n : ℕ) (a : ℂ) :=
  a * (n:ℂ)^(-(1+(u:ℂ))) * pulse u (logratio M n/tau)

private lemma one_integral {u : ℝ} (hu : 0 ≤ u) {M : ℕ} (hM : 0 < M)
    (f : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) :
    (tau:ℂ)⁻¹ * (∫ t : ℝ, LSeries.term f (z u t) n * (phase M t * K u t)) =
      val M u n (f n) := by
  let a := f n * (n:ℂ)^(-(1+(u:ℂ)))
  let x := logratio M n
  have e (t : ℝ) : LSeries.term f (z u t) n * (phase M t * K u t) =
      a * (Complex.exp (↑x * t * I) * K u t) := by
    unfold a x logratio
    rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,←Complex.cpow_neg,phase,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : (n:ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hM.ne' : (M:ℂ) ≠ 0),
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hn : (n:ℂ) ≠ 0)]
    simp only [Complex.ofReal_sub,Complex.natCast_log]
    simp only [mul_assoc]
    rw [←mul_assoc (Complex.exp _) _ (K u t),←Complex.exp_add,
      ←mul_assoc (Complex.exp _) _ (K u t),←Complex.exp_add]
    congr 3
    unfold z
    ring
  simp_rw [e]
  rw [integral_const_mul,mul_left_comm,pulse_eq hu]
  rfl

private lemma val_zero {M n : ℕ} (hn : 0 < n) (hnM : n ≤ M) (a : ℂ) :
    val M 0 n a = a * (1 - (n:ℂ)/M) / M := by
  have hM := hn.trans_le hnM
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hM0 : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 0 ≤ logratio M n := sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hnM))
  have eq : Complex.exp (-↑tau * ↑(logratio M n/tau)) = (n:ℂ)/M := by
    rw [ofReal_div,neg_mul,mul_div_cancel₀ _ taunz,logratio,
      ofReal_sub,neg_sub,Complex.exp_sub,Complex.natCast_log,Complex.natCast_log,
      Complex.exp_log hn0,Complex.exp_log hM0]
  unfold val pulse
  rw [max_eq_left (div_nonneg h taupos.le),Complex.ofReal_zero,add_zero,add_zero,mul_one,
    show -↑tau * (2:ℂ) * ↑(logratio M n/tau) = -↑tau * ↑(logratio M n/tau) +
      -↑tau * ↑(logratio M n/tau) by ring,Complex.exp_add,eq,
    Complex.cpow_neg,Complex.cpow_one]
  field_simp

private def coeff (n : ℕ) := χ n * (ArithmeticFunction.vonMangoldt n : ℂ)

private lemma Jsum {u : ℝ} (hu : 0 < u) {M : ℕ} (hM : 0 < M) :
    (tau:ℂ)⁻¹ * (∫ t, J χ M u t) =
      ∑ n ∈ Finset.Icc 1 M, val M u n (coeff χ n) := by
  have hz (t : ℝ) : 1 < (z u t).re := by rw [z_re]; linarith
  have hs (t : ℝ) : LSeriesSummable (coeff χ) (z u t) :=
    χ.LSeriesSummable_twist_vonMangoldt (hz t)
  have he (t : ℝ) : LSeries (coeff χ) (z u t) = ld χ u t := by
    rw [ld,χ.deriv_LFunction_eq_deriv_LSeries (hz t),χ.LFunction_eq_LSeries (hz t)]
    exact χ.LSeries_twist_vonMangoldt_eq (hz t)
  let F := fun (n : ℕ) (t : ℝ) => LSeries.term (coeff χ) (z u t) n * (phase M t * K u t)
  let G := fun n : ℕ => ‖LSeries.term (coeff χ) (z u 0) n‖
  have hG : Summable G := (hs 0).norm
  have e : HasSum (fun n => ∫ t, F n t) (∫ t, J χ M u t) := by
    refine hasSum_integral_of_dominated_convergence (F:=F) (fun n t => G n * ‖K u t‖)
      ?_ ?_ ?_ ?_ ?_
    · intro n
      apply Continuous.aestronglyMeasurable
      have k : Continuous (K u) := continuous_iff_continuousAt.mpr fun t =>
        (Kcont hu.le t).comp (f:=fun x => (u,x)) (by fun_prop)
      by_cases hn : n = 0
      · simp [F,hn]; exact continuous_const
      unfold F
      simp_rw [LSeries.term_of_ne_zero hn,div_eq_mul_inv,←Complex.cpow_neg]
      have ph : Continuous (phase M) := by
        unfold phase
        exact continuous_const.cpow (by fun_prop) (fun _ => Or.inl (by exact_mod_cast hM))
      exact (continuous_const.mul (continuous_const.cpow (by unfold z;fun_prop)
        (fun _ => Or.inl (by exact_mod_cast Nat.pos_of_ne_zero hn)))).mul (ph.mul k)
    · intro n
      filter_upwards with t
      simp only [F,G,norm_mul,phase_norm hM,one_mul,LSeries.norm_term_eq,z_re,le_refl]
    · filter_upwards with t
      exact hG.mul_right _
    · simp_rw [tsum_mul_right]
      exact (Kint hu.le).norm.const_mul _
    · filter_upwards with t
      unfold J
      rw [← he]
      exact (hs t).LSeriesHasSum.mul_right _
  rw [←e.tsum_eq,←tsum_mul_left]
  refine (tsum_eq_sum (s:=Finset.Icc 1 M) ?_).trans ?_
  · intro n hn
    by_cases hn0 : n = 0
    · simp [F,hn0]
    have hMn : M < n := by simp [Finset.mem_Icc] at hn;omega
    rw [show (tau:ℂ)⁻¹ * (∫ t, F n t) = _ from one_integral hu.le hM _ n hn0]
    have h : logratio M n/tau ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hMn.le))) taupos.le
    simp [val,pulse,max_eq_right h]
  · exact Finset.sum_congr rfl (fun n hn => one_integral hu.le hM _ n
      (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1))

private lemma perron (hχ : χ ≠ 1) {M : ℕ} (hM : 0 < M) :
    Integrable (fun t : ℝ =>
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
        ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I)))) ∧
    (∑ n ∈ Finset.Icc 1 M,
      χ n * ((ArithmeticFunction.vonMangoldt n * (1 - (n : ℝ) / M) : ℝ) : ℂ)) / (M : ℂ) =
      (((2 * Real.pi : ℝ) : ℂ)⁻¹) *
        ∫ t : ℝ, -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
          ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I))) := by
  have e (t : ℝ) :
      -(deriv χ.LFunction (1 + (t : ℂ) * I) / χ.LFunction (1 + (t : ℂ) * I)) *
      ((M : ℂ) ^ ((t : ℂ) * I) / ((1 + (t : ℂ) * I) * (2 + (t : ℂ) * I))) = J χ M 0 t := by
    unfold J ld phase K z
    rw [Complex.ofReal_zero,add_zero,mul_comm I,show 1 + (t:ℂ)*I+1=2+t*I by ring,
      neg_div, div_eq_mul_inv ((M:ℂ)^((t:ℂ)*I))]
  simp_rw [e]
  obtain ⟨hint,hlim⟩ := Jlim hχ hM
  refine ⟨hint,?_⟩
  let G := fun u : ℝ => ∑ n ∈ Finset.Icc 1 M, val M u n (coeff χ n)
  have hG : Continuous G := by
    apply continuous_finsetSum
    intro n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hn).1)
    unfold val pulse
    exact (continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn'))).mul
      (by fun_prop)
  have hg := tendsto_nhds_unique
    ((hG.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto)
    ((hlim.const_mul (tau:ℂ)⁻¹).congr' (eventually_mem_nhdsWithin.mono
      fun u hu => Jsum χ hu hM))
  refine Eq.trans ?_ hg
  unfold G
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hn
  rw [val_zero h₁ h₂]
  simp only [coeff,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,
    Complex.ofReal_div,Complex.ofReal_natCast,mul_assoc]

end Cesaro
end

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro χ h M hM
  have hχ : χ ≠ 1 := by
    intro e
    subst χ
    have h' : (1 : DirichletCharacter ℂ 5) (2 : ZMod 5) = 1 :=
      MulChar.one_apply (by decide)
    rw [h'] at h
    rcases h with h|h
    · norm_num at h
    · apply_fun Complex.re at h; simp at h
  exact Cesaro.perron χ hχ (lt_of_lt_of_le (by norm_num) hM)
