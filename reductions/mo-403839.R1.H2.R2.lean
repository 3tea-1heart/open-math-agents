import OMAReductions.R_mo_403839_R1

-- Reduction mo-403839.R1.H2.R2 of step mo-403839.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_mo_403839_R1_H2_R2

open Filter MeasureTheory Asymptotics Set OMA.S_mo_403839
open scoped Topology Interval

-- A right-hand derivative lets the integral transfer include the jumps of the prime count.

private lemma right_primitive (f : ℝ → ℝ)
    (hi : ∀ y : ℝ, 2 ≤ y → IntervalIntegrable f volume 2 y)
    {x : ℝ} (hx : 2 ≤ x) (hc : ContinuousWithinAt f (Ici x) x) :
    HasDerivWithinAt (fun y => ∫ t in (2 : ℝ)..y, f t) (f x) (Ioi x) x := by
  have hmeas : StronglyMeasurableAtFilter f (𝓝[>] x) volume := by
    have h := (intervalIntegrable_iff').mp (hi (x+1) (by linarith))
    rw [uIcc_of_le (by linarith : (2:ℝ) ≤ x+1)] at h
    refine ⟨Icc 2 (x+1), mem_of_superset (Ioo_mem_nhdsGT (by linarith : x < x+1)) ?_, h.1⟩
    exact fun t ht => ⟨hx.trans ht.1.le,ht.2.le⟩
  have hder : HasDerivWithinAt (fun y => ∫ t in (2 : ℝ)..y, f t) (f x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (hi x hx) hmeas (hc.mono Ioi_subset_Ici_self)
  exact hder.mono Ioi_subset_Ici_self

private lemma div_int (f : ℝ → ℝ)
    (hi : ∀ y : ℝ, 2 ≤ y → IntervalIntegrable f volume 2 y) :
    ∀ y : ℝ, 2 ≤ y → IntervalIntegrable (fun t => f t / t) volume 2 y := by
  intro y hy
  simp only [div_eq_mul_inv]
  apply (hi y hy).mul_continuousOn
  rw [uIcc_of_le hy]
  exact continuousOn_id.inv₀ fun t ht => (show 0 < t by linarith [ht.1]).ne'

private lemma prim_cont (f : ℝ → ℝ)
    (hi : ∀ y : ℝ, 2 ≤ y → IntervalIntegrable f volume 2 y)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun x => ∫ t in (2 : ℝ)..x, f t) (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval
    ((intervalIntegrable_iff').mp (hi b (ha.trans hab)))
  rw [uIcc_of_le (ha.trans hab)] at h
  exact h.mono (Icc_subset_Icc ha le_rfl)

lemma transfer_identity (f : ℝ → ℝ)
    (hi : ∀ y : ℝ, 2 ≤ y → IntervalIntegrable f volume 2 y)
    (hc : ∀ x : ℝ, 2 ≤ x → ContinuousWithinAt f (Ici x) x)
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    let F := fun x => ∫ t in (2 : ℝ)..x, f t
    let W := fun x => ∫ t in (2 : ℝ)..x, f t / t
    (∫ t in a..b, F t / t^2) = (W b - F b / b) - (W a - F a / a) := by
  intro F W
  have pos : ∀ t ∈ Icc a b, t ≠ (0 : ℝ) := fun t ht => ne_of_gt (by linarith [ht.1])
  have hF : ContinuousOn F (Icc a b) := prim_cont f hi ha hab
  have hW : ContinuousOn W (Icc a b) := prim_cont _ (div_int f hi) ha hab
  have hd : ∀ x ∈ Ioo a b, HasDerivWithinAt (fun t => W t - F t / t) (F x / x^2) (Ioi x) x := by
    intro x hx
    have ne := pos x ⟨hx.1.le,hx.2.le⟩
    have h := ha.trans hx.1.le
    have dF : HasDerivWithinAt F (f x) (Ioi x) x := right_primitive _ hi h (hc x h)
    have dW : HasDerivWithinAt W (f x / x) (Ioi x) x :=
      right_primitive _ (div_int f hi) h ((hc x h).div continuousWithinAt_id ne)
    have hder := dW.sub (dF.div (hasDerivWithinAt_id x (Ioi x)) ne)
    rw [show F x / x^2 = f x / x - (f x * id x - F x * 1) / id x ^ 2 by
      simp only [id_eq]; field_simp;ring]
    exact hder
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab
    (hW.sub (hF.div continuousOn_id pos)) hd ?_
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact hF.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero 2 (pos t ht))

private lemma scale_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => Real.sqrt t / Real.log t)
      ((Real.log x - 2) / (2 * Real.sqrt x * (Real.log x)^2)) x := by
  have hp : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have hl := Real.log_pos hx
  have h := (Real.hasDerivAt_sqrt hp.ne').div (Real.hasDerivAt_log hp.ne') hl.ne'
  convert h using 1 <;> try rfl
  field_simp
  nlinarith [Real.sq_sqrt hp.le]

private lemma scale_compare {x : ℝ} (hx : 1 < x) (hl : 4 ≤ Real.log x) :
    (x * (Real.sqrt x / Real.log x)) / x^2 ≤
      4 * ((Real.log x - 2) / (2 * Real.sqrt x * (Real.log x)^2)) := by
  have hp : 0 < x := by linarith
  have hs := Real.sqrt_pos.mpr hp
  have hlog := Real.log_pos hx
  field_simp
  rw [Real.sq_sqrt hp.le]
  nlinarith

private lemma scale_one : ∀ᶠ x : ℝ in atTop, 1 ≤ Real.sqrt x / Real.log x := by
  have small := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).bound zero_lt_one
  filter_upwards [small,eventually_gt_atTop (1:ℝ)] with x h hx
  have hl := Real.log_pos hx
  rw [Real.norm_eq_abs,abs_of_pos hl,one_mul,← Real.sqrt_eq_rpow,
    Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg x)] at h
  exact (one_le_div hl).mpr h

private lemma remainder_bound (F : ℝ → ℝ) {a b C : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hC : 0 < C) (cont : ContinuousOn F (Icc a b))
    (cond : ∀ t ≥ a, 4 ≤ Real.log t ∧ ‖F t‖ ≤ C * (t * (Real.sqrt t / Real.log t))) :
    ‖∫ t in a..b, F t / t^2‖ ≤ (4*C) * (Real.sqrt b / Real.log b) := by
  let D := fun t : ℝ => (Real.log t - 2) / (2 * Real.sqrt t * (Real.log t)^2)
  have pos : ∀ t ∈ [[a,b]], 1 < t := by
    rw [uIcc_of_le hab]
    exact fun t ht => by linarith [ht.1]
  have hf : IntervalIntegrable (fun t => F t / t^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact cont.div (continuousOn_id.pow 2) (fun t ht =>
      pow_ne_zero 2 (show t ≠ 0 by linarith [ht.1]))
  have hg : IntervalIntegrable (fun t => 4*C*D t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have ht' := pos t ht
    have hp : 0 < t := by linarith
    have hl := Real.log_pos ht'
    have hs := Real.sqrt_pos.mpr hp
    apply ContinuousAt.continuousWithinAt
    dsimp only [D]
    fun_prop (disch := positivity)
  have int : (∫ t in a..b, 4*C*D t) =
      (4*C) * (Real.sqrt b / Real.log b) - (4*C) * (Real.sqrt a / Real.log a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => (4*C)*(Real.sqrt t / Real.log t))
      (fun t ht => (scale_deriv (pos t ht)).const_mul (4*C)) hg
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans
    ((intervalIntegral.integral_mono_on hab hf.norm hg ?_).trans ?_)
  · intro t ht
    have ht' : 1 < t := by linarith [ht.1]
    obtain ⟨logt,bnd⟩ := cond t ht.1
    rw [norm_div,Real.norm_eq_abs (t^2),abs_of_nonneg (sq_nonneg t)]
    refine (div_le_div_of_nonneg_right bnd (sq_nonneg t)).trans ?_
    rw [mul_div_assoc]
    calc
      _ ≤ C * (4 * D t) := mul_le_mul_of_nonneg_left (scale_compare ht' logt) hC.le
      _ = _ := by ring
  · rw [int]
    have := Real.log_pos (by linarith : 1 < a)
    exact sub_le_self _ (by positivity)

lemma transfer (f : ℝ → ℝ)
    (hi : ∀ y : ℝ, 2 ≤ y → IntervalIntegrable f volume 2 y)
    (hc : ∀ x : ℝ, 2 ≤ x → ContinuousWithinAt f (Ici x) x)
    (h : (fun x => ∫ t in (2 : ℝ)..x, f t) =O[atTop]
      (fun x => x * (Real.sqrt x / Real.log x))) :
    (fun x => ∫ t in (0 : ℝ)..x, f t / t) =O[atTop]
      (fun x => Real.sqrt x / Real.log x) := by
  let F := fun x : ℝ => ∫ t in (2 : ℝ)..x, f t
  let W := fun x : ℝ => ∫ t in (2 : ℝ)..x, f t / t
  let K := ∫ t in (0 : ℝ)..2, f t / t
  let S := fun x : ℝ => Real.sqrt x / Real.log x
  obtain ⟨C,hC,bnd⟩ := h.exists_pos
  have good : ∀ᶠ t in atTop, 2 ≤ t ∧ 4 ≤ Real.log t ∧ ‖F t‖ ≤ C * (t * S t) := by
    filter_upwards [bnd.bound, Real.tendsto_log_atTop.eventually_ge_atTop 4,
      eventually_ge_atTop (2:ℝ)] with t hb hl ht
    refine ⟨ht,hl,?_⟩
    have pos : 0 < t := by linarith
    have hlog : 0 < Real.log t := by linarith
    change ‖F t‖ ≤ C * ‖t * S t‖ at hb
    rwa [Real.norm_eq_abs (t * S t), abs_of_nonneg (by dsimp [S]; positivity : 0 ≤ t*S t)] at hb
  obtain ⟨a,ha⟩ := eventually_atTop.mp good
  let D := ‖K‖ + ‖W a - F a/a‖
  refine isBigO_iff.mpr ⟨D + 5*C, ?_⟩
  filter_upwards [eventually_ge_atTop a, scale_one] with b hab hb
  have a2 := (ha a le_rfl).1
  have b2 := (ha b hab).1
  have pb : 0 < b := by linarith
  have hb' : 1 ≤ S b := hb
  have e : ‖∫ t in (0 : ℝ)..b, f t / t‖ ≤ ‖K‖ + ‖W b‖ := by
    by_cases init : IntervalIntegrable (fun t => f t / t) volume 0 2
    · rw [← intervalIntegral.integral_add_adjacent_intervals init (div_int f hi b b2)]
      exact norm_add_le _ _
    · have ni : ¬ IntervalIntegrable (fun t => f t / t) volume 0 b := by
        intro ib
        apply init
        exact ib.trans (div_int f hi b b2).symm
      rw [intervalIntegral.integral_undef ni, norm_zero]
      positivity
  have q : ‖F b / b‖ ≤ C * S b := by
    rw [norm_div,Real.norm_eq_abs b,abs_of_pos pb,div_le_iff₀ pb]
    exact ((ha b hab).2.2).trans_eq (by ring)
  have r := remainder_bound F a2 hab hC (prim_cont f hi a2 hab)
    (fun t ht => (ha t ht).2)
  have eq : (∫ t in a..b, F t / t^2) = W b - F b / b - (W a - F a / a) :=
    transfer_identity f hi hc a2 hab
  rw [eq] at r
  have w : ‖W b‖ ≤ (‖W b - F b/b - (W a - F a/a)‖ + ‖W a - F a/a‖) + ‖F b/b‖ := by
    have w1 := norm_add_le (W b - F b/b - (W a - F a/a)) (W a - F a/a)
    have w2 := norm_add_le (W b - F b/b) (F b/b)
    rw [sub_add_cancel] at w1 w2
    exact w2.trans (add_le_add_left w1 _)
  change ‖∫ t in (0 : ℝ)..b, f t / t‖ ≤ (D + 5*C)*‖S b‖
  rw [Real.norm_eq_abs (S b), abs_of_nonneg (zero_le_one.trans hb')]
  have hd : D ≤ D*S b := le_mul_of_one_le_right (by dsimp [D]; positivity) hb'
  change _ ≤ 4*C*S b at r
  dsimp only [D] at hd ⊢
  linarith only [e,w,q,r,hd]

private lemma scale_mono {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hl : 4 ≤ Real.log a) :
    Real.sqrt a / Real.log a ≤ Real.sqrt b / Real.log b := by
  let S := fun x : ℝ => Real.sqrt x / Real.log x
  have h : ∀ x ∈ Ici a, HasDerivAt S
      ((Real.log x - 2) / (2 * Real.sqrt x * (Real.log x)^2)) x :=
    fun x hx => scale_deriv (by have : a ≤ x := hx; linarith)
  have mono : MonotoneOn S (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have ht : a ≤ x := interior_subset hx
    have logx := hl.trans (Real.log_le_log (by linarith) ht)
    rw [(h x ht).deriv]
    exact div_nonneg (by linarith) (by positivity)
  exact mono (le_refl a) hab hab

private lemma average (g : ℝ → ℝ)
    (hint : ∀ a b : ℝ, IntervalIntegrable g volume a b)
    (bound : g =O[atTop] (fun t => Real.sqrt t / Real.log t)) :
    (fun x => ∫ t in (2:ℝ)..x, g t) =O[atTop]
      (fun x => x * (Real.sqrt x / Real.log x)) := by
  let S := fun x : ℝ => Real.sqrt x / Real.log x
  obtain ⟨C,hC,big⟩ := bound.exists_pos
  obtain ⟨a,ha⟩ := eventually_atTop.mp
    (((eventually_ge_atTop (2:ℝ)).and (Real.tendsto_log_atTop.eventually_ge_atTop 4)).and big.bound)
  let c := ∫ t in (2:ℝ)..a, g t
  refine isBigO_iff.mpr ⟨‖c‖+C, ?_⟩
  filter_upwards [eventually_ge_atTop a,scale_one] with b hab hs
  have a2 := (ha a le_rfl).1.1
  have hb : 1 ≤ S b := hs
  have hT : 1 ≤ b * S b := one_le_mul_of_one_le_of_one_le (by linarith) hb
  have est : ‖∫ t in a..b, g t‖ ≤ C * S b * |b-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    rw [uIoc_of_le hab]
    intro t ht
    obtain ⟨⟨ht2,hlog⟩,hn⟩ := ha t ht.1.le
    change ‖g t‖ ≤ C * ‖S t‖ at hn
    rw [Real.norm_eq_abs (S t), abs_of_nonneg (show 0 ≤ S t by
      have : 0 < Real.log t := by linarith
      dsimp [S]; positivity)] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (scale_mono ht2 ht.2 hlog) hC.le)
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at est
  change ‖∫ t in (2:ℝ)..b, g t‖ ≤ (‖c‖+C)*‖b*S b‖
  rw [Real.norm_eq_abs (b*S b), abs_of_nonneg (zero_le_one.trans hT),
    ← intervalIntegral.integral_add_adjacent_intervals (hint 2 a) (hint a b),add_mul]
  refine (norm_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (norm_nonneg c) hT) ?_)
  exact est.trans ((mul_le_mul_of_nonneg_left (sub_le_self b (by linarith : 0 ≤ a))
    (mul_nonneg hC.le (zero_le_one.trans hb))).trans_eq (by ring))

private lemma li_cont {b : ℝ} (h : 2 ≤ b) :
    ContinuousOn logarithmicIntegral (Icc 2 b) := by
  let c := ∫ u in Ioo (0:ℝ) 1, (1 / Real.log (1 + u) + 1 / Real.log (1 - u))
  let f := fun t : ℝ => 1 / Real.log t
  have cf : ContinuousOn f (Icc 2 b) := by
    intro x hx
    have h1 : 1 < x := by linarith [hx.1]
    exact (continuousWithinAt_const.div (continuousWithinAt_id.log (by linarith : x ≠ 0))
      (Real.log_pos h1).ne')
  have hi : IntervalIntegrable f volume 2 b := cf.intervalIntegrable_of_Icc h
  have cont := intervalIntegral.continuousOn_primitive_interval ((intervalIntegrable_iff').mp hi)
  rw [uIcc_of_le h] at cont
  apply (continuousOn_const (c := c) |>.add cont).congr
  intro x hx
  have h1 : 1 < x := by linarith [hx.1]
  simp only [logarithmicIntegral, if_neg (not_lt.mpr h1.le), if_neg h1.ne']
  rfl

private lemma pc_mono : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) := by
  intro a b hab
  exact Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hab))

private lemma error_int (b : ℝ) (h : 2 ≤ b) :
    IntervalIntegrable primeCountingError volume 2 b :=
  ((li_cont h).intervalIntegrable_of_Icc h).sub pc_mono.intervalIntegrable

private lemma error_right (x : ℝ) (h : 2 ≤ x) :
    ContinuousWithinAt primeCountingError (Ici x) x := by
  have l : ContinuousWithinAt logarithmicIntegral (Ici x) x := by
    have c := li_cont (show 2 ≤ x+1 by linarith) x ⟨h, by linarith⟩
    apply c.mono_of_mem_nhdsWithin
    exact mem_of_superset (Ico_mem_nhdsGE (by linarith : x < x+1))
      (fun y hy => ⟨h.trans hy.1, hy.2.le⟩)
  change ContinuousWithinAt (fun t => logarithmicIntegral t - (Nat.primeCounting ⌊t⌋₊ : ℝ)) (Ici x) x
  apply l.sub
  refine (continuousWithinAt_const (b := (Nat.primeCounting ⌊x⌋₊ : ℝ))).congr_of_eventuallyEq ?_ rfl
  filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one x)] with y hy
  have he : ⌊y⌋₊ = ⌊x⌋₊ := Nat.floor_eq_on_Ico _ _
    ⟨(Nat.floor_le (show 0 ≤ x by linarith)).trans hy.1, hy.2⟩
  simp only [he]

private lemma pp_mono : Monotone (fun x : ℝ =>
    ∑ n ∈ Finset.Icc 2 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / Real.log n) := by
  intro a b hab
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl (Nat.floor_mono hab)) ?_
  exact fun i _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.log_natCast_nonneg _)

-- The first input concerns a smoothed sum of all prime powers. A power
-- q^k contributes 1/k. Its denominator is the logarithm of q^k.
def H1 : Prop :=
  (fun x => ∫ t in (2:ℝ)..x, logarithmicIntegral t -
    ∑ n ∈ Finset.Icc 2 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n / Real.log n)
    =O[atTop] (fun x => x * (Real.sqrt x / Real.log x))

-- The second input is pointwise and accounts for powers with k at least two.
def H2 : Prop :=
  (fun t : ℝ => (∑ n ∈ Finset.Icc 2 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n / Real.log n) -
    (Nat.primeCounting ⌊t⌋₊ : ℝ)) =O[atTop] (fun t => Real.sqrt t / Real.log t)

theorem main : H1 → H2 → OMA.R_mo_403839_R1.H2 := by
  intro smooth powers
  let J := fun x : ℝ => ∑ n ∈ Finset.Icc 2 ⌊x⌋₊,
    ArithmeticFunction.vonMangoldt n / Real.log n
  let P := fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)
  let S := fun x => Real.sqrt x / Real.log x
  have int : ∀ a b : ℝ, IntervalIntegrable (fun x => J x - P x) volume a b :=
    fun _ _ => pp_mono.intervalIntegrable.sub pc_mono.intervalIntegrable
  have total : (fun x => ∫ t in (2:ℝ)..x, primeCountingError t) =O[atTop]
      (fun x => x * S x) := by
    have first : (fun x => ∫ t in (2:ℝ)..x, logarithmicIntegral t - J t) =O[atTop]
        (fun x => x * S x) := smooth
    apply (first.add (average _ int powers)).congr' _ (EventuallyEq.refl _ _)
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    have c : IntervalIntegrable (fun t => logarithmicIntegral t - J t) volume 2 x :=
      ((li_cont hx).intervalIntegrable_of_Icc hx).sub pp_mono.intervalIntegrable
    rw [← intervalIntegral.integral_add c (int 2 x)]
    have eq : (fun t => logarithmicIntegral t - J t + (J t - P t)) = primeCountingError := by
      funext t
      simp only [primeCountingError,P]
      ring
    rw [eq]
  have bound := transfer primeCountingError error_int error_right total
  have logs := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  refine bound.trans (isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [logs.eventually_ge_atTop 1, eventually_gt_atTop (1:ℝ)] with x hl hx
  change 1 ≤ Real.log (Real.log (Real.log x)) at hl
  have hp := Real.log_pos hx
  have hn := Real.sqrt_nonneg x
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn hp.le),
    abs_of_nonneg (div_nonneg (mul_nonneg hn (zero_le_one.trans hl)) hp.le)]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hn hl) hp.le

end OMA.R_mo_403839_R1_H2_R2
