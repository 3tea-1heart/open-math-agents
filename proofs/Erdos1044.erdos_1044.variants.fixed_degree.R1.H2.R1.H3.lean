import OMAReductions.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1
import Mathlib

/-!
Geometric restrictions on any strict fixed-degree counterexample.
Credit: @mjkang-estrella.
Erdős, Herzog and Piranian, https://www.erdosproblems.com/1044
Fixed-degree question of Quanyu Tang, https://github.com/QuanyuTang/erdos-problem-1044
Reduction of @itzGreatL, https://github.com/lefttosolve2/open-math-agents/pull/213026
See the projection discussion by @minimumnz at
https://lefttosolve.com/p/Erdos1044.erdos_1044.variants.fixed_degree.R1.H2.R1.H3 .

The Petal parametrization, arc and cover proofs below are adapted from
@bennybuoy's proof of the model integral bound, with a sharper estimate:
https://github.com/lefttosolve2/open-math-agents/blob/cc8f9891f320a7217fbf398a6705640977bf11c6/proofs/Erdos1044.erdos_1044.variants.fixed_degree.R1.H2.R2.H1.lean
The vertical frontier and projection arguments extend @koolkao's
argument for sets containing a segment:
https://github.com/lefttosolve2/open-math-agents/blob/ad758a4f24f68c46a63370b4f246c6e420652d80/proofs/Erdos1044.erdos_1044.variants.fixed_degree_of_le_two.lean

For the model integrate the pointwise inequality obtained from
1 - sin(t/2) ≤ cos(t/2)². For arbitrary open fibres use the measurable
set of frontier points with a point of the open set strictly above
them. It contains the bottom endpoint of every nonempty vertical fibre
and misses every top endpoint. A disk gives four separate projections
in disjoint sectors.

A new collinear bound is 2√2. Move and orient the root line so the
roots z_i are in [-1,1] with nonnegative sum m. Write s = ∑ z_i²
and δ = (n-s)/(√2 n+m). The entire interval (-δ, √2-δ) is in the
sublevel set. On the left use mean square distances. In (0,1) use
|x-z_i| ≤ 1-x z_i with strict AM-GM. For x ≥ 1 use the arithmetic
mean of (x-z_i)(√2+z_i). The product of the correcting factors is
at least one by the chord inequality for the logarithm.
-/

open Polynomial ENNReal Erdos1044 MeasureTheory Set Real
open scoped ComplexConjugate
noncomputable section

namespace Petal
def base (t : ℝ) := 1 + Complex.exp (t * Complex.I)
def speed (n : ℕ) (t : ℝ) := ‖base t‖ ^ ((n : ℝ)⁻¹ - 1) / (n : ℝ)

lemma sq (t : ℝ) : ‖base t‖ ^ 2 = 2 + 2 * cos t := by
  rw [← Complex.normSq_eq_norm_sq, base, Complex.normSq_add,
    Complex.normSq_eq_norm_sq (Complex.exp _), Complex.norm_exp_ofReal_mul_I]
  simp [Complex.exp_ofReal_mul_I_re]
  ring

lemma evenSpeed (n : ℕ) (t : ℝ) : speed n (-t) = speed n t := by
  have h : ‖base (-t)‖ = ‖base t‖ := by
    have e := sq (-t)
    rw [cos_neg, ← sq] at e
    nlinarith [norm_nonneg (base t), norm_nonneg (base (-t))]
  simp [speed, h]

lemma sp_nonneg (n : ℕ) (t : ℝ) : 0 ≤ speed n t := by unfold speed; positivity

open intervalIntegral

lemma estimate (n : ℕ) (hn : 0 < n) :
    IntervalIntegrable (speed n) volume (-π) π ∧
    (∫ t in (-π)..π, speed n t) ≤ 2 * ((2:ℝ)^((n:ℝ)⁻¹) * (1+(n:ℝ)⁻¹)) := by
  have hp := Real.pi_pos
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let a := (n : ℝ)⁻¹ - 1
  have ha : -1 < a := by unfold a; linarith [show 0 < (n : ℝ)⁻¹ by positivity]
  have ha' : a ≤ 0 := sub_nonpos.mpr (inv_le_one_of_one_le₀ hn')
  let g := fun t : ℝ => (π - t) ^ a / π ^ a / n
  have hg : IntervalIntegrable g volume 0 π := by
    have h := (intervalIntegrable_rpow' (a := 0) (b := π) ha).comp_sub_left π
    simp only [sub_zero, sub_self] at h
    exact (h.symm.div_const _).div_const _
  have hle : ∀ t ∈ Ioo 0 π, speed n t ≤ g t := by
    intro t ht
    have ht' := ht.2
    have ht0 := ht.1
    have hc := one_sub_mul_le_cos (x := t / 2) (by linarith) (by linarith)
    have hb : (π - t) / π ≤ 2 * cos (t / 2) := by
      have e : (π - t) / π = 1 - 2 / π * (t / 2) := by field_simp
      linarith [show 0 < (π - t) / π by positivity]
    have hs := sq t
    rw [show cos t = 2 * cos (t / 2) ^ 2 - 1 by
      simpa only [show 2 * (t / 2) = t by ring] using cos_two_mul (t / 2)] at hs
    have hnorm : (π - t) / π ≤ ‖base t‖ := by
      apply hb.trans
      nlinarith [norm_nonneg (base t)]
    unfold speed g
    rw [← Real.div_rpow (by linarith : 0 ≤ π - t) hp.le]
    exact div_le_div_of_nonneg_right (rpow_le_rpow_of_nonpos (by positivity) hnorm ha') (by positivity)
  have hi : IntervalIntegrable (speed n) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le] at hg ⊢
    refine hg.mono' ?_ ?_
    · unfold speed base
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      simpa [Real.norm_of_nonneg (sp_nonneg n t)] using hle t ht
  have hj : IntervalIntegrable (speed n) volume (-π) 0 := by
    simpa [evenSpeed] using (hi.comp_sub_left 0).symm
  refine ⟨hj.trans hi, ?_⟩
  have he := integral_comp_neg (a := 0) (b := π) (speed n)
  simp only [evenSpeed, neg_zero] at he
  rw [← integral_add_adjacent_intervals hj hi, ← he]
  let b := (n : ℝ)⁻¹
  have hb : 0 < b := by unfold b; positivity
  let G (t : ℝ) := (2:ℝ)^b * (1 - cos (t/2)^b + b*sin (t/2))
  let D (t : ℝ) := (2:ℝ)^b * (b/2) * (sin (t/2) * cos (t/2)^(b-1) + cos (t/2))
  have cp (t : ℝ) (ht : t ∈ Ioo 0 π) : 0 < cos (t/2) :=
    cos_pos_of_mem_Ioo (by constructor <;> linarith [ht.1,ht.2])
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) : HasDerivWithinAt G (D t) (Ioi t) t := by
    have di := (hasDerivAt_id' t).div_const 2
    have dc := di.cos.rpow_const (p:=b) (Or.inl (cp t ht).ne')
    have g := (((dc.const_sub 1).add (di.sin.const_mul b)).const_mul ((2:ℝ)^b))
    unfold G D
    apply HasDerivAt.hasDerivWithinAt
    convert g using 1 <;> try rfl
    ring
  have hc : Continuous G := by
    have hpow : Continuous (fun t : ℝ => cos (t/2)^b) :=
      (show Continuous (fun t : ℝ => cos (t/2)) by fun_prop).rpow_const (fun _ => Or.inr hb.le)
    exact continuous_const.mul ((continuous_const.sub hpow).add (by fun_prop))
  have ineq (t : ℝ) (ht : t ∈ Ioo 0 π) : speed n t ≤ D t := by
    have hpos := cp t ht
    have hs := sq t
    rw [show cos t = 2 * cos (t/2)^2 - 1 by
      simpa only [show 2 * (t/2) = t by ring] using cos_two_mul (t/2)] at hs
    have en : ‖base t‖ = 2 * cos (t/2) := by nlinarith [norm_nonneg (base t)]
    have e : speed n t = (2:ℝ)^b*(b/2)*cos (t/2)^(b-1) := by
      unfold speed
      rw [en, Real.mul_rpow (by norm_num) hpos.le, Real.rpow_sub_one (by norm_num : (2:ℝ) ≠ 0)]
      unfold b; ring
    rw [e]
    unfold D
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have g : 1-sin (t/2) ≤ cos (t/2)^2 := by
      have hy := Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤t/2 by linarith [ht.1])
        (by linarith [ht.2])
      nlinarith [Real.sin_sq_add_cos_sq (t/2),Real.sin_le_one (t/2)]
    have hi' := mul_le_mul_of_nonneg_right g
      (show 0 ≤ cos (t/2)^(b-1) by positivity)
    have hle := Real.rpow_le_one hpos.le (Real.cos_le_one _) hb.le
    rw [Real.rpow_sub_one hpos.ne'] at hi' ⊢
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ cos (t/2)^b by positivity),mul_le_mul_of_nonneg_left hle (sq_nonneg (cos (t/2)))]
  have hx := integral_le_sub_of_hasDeriv_right_of_le hp.le hc.continuousOn hd
    (show IntegrableOn (speed n) (Icc 0 π) volume by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]; simpa [uIoc_of_le hp.le] using hi.def') ineq
  simp [G,Real.cos_pi_div_two,Real.zero_rpow hb.ne'] at hx
  change _ ≤ 2 * ((2:ℝ)^b * (1+b))
  linarith
lemma arc (n : ℕ) (hi : IntervalIntegrable (speed n) volume (-π) π)
    (f d : ℝ → ℂ) (hd : ContinuousOn d (Ioo (-π) π))
    (hf : ∀ t ∈ Ioo (-π) π, HasDerivAt f (d t) t)
    (hs : ∀ t ∈ Ioo (-π) π, ‖d t‖ = speed n t) :
    Erdos1041.length (f '' Ioo (-π) π) ≤ ENNReal.ofReal (∫ t in (-π)..π, speed n t) := by
  let S := Ioo (-π) π
  let A := fun x => ∫ t in (-π)..x, speed n t
  have hp := pi_pos
  have ia (x : ℝ) (hx : x ∈ S) : IntervalIntegrable (speed n) volume (-π) x := by
    apply hi.mono_set
    rw [uIcc_of_le hx.1.le, uIcc_of_le (by linarith : -π ≤ π)]
    exact Icc_subset_Icc_right hx.2.le
  have step (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) (h : x ≤ y) :
      dist (f y) (f x) ≤ dist (A y) (A x) := by
    have sub : uIcc x y ⊆ S := by
      rw [uIcc_of_le h]
      exact fun t ht => ⟨hx.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
    have e := integral_eq_sub_of_hasDerivAt (fun t ht => hf t (sub ht))
      ((hd.mono sub).intervalIntegrable)
    have j := integral_add_adjacent_intervals (ia x hx) ((ia x hx).symm.trans (ia y hy))
    rw [dist_eq_norm, ← e, Real.dist_eq]
    refine (intervalIntegral.norm_integral_le_integral_norm h).trans ?_
    rw [intervalIntegral.integral_congr (g := speed n) (fun t ht => hs t (sub ht))]
    apply le_trans _ (le_abs_self _)
    unfold A
    linarith
  have ctr (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      dist (f x) (f y) ≤ dist (A x) (A y) := by
    rcases le_total y x with h|h
    · exact step y hy x hx h
    rw [dist_comm, dist_comm (A x)]
    exact step x hx y hy h
  let B := A '' S
  let r := Function.invFunOn A S
  have hr (x : ℝ) (hx : x ∈ B) : r x ∈ S ∧ A (r x) = x :=
    Function.invFunOn_pos hx
  have lip : LipschitzOnWith 1 (f ∘ r) B := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    simpa [(hr x hx).2, (hr y hy).2] using ctr _ (hr x hx).1 _ (hr y hy).1
  have sub : f '' S ⊆ (f ∘ r) '' B := by
    rintro _ ⟨x,hx,rfl⟩
    have h := hr (A x) ⟨x,hx,rfl⟩
    refine ⟨A x, ⟨x,hx,rfl⟩, dist_le_zero.mp ?_⟩
    exact (ctr _ h.1 x hx).trans (by simp [h.2])
  have sb : B ⊆ Icc 0 (A π) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨intervalIntegral.integral_nonneg hx.1.le (fun t _ => sp_nonneg n t),
      integral_mono_interval le_rfl hx.1.le hx.2.le
        (Filter.Eventually.of_forall (sp_nonneg n)) hi⟩
  unfold Erdos1041.length
  refine (measure_mono sub).trans ((lip.hausdorffMeasure_image_le zero_le_one).trans ?_)
  rw [hausdorffMeasure_real, ENNReal.rpow_one, ENNReal.coe_one, one_mul]
  exact (measure_mono sb).trans (by rw [Real.volume_Icc, sub_zero])

def curve (n : ℕ) (c : ℂ) (t : ℝ) := c * base t ^ (n : ℂ)⁻¹

lemma curve_bound (n : ℕ) (hn : 0 < n) (c : ℂ) (hc : ‖c‖ = 1) :
    Erdos1041.length (curve n c '' Ioo (-π) π) ≤ ENNReal.ofReal (∫ t in (-π)..π, speed n t) := by
  have slit (t : ℝ) (ht : t ∈ Ioo (-π) π) : base t ∈ Complex.slitPlane := by
    left
    simp only [base, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    have h := cos_pos_of_mem_Ioo (x := t / 2) (by constructor <;> linarith [ht.1,ht.2])
    have e := cos_two_mul (t / 2)
    rw [show 2 * (t / 2) = t by ring] at e
    nlinarith
  let d := fun t : ℝ => c * ((n : ℂ)⁻¹ * base t ^ ((n : ℂ)⁻¹ - 1) *
    (Complex.exp (t * Complex.I) * (1 * Complex.I)))
  apply arc n (estimate n hn).1 _ d
  · have hb : Continuous (base) := by unfold base; fun_prop
    exact continuousOn_const.mul ((continuousOn_const.mul
      (hb.continuousOn.cpow continuousOn_const slit)).mul (by fun_prop))
  · intro t ht
    exact (((((hasDerivAt_id' (t : ℂ)).mul_const Complex.I).cexp).const_add 1).cpow_const
      (c := (n : ℂ)⁻¹) (slit t ht)).comp_ofReal.const_mul c
  · intro t _
    have e : (n : ℂ)⁻¹ - 1 = (((n : ℝ)⁻¹ - 1 : ℝ) : ℂ) := by push_cast; rfl
    simp only [d, e, norm_mul, hc, Complex.norm_cpow_real, norm_inv, Complex.norm_natCast,
      Complex.norm_exp_ofReal_mul_I, norm_one, Complex.norm_I, speed]
    ring

lemma cover (n : ℕ) (hn : 0 < n) (z : ℂ) (hz : ‖z ^ n - 1‖ < 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ frontier (connectedComponentIn {w : ℂ | ‖w ^ n - 1‖ < 1} z)
      ⊆ {0} ∪ curve n c '' Ioo (-π) π := by
  let U := {w : ℂ | ‖w ^ n - 1‖ < 1}
  let D := connectedComponentIn U z
  have hD : D ⊆ U := connectedComponentIn_subset U z
  have hzD : z ∈ D := mem_connectedComponentIn hz
  have hzero (w : ℂ) (hw : w ∈ U) : w ≠ 0 := by
    intro e
    change ‖w ^ n - 1‖ < 1 at hw
    simp [e, zero_pow hn.ne'] at hw
  have hcl : closure D ⊆ {w : ℂ | ‖w ^ n - 1‖ ≤ 1} :=
    closure_minimal (fun w hw => (show ‖w ^ n - 1‖ < 1 from hD hw).le)
      (isClosed_le (by fun_prop) continuous_const)
  let T := {w : ℂ | w ∈ closure D ∧ w ≠ 0}
  have ht : D ⊆ T := fun w hw => ⟨subset_closure hw, hzero w (hD hw)⟩
  have pc : IsPreconnected T :=
    isPreconnected_connectedComponentIn.subset_closure ht (fun _ h => h.1)
  have slit (w : ℂ) (hw : w ∈ T) : w ^ n ∈ Complex.slitPlane := by
    have h : ‖w ^ n - 1‖ ≤ 1 := hcl hw.1
    have hr := (abs_le.mp ((Complex.abs_re_le_norm _).trans h)).1
    simp only [Complex.sub_re, Complex.one_re] at hr
    rw [Complex.mem_slitPlane_iff]
    by_cases hi : (w ^ n).im = 0
    · left
      have ne := pow_ne_zero n hw.2
      by_contra! hh
      exact ne (Complex.ext (by simp; linarith) (by simp [hi]))
    exact Or.inr hi
  let R := fun w : ℂ => (w ^ n) ^ (n : ℂ)⁻¹
  let q := fun w : ℂ => w / R w
  have powR (w : ℂ) : R w ^ n = w ^ n := Complex.cpow_nat_inv_pow _ hn.ne'
  have rn (w : ℂ) (hw : w ∈ T) : R w ≠ 0 := by
    intro e
    exact pow_ne_zero n hw.2 ((powR w).symm.trans (by rw [e, zero_pow hn.ne']))
  have cq : ContinuousOn q T :=
    continuousOn_id.div ((continuousOn_id.pow n).cpow continuousOn_const slit) rn
  have pq (w : ℂ) (hw : w ∈ T) : q w ^ n = 1 := by
    unfold q
    rw [div_pow, powR, div_self (pow_ne_zero n hw.2)]
  have fin : (q '' T).Finite := by
    apply (Multiset.finite_toSet ((X ^ n - C 1 : ℂ[X]).roots)).subset
    rintro _ ⟨w,hw,rfl⟩
    apply (Polynomial.mem_roots (X_pow_sub_C_ne_zero hn (1 : ℂ))).mpr
    simp [Polynomial.IsRoot, pq w hw]
  have uniq := (pc.image q cq).isDiscrete_iff_subsingleton.mp fin.isDiscrete
  refine ⟨q z, ?_, ?_⟩
  · apply pow_left_inj₀ (norm_nonneg _) zero_le_one hn.ne' |>.mp
    rw [← norm_pow, pq z (ht hzD), norm_one, one_pow]
  intro w hw
  by_cases h : w = 0
  · exact Or.inl h
  right
  have wt : w ∈ T := ⟨hw.1,h⟩
  have eq : ‖w ^ n - 1‖ = 1 := by
    refine le_antisymm (hcl hw.1) (le_of_not_gt ?_)
    intro hu
    have co : IsPreconnected (insert w D) :=
      isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
        (insert_subset hw.1 subset_closure)
    have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    apply hw.2
    rw [op.connectedComponentIn.interior_eq]
    exact co.subset_connectedComponentIn (mem_insert_of_mem _ hzD)
      (insert_subset hu hD) (mem_insert _ _)
  let t := (w ^ n - 1).arg
  have eb : base t = w ^ n := by
    have e := Complex.norm_mul_exp_arg_mul_I (w ^ n - 1)
    rw [eq, Complex.ofReal_one, one_mul] at e
    unfold base t
    rw [e]
    ring
  have lt : t < π := by
    refine (Complex.arg_le_pi _).lt_of_ne ?_
    intro e
    change t = π at e
    exact pow_ne_zero n h (by rw [← eb, e, base, Complex.exp_pi_mul_I]; ring)
  refine ⟨t, ⟨Complex.neg_pi_lt_arg _, lt⟩, ?_⟩
  have qe : q z = q w := uniq ⟨z,ht hzD,rfl⟩ ⟨w,wt,rfl⟩
  rw [curve, eb, qe]
  exact div_mul_cancel₀ w (rn w wt)

end Petal
lemma model (n : ℕ) (hn : 0 < n) : maxBoundaryLength (X^n-1) ≤
    ENNReal.ofReal (2 * ((2:ℝ)^((n:ℝ)⁻¹) * (1+(n:ℝ)⁻¹))) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Petal.estimate n hn).2)
  unfold maxBoundaryLength
  simp only [eval_sub, eval_pow, eval_X, eval_one]
  refine iSup_le fun z => iSup_le fun hz => ?_
  obtain ⟨c,hc,h⟩ := Petal.cover n hn z hz
  unfold Erdos1041.length
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  have := Measure.nullSingletonClass_hausdorff ℂ (zero_lt_one : (0 : ℝ) < 1)
  rw [measure_singleton, zero_add]
  exact Petal.curve_bound n hn c hc
end
open Polynomial MeasureTheory MeasureTheory.Measure Set Erdos1044 Complex
open scoped ENNReal

namespace Chord1044

noncomputable section

private def proj (c v z : ℂ) : ℝ := ((z-c)/v).re
private def alt (c v z : ℂ) : ℝ := ((z-c)/v).im
private def pt (c v : ℂ) (x y : ℝ) : ℂ := c + v*((x:ℂ)+(y:ℂ)*I)

variable {C : Set ℂ} {c v z : ℂ} {R x y : ℝ}

private lemma unit_ne (hv : ‖v‖=1) : v≠0 := by
  intro he; simp [he] at hv

private lemma pt_inv (hv : ‖v‖=1) (c z : ℂ) : pt c v (proj c v z) (alt c v z) = z := by
  unfold pt proj alt
  rw [re_add_im,mul_div_cancel₀ _ (unit_ne hv),add_sub_cancel]

private lemma coord (hv : ‖v‖=1) (c : ℂ) (x y : ℝ) :
    proj c v (pt c v x y) = x ∧ alt c v (pt c v x y)=y := by
  simp [pt,proj,alt,unit_ne hv]

private lemma lip (hv : ‖v‖=1) (c : ℂ) : LipschitzWith 1 (proj c v) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [NNReal.coe_one,one_mul]
  have h : LipschitzWith 1 Complex.re := RCLike.lipschitzWith_re
  exact (h.dist_le_mul ((z-c)/v) ((w-c)/v)).trans_eq (by
    rw [NNReal.coe_one,one_mul,dist_eq_norm_sub,dist_eq_norm_sub,← sub_div,
      sub_sub_sub_cancel_right,norm_div,hv,div_one])

private lemma projection (hv : ‖v‖=1) (c : ℂ) {A : Set ℂ} {a b : ℝ}
    (h : Ioo a b ⊆ proj c v '' A) :
    ENNReal.ofReal (b-a) ≤ μH[1] A := by
  have h1 := (lip hv c).hausdorffMeasure_image_le (d:=1) zero_le_one A
  rw [ENNReal.coe_one,ENNReal.one_rpow,one_mul,hausdorffMeasure_real] at h1
  rw [← Real.volume_Ioo]
  exact (measure_mono h).trans h1

/-- Extreme point on one vertical fibre. -/
private lemma top (hC : IsOpen C) (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    (hv : ‖v‖=1) (ht : pt c v x y ∈ C) {s : ℝ} (hs : |s|=1) :
    ∃ t : ℝ, 0 < t ∧ pt c v x (y+s*t) ∈ frontier C ∧
      ∀ u : ℝ, pt c v x (y+s*u) ∈ C → u ≤ t := by
  let g := fun t : ℝ => pt c v x (y+s*t)
  have gc : Continuous g := by unfold g pt; fun_prop
  let T := g ⁻¹' C
  have hTo : IsOpen T := hC.preimage gc
  have h0 : (0:ℝ)∈T := by simpa [T,g] using ht
  have hbdd : BddAbove T := by
    refine ⟨R+‖c‖+|y|, fun t h => ?_⟩
    have he : |y+s*t| ≤ R+‖c‖ := by
      rw [← (coord hv c x (y+s*t)).2]
      refine (abs_im_le_norm _).trans ?_
      rw [norm_div,hv,div_one]
      exact (norm_sub_le _ _).trans (add_le_add_left (hR (g t) h) _)
    have := abs_sub (y+s*t) y
    rw [add_sub_cancel_left,abs_mul,hs,one_mul] at this
    linarith [le_abs_self t]
  let t := sSup T
  have htcl : t ∈ closure T := csSup_mem_closure ⟨0,h0⟩ hbdd
  have hnot : t∉T := by
    intro h
    have hcl : t ∈ closure (Ioi t) := by simp
    obtain ⟨u,hu,hgt⟩ := mem_closure_iff.mp hcl T hTo h
    exact (not_lt_of_ge (le_csSup hbdd hu)) hgt
  refine ⟨t, lt_of_le_of_ne (le_csSup hbdd h0) (fun he => hnot (he ▸ h0)), ?_,
    fun u hu => le_csSup hbdd (show u∈T from hu)⟩
  rw [hC.frontier_eq]
  exact ⟨closure_mono (image_preimage_subset g C)
    (image_closure_subset_closure_image gc ⟨t,htcl,rfl⟩),hnot⟩

/-- Separate the lower and upper points measurably, even for disconnected fibres. -/
private lemma two_sheets (hC : IsOpen C) (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    (hv : ‖v‖=1) (c : ℂ) {a b : ℝ} (hab : a≤b) (h : Ioo a b ⊆ proj c v '' C) :
    ENNReal.ofReal (2*(b-a)) ≤ μH[1] (frontier C) := by
  let A := {z : ℂ | ∃ y : ℝ, alt c v z < y ∧ pt c v (proj c v z) y ∈ C}
  have op : IsOpen A := by
    simp only [A,ofPred_exists]
    apply isOpen_iUnion
    intro y
    exact (isOpen_lt (show Continuous (alt c v) by unfold alt; fun_prop) (continuous_const (y:=y))).inter
      (hC.preimage (show Continuous (fun z => pt c v (proj c v z) y) by
        unfold pt proj; fun_prop))
  have bot : ENNReal.ofReal (b-a) ≤ μH[1] (frontier C ∩ A) := by
    apply projection hv c
    intro x hx
    obtain ⟨w,hw,rfl⟩ := h hx
    obtain ⟨t,ht,hf,_⟩ := top hC hR hv (show pt c v (proj c v w) (alt c v w) ∈ C
      by rwa [pt_inv hv]) (s:=-1) (by norm_num)
    refine ⟨_,⟨hf,alt c v w,?_,?_⟩,(coord hv _ _ _).1⟩
    · rw [(coord hv _ _ _).2]; linarith
    · rwa [(coord hv _ _ _).1,pt_inv hv]
  have upper : ENNReal.ofReal (b-a) ≤ μH[1] (frontier C ∩ Aᶜ) := by
    apply projection hv c
    intro x hx
    obtain ⟨w,hw,rfl⟩ := h hx
    obtain ⟨t,_,hf,hm⟩ := top hC hR hv (show pt c v (proj c v w) (alt c v w) ∈ C
      by rwa [pt_inv hv]) (s:=1) (by norm_num)
    refine ⟨_,⟨hf,?_⟩,(coord hv _ _ _).1⟩
    rintro ⟨y,hy,he⟩
    rw [(coord hv _ _ _).2] at hy
    rw [(coord hv _ _ _).1] at he
    have := hm (y-alt c v w) (by simpa using he)
    linarith
  rw [two_mul,ENNReal.ofReal_add (by linarith) (by linarith)]
  exact (add_le_add bot upper).trans_eq (measure_inter_add_sdiff _ op.measurableSet)

private lemma chord (hC : IsOpen C) (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    (conn : IsPreconnected C) {w : ℂ} (hz : z∈C) (hw : w∈C) :
    ENNReal.ofReal (2*‖w-z‖) ≤ μH[1] (frontier C) := by
  by_cases he : w=z
  · simp [he]
  let v := (w-z)/(‖w-z‖:ℂ)
  have h0 : ‖w-z‖≠0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)
  have hv : ‖v‖=1 := by simp [v,h0]
  have h1 : proj z v w = ‖w-z‖ := by
    unfold proj v
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ (sub_ne_zero.mpr he), ofReal_re]
  have h2 : proj z v z = 0 := by simp [proj]
  have co := conn.image (proj z v) (lip hv z).continuous.continuousOn
  have hi := co.ordConnected
  have hs : Ioo 0 ‖w-z‖ ⊆ proj z v '' C :=
    Ioo_subset_Icc_self.trans (hi.out ⟨z,hz,h2⟩ ⟨w,hw,h1⟩)
  simpa using two_sheets hC hR hv z (norm_nonneg _) hs

private def north (c v : ℂ) := {w : ℂ | |proj c v w| < alt c v w}

private lemma meas (C : Set ℂ) (c v : ℂ) :
    MeasurableSet (frontier C ∩ north c v) := by
  refine isClosed_frontier.measurableSet.inter (isOpen_lt ?_ ?_).measurableSet
  · unfold proj; fun_prop
  · unfold alt; fun_prop

private lemma sector (hC : IsOpen C) (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    {r d : ℝ} (hr : 0 < r) (hd : 2*d^2=r^2) (hd0 : 0<d)
    (hs : Metric.closedBall c r ⊆ C) (hv : ‖v‖=1) :
    ENNReal.ofReal (2*d) ≤ μH[1] (frontier C ∩ north c v) := by
  rw [show 2*d=d-(-d) by ring]
  apply projection hv c
  intro x hx
  have h : |x|<d := abs_lt.mpr hx
  have hin : pt c v x d ∈ C := by
    apply hs
    rw [Metric.mem_closedBall,dist_eq_norm_sub,pt,add_sub_cancel_left,norm_mul,hv,one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) hr.le).mp
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp
    nlinarith [sq_abs x,abs_nonneg x]
  obtain ⟨t,ht,hf,_⟩ := top hC hR hv hin (s:=1) (by norm_num)
  refine ⟨_,⟨hf,?_⟩,(coord hv _ _ _).1⟩
  simp only [north,mem_ofPred_eq,(coord hv _ _ _).1,(coord hv _ _ _).2]
  linarith

private lemma disk (hC : IsOpen C) (hR : ∀ w ∈ C, ‖w‖ ≤ R)
    {r : ℝ} (hr : 0 < r) (hs : Metric.closedBall c r ⊆ C) :
    ENNReal.ofReal (2*(2*Real.sqrt (r^2+r^2))) ≤ μH[1] (frontier C) := by
  let d := Real.sqrt (r^2+r^2)/2
  have hd : 2*d^2=r^2 := by unfold d; nlinarith [Real.sq_sqrt (show 0≤r^2+r^2 by positivity)]
  have hd0 : 0<d := by unfold d; positivity
  let A := fun v : ℂ => frontier C ∩ north c v
  have h1 := sector hC hR hr hd hd0 hs (v:=1) (by simp)
  have h2 := sector hC hR hr hd hd0 hs (v:=-1) (by simp)
  have h3 := sector hC hR hr hd hd0 hs (v:=I) (by simp)
  have h4 := sector hC hR hr hd hd0 hs (v:=-I) (by simp)
  have d12 : Disjoint (A 1) (A (-1)) := by
    rw [Set.disjoint_left]
    rintro w ⟨_,ha⟩ ⟨_,hb⟩
    simp [north,proj,alt,div_eq_mul_inv] at ha hb
    linarith [abs_nonneg (w.re-c.re),abs_nonneg (c.re-w.re)]
  have d34 : Disjoint (A I) (A (-I)) := by
    rw [Set.disjoint_left]
    rintro w ⟨_,ha⟩ ⟨_,hb⟩
    simp [north,proj,alt,div_eq_mul_inv] at ha hb
    linarith [abs_nonneg (w.im-c.im),abs_nonneg (c.im-w.im)]
  have d4 : Disjoint (A 1 ∪ A (-1)) (A I ∪ A (-I)) := by
    rw [Set.disjoint_left]
    intro w h k
    rcases h with ⟨_,ha⟩|⟨_,ha⟩ <;> rcases k with ⟨_,hb⟩|⟨_,hb⟩ <;>
      simp [north,proj,alt,div_eq_mul_inv,abs_lt] at ha hb <;> linarith
  have hu : (A 1 ∪ A (-1)) ∪ (A I ∪ A (-I)) ⊆ frontier C :=
    union_subset (union_subset inter_subset_left inter_subset_left)
      (union_subset inter_subset_left inter_subset_left)
  apply le_trans _ (measure_mono hu)
  rw [measure_union d4 ((meas C c I).union (meas C c (-I))), measure_union d12 (meas C c (-1)),
    measure_union d34 (meas C c (-I))]
  refine le_trans ?_ (add_le_add (add_le_add h1 h2) (add_le_add h3 h4))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by unfold d; ring))

open Finset

private lemma product_lt {n : ℕ} (f : Fin n → ℝ) (hf : ∀ i,0 ≤ f i)
    (h : (∑ i,f i) < n ∨ (∑ i,f i) ≤ n ∧ ∃ i, f i ≠ 1) :
    ∏ i,f i < 1 := by
  by_cases h0 : ∃ i, f i = 0
  · obtain ⟨i,hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi]; norm_num
  push Not at h0
  have hp (i : Fin n) := lt_of_le_of_ne (hf i) (Ne.symm (h0 i))
  have he : 0 < ∏ i,f i := Finset.prod_pos (fun i _ => hp i)
  apply (Real.log_lt_log_iff he zero_lt_one).mp
  rw [Real.log_one,Real.log_prod (fun i _ => h0 i)]
  have hh : ∀ i ∈ Finset.univ, Real.log (f i) ≤ f i-1 :=
    fun i _ => Real.log_le_sub_one_of_pos (hp i)
  rcases h with h|⟨h,i,hi⟩
  · apply (Finset.sum_le_sum hh).trans_lt
    simpa [Finset.sum_sub_distrib,sub_neg] using h
  · apply (Finset.sum_lt_sum hh ⟨i,Finset.mem_univ _,Real.log_lt_sub_one_of_pos (hp i) hi⟩).trans_le
    simpa [Finset.sum_sub_distrib,sub_nonpos] using h

private lemma tilt (c x : ℝ) (hc : 1<c) (hs : c^2=2) (hx : |x|≤1) :
    x*Real.log (c+1) ≤ Real.log (c+x) := by
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show c+1 ∈ Set.Ioi (0:ℝ) by simp; linarith)
    (show c-1 ∈ Set.Ioi (0:ℝ) by simp; linarith)
    (show 0 ≤ (1+x)/2 by linarith [(abs_le.mp hx).1])
    (show 0 ≤ (1-x)/2 by linarith [(abs_le.mp hx).2])
    (by ring)
  simp only [smul_eq_mul] at h
  have ht : Real.log (c-1) = -Real.log (c+1) := by
    have he : (c-1)*(c+1)=1 := by nlinarith
    have hl := Real.log_mul (show c-1≠0 by linarith) (show c+1≠0 by linarith)
    rw [he,Real.log_one] at hl
    linarith
  rw [ht,show (1+x)/2*(c+1)+(1-x)/2*(c-1) = c+x by ring] at h
  linarith

private lemma weighted {n : ℕ} (z : Fin n → ℝ) (hz : ∀ i,|z i|≤1)
    (hm : 0 ≤ ∑ i,z i) {c : ℝ} (hc : 1<c) (hs : c^2=2) :
    1 ≤ ∏ i,(c+z i) := by
  have hp (i : Fin n) : 0 < c+z i := by linarith [(abs_le.mp (hz i)).1]
  have hh : 0 < ∏ i,(c+z i) := Finset.prod_pos (fun i _ => hp i)
  apply (Real.log_le_log_iff zero_lt_one hh).mp
  rw [Real.log_one,Real.log_prod (fun i _ => (hp i).ne')]
  refine le_trans ?_ (Finset.sum_le_sum (fun i _ => tilt c (z i) hc hs (hz i)))
  rw [← Finset.sum_mul]
  exact mul_nonneg hm (Real.log_nonneg (by linarith))

private lemma inside {n : ℕ} (hn : 0<n) (z : Fin n → ℝ) (hz : ∀ i,|z i|≤1)
    (hm : 0 ≤ ∑ i,z i) {x : ℝ} (hx : 0<x) (hx' : x<1) :
    ∏ i,|x-z i| < 1 := by
  refine product_lt _ (fun _ => abs_nonneg _) (Or.inr ⟨?_,?_⟩)
  · have hi : ∀ i ∈ Finset.univ, |x-z i| ≤ 1-x*z i := by
      intro i _
      obtain ⟨a,b⟩ := abs_le.mp (hz i)
      exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    apply (Finset.sum_le_sum hi).trans
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simpa using sub_le_self (n:ℝ) (mul_nonneg hx.le hm)
  · have h : ∃ i, 0 ≤ z i := by
      by_contra! h
      have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      exact hm.not_gt (Finset.sum_neg (fun i _ => h i) Finset.univ_nonempty)
    obtain ⟨i,hi⟩ := h
    exact ⟨i,ne_of_lt (abs_lt.mpr ⟨by linarith [(abs_le.mp (hz i)).2],by linarith⟩)⟩

private lemma real_chord {n : ℕ} (hn : 0<n) (z : Fin n → ℝ) (hz : ∀ i,|z i|≤1)
    (hm : 0 ≤ ∑ i,z i) {c : ℝ} (hc : 1<c) (hs : c^2=2) :
    ∃ δ : ℝ, ∀ x ∈ Set.Ioo (-δ) (c-δ), ∏ i,|x-z i| < 1 := by
  let m := ∑ i,z i
  let s := ∑ i,(z i)^2
  have n0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have m0 : 0 ≤ m := hm
  have m1 : m ≤ n := by
    simpa [m] using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (abs_le.mp (hz i)).2)
  have s0 : 0 ≤ s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have s1 : s ≤ n := by
    have h : ∀ i ∈ Finset.univ, (z i)^2 ≤ 1 := by
      intro i _; nlinarith [hz i,abs_nonneg (z i),sq_abs (z i)]
    simpa [s] using Finset.sum_le_sum h
  let δ := (n-s)/(c*n+m)
  have hpos : 0 < c*n+m := by positivity
  have hd : 0 ≤ δ := div_nonneg (by linarith) hpos.le
  have he : δ*(c*n+m)=n-s := div_mul_cancel₀ _ hpos.ne'
  have hs' : δ*n + m ≤ c*n := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [congrArg (fun y => y*(n:ℝ)) he,congrArg (fun y => y*(n:ℝ)^2) hs,
      mul_nonneg s0 n0.le,pow_le_pow_left₀ m0 m1 2]
  refine ⟨δ,?_⟩
  intro x hx
  obtain ⟨xl,xr⟩ := hx
  rcases le_or_gt x 0 with h|h
  · have aux : (∑ i,|x-z i|^2) < n := by
      simp only [sq_abs,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
      change (n:ℝ)*x^2 - 2*x*m+s < n
      have h1 := mul_lt_mul_of_pos_right
        (show (-x)^2 < δ^2 by nlinarith) n0
      have h2 := mul_le_mul_of_nonneg_right (show -x ≤ δ by linarith) m0
      nlinarith only [he,h1,h2,mul_le_mul_of_nonneg_left hs' hd]
    have hle := product_lt _ (fun i => sq_nonneg |x-z i|) (Or.inl aux)
    rw [Finset.prod_pow] at hle
    nlinarith
  rcases lt_or_ge x 1 with h'|h'
  · exact inside hn z hz hm h h'
  have hu : (∑ i, |x-z i| *(c+z i)) < n := by
    have eq (i : Fin n) : |x-z i| *(c+z i) = x*c+(x-c)*z i-(z i)^2 := by
      rw [abs_of_nonneg (by linarith [(abs_le.mp (hz i)).2] : 0≤x-z i)]
      ring
    simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum]
    change (n:ℝ)*(x*c)+(x-c)*m-s < n
    nlinarith only [he,congrArg (fun y => y*(n:ℝ)) hs,mul_lt_mul_of_pos_right xr hpos]
  have ht := product_lt _ (fun i => mul_nonneg (abs_nonneg (x-z i))
    (show 0 ≤ c+z i by linarith [(abs_le.mp (hz i)).1])) (Or.inl hu)
  rw [Finset.prod_mul_distrib] at ht
  exact (le_mul_of_one_le_right (Finset.prod_nonneg (fun _ _ => abs_nonneg _))
    (weighted z hz hm hc hs)).trans_lt ht

private def region (p : ℂ[X]) := {z : ℂ | ‖p.eval z‖<1}

private lemma eval {n : ℕ} {p : ℂ[X]} {z : Fin n → ℂ}
    (e : p = ∏ i, (X - Polynomial.C (z i))) (w : ℂ) :
    ‖p.eval w‖ = ∏ i,‖w-z i‖ := by
  simp [e,Polynomial.eval_prod,norm_prod]

private lemma bound {p : ℂ[X]} (hp : IsAdmissible p) (w : ℂ) (h : w∈region p) :
    ‖w‖ ≤ 2 := by
  obtain ⟨n,_,z,hz,e⟩ := hp
  by_contra! he
  apply (not_le.mpr (show ‖p.eval w‖ < 1 from h))
  rw [eval e]
  refine Finset.one_le_prod ?_
  intro i _
  linarith [hz i,norm_sub_norm_le w (z i)]

private lemma cap {p : ℂ[X]} {x : ℂ} (hx : x ∈ region p) :
    μH[1] (frontier (connectedComponentIn (region p) x)) ≤ maxBoundaryLength p :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

private lemma large {p : ℂ[X]} (hp : IsAdmissible p) {v : ℂ} (hv : ‖v‖=1)
    {c : ℂ} {a b : ℝ} (hab : a<b)
    (h : ∀ x ∈ Set.Ioo a b, pt c v x 0 ∈ region p) :
    ENNReal.ofReal (2*(b-a)) ≤ maxBoundaryLength p := by
  let f := fun x : ℝ => pt c v x 0
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab
  let U := connectedComponentIn (region p) (f x)
  have ho : IsOpen (region p) := isOpen_lt p.continuous.norm continuous_const
  have hr : ∀ w∈U, ‖w‖ ≤ 2 := fun w hw => bound hp w (connectedComponentIn_subset _ _ hw)
  have hi : f '' Set.Ioo a b ⊆ U := by
    apply IsPreconnected.subset_connectedComponentIn
      (isPreconnected_Ioo.image _ (show Continuous f by unfold f pt; fun_prop).continuousOn)
      ⟨x,hx,rfl⟩
    rintro _ ⟨t,ht,rfl⟩
    exact h t ht
  refine le_trans ?_ (cap (h x hx))
  exact two_sheets ho.connectedComponentIn hr hv c hab.le
    (fun t ht => ⟨_,hi ⟨t,ht,rfl⟩,(coord hv c t 0).1⟩)

private lemma orient {n : ℕ} {p : ℂ[X]} {z : Fin n → ℂ}
    (e : p = ∏ i,(X - Polynomial.C (z i)))
    (h : ∃ v : ℂ, ‖v‖=1 ∧ ∃ b : ℝ, ∀ w : ℂ, p.IsRoot w → (w/v).im=b) :
    ∃ v : ℂ, ‖v‖=1 ∧ 0 ≤ ∑ i,(z i/v).re ∧ ∃ b : ℝ, ∀ i, (z i/v).im=b := by
  obtain ⟨v,hv,b,hb⟩ := h
  have hi (i : Fin n) : (z i/v).im=b := by
    apply hb
    rw [Polynomial.IsRoot,e,Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rcases le_total 0 (∑ i,(z i/v).re) with h|h
  · exact ⟨v,hv,h,b,hi⟩
  · exact ⟨-v,by simpa using hv,by simp [div_neg,Finset.sum_neg_distrib,h],-b,by simp [div_neg,hi]⟩

private lemma collinear {p : ℂ[X]} (hp : IsAdmissible p)
    (h : ∃ v : ℂ, ‖v‖=1 ∧ ∃ b : ℝ, ∀ w : ℂ, p.IsRoot w → (w/v).im=b) :
    ENNReal.ofReal (2*Real.sqrt 2) ≤ maxBoundaryLength p := by
  obtain ⟨n,hn,z,hz,e⟩ := hp
  obtain ⟨v,hv,hm,b,hb⟩ := orient e h
  have hz' (i : Fin n) : |(z i/v).re|≤1 :=
    (abs_re_le_norm _).trans (by rw [norm_div,hv,div_one]; exact hz i)
  have h2 : 1 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg (2:ℝ)]
  obtain ⟨δ,hδ⟩ := real_chord hn _ hz' hm h2 (Real.sq_sqrt (by norm_num))
  let c := v*((b:ℂ)*I)
  rw [show Real.sqrt 2 = (Real.sqrt 2-δ)-(-δ) by ring]
  apply large ⟨n,hn,z,hz,e⟩ hv (c:=c) (by linarith)
  intro x hx
  change ‖p.eval _‖ < 1
  rw [eval e]
  apply lt_of_eq_of_lt _ (hδ x hx)
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have he : pt c v x 0 - z i = v*((x-(z i/v).re:ℝ):ℂ) := by
    have hi := re_add_im (z i/v)
    rw [hb] at hi
    have hh := congrArg (v*·) hi
    rw [mul_div_cancel₀ _ (unit_ne hv)] at hh
    unfold pt c
    push_cast
    linear_combination hh
  rw [he,norm_mul,hv,one_mul,Complex.norm_real,Real.norm_eq_abs]

private lemma model_cap {n : ℕ} (hn : 5 ≤ n) :
    (2:ℝ)^(1/(n:ℝ))*(1+1/(n:ℝ)) ≤ Real.sqrt 2 := by
  have hn' : (5:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 1/(n:ℝ) ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) hn'
  have hpow : (2:ℝ)^(1/(n:ℝ)) ≤ 7/6 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha).trans
    apply le_of_pow_le_pow_left₀ (by decide : 5≠0) (by norm_num : (0:ℝ) ≤ 7/6)
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  have h := mul_le_mul hpow (add_le_add_right ha 1) (by positivity) (by norm_num)
  exact h.trans ((Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num))

end

end Chord1044

open Chord1044

theorem OMA.solution : OMA.R_Erdos1044_erdos_1044_variants_fixed_degree_R1_H2_R1.H3 := by
  intro n hn p hp _ S T h
  have hu : maxBoundaryLength p < ENNReal.ofReal (2*T) :=
    h.trans_le (by simpa [T,one_div] using model n (by omega))
  have op : IsOpen S := isOpen_lt p.continuous.norm continuous_const
  refine ⟨?_,?_,?_⟩
  · intro hcol
    exact hu.not_ge ((ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (model_cap hn) (by norm_num : (0:ℝ) ≤ 2))).trans (collinear hp hcol))
  · intro x hx y hy
    have hh := chord (C:=connectedComponentIn S x) op.connectedComponentIn
      (fun w hw => bound hp w (connectedComponentIn_subset _ _ hw))
      isPreconnected_connectedComponentIn (mem_connectedComponentIn hx) hy
    by_contra! he
    exact hu.not_ge ((ENNReal.ofReal_le_ofReal (by linarith : 2*T ≤ 2*‖y-x‖)).trans
      (hh.trans (cap hx)))
  · intro c r hr hs
    have hc := hs (Metric.mem_closedBall_self hr.le)
    have sub := (convex_closedBall c r).isPreconnected.subset_connectedComponentIn
      (Metric.mem_closedBall_self hr.le) hs
    have hh := disk (C:=connectedComponentIn S c) op.connectedComponentIn
      (fun w hw => bound hp w (connectedComponentIn_subset _ _ hw)) hr sub
    by_contra! he
    exact hu.not_ge ((ENNReal.ofReal_le_ofReal
      (by linarith : 2*T ≤ 2*(2*Real.sqrt (r^2+r^2)))).trans (hh.trans (cap hc)))
