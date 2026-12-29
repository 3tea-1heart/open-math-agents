import OMAReductions.R_finance_skewed_cauchy_diversification_order_R1

-- Credit: @JasonZhu314
-- Source: https://arxiv.org/abs/2505.01739 (Section 4)
-- Source: https://arxiv.org/abs/2612.06573 (Sections 1 and 5)
-- The estimates are described in Left to Solve notes 3244615, 3244740,
-- 3244862, 3244944 and 3244977 on the original problem.
-- Here f includes the factor 2/pi. Thus y^2 f(y) equals (2/pi) h(y)
-- in those notes. None of the four hypotheses involves the weight p.

namespace OMA.R_finance_skewed_cauchy_diversification_order_R1_H3_R1

open MeasureTheory

/-- Regularity, positivity, and one-sided estimates for the normalized density tail. -/
def H1 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    Continuous f ∧ (∀ y, 0 ≤ y → 0 ≤ f y) ∧
      ∀ s y : ℝ, 2 ≤ s → s ≤ y →
        (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2) ≤ y^2 * f y

/-- Monotonicity on short intervals and comparisons across the gaps.
The three comparisons can use barriers of 0.6, 0.85, and 0.975 for h. -/
def H2 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 0 (5/4)) ∧
      MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 2 8) ∧
      (∀ a : ℝ, 1/2 ≤ a → MonotoneOn (fun y : ℝ => (y-a)^2 * f y) (Set.Icc a 8)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 8/9 → 5/4 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 2 → 7/2 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 8 ≤ v → u^2 * f u ≤ v^2 * f v)

/-- A single monotonicity test for the tail. Subtracting the explicit term
permits y^2 f(y) to decrease beyond 5. The correction is continuous at 5. -/
def H3 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    MonotoneOn (fun y : ℝ => y^2 * f y - 2 * (2 / Real.pi)^2 *
      (if 5 ≤ y then 1/y * (1 + Real.log (y/5)) else 1/5)) (Set.Ici 2)

/-- A truncated moment depending on s alone. It can be bounded by comparison
of the truncated absolute first moment with that of a standard Cauchy. -/
def H4 : Prop :=
  ∀ β : ℝ, β ∈ Set.Icc (-1 : ℝ) 1 → ∀ f : ℝ → ℝ,
    (∀ y : ℝ, f y = (2 / Real.pi) *
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * Real.cos (y*t) *
        Real.cos ((2*β / Real.pi)*t*Real.log t)) →
    ∀ s : ℝ, 2 ≤ s →
      let L := (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2)
      let D := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
      0 ≤ ∫ x in (0 : ℝ)..s, f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D)

lemma small_point (f : ℝ → ℝ) (hn : ∀ y, 0 ≤ y → 0 ≤ f y)
    (hb : MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 0 (5/4)) ∧
      MonotoneOn (fun y : ℝ => y^2 * f y) (Set.Icc 2 8) ∧
      (∀ a : ℝ, 1/2 ≤ a → MonotoneOn (fun y : ℝ => (y-a)^2 * f y) (Set.Icc a 8)) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 8/9 → 5/4 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 2 → 7/2 ≤ v → u^2 * f u ≤ v^2 * f v) ∧
      (∀ u v : ℝ, 0 ≤ u → u ≤ 4 → 8 ≤ v → u^2 * f u ≤ v^2 * f v))
    {s p x : ℝ} (hs2 : s ≤ 2) (hp1 : p < 1)
    (hfar : 8*(1-p) < s) (hx : 0 ≤ x) (hxs : x ≤ s) :
    (s-x)*f x*f (x+(s-x)/p)/p^2 ≤ (s-x)*f x*f (x+(s-x)/(1-p))/(1-p)^2 := by
  rcases hxs.eq_or_lt with he | hlt
  · subst x
    simp
  obtain ⟨hlo, hhi, hshift, hfirst, hsecond, hlast⟩ := hb
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < 1-p := sub_pos.mpr hp1
  have hd : 0 < s-x := sub_pos.mpr hlt
  let u := x + (s-x)/p
  let v := x + (s-x)/(1-p)
  have hxu : x < u := lt_add_of_pos_right _ (div_pos hd hp0)
  have hu : 0 < u := lt_of_le_of_lt hx hxu
  have huv : u ≤ v :=
    add_le_add_right (div_le_div_of_nonneg_left hd.le hq0 (by linarith : 1-p ≤ p)) x
  have hv : 0 < v := hu.trans_le huv
  have hcap (a : ℝ) (ha : s ≤ a*p) : u ≤ a := by
    change x + (s-x)/p ≤ a
    rw [← le_sub_iff_add_le', div_le_iff₀ hp0]
    nlinarith only [ha, mul_nonneg hx hq0.le]
  have lift_bound (hab : u^2 * f u ≤ v^2 * f v) :
      (u-x)^2 * f u ≤ (v-x)^2 * f v := by
    have hcross : v * (u-x) ≤ u * (v-x) := by
      nlinarith only [mul_le_mul_of_nonneg_left huv hx]
    have hsquare := pow_le_pow_left₀
      (mul_nonneg hv.le (sub_nonneg.mpr hxu.le)) hcross 2
    refine le_of_mul_le_mul_left ?_ (show 0 < v^2 by positivity)
    calc
      _ = (v * (u-x))^2 * f u := by ring
      _ ≤ (u * (v-x))^2 * f u := mul_le_mul_of_nonneg_right hsquare (hn u hu.le)
      _ = (v-x)^2 * (u^2 * f u) := by ring
      _ ≤ (v-x)^2 * (v^2 * f v) := mul_le_mul_of_nonneg_left hab (sq_nonneg _)
      _ = _ := by ring
  have key : (u-x)^2 * f u ≤ (v-x)^2 * f v := by
    rcases le_total 8 v with hv8 | hv8
    · exact lift_bound (hlast u v hu.le (hcap 4 (by linarith)) hv8)
    rcases le_or_gt (1/2 : ℝ) x with hx2 | hx2
    · exact hshift x hx2 ⟨hxu.le, huv.trans hv8⟩ ⟨hxu.le.trans huv, hv8⟩ huv
    apply lift_bound
    rcases le_or_gt s (4/5) with hs4 | hs4
    · have hu8 : u ≤ 8/9 := hcap _ (by linarith)
      rcases le_total v (5/4) with hv5 | hv5
      · exact hlo ⟨hu.le, huv.trans hv5⟩ ⟨hv.le, hv5⟩ huv
      · exact hfirst u v hu.le hu8 hv5
    · have hv7 : 7/2 ≤ v := by
        change 7/2 ≤ x + (s-x)/(1-p)
        rw [← sub_le_iff_le_add', le_div_iff₀ hq0]
        nlinarith only [hs4, hfar, mul_le_mul_of_nonneg_right hx2.le hp0.le]
      rcases le_total u 2 with hu2 | hu2
      · exact hsecond u v hu.le hu2 hv7
      · exact hhi ⟨hu2, huv.trans hv8⟩ ⟨hu2.trans huv, hv8⟩ huv
  refine le_of_mul_le_mul_left ?_ hd
  calc
    _ = f x * ((u-x)^2 * f u) := by
      dsimp only [u]
      rw [add_sub_cancel_left, div_pow]
      ring
    _ ≤ f x * ((v-x)^2 * f v) := mul_le_mul_of_nonneg_left key (hn x hx)
    _ = _ := by
      dsimp only [v]
      rw [add_sub_cancel_left, div_pow]
      ring

lemma kernel_estimates {s p q x : ℝ} (hs : 0 < s) (hpq : q ≤ p)
    (hq : 0 < q) (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s) :
    (x * ((1 - x/s) / (1 - x/s/2)^3) ≤
      s^2 * (s-x) * x * (s-x/2) / ((s-p*x)^2 * (s-q*x)^2)) ∧
    (s^2 * (s-x)^2 ≤ (s-p*x) * (s-q*x)^3) := by
  have hp : 0 < p := hq.trans_le hpq
  have hdiff : 0 ≤ s - x := sub_nonneg.mpr hxs
  have hmid : 0 < s - x / 2 := by linarith
  have hleft : 0 < s - p * x := by
    nlinarith [mul_le_mul_of_nonneg_left hxs hp.le, mul_pos hq hs]
  have hright : s - x / 2 ≤ s - q * x := by
    nlinarith [mul_le_mul_of_nonneg_right hpq hx]
  have hrightpos : 0 < s - q * x := hmid.trans_le hright
  have hprod : (s - p * x) * (s - q * x) = s * (s - x) + p * q * x^2 := by
    rw [show p = 1 - q by linarith]
    ring
  have hover : (s - p * x) * (s - q * x) ≤ (s - x / 2)^2 := by
    rw [hprod]
    nlinarith [sq_nonneg (p * x - q * x),
      congrArg (fun a : ℝ => (a * x)^2) hsum]
  constructor
  · calc
      _ = s^2 * (s-x) * x * (s-x/2) / ((s-x/2)^2)^2 := by
        rw [show 1 - x/s = (s-x)/s by field_simp,
          show 1 - x/s/2 = (s-x/2)/s by field_simp]
        field_simp
      _ ≤ _ := by
        rw [← mul_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ (by positivity) hover 2)
  · have hlower : s * (s - x) ≤ (s - p * x) * (s - q * x) := by
      rw [hprod]
      exact le_add_of_nonneg_right (by positivity)
    have hsquare : s * (s - x) ≤ (s - q * x)^2 := by
      calc
        _ ≤ (s - x / 2)^2 := by nlinarith [sq_nonneg x]
        _ ≤ _ := pow_le_pow_left₀ hmid.le hright 2
    calc
      _ = (s * (s - x)) * (s * (s - x)) := by ring
      _ ≤ ((s - p * x) * (s - q * x)) * (s - q * x)^2 :=
        mul_le_mul hlower hsquare (by positivity) (by positivity)
      _ = _ := by ring

lemma secant_point {s p q x u v L D F G W : ℝ} (hs : 0 < s) (hq : 0 < q)
    (hpq : q < p) (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s)
    (hu : u = x + (s - x) / p) (hv : v = x + (s - x) / q)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hG : L ≤ v ^ 2 * G)
    (hsec : u ^ 2 * F - v ^ 2 * G ≤ 2 * D * (1 / u - 1 / v))
    (hk : x * W ≤ s ^ 2 * (s - x) * x * (s - x / 2) / ((s - p * x) ^ 2 * (s - q * x) ^ 2))
    (hb : s ^ 2 * (s - x) ^ 2 ≤ (s - p * x) * (s - q * x) ^ 3) :
    (2 * (p - q) / s ^ 2) * (x * W * L - D) ≤ (s - x) * G / q ^ 2 - (s - x) * F / p ^ 2 := by
  let a := s - p * x
  let b := s - q * x
  have hp : 0 < p := hq.trans hpq
  have hdiff := sub_pos.mpr hpq
  have hrem := sub_nonneg.mpr hxs
  have hmid : 0 ≤ s - x / 2 := by linarith
  have ha : 0 < a := by
    have hps : p * x ≤ p * s := mul_le_mul_of_nonneg_left hxs hp.le
    have hlt : p * s < s := mul_lt_of_lt_one_left hs (by linarith : p < 1)
    exact sub_pos.mpr (hps.trans_lt hlt)
  have hab : a ≤ b := by
    dsimp [a, b]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right hpq.le hx) s
  have hbpos : 0 < b := ha.trans_le hab
  have hav : a = q * v := by
    rw [hv, mul_add, mul_div_cancel₀ _ hq.ne']
    dsimp [a]
    linear_combination -x * hsum
  have hbu : b = p * u := by
    rw [hu, mul_add, mul_div_cancel₀ _ hp.ne']
    dsimp [b]
    linear_combination -x * hsum
  have hup : 0 < u := pos_of_mul_pos_right (hbu ▸ hbpos : 0 < p * u) hp.le
  have hvp : 0 < v := pos_of_mul_pos_right (hav ▸ ha : 0 < q * v) hq.le
  have hrec : 1 / u - 1 / v = (p - q) * (s - x) / (a * b) := by
    have hnum : p * a - q * b = (p - q) * (s - x) := by
      dsimp [a, b]
      linear_combination -(p - q) * x * hsum
    calc
      _ = p / b - q / a := by rw [hav, hbu]; field_simp
      _ = (p * a - q * b) / (a * b) := by field_simp
      _ = _ := by rw [hnum]
  let k := s ^ 2 * (s - x) * x * (s - x / 2) / (a ^ 2 * b ^ 2)
  let c := 2 * (p - q) / s ^ 2
  have hk0 : 0 ≤ k := by dsimp [k]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcoef : (s - x) / a ^ 2 - (s - x) / b ^ 2 = c * k := by
    have hsq : b ^ 2 - a ^ 2 = 2 * (p - q) * x * (s - x / 2) := by
      dsimp [a, b]
      linear_combination -(p - q) * x ^ 2 * hsum
    calc
      _ = (s - x) * (b ^ 2 - a ^ 2) / (a ^ 2 * b ^ 2) := by field_simp
      _ = _ := by rw [hsq]; dsimp [c, k]; field_simp
  have hmain : c * (x * W * L) ≤ ((s - x) / a ^ 2 - (s - x) / b ^ 2) * (v ^ 2 * G) := by
    rw [hcoef, mul_assoc c]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hk hL).trans (mul_le_mul_of_nonneg_left hG hk0)) hc
  have herr : (s - x) / b ^ 2 * (u ^ 2 * F - v ^ 2 * G) ≤ c * D := by
    have hscale : s ^ 2 * (s - x) ^ 2 / (a * b ^ 3) ≤ 1 :=
      (div_le_one (by positivity : 0 < a * b ^ 3)).mpr hb
    calc
      _ ≤ (s - x) / b ^ 2 * (2 * D * (1 / u - 1 / v)) :=
        mul_le_mul_of_nonneg_left hsec (by positivity)
      _ = c * D * (s ^ 2 * (s - x) ^ 2 / (a * b ^ 3)) := by
        rw [hrec]
        dsimp [c]
        field_simp
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hc hD) hscale
  have hg : (s - x) * G / q ^ 2 = (s - x) / a ^ 2 * (v ^ 2 * G) := by
    rw [hav]
    field_simp
  have hf : (s - x) * F / p ^ 2 = (s - x) / b ^ 2 * (u ^ 2 * F) := by
    rw [hbu]
    field_simp
  rw [hg, hf, mul_sub]
  exact (sub_le_sub hmain herr).trans_eq (by ring)

lemma response_integrable {f : ℝ → ℝ} (hc : Continuous f) (s r : ℝ) :
    IntervalIntegrable (fun x => (s-x)*f x*f (x+(s-x)/r)/r^2) volume 0 s := by
  apply Continuous.intervalIntegrable
  exact (((continuous_const.sub continuous_id).mul hc).mul
    (hc.comp (continuous_id.add ((continuous_const.sub continuous_id).div_const r)))).div_const _

lemma log_chord {a b s : ℝ} (hb : 0 < b) (hba : b ≤ a) (hs : 0 < s)
    (hmid : 1 ≤ s * (a+b)) :
    a*(1+Real.log (1/(5*a))) - b*(1+Real.log (1/(5*b))) ≤
      (a-b)*(1+Real.log (s/5)) := by
  have ha : 0 < a := hb.trans_le hba
  have h₁ : Real.log (1/(5*a)) - Real.log (s/5) ≤ b/a := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (1/(5*a))/(s/5) = 1/(s*a) by field_simp]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    linarith
  have h₂ : Real.log (1/(5*a)) - Real.log (1/(5*b)) ≤ b/a - 1 := by
    rw [← Real.log_div (by positivity) (by positivity),
      show (1/(5*a))/(1/(5*b)) = b/a by field_simp]
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hzero : (a-b)*(b/a) + b*(b/a - 1) = 0 := by
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hba),
    mul_le_mul_of_nonneg_left h₂ hb.le, hzero]

lemma log_cross {a b s : ℝ} (hb : 0 < b) (hba : b ≤ 1/5) (ha : 1/5 ≤ a)
    (hs : 0 < s) (hmid : 1 ≤ s * (a+b)) :
    1/5 - b*(1+Real.log (1/(5*b))) ≤ (a-b)*(if s ≤ 5 then s/5 else 1 + Real.log (s/5)) := by
  have hab : 0 < a + b := pos_of_mul_pos_right (zero_lt_one.trans_le hmid) hs.le
  have hdiff : 0 ≤ a - b := sub_nonneg.mpr (hba.trans ha)
  split_ifs with h
  · have hlog : 2 - 5*b ≤ 1 + Real.log (1/(5*b)) := by
      rw [one_div, Real.log_inv]
      linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 5*b)]
    have hbound : 2/5 ≤ (a+b) * (1 + Real.log (1/(5*b))) := by
      calc
        _ ≤ (1/5+b) * (2-5*b) := by
          linarith only [mul_nonneg hb.le (sub_nonneg.mpr hba)]
        _ ≤ (a+b) * (2-5*b) := mul_le_mul_of_nonneg_right
          (add_le_add_left ha b) (by linarith only [hba])
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hab.le
    apply le_of_mul_le_mul_left _ hab
    linarith only [mul_le_mul_of_nonneg_left hbound hb.le,
      mul_le_mul_of_nonneg_left hmid hdiff]
  · have hlogb : 0 ≤ Real.log (1/(5*b)) :=
      Real.log_nonneg ((one_le_div (by positivity : 0 < 5*b)).mpr (by linarith only [hba]))
    have hlogs : 0 ≤ Real.log (s/5) := Real.log_nonneg (by linarith only [h])
    linarith only [ha, mul_nonneg hb.le hlogb, mul_nonneg hdiff hlogs]

lemma tail_secant {f : ℝ → ℝ}
    (ht : MonotoneOn (fun y : ℝ => y^2 * f y - 2 * (2 / Real.pi)^2 *
      (if 5 ≤ y then 1/y * (1 + Real.log (y/5)) else 1/5)) (Set.Ici 2))
    {s u v : ℝ} (hs : 2 ≤ s) (hu : s ≤ u) (huv : u ≤ v) (hmid : 1 ≤ s/v + s/u) :
    let D := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
    u^2 * f u - v^2 * f v ≤ 2 * D * (1/u - 1/v) := by
  let R : ℝ := if s ≤ 5 then s/5 else 1 + Real.log (s/5)
  have hs0 : 0 < s := by linarith
  have hu0 := hs0.trans_le hu
  have hv0 := hu0.trans_le huv
  have hab := one_div_le_one_div_of_le hu0 huv
  have hmid' : 1 ≤ s * (1/u + 1/v) := by
    rw [mul_add, mul_one_div, mul_one_div, add_comm]
    exact hmid
  have hlog (y : ℝ) (hy : 0 < y) : 1/(5*(1/y)) = y/5 := by
    field_simp
  have hR : 1 + Real.log (s/5) ≤ R := by
    dsimp only [R]
    split
    · linarith [Real.log_le_sub_one_of_pos (show 0 < s/5 by positivity)]
    · exact le_rfl
  have hbound :
      (if 5 ≤ u then 1/u * (1 + Real.log (u/5)) else 1/5) -
      (if 5 ≤ v then 1/v * (1 + Real.log (v/5)) else 1/5) ≤ (1/u - 1/v)*R := by
    by_cases h : 5 ≤ u
    · rw [if_pos h, if_pos (h.trans huv)]
      have b := log_chord (one_div_pos.mpr hv0) hab hs0 hmid'
      rw [hlog u hu0, hlog v hv0] at b
      exact b.trans (mul_le_mul_of_nonneg_left hR (sub_nonneg.mpr hab))
    rw [if_neg h]
    by_cases h' : 5 ≤ v
    · rw [if_pos h']
      have b := log_cross (one_div_pos.mpr hv0)
        (one_div_le_one_div_of_le (by norm_num) h')
        (one_div_le_one_div_of_le hu0 (le_of_not_ge h)) hs0 hmid'
      rw [hlog v hv0] at b
      exact b
    rw [if_neg h', sub_self]
    have hR0 : 0 ≤ R := by
      rw [show R = s/5 from if_pos (by linarith)]
      positivity
    exact mul_nonneg (sub_nonneg.mpr hab) hR0
  have b := ht (show 2 ≤ u from hs.trans hu) (show 2 ≤ v from (hs.trans hu).trans huv) huv
  dsimp only at b ⊢
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 2*(2/Real.pi)^2 by positivity)).trans_eq ?_)
  · linarith only [b]
  · unfold R
    ring

lemma inverse_points {s p q x : ℝ} (hs : 0 < s) (hq : 0 < q) (hpq : q < p)
    (hsum : p + q = 1) (hx : 0 ≤ x) (hxs : x ≤ s) :
    let u := x + (s-x)/p
    let v := x + (s-x)/q
    s ≤ u ∧ u ≤ v ∧ 1 ≤ s/v + s/u := by
  have hp := hq.trans hpq
  have hxp : s - x ≤ (s-x)/p := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right (sub_nonneg.mpr hxs) (by linarith))
  have hu : s ≤ x + (s-x)/p := by linarith
  have huv : x + (s-x)/p ≤ x + (s-x)/q :=
    add_le_add_right (div_le_div_of_nonneg_left (sub_nonneg.mpr hxs) hq hpq.le) _
  have lower (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) (hy : 0 < x + (s-x)/r) :
      r ≤ s / (x + (s-x)/r) := by
    rw [le_div_iff₀ hy, mul_add, mul_div_cancel₀ _ hr.ne']
    linarith [mul_le_of_le_one_left hx hr1]
  exact ⟨hu, huv, by
    have h1 := lower q hq (by linarith) (hs.trans_le (hu.trans huv))
    have h2 := lower p hp (by linarith) (hs.trans_le hu)
    linarith⟩

lemma integrate_gap (f : ℝ → ℝ) (hc : Continuous f)
    {s p q L D : ℝ} (hs : 0 < s) (hpq : q < p)
    (hm : 0 ≤ ∫ x in (0 : ℝ)..s, f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D))
    (hpt : ∀ x ∈ Set.Icc 0 s,
      (2*(p-q)/s^2) * (f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D)) ≤
        (s-x)*f x*f (x+(s-x)/q)/q^2 - (s-x)*f x*f (x+(s-x)/p)/p^2) :
    (∫ x in (0 : ℝ)..s, (s-x)*f x*f (x+(s-x)/p)/p^2) ≤
      ∫ x in (0 : ℝ)..s, (s-x)*f x*f (x+(s-x)/q)/q^2 := by
  have hw : ContinuousOn (fun x : ℝ => (1 - x/s) / (1 - x/s/2)^3) (Set.Icc 0 s) := by
    refine ContinuousOn.div (continuous_const.sub (continuous_id.div_const s)).continuousOn
      (((continuous_const.sub ((continuous_id.div_const s).div_const 2)).pow 3).continuousOn) ?_
    intro x hx
    have h := (div_le_one hs).mpr hx.2
    exact pow_ne_zero 3 (by change 1 - x/s/2 ≠ 0; linarith)
  have hwt : ContinuousOn (fun x : ℝ =>
      (2*(p-q)/s^2) * (f x * (x * ((1 - x/s) / (1 - x/s/2)^3) * L - D))) (Set.Icc 0 s) :=
    continuousOn_const.mul (hc.continuousOn.mul
      (((continuousOn_id.mul hw).mul continuousOn_const).sub continuousOn_const))
  have b := intervalIntegral.integral_mono_on hs.le
    (hwt.intervalIntegrable_of_Icc hs.le) ((response_integrable hc s q).sub (response_integrable hc s p)) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (response_integrable hc s q) (response_integrable hc s p)] at b
  exact sub_nonneg.mp ((mul_nonneg
    (div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hpq.le)) (sq_nonneg s)) hm).trans b)

theorem main : H1 → H2 → H3 → H4 → OMA.R_finance_skewed_cauchy_diversification_order_R1.H3 := by
  intro regular barriers secants moment β hβ s hs f A hf hA p hp hregion
  obtain ⟨hc, hn, lower⟩ := regular β hβ f hf
  have hp0 : 0 < p := by linarith [hp.1]
  have hq : 0 < 1 - p := sub_pos.mpr hp.2
  have hpq : 1 - p < p := by linarith [hp.1]
  have hsum : p + (1 - p) = 1 := by ring
  rw [hA p hp0, hA (1-p) hq]
  by_cases hlarge : 2 ≤ s
  · let L : ℝ := (2 / Real.pi) * (if s < 3 then 3/5 else if s < 4 then 4/5 else 1-2/s^2)
    let D : ℝ := (2 / Real.pi)^2 * (if s ≤ 5 then s/5 else 1 + Real.log (s/5))
    have hL : 0 ≤ L := by
      dsimp only [L]
      apply mul_nonneg (by positivity)
      split
      · norm_num
      split
      · norm_num
      exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < s^2)).mpr (by nlinarith))
    have hD : 0 ≤ D := by
      dsimp only [D]
      apply mul_nonneg (sq_nonneg _)
      split
      · positivity
      · exact add_nonneg zero_le_one (Real.log_nonneg (by linarith))
    apply integrate_gap f hc (L := L) (D := D) hs hpq (moment β hβ f hf s hlarge)
    intro x hx
    obtain ⟨hu, huv, hmid⟩ := inverse_points hs hq hpq hsum hx.1 hx.2
    obtain ⟨hk, hb⟩ := kernel_estimates hs hpq.le hq hsum hx.1 hx.2
    have hsec := tail_secant (secants β hβ f hf) hlarge hu huv hmid
    have hG := lower s _ hlarge (hu.trans huv)
    have hraw := secant_point hs hq hpq hsum hx.1 hx.2 rfl rfl hL hD hG hsec hk hb
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hraw (hn x hx.1)).trans_eq ?_)
    · ring
    · ring
  · apply intervalIntegral.integral_mono_on hs.le (response_integrable hc s p)
      (response_integrable hc s (1-p))
    intro x hx
    exact small_point f hn (barriers β hβ f hf) (le_of_not_ge hlarge) hp.2
      (hregion.resolve_left hlarge) hx.1 hx.2

end OMA.R_finance_skewed_cauchy_diversification_order_R1_H3_R1
