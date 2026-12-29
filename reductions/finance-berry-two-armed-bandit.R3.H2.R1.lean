import OMAReductions.R_finance_berry_two_armed_bandit_R3
import Mathlib

-- Credit: @Magicalliuning (Liuning Peng), with OpenAI Codex.
-- Source: https://www.dpmms.cam.ac.uk/~rrw1/research/unsolved.html
-- Uses the R3 exchange identity (JasonZhu314, after TommyMaHaoKun).
namespace OMA.R_finance_berry_two_armed_bandit_R3_H2_R1

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R3 (symmetric_exchange monotone_gap swap_gap)

lemma linear_avg (a b x r : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / (a+b) * (x - r * (b / (a+1+b))) +
      (1-a/(a+b)) * (x - r * ((b+1) / (a+(b+1)))) =
        x - r * (b / (a+b)) := by
  rw [show a+1+b = a+(b+1) by ring]
  field_simp
  ring

lemma chord_step {a b x r k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (h : r * (b+k) ≤ x * (a+b+k)) :
    0 ≤ x - r * (b/(a+b)) := by
  rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < a+b+k by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ a+b by positivity),
    show 0 ≤ r*a*k by positivity]

theorem chord (n : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r * (b+n) ≤ d/(c+d) * (a+b+n)) :
    pullFirst n a b c d - pullSecond n a b c d ≤ d/(c+d) - r*(b/(a+b)) := by
  induction n generalizing a b with
  | zero =>
    simp only [pullFirst, pullSecond, value, add_zero, mul_one, mul_zero]
    have h₁ : a/(a+b) + b/(a+b) = 1 := by field_simp
    have h₂ : c/(c+d) + d/(c+d) = 1 := by field_simp
    nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hr1 (show 0 ≤ b/(a+b) by positivity)]
  | succ n ih =>
    rw [Nat.cast_succ] at h
    have hs : r * (b+n) ≤ d/(c+d) * (a+1+b+n) := by
      rw [show a+1+b+(n : ℝ) = a+b+(n+1 : ℝ) by ring]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hr) h
    have hf : r * (b+1+n) ≤ d/(c+d) * (a+(b+1)+n) := by
      rwa [show b+1+(n : ℝ) = b+(n+1 : ℝ) by ring,
        show a+(b+1)+(n : ℝ) = a+b+(n+1 : ℝ) by ring]
    rw [symmetric_exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    have hv : 0 ≤ 1-c/(c+d) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    have hu : 0 ≤ 1-a/(a+b) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    refine le_trans (sub_le_self _ (by positivity)) ?_
    rw [← linear_avg a b (d/(c+d)) r ha hb]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (max_le (ih _ _ (by positivity) hb hs)
        (chord_step (by positivity) hb (by positivity) hr hs)) (by positivity))
      (mul_le_mul_of_nonneg_left (max_le (ih _ _ ha (by positivity) hf)
        (chord_step ha (by positivity) (by positivity) hr hf)) hu)

lemma compl_prob (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    1-x/(x+y) = y/(x+y) := by field_simp; ring

lemma cap (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    max (pullFirst n a b c d - pullSecond n a b c d) 0 ≤
      d/(c+d) - (d/(c+d))*(b/(a+b)) := by
  have hr : d/(c+d) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h : d/(c+d) * (b+n) ≤ d/(c+d) * (a+b+n) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine max_le (chord n a b c d _ ha hb hc hd (by positivity) hr h) ?_
  rw [← mul_one_sub]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))

lemma lower (n : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) :
    d/(c+d) - (1 + n*(c/(c+d))) * (b/(a+b)) ≤
      pullFirst n a b c d - pullSecond n a b c d := by
  induction n generalizing a b with
  | zero =>
    simp only [pullFirst, pullSecond, value, Nat.cast_zero, zero_mul, add_zero,
      mul_one, mul_zero, one_mul]
    linarith [compl_prob a b ha hb, compl_prob c d hc hd]
  | succ n ih =>
    rw [symmetric_exchange n a b c d (by positivity) (by positivity)]
    dsimp only
    have hu : 0 ≤ 1-a/(a+b) := by rw [compl_prob _ _ ha hb]; positivity
    have hv : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
    have lhs := add_le_add
      (mul_le_mul_of_nonneg_left
        ((ih (a+1) b (by positivity) hb).trans (le_max_left _ 0))
        (show 0 ≤ a/(a+b) by positivity))
      (mul_le_mul_of_nonneg_left
        ((ih a (b+1) ha (by positivity)).trans (le_max_left _ 0)) hu)
    have rhs := add_le_add
      (mul_le_mul_of_nonneg_left (cap n (c+1) d a b (by positivity) hd ha hb)
        (show 0 ≤ c/(c+d) by positivity))
      (mul_le_mul_of_nonneg_left (cap n c (d+1) a b hc (by positivity) ha hb) hv)
    rw [linear_avg _ _ _ _ ha hb] at lhs
    rw [linear_avg _ _ _ _ hc hd] at rhs
    refine le_trans (le_of_eq ?_) (sub_le_sub lhs rhs)
    rw [Nat.cast_succ, ← compl_prob c d hc hd]
    ring

lemma scaled_failure (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    b/(a+1+b) = b/(a+b) * ((a+b)/(a+b+1)) := by
  rw [show a+1+b = a+b+1 by ring]
  field_simp

theorem margin (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (prev : pullSecond k a b c d ≤ pullFirst k a b c d) :
    c/(c+d) * (d/(c+d)) * (r*((c+d)/(c+d+1)) -
      (1+k*(c/(c+d)))*((a+b)/(a+b+1))) ≤
      pullFirst (k+1) a b c d - pullSecond (k+1) a b c d := by
  have hprev := monotone_gap k c (d+1) c d a b hc hd ha hb le_rfl (by linarith)
  rw [swap_gap k c d a b] at hprev
  have hstop : pullFirst k c (d+1) a b - pullSecond k c (d+1) a b ≤ 0 := by linarith
  have hlo := lower k (a+1) b c d (by positivity) hb hc hd
  have hup := chord k (c+1) d a b r (by positivity) hd ha hb hr hr1
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have hue := chord_step (a := c+1) (b := d) (x := b/(a+b)) (k := (k : ℝ))
    (by positivity) hd (by positivity) hr
    (by rwa [show c+1+d+(k : ℝ) = c+d+1+k by ring])
  have eb : b/(a+b) = d/(c+d) := by
    rw [← compl_prob _ _ ha hb, ← compl_prob _ _ hc hd, he]
  rw [symmetric_exchange k a b c d (by positivity) (by positivity)]
  dsimp only
  rw [max_eq_right hstop, mul_zero, add_zero, he]
  have hp : 0 ≤ c/(c+d) := by positivity
  have hf : 0 ≤ 1-c/(c+d) := by rw [compl_prob _ _ hc hd]; positivity
  refine le_trans (le_of_eq ?_) (sub_le_sub
    ((mul_le_mul_of_nonneg_left (hlo.trans (le_max_left _ 0)) hp).trans
      (le_add_of_nonneg_right (by positivity)))
    (mul_le_mul_of_nonneg_left (max_le hup hue) hp))
  rw [scaled_failure _ _ ha hb, scaled_failure _ _ hc hd, eb]
  ring

lemma extend_back {k a b x r : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    (hx : 0 ≤ x) (h : r*(b+(k+1)) ≤ x*(a+b+(k+1))) :
    r*(b+k) ≤ x*(a+b+k) := by
  rcases le_total x r with hxr | hxr
  · linarith
  · exact (mul_le_mul_of_nonneg_right hxr (by positivity)).trans
      (mul_le_mul_of_nonneg_left (by linarith) hx)

theorem region (k : ℕ) (a b c d r : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (h : r*(d+k) ≤ b/(a+b)*(c+d+1+k))
    (hs : (1+k*(c/(c+d)))*((a+b)/(a+b+1)) ≤ r*((c+d)/(c+d+1))) :
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d := by
  induction k with
  | zero =>
    have prev : pullSecond 0 a b c d ≤ pullFirst 0 a b c d := by
      simpa only [pullFirst, pullSecond, value, mul_zero, add_zero, mul_one] using he.ge
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (margin 0 a b c d r ha hb hc hd he hr hr1 h prev))
  | succ k ih =>
    have h' := h
    rw [Nat.cast_succ] at h'
    have z := extend_back (a := c+1) (b := d) (k := (k : ℝ)) (x := b/(a+b))
      (by positivity) hd (by positivity) (by positivity)
      (by rwa [show c+1+d = c+d+1 by ring])
    rw [show c+1+d = c+d+1 by ring] at z
    have hprev := ih z (by
      rw [Nat.cast_succ] at hs
      refine le_trans ?_ hs
      exact mul_le_mul_of_nonneg_right (by linarith [show 0 < c/(c+d) by positivity])
        (by positivity))
    exact sub_nonneg.mp (le_trans (mul_nonneg (by positivity) (sub_nonneg.mpr hs))
      (margin _ a b c d r ha hb hc hd he hr hr1 h hprev))

/-- When one initial success keeps the observed arm above the prior mean
for all remaining observations, failure weight one is admissible. -/
lemma unit_weight (k : ℕ) (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (he : a/(a+b) = c/(c+d))
    (hl : ((k : ℝ)+1)*(c/(c+d)) ≤ 1) :
    (1 : ℝ)*(d+k) ≤ b/(a+b)*(c+d+1+k) := by
  rw [← compl_prob a b ha hb, he]
  have hm := div_mul_cancel₀ c (show c+d ≠ 0 by positivity)
  linarith

/-- The two residual regions have different posterior geometry.
The strict bounds below are necessary at a counterexample. -/
def H1 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b) = c/(c+d) → a+b < c+d → c+d+4 < a+b+((k : ℝ)+1) →
    (c+d)/(c+d+((k : ℝ)+1)) < ((k : ℝ)+1)*(a+b)/(a+b+1) →
    ((k : ℝ)+1)*(c/(c+d)) ≤ 1 →
    (c+d)/(c+d+1) < (1+k*(c/(c+d)))*((a+b)/(a+b+1)) →
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d

def H2 : Prop :=
  ∀ (k : ℕ) (a b c d : ℝ), 0 < a → 0 < b → 0 < c → 0 < d →
    a/(a+b) = c/(c+d) → a+b < c+d → c+d+4 < a+b+((k : ℝ)+1) →
    (c+d)/(c+d+((k : ℝ)+1)) < ((k : ℝ)+1)*(a+b)/(a+b+1) →
    1 < ((k : ℝ)+1)*(c/(c+d)) →
    (b/(a+b)*(c+d+1+k)/(d+k))*((c+d)/(c+d+1)) <
      (1+k*(c/(c+d)))*((a+b)/(a+b+1)) →
    pullSecond (k+1) a b c d ≤ pullFirst (k+1) a b c d

theorem main : H1 → H2 → OMA.R_finance_berry_two_armed_bandit_R3.H2 := by
  intro low high n a b c d ha hb hc hd he hs ht hui
  cases n with
  | zero => simp only [Nat.cast_zero] at ht; linarith
  | succ k =>
    rw [Nat.cast_succ] at ht hui
    rcases le_or_gt (((k : ℝ)+1)*(c/(c+d))) 1 with hp | hp
    · rcases lt_or_ge ((c+d)/(c+d+1)) ((1+k*(c/(c+d)))*((a+b)/(a+b+1))) with hw | hw
      · exact low k a b c d ha hb hc hd he hs ht hui hp hw
      exact region k a b c d 1 ha hb hc hd he (by norm_num) le_rfl
        (unit_weight k a b c d ha hb hc hd he hp) (by rwa [one_mul])
    · let r := b/(a+b)*(c+d+1+k)/(d+k)
      have hr1 : r ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        rw [← compl_prob a b ha hb, he]
        have hm := div_mul_cancel₀ c (show c+d ≠ 0 by positivity)
        linarith
      rcases lt_or_ge (r*((c+d)/(c+d+1))) ((1+k*(c/(c+d)))*((a+b)/(a+b+1))) with hw | hw
      · exact high k a b c d ha hb hc hd he hs ht hui hp hw
      exact region k a b c d r ha hb hc hd he (by unfold r; positivity) hr1
        (div_mul_cancel₀ _ (show d+(k : ℝ) ≠ 0 by positivity)).le hw

end OMA.R_finance_berry_two_armed_bandit_R3_H2_R1
