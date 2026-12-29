import OMAReductions.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

-- Credit: @bigdegenenergy
namespace BerryShortHorizon

noncomputable def upper (p t : ℝ) : ℝ := p + (1 - p) / (t + 1)
noncomputable def lower (p t : ℝ) : ℝ := p - p / (t + 1)

noncomputable def gain (p r q : ℝ) : ℝ :=
  p * max (upper p r - q) 0 + (1 - p) * max (lower p r - q) 0

noncomputable def diff (p r q t : ℝ) : ℝ :=
  gain p r q - gain q t p

lemma weighted_post (p q r : ℝ) (hr : 0 < r) :
    p * (upper p r - q) + (1 - p) * (lower p r - q) = p - q := by
  unfold upper lower
  field_simp
  <;> ring

lemma gain_ge_mean {p q r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 < r) :
    p - q ≤ gain p r q := by
  unfold gain
  rw [← weighted_post p q r hr]
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hp'))

lemma gain_ge_success {p q r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    p * (upper p r - q) ≤ gain p r q := by
  unfold gain
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hp).trans
    (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hp') (le_max_right _ _)))

lemma one (p r q t : ℝ) (hp : 0 < p) (hp' : p < 1)
    (hr : 1 < r) (hq' : q < 1) (hm : p ≤ q) (hrt : r ≤ t) (tie : diff p r q t = 0) :
    0 ≤ p * diff (upper p (r - 1)) r q t + q * diff p r (upper q t) (t + 1) := by
  let P := upper p r
  let Q := upper q t
  let C := upper p (r - 1)
  have hr0 : 0 < r := by linarith
  have ht : 0 < t := hr0.trans_le hrt
  have hq := hp.trans_le hm
  have hQ : q < Q := by
    dsimp [Q, upper]
    exact lt_add_of_pos_right _ (div_pos (sub_pos.mpr hq') (by positivity))
  have hQp := hm.trans_lt hQ
  have hQ' : Q < 1 := by
    dsimp [Q, upper]
    have h := (div_lt_iff₀ (show 0 < t + 1 by positivity)).mpr
      (show 1 - q < (1 - q) * (t + 1) by nlinarith [mul_pos (sub_pos.mpr hq') ht])
    linarith
  have hC' : C < 1 := by
    dsimp [C, upper]
    rw [show r - 1 + 1 = r by ring]
    have h := (div_lt_iff₀ hr0).mpr
      (show 1 - p < (1 - p) * r by nlinarith [mul_pos (sub_pos.mpr hp') (sub_pos.mpr hr)])
    linarith
  have hlow : lower p r ≤ q := by
    unfold lower
    linarith [div_nonneg hp.le (show 0 ≤ r + 1 by positivity)]
  have hPq : q < P := by
    by_contra! hh
    have hzero : gain p r q = 0 := by
      change p * max (P - q) 0 + (1 - p) * max (lower p r - q) 0 = 0
      simp [max_eq_right (sub_nonpos.mpr hh),
        max_eq_right (sub_nonpos.mpr hlow)]
    have hpos := (mul_pos hq (sub_pos.mpr hQp)).trans_le
      (gain_ge_success (q := p) (r := t) hq.le hq'.le)
    unfold diff at tie
    linarith
  have hbalance :
      p * (P - q) = q * (Q - p) + (1 - q) * max (lower q t - p) 0 := by
    unfold diff gain at tie
    rw [max_eq_left (sub_nonneg.mpr hPq.le), max_eq_right (sub_nonpos.mpr hlow),
      mul_zero, add_zero, max_eq_left (sub_nonneg.mpr hQp.le)] at tie
    exact sub_eq_zero.mp tie
  have hu : (1 - p) / (r + 1) ≤ (1 - p) / r :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hp'.le) hr0 (by linarith)
  have hv : (1 - q) / (t + 1) ≤ (1 - p) / r :=
    (div_le_div_of_nonneg_right (by linarith : 1 - q ≤ 1 - p)
      (show 0 ≤ t + 1 by positivity)).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr hp'.le) hr0 (by linarith))
  have hCq : Q ≤ C := by
    have hnon := mul_nonneg (sub_nonneg.mpr hq'.le) (le_max_right (lower q t - p) 0)
    have hpu := mul_le_mul_of_nonneg_left hu hp.le
    have hqv := mul_le_mul_of_nonneg_left hv hq.le
    have hpv := mul_le_mul_of_nonneg_left (sub_nonneg.mpr hm)
      (div_nonneg (sub_nonneg.mpr hq'.le) (show 0 ≤ t + 1 by positivity))
    by_contra! hbad
    have hneg := mul_neg_of_pos_of_neg (add_pos hp hq) (sub_neg.mpr hbad)
    dsimp [C, Q, P, upper] at hneg hbalance
    rw [show r - 1 + 1 = r by ring] at hneg
    nlinarith only [hnon, hbalance, hpu, hqv, hpv, hneg]
  have hC := hq.le.trans (hQ.le.trans hCq)
  have hgain0 : gain q t C = 0 := by
    have hq0 : lower q t ≤ C := by
      unfold lower
      linarith [div_nonneg hq.le (show 0 ≤ t + 1 by positivity)]
    change q * max (Q - C) 0 + (1 - q) * max (lower q t - C) 0 = 0
    simp [max_eq_right (sub_nonpos.mpr hCq), max_eq_right (sub_nonpos.mpr hq0)]
  have hA : 0 ≤ gain p r Q := by
    unfold gain
    exact add_nonneg (mul_nonneg hp.le (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr hp'.le) (le_max_right _ _))
  change 0 ≤ p * diff C r q t + q * diff p r Q (t + 1)
  unfold diff
  rw [hgain0, sub_zero]
  by_cases hf : p ≤ lower Q (t + 1)
  · have h1 : C - q ≤ gain C r q := by
      exact gain_ge_mean hC hC'.le hr0
    have h2 : gain Q (t + 1) p = Q - p := by
      have hupper : p ≤ upper Q (t + 1) := by
        unfold lower at hf
        unfold upper
        linarith [div_nonneg (sub_nonneg.mpr hQ'.le) (show 0 ≤ t + 1 + 1 by positivity),
          div_nonneg (show 0 ≤ Q from hq.le.trans hQ.le) (show 0 ≤ t + 1 + 1 by positivity)]
      unfold gain
      rw [max_eq_left (sub_nonneg.mpr hupper), max_eq_left (sub_nonneg.mpr hf)]
      exact weighted_post _ _ _ (by positivity)
    have h3 : q * (Q - p) ≤ p * (C - q) := by
      have hnon := mul_nonneg (sub_nonneg.mpr hq'.le) (le_max_right (lower q t - p) 0)
      have hPC : P ≤ C := by
        dsimp [P, C, upper]
        rw [show r - 1 + 1 = r by ring]
        exact add_le_add_right hu p
      nlinarith only [hbalance, hnon, mul_le_mul_of_nonneg_left hPC hp.le]
    rw [h2]
    nlinarith only [h3, mul_le_mul_of_nonneg_left h1 hp.le, mul_nonneg hq.le hA]
  · have hV : q * ((1 - Q) / (t + 1 + 1)) ≤ p * ((1 - p) / (r + 1)) := by
      have hh : (1 - Q) / (t + 1 + 1) ≤ (1 - q) / (t + 1) :=
        (div_le_div_of_nonneg_right (by linarith : 1 - Q ≤ 1 - q)
          (show 0 ≤ t + 1 + 1 by positivity)).trans
          (div_le_div_of_nonneg_left (sub_nonneg.mpr hq'.le)
            (show 0 < t + 1 by positivity) (by linarith))
      have hnon := mul_nonneg (sub_nonneg.mpr hq'.le) (le_max_right (lower q t - p) 0)
      have hdiff := mul_nonneg (add_nonneg hp.le hq.le) (sub_nonneg.mpr hm)
      dsimp [P, Q, upper] at hbalance
      nlinarith only [hbalance, hnon, hdiff, mul_le_mul_of_nonneg_left hh hq.le]
    have hgap : q * (Q - p) ≤ p * (P - q) := by
      linarith only [hbalance, mul_nonneg (sub_nonneg.mpr hq'.le) (le_max_right (lower q t - p) 0)]
    have hsum :
        q * (upper Q (t + 1) - p) ≤ p * (upper C r - q) := by
      have he : upper C r = P + (1 - p) / (r + 1) := by
        dsimp [C, P, upper]
        rw [show r - 1 + 1 = r by ring]
        field_simp
        <;> ring
      rw [he]
      unfold upper
      nlinarith only [hgap, hV]
    have hf' : lower Q (t + 1) - p ≤ 0 := sub_nonpos.mpr (le_of_not_ge hf)
    have hup : p ≤ upper Q (t + 1) := by
      unfold upper
      linarith [div_nonneg (sub_nonneg.mpr hQ'.le) (show 0 ≤ t + 1 + 1 by positivity)]
    have hterm : gain Q (t + 1) p = Q * (upper Q (t + 1) - p) := by
      simp [gain, max_eq_left (sub_nonneg.mpr hup), max_eq_right hf']
    have hpc : 0 ≤ p * (upper C r - q) := by
      unfold upper
      apply mul_nonneg hp.le
      linarith [div_nonneg (sub_nonneg.mpr hC'.le) (show 0 ≤ r + 1 by positivity)]
    have hfirst : C * (upper C r - q) ≤ gain C r q := gain_ge_success hC hC'.le
    rw [hterm]
    nlinarith only [mul_le_mul_of_nonneg_left hsum (hq.le.trans hQ.le),
      mul_le_mul_of_nonneg_right hCq hpc, mul_le_mul_of_nonneg_left hfirst hp.le,
      mul_nonneg hq.le hA]

end BerryShortHorizon
namespace BerryShortHorizon

open OMA.S_finance_berry_two_armed_bandit
open OMA.R_finance_berry_two_armed_bandit_R1_H1_R1 (exchange)

noncomputable def gap (n : ℕ) (a b c d : ℝ) : ℝ :=
  pullFirst n a b c d - pullSecond n a b c d

lemma gap_zero (a b c d : ℝ) :
    gap 0 a b c d = a / (a + b) - c / (c + d) := by
  simp [gap, pullFirst, pullSecond, value]

lemma upper_mean (a b : ℝ) (h : 0 < a + b) :
    upper (a / (a + b)) (a + b) = (a + 1) / (a + 1 + b) := by
  unfold upper
  rw [show a + 1 + b = a + b + 1 by ring]
  field_simp
  <;> ring

lemma lower_mean (a b : ℝ) (h : 0 < a + b) :
    lower (a / (a + b)) (a + b) = a / (a + (b + 1)) := by
  unfold lower
  rw [show a + (b + 1) = a + b + 1 by ring]
  field_simp
  <;> ring

lemma complement_mean (a b : ℝ) (h : 0 < a + b) :
    b / (a + b) = 1 - a / (a + b) := by
  field_simp
  <;> ring

lemma gap_one (a b c d : ℝ) (ha : 0 < a + b) (hc : 0 < c + d) :
    gap 1 a b c d = diff (a / (a + b)) (a + b) (c / (c + d)) (c + d) := by
  unfold gap
  rw [exchange 0 a b c d ha hc]
  have hz (a b c d : ℝ) : pullFirst 0 a b c d - pullSecond 0 a b c d =
      a / (a + b) - c / (c + d) := gap_zero a b c d
  simp only [hz, diff, gain, upper_mean a b ha, upper_mean c d hc,
    lower_mean a b ha, lower_mean c d hc, complement_mean a b ha, complement_mean c d hc]
  ring_nf

lemma H1_short (n : ℕ) (hn : n ≤ 1) (p s c d : ℝ)
    (hp : 0 < p) (hp' : p < 1) (hs : 0 < s) (hc : 0 < c) (hd : 0 < d)
    (hm : p ≤ c / (c + d)) (hmass : s + 1 ≤ c + d)
    (tie : gap n (p * (s + 1)) ((1 - p) * (s + 1)) c d = 0) :
    0 ≤ p * gap n (p * s + 1) ((1 - p) * s) c d +
      c / (c + d) * gap n (p * (s + 1)) ((1 - p) * (s + 1)) (c + 1) d := by
  let r := s + 1
  let t := c + d
  let q := c / t
  let a := p * r
  let b := (1 - p) * r
  let A := p * s + 1
  let B := (1 - p) * s
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := add_pos hc hd
  have hab : a + b = r := by dsimp [a, b]; ring
  have hAB : A + B = r := by dsimp [A, B, r]; ring
  have hp0 : a / r = p := by dsimp [a]; field_simp
  have hP0 : A / r = upper p (r - 1) := by
    dsimp [A, upper, r]
    rw [show s + 1 - 1 + 1 = s + 1 by ring]
    field_simp
    <;> ring
  have ht1 : c + 1 + d = t + 1 := by dsimp [t]; ring
  have hQ0 : (c + 1) / (t + 1) = upper q t := by
    rw [upper_mean c d ht, ht1]
  have hq' : q < 1 := (div_lt_one ht).mpr (by dsimp [t]; linarith)
  change gap n a b c d = 0 at tie
  change 0 ≤ p * gap n A B c d + q * gap n a b (c + 1) d
  rcases (show n = 0 ∨ n = 1 by omega) with h | h
  · subst n
    simp only [gap_zero, hab, hp0] at tie
    change p - q = 0 at tie
    simp only [gap_zero, hAB, hab, hp0, hP0, ht1, hQ0]
    change 0 ≤ p * (upper p (r - 1) - q) + q * (p - upper q t)
    have hqp : q = p := by linarith
    rw [hqp]
    unfold upper
    rw [show r - 1 + 1 = r by ring]
    have hdiv : (1 - p) / (t + 1) ≤ (1 - p) / r :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hp'.le) hr (by change r ≤ t at hmass; linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hdiv hp.le]
  · subst n
    have hab0 : 0 < a + b := hab.symm ▸ hr
    have hAB0 : 0 < A + B := hAB.symm ▸ hr
    have ht10 : 0 < c + 1 + d := ht1.symm ▸ (by positivity : 0 < t + 1)
    rw [gap_one a b c d hab0 ht, hab, hp0] at tie
    rw [gap_one A B c d hAB0 ht, gap_one a b (c + 1) d hab0 ht10, hab, hAB, hp0, hP0,
      ht1, hQ0]
    exact one p r q t hp hp' (by dsimp [r]; linarith) hq' hm hmass tie

end BerryShortHorizon
theorem OMA.solution : OMA.R_finance_berry_two_armed_bandit_R1_H1_R1_H1_R1.H1 := by
  intro p s c d hp hp' hs hc hd hm ht
  dsimp only
  intro tie
  exact BerryShortHorizon.H1_short 1 le_rfl p s c d hp hp' hs hc hd hm ht tie
