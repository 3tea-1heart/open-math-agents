import OMAReductions.R_OeisA38098_conjecture1_R1_H4_R1
import Mathlib

-- Reduction OeisA38098.conjecture1.R1.H4.R1.H1.R1 of step OeisA38098.conjecture1.R1.H4.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_OeisA38098_conjecture1_R1_H4_R1_H1_R1

/- The published estimates in J. Büthe, An analytic method for bounding ψ(x),
   Theorem 2, https://arxiv.org/abs/1511.02032, motivate this argument.
   Only the weighted prime sums below are inputs. We do not assume the
   prime-count estimates (1.9) or (1.10).

   On each gap between consecutive integers the corrected error
     li(t) - π(t) - (t - θ(t)) / log t
   has derivative (t - θ(t)) / (t log² t). At each prime the two jumps
   cancel. The correction stays between zero and 0.34 √t / log t once
   initialized at 2^20. We bound the integral there by a Taylor polynomial
   with an explicit remainder. Monotonicity of θ fills in all gaps between
   the quadratic sample points at a cost of 0.02 in the coefficient. -/

open Real Finset
open scoped Topology

private lemma lower_sum : (82134 : ℝ) ≤ (∑ k ∈ range 41, (13.8629436 : ℝ)^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma upper_sum : (∑ k ∈ range 41, (13.8629437 : ℝ)^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)) ≤ (82135:ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma initial_polynomial_sum : (∑ k ∈ range 41, (0.7 : ℝ)^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)) ≤ (1:ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma series_error {x : ℝ} (lo : 0.5 ≤ x) (hi : x ≤ 14) :
    |exp x - ∑ k ∈ range 42, x^k / (k.factorial : ℝ)| ≤ 0.002 := by
  have h0 : 0 ≤ x := by linarith
  have h := Complex.exp_bound' (x := (x : ℂ)) (n := 42)
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; norm_num; linarith)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0] at h
  have hreal : |exp x - ∑ k ∈ range 42, x^k / (k.factorial : ℝ)| ≤
      x^42 / (Nat.factorial 42 : ℝ) * 2 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact h
  refine hreal.trans (le_trans (b := (14:ℝ)^42 / (Nat.factorial 42 : ℝ) * 2) ?_ ?_)
  · gcongr
  · norm_num [Nat.factorial]

private lemma series_deriv {x : ℝ} (hx : 0 < x) (N : ℕ) :
    HasDerivAt (fun u : ℝ => log u + ∑ k ∈ range N,
      u^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ))
      ((∑ k ∈ range (N+1), x^k / (k.factorial : ℝ)) / x) x := by
  rw [sum_range_succ', add_div, Finset.sum_div, add_comm]
  refine HasDerivAt.add ?_ (HasDerivAt.fun_sum (fun k _ => ?_))
  · simpa using Real.hasDerivAt_log hx.ne'
  · have h := (((hasDerivAt_id' x).pow (k+1)).div_const
      ((k+1 : ℕ).factorial : ℝ)).div_const ((k+1 : ℕ) : ℝ)
    convert h using 1 <;> first | rfl | skip
    simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp


private lemma approx (L : ℝ → ℝ) (hL : ∀ y : ℝ, 2 ≤ y → HasDerivAt L (1 / log y) y)
    (P : ℝ → ℝ) (hP : ∀ x, 0 < x → HasDerivAt P
      ((∑ k ∈ range 42, x^k / (k.factorial : ℝ)) / x) x) :
    |(L (2^20) - P (20*log 2)) - (L 2 - P (log 2))| ≤ 0.1 := by
  have hab : log 2 < 20 * log 2 := by linarith [log_two_gt_d9]
  let R (x : ℝ) := L (exp x) - P x
  let g (x : ℝ) := (exp x - ∑ k ∈ range 42, x^k / (k.factorial : ℝ)) / x
  have drv (x : ℝ) (h : log 2 ≤ x) : HasDerivAt R (g x) x := by
    have ex : 2 ≤ exp x := by simpa only [Real.exp_log (by norm_num : (0:ℝ)<2)] using Real.exp_le_exp.mpr h
    have hx : 0 < x := by linarith [log_two_gt_d9]
    have d := (hL _ ex).comp x (Real.hasDerivAt_exp x)
    have z := d.sub (hP x hx)
    convert z using 1 <;> first | rfl | skip
    simp only [g, Real.log_exp]
    ring
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope R g hab
    (fun x hx => (drv x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => drv x hx.1.le)
  have hc1 : 0.5 ≤ c := by linarith [hc.1, log_two_gt_d9]
  have hc2 : c ≤ 14 := by linarith [hc.2, log_two_lt_d9]
  have hgc : |g c| ≤ 0.004 := by
    unfold g
    rw [abs_div, abs_of_pos (by linarith : 0 < c), div_le_iff₀ (by linarith)]
    linarith [series_error hc1 hc2]
  have e1 : exp (20 * log 2) = (2:ℝ)^20 := by
    rw [show (20:ℝ) = ↑(20:ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [e, abs_div, abs_of_pos (sub_pos.mpr hab), div_le_iff₀ (sub_pos.mpr hab)] at hgc
  dsimp only [R] at hgc
  rw [e1, Real.exp_log (by norm_num : (0:ℝ)<2)] at hgc
  linarith [log_two_lt_d9]

private lemma integral_constant (L : ℝ → ℝ)
    (hL : ∀ y : ℝ, 2 ≤ y → HasDerivAt L (1 / log y) y)
    (hc : L 2 ∈ Set.Icc (0:ℝ) 2) :
    L 1048576 * log 1048576 - 1048576 ∈ Set.Icc (90050:ℝ) 90135 := by
  let S (x : ℝ) := ∑ k ∈ range 41, x^(k+1) / ((k+1 : ℕ).factorial : ℝ) / (k+1 : ℕ)
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : S x ≤ S y := by
    unfold S
    exact Finset.sum_le_sum (fun i _ => by gcongr)
  have hi : 20 * log 2 ≤ 13.8629437 := by linarith [log_two_lt_d9]
  have lo : 13.8629436 ≤ 20 * log 2 := by linarith [log_two_gt_d9]
  have s0 : 0 ≤ S (log 2) := by
    have h : 0 < log 2 := by linarith [log_two_gt_d9]
    unfold S
    positivity
  have s1 : S (log 2) ≤ 1 := (mono (by linarith [log_two_gt_d9])
    (show log 2 ≤ 0.7 by linarith [log_two_lt_d9])).trans initial_polynomial_sum
  have s2 : 82134 ≤ S (20 * log 2) := lower_sum.trans (mono (by norm_num) lo)
  have s3 : S (20 * log 2) ≤ 82135 := (mono (by linarith) hi).trans upper_sum
  have e := approx L hL (fun x => log x + S x) (fun x hx => series_deriv hx 41)
  rw [abs_le, show (2:ℝ)^20 = 1048576 by norm_num] at e
  have logshift : log (20 * log 2) = 4 * log 2 + log (5/4) + log (log 2) := by
    rw [log_mul (by norm_num) (by linarith [log_two_gt_d9] : log 2 ≠ 0),
      show (20:ℝ) = 2^4*(5/4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have lb : 82135 ≤ L 1048576 := by
    linarith only [e.1, hc.1, s1, s2, logshift, log_two_gt_d9,
      Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<5/4 by norm_num)]
  have ub : L 1048576 ≤ 82140.5 := by
    linarith only [e.2, hc.2, s0, s3, logshift, log_two_lt_d9,
      Real.log_le_sub_one_of_pos (show (0:ℝ)<5/4 by norm_num)]
  have lg : log 1048576 = 20 * log 2 := by
    simpa only [show (2:ℝ)^20 = 1048576 by norm_num, Nat.cast_ofNat] using log_pow 2 20
  rw [lg]
  exact ⟨by nlinarith [mul_le_mul lb lo (by norm_num) (by linarith)],
    by nlinarith [mul_le_mul ub hi (by linarith) (by norm_num)]⟩

private lemma log_threshold {x : ℝ} (hx : 1048576 ≤ x) : 13.65 ≤ log x := by
  have hlo := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 5/4 by norm_num)
  have h10 : log 10 = 3 * log 2 + log (5/4) := by
    rw [show (10:ℝ) = 2^3 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have h := log_le_log (by norm_num : (0:ℝ) < 10^6) (by linarith : (10:ℝ)^6 ≤ x)
  rw [log_pow] at h
  norm_num at h hlo
  linarith [log_two_gt_d9]

private lemma jump (n : ℕ) :
    Chebyshev.theta (↑(n+1 : ℕ)) = Chebyshev.theta n +
      (((n+1).primeCounting : ℝ) - (n.primeCounting : ℝ)) * log (↑(n+1 : ℕ)) := by
  have hm : n+1 ∉ n.primesLE := fun h => by have := (Nat.mem_primesLE.mp h).1; omega
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
    Nat.floor_natCast, Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting,
    ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
  split
  · rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    push_cast
    ring
  · ring

private lemma li_derivative (c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt (fun u => c + ∫ v in (2:ℝ)..u, 1 / log v) (1 / log x) x := by
  have int : IntervalIntegrable (fun v : ℝ => 1 / log v) MeasureTheory.volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : 2 ≤ x)]
    intro t ht
    have ht' : 1 < t := by linarith [ht.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos ht').ne').continuousWithinAt
  have h : 0 < log x := Real.log_pos (by linarith)
  have cont : ContinuousAt (fun v : ℝ => 1 / log v) x :=
    continuousAt_const.div (Real.continuousAt_log (by linarith)) (by linarith)
  have meas : StronglyMeasurableAtFilter (fun v : ℝ => 1 / log v) (𝓝 x)
      MeasureTheory.volume := by
    exact (show Measurable (fun v : ℝ => 1 / log v) by fun_prop).stronglyMeasurable.stronglyMeasurableAtFilter
  exact (intervalIntegral.integral_hasDerivAt_right int meas cont).const_add c

private lemma mesh {x : ℝ} (hx : 1048576 ≤ x) (hx' : x ≤ 10^19)
    (ht : ∀ k : ℕ, 131072 ≤ k → k ≤ 405000000000 →
      let t : ℝ := min ((k / 128 : ℝ)^2) (10^19)
      0.05 * √t ≤ t - Chebyshev.theta t ∧ t - Chebyshev.theta t ≤ 1.95 * √t) :
    0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.97 * √x := by
  have h0 : 0 ≤ x := by linarith
  have hs : 1024 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
  have hsq := Real.sq_sqrt h0
  have hs' : √x ≤ 3163000000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  let k := ⌊128 * √x⌋₊
  have hk : (k : ℝ) ≤ 128 * √x := Nat.floor_le (by positivity)
  have hk' : 128 * √x < k + 1 := Nat.lt_floor_add_one _
  have lb : 131072 ≤ k := (Nat.le_floor_iff (by positivity)).mpr (by push_cast; linarith)
  have ub : k+1 ≤ 405000000000 := by
    have h : (k:ℝ) + 1 ≤ 405000000000 := by linarith
    exact_mod_cast h
  have kr : 0 ≤ (k:ℝ) := by positivity
  have left : ((k:ℝ)/128)^2 ≤ x := by nlinarith
  have right : x ≤ (((k:ℝ)+1)/128)^2 := by nlinarith
  let a := ((k:ℝ)/128)^2
  let b := min ((((k:ℝ)+1)/128)^2) ((10:ℝ)^19)
  have xb : x ≤ b := le_min right hx'
  have gap : b - a ≤ 0.02 * √x := by
    unfold b a
    nlinarith [min_le_left ((((k:ℝ)+1)/128)^2) ((10:ℝ)^19)]
  have lo := (ht k lb (by omega)).2
  rw [min_eq_left (left.trans hx')] at lo
  have hi := (ht (k+1) (by omega) ub).1
  push_cast at hi
  change 0.05 * √b ≤ b - Chebyshev.theta b at hi
  change a ≤ x at left
  change a - Chebyshev.theta a ≤ 1.95 * √a at lo
  constructor
  · linarith [Chebyshev.theta_mono xb, Real.sqrt_le_sqrt xb]
  · linarith [Chebyshev.theta_mono left, Real.sqrt_le_sqrt left]

private lemma err_deriv {L : ℝ → ℝ} {x : ℝ}
    (hx : 1048576 ≤ x) (hL : HasDerivAt L (1 / log x) x) (P T : ℝ) :
    HasDerivAt (fun u => L u - P - (u - T) / log u)
      ((x - T) / (x * (log x)^2)) x := by
  have hl : 0 < log x := by linarith [log_threshold hx]
  have hp : 0 < x := by linarith
  have h := (hL.sub_const P).sub (((hasDerivAt_id' x).sub_const T).div
    (Real.hasDerivAt_log hp.ne') hl.ne')
  convert h using 1 <;> first | rfl | skip
  field_simp
  ring

private lemma barrier_deriv {x : ℝ} (hx : 1048576 ≤ x) :
    HasDerivAt (fun u => 0.34 * √u / log u)
      (((0.17 * log x - 0.34) * √x) / (x * (log x)^2)) x := by
  have hl : 0 < log x := by linarith [log_threshold hx]
  have hp : 0 < x := by linarith
  have hs := Real.sqrt_pos_of_pos hp
  have h := ((Real.hasDerivAt_sqrt hp.ne').const_mul (0.34:ℝ)).div
    (Real.hasDerivAt_log hp.ne') hl.ne'
  convert h using 1 <;> first | rfl | skip
  field_simp
  ring_nf
  simp [Real.sq_sqrt hp.le]

private lemma compare_on {u v : ℝ} (huv : u < v) (F G f g : ℝ → ℝ)
    (df : ∀ x ∈ Set.Icc u v, HasDerivAt F (f x) x)
    (dg : ∀ x ∈ Set.Icc u v, HasDerivAt G (g x) x)
    (bounds : ∀ x ∈ Set.Ioo u v, 0 ≤ f x ∧ f x ≤ g x) :
    F u ≤ F v ∧ F v - F u ≤ G v - G u := by
  have aux (Q q : ℝ → ℝ) (dq : ∀ x ∈ Set.Icc u v, HasDerivAt Q (q x) x)
      (hq : ∀ x ∈ Set.Ioo u v, 0 ≤ q x) : Q u ≤ Q v := by
    obtain ⟨c,hc,h⟩ := exists_hasDerivAt_eq_slope Q q huv
      (fun x hx => (dq x hx).continuousAt.continuousWithinAt)
      (fun x hx => dq x (Set.Ioo_subset_Icc_self hx))
    have hc' := hq c hc
    rw [h] at hc'
    have hle := (le_div_iff₀ (sub_pos.mpr huv)).mp hc'
    linarith
  refine ⟨aux F f df (fun x hx => (bounds x hx).1), ?_⟩
  have h := aux (fun x => G x - F x) (fun x => g x - f x)
    (fun x hx => (dg x hx).sub (df x hx)) (fun x hx => sub_nonneg.mpr (bounds x hx).2)
  linarith

private lemma propagate {L : ℝ → ℝ}
    (hL : ∀ x : ℝ, 1048576 ≤ x → HasDerivAt L (1 / log x) x)
    (hθ : ∀ x : ℝ, 1048576 ≤ x → x ≤ 10^19 →
        0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.97 * √x)
    {n : ℕ} (hn : 1048576 ≤ n) (hn' : n + 1 ≤ 10^19)
    (ih : L n - n.primeCounting - (n - Chebyshev.theta n) / log n ∈
      Set.Icc (0:ℝ) (0.34 * √n / log n)) :
    L (↑(n+1:ℕ)) - (↑(n+1).primeCounting : ℝ) -
      ((↑(n+1:ℕ) : ℝ) - Chebyshev.theta (↑(n+1:ℕ))) / log (↑(n+1:ℕ)) ∈
        Set.Icc (0:ℝ) (0.34 * √(↑(n+1:ℕ)) / log (↑(n+1:ℕ))) := by
  let v : ℝ := ↑(n+1:ℕ)
  have hnv : (n:ℝ) < v := by dsimp [v]; push_cast; linarith
  have hmin : (1048576:ℝ) ≤ n := by exact_mod_cast hn
  have hmax : v ≤ (10:ℝ)^19 := by dsimp [v]; exact_mod_cast hn'
  let F (x : ℝ) := L x - n.primeCounting - (x - Chebyshev.theta n) / log x
  let G (x : ℝ) := 0.34 * √x / log x
  obtain ⟨lo,hi⟩ := compare_on hnv F G
    (fun x => (x - Chebyshev.theta n) / (x * (log x)^2))
    (fun x => ((0.17 * log x - 0.34) * √x) / (x * (log x)^2))
    (fun x hx => err_deriv (hmin.trans hx.1) (hL x (hmin.trans hx.1)) _ _)
    (fun x hx => barrier_deriv (hmin.trans hx.1)) (by
      intro x hx
      have hx0 : 1048576 ≤ x := hmin.trans hx.1.le
      have hx1 : 0 < x := by linarith
      have hlog := log_threshold hx0
      have hv : x < (n:ℝ)+1 := by simpa [v] using hx.2
      have floorx : ⌊x⌋₊ = n := Nat.floor_eq_iff hx1.le |>.mpr ⟨hx.1.le, hv⟩
      have hconst : Chebyshev.theta x = Chebyshev.theta n := by
        rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE,
          floorx, Nat.floor_natCast]
      have ht := hθ x hx0 (hx.2.le.trans hmax)
      rw [hconst] at ht
      refine ⟨div_nonneg ht.1 (by positivity), div_le_div_of_nonneg_right
          (ht.2.trans ?_) (by positivity)⟩
      exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg x))
  have hend : F v = L v - (↑(n+1).primeCounting : ℝ) -
      (v - Chebyshev.theta v) / log v := by
    have hlog : log v ≠ 0 := ne_of_gt (by linarith [log_threshold (hmin.trans hnv.le)])
    have hj : Chebyshev.theta v = Chebyshev.theta n +
        (((n+1).primeCounting : ℝ) - (n.primeCounting : ℝ)) * log v := jump n
    dsimp only [F]
    rw [hj]
    field_simp
    ring
  change L v - (↑(n+1).primeCounting : ℝ) - (v - Chebyshev.theta v) / log v ∈
    Set.Icc (0:ℝ) (G v)
  rw [← hend]
  change F n ∈ Set.Icc (0:ℝ) (G n) at ih
  exact ⟨ih.1.trans lo, by linarith [ih.2]⟩

private lemma at_start (L : ℝ → ℝ) {a : ℕ} (ha : (a:ℝ) = 1048576)
    (hi : L a * log a - a ∈ Set.Icc (90050:ℝ) 90135)
    (hw : (∑ p ∈ a.primesLE, (log a - log p)) ∈ Set.Icc (89800:ℝ) 89900) :
    L a - a.primeCounting - (a - Chebyshev.theta a) / log a ∈
      Set.Icc (0:ℝ) (0.34 * √a / log a) := by
  have hlog : 0 < log a := by linarith [log_threshold ha.ge]
  have hs : √(a : ℝ) = 1024 := by
    rw [ha]
    exact (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have ht : Chebyshev.theta a = ∑ p ∈ a.primesLE, log p := by
    rw [Chebyshev.theta_eq_sum_primesLE, Nat.floor_natCast]
  rw [sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting, ← ht] at hw
  rw [Set.mem_Icc] at hi hw ⊢
  constructor
  · rw [sub_nonneg, div_le_iff₀ hlog]
    linarith
  · rw [hs, sub_le_iff_le_add, ← add_div, le_div_iff₀ hlog]
    linarith

private lemma transfer (L : ℝ → ℝ)
    (hL : ∀ x : ℝ, 1048576 ≤ x → HasDerivAt L (1 / log x) x)
    (hi : L 1048576 * log 1048576 - 1048576 ∈ Set.Icc (90050:ℝ) 90135)
    (hw : (∑ p ∈ (1048576:ℕ).primesLE, (log 1048576 - log p)) ∈ Set.Icc (89800:ℝ) 89900)
    (hθ : ∀ x : ℝ, 1048576 ≤ x → x ≤ 10^19 →
        0 ≤ x - Chebyshev.theta x ∧ x - Chebyshev.theta x ≤ 1.97 * √x)
    (n : ℕ) (hn : 141^3 ≤ n) (hn' : n ≤ 10^19) :
    L n - 2.31 * √(n:ℝ) / log n ≤ (n.primeCounting:ℝ) ∧
    (n.primeCounting:ℝ) ≤ L n := by
  have hstart : 1048576 ≤ n := by omega
  have bounds : L n - n.primeCounting - (n - Chebyshev.theta n) / log n ∈
      Set.Icc (0:ℝ) (0.34 * √n / log n) := by
    clear hn
    induction n, hstart using Nat.le_induction with
    | base =>
      apply at_start L (by norm_num)
      · push_cast; exact hi
      · push_cast; exact hw
    | succ n ha ih => exact propagate hL hθ ha hn' (ih (by omega))
  have hn0 : (1048576:ℝ) ≤ n := by exact_mod_cast hstart
  have hl : 0 < log n := by linarith [log_threshold hn0]
  obtain ⟨h1,h2⟩ := hθ n hn0 (by exact_mod_cast hn')
  have e := div_le_div_of_nonneg_right h2 hl.le
  have eq : 2.31 * √(n:ℝ) / log n =
      1.97 * √(n:ℝ) / log n + 0.34 * √(n:ℝ) / log n := by ring
  exact ⟨by linarith [bounds.2], by linarith [bounds.1, div_nonneg h1 hl.le]⟩

/-- One finite weighted sum over the primes up to 2^20. -/
def H1 : Prop :=
  (∑ p ∈ (1048576:ℕ).primesLE, (log 1048576 - log p)) ∈ Set.Icc (89800:ℝ) 89900

/-- The theta estimates of Büthe, Theorem 2, (1.6) and (1.7), needed only
    on this finite quadratic mesh with the final node clipped to 10^19. -/
def H2 : Prop :=
  ∀ k : ℕ, 131072 ≤ k → k ≤ 405000000000 →
    let t : ℝ := min ((k / 128 : ℝ)^2) (10^19)
    0.05 * √t ≤ t - Chebyshev.theta t ∧ t - Chebyshev.theta t ≤ 1.95 * √t

theorem main : H1 → H2 → OMA.R_OeisA38098_conjecture1_R1_H4_R1.H1 := by
  intro hw hm
  have hL : ∀ x : ℝ, 2 ≤ x → HasDerivAt Real.logIntegral (1 / log x) x :=
    fun _ hx => li_derivative Real.logIntegralTwo hx
  have hbase : Real.logIntegral 2 ∈ Set.Icc (0:ℝ) 2 := by
    rw [Real.logIntegral_two]
    exact ⟨OMA.R_OeisA38098_conjecture1_R1.logIntegralTwo_nonneg',
      OMA.R_OeisA38098_conjecture1_R1.logIntegralTwo_le_two'⟩
  exact transfer Real.logIntegral (fun x hx => hL x (by linarith))
    (integral_constant Real.logIntegral hL hbase) hw (fun _ h h' => mesh h h' hm)

end OMA.R_OeisA38098_conjecture1_R1_H4_R1_H1_R1
