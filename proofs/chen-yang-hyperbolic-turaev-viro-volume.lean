import OMAStatements.S_chen_yang_hyperbolic_turaev_viro_volume

open Real MeasureTheory
open OMA.S_chen_yang_hyperbolic_turaev_viro_volume

noncomputable section

namespace QuantumEstimate

private def F (x : ℝ) := log |2 * sin x|

private lemma integrableF (a b : ℝ) : IntervalIntegrable F volume a b := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => 2 * sin x) (Set.uIcc a b) :=
    analyticOnNhd_const.mul analyticOnNhd_sin
  unfold F
  simpa only [Real.log_abs, Function.comp_def] using ha.meromorphicOn.intervalIntegrable_log

private lemma reflectF (x : ℝ) : F (π - x) = F x := by
  simp only [F, sin_pi_sub]

private lemma periodF (x : ℝ) : F (x + π) = F x := by
  simp only [F, sin_add_pi, mul_neg, abs_neg]

-- 用正弦函数的凹性控制对数增量。反射后同一估计也控制右端点。
private lemma log_increment {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    F y - F x ≤ log y - log x := by
  have hy0 := hx.trans_le hxy
  have hs : x / y * sin y ≤ sin x := by
    have hc := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Set.Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show y ∈ Set.Icc 0 π from ⟨hy0.le, hy.le⟩)
      (sub_nonneg.mpr ((div_le_one hy0).mpr hxy))
      (div_nonneg hx.le hy0.le) (sub_add_cancel 1 (x / y))
    simpa only [smul_eq_mul, sin_zero, mul_zero, zero_add, div_mul_cancel₀ _ hy0.ne'] using hc
  have sy := sin_pos_of_pos_of_lt_pi hy0 hy
  have sx := sin_pos_of_pos_of_lt_pi hx (hxy.trans_lt hy)
  have hl := log_le_log (mul_pos (div_pos hx hy0) sy) hs
  rw [Real.log_mul (div_pos hx hy0).ne' sy.ne', Real.log_div hx.ne' hy0.ne'] at hl
  simp only [F, Real.log_abs, Real.log_mul two_ne_zero sy.ne', Real.log_mul two_ne_zero sx.ne']
  linarith only [hl]

private def cell (a b : ℝ) : ℝ := (b - a) * F b - ∫ x in a..b, F x

private lemma cell_lower {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b < π) :
    (b - a) * (log (π - b) - log (π - a)) ≤ cell a b := by
  have hi : (∫ x in a..b, F x) ≤ ∫ _ in a..b, F b + log (π - a) - log (π - b) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le (integrableF a b)
      intervalIntegrable_const
    intro x hx
    have ht := log_increment (sub_pos.mpr hb) (sub_le_sub_left hx.2.le π)
      (sub_lt_self π (ha.trans_lt hx.1))
    rw [reflectF, reflectF] at ht
    linarith only [ht, log_le_log (sub_pos.mpr (hx.2.trans hb)) (sub_le_sub_left hx.1.le π)]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold cell
  linarith only [hi]

private lemma cell_upper {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) :
    cell a b ≤ (b - a) * (log b - log a) := by
  have hi : (∫ _ in a..b, F b - log b + log a) ≤ ∫ x in a..b, F x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le intervalIntegrable_const
      (integrableF a b)
    intro x hx
    linarith only [log_increment (ha.trans hx.1) hx.2.le hb, log_le_log ha hx.1.le]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold cell
  linarith only [hi]

-- 左端点为零时直接积分 log x，得到有限误差。
private lemma cell_zero {b : ℝ} (hb : 0 < b) (hbπ : b < π) : cell 0 b ≤ b := by
  have hi : (∫ x in (0 : ℝ)..b, log x + (F b - log b)) ≤ ∫ x in (0 : ℝ)..b, F x := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hb.le
      (intervalIntegral.intervalIntegrable_log'.add intervalIntegrable_const) (integrableF 0 b)
    intro x hx
    linarith only [log_increment hx.1 hx.2.le hbπ]
  rw [intervalIntegral.integral_add intervalIntegral.intervalIntegrable_log' intervalIntegrable_const,
    integral_log_from_zero, intervalIntegral.integral_const, smul_eq_mul] at hi
  unfold cell
  linarith only [hi]

private lemma shift_cell (s : ℝ) (hs : ∀ x, F (x + s) = F x) (a b : ℝ) :
    cell (a + s) (b + s) = cell a b := by
  unfold cell
  rw [← intervalIntegral.integral_comp_add_right F s, hs b, add_sub_add_right_eq_sub]
  simp only [hs]

-- 奇数层级的中央区间恰以 π 为中点，两半的积分相同。
private lemma center_cell (u : ℝ) :
    cell (π - u) (u + π) = 2 * cell 0 u := by
  have hleft : (∫ x in π - u..π, F x) = ∫ x in (0 : ℝ)..u, F x := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := u) F π
    simp only [reflectF, sub_zero] at h
    exact h.symm
  have hright : (∫ x in π..u + π, F x) = ∫ x in (0 : ℝ)..u, F x := by
    have h := intervalIntegral.integral_comp_add_right (a := 0) (b := u) F π
    simp only [periodF, zero_add] at h
    exact h.symm
  unfold cell
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrableF (π - u) π)
    (integrableF π (u + π)), hleft, hright, periodF]
  ring

private def err (h : ℝ) (n : ℕ) : ℝ :=
  h * (∑ k ∈ Finset.range n, F (↑(k + 1) * h)) - ∫ x in (0 : ℝ)..(n * h), F x

private lemma err_step (h : ℝ) (n : ℕ) :
    err h (n + 1) - err h n = cell (n * h) (↑(n + 1) * h) := by
  unfold err cell
  rw [Finset.sum_range_succ, ← intervalIntegral.integral_add_adjacent_intervals
    (integrableF 0 (n * h)) (integrableF (n * h) (↑(n + 1) * h))]
  push_cast
  ring

-- 一个周期内分别跟踪左右两端的对数项，使相邻区间的误差界相消。
private def bounds (h x e : ℝ) : Prop :=
  h * (log (π - x) - log π) ≤ e ∧ e ≤ h * (1 + log x - log (h / 2))

private lemma bounds_step {a b h e : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π)
    (hd : b - a = h) (he : bounds h a e) : bounds h b (e + cell a b) := by
  have hlo := cell_lower ha.le hab hb
  have hhi := cell_upper ha hab hb
  rw [hd] at hlo hhi
  constructor
  · linarith only [hlo, he.1]
  · linarith only [hhi, he.2]

private lemma bounds_abs {h x e : ℝ} (hh : 0 < h) (hx : 0 < x) (hxπ : x ≤ π - h / 2)
    (he : bounds h x e) : |e| ≤ h * (1 + log (π / (h / 2))) := by
  rw [Real.log_div pi_pos.ne' (half_pos hh).ne']
  have hlo := log_le_log (half_pos hh) (show h / 2 ≤ π - x by linarith)
  have hhi := log_le_log hx (show x ≤ π by linarith)
  apply abs_le.mpr
  constructor
  · linarith only [hh, he.1, mul_le_mul_of_nonneg_left hlo hh.le]
  · linarith only [he.2, mul_le_mul_of_nonneg_left hhi hh.le]

private lemma block {h s : ℝ} {p n : ℕ} (hh : 0 < h) (hs : ∀ x, F (x + s) = F x)
    (hfirst : 0 < ↑(p + 1) * h - s)
    (hbase : bounds h (↑(p + 1) * h - s) (err h (p + 1) - err h p))
    (hpn : p + 1 ≤ n) (hend : n * h - s ≤ π - h / 2) :
    |err h n - err h p| ≤ h * (1 + log (π / (h / 2))) := by
  have hp : ∀ k : ℕ, p + 1 ≤ k → 0 < k * h - s := by
    intro k hk
    have hl := mul_le_mul_of_nonneg_right (show (↑(p + 1) : ℝ) ≤ k by exact_mod_cast hk) hh.le
    linarith only [hfirst, hl]
  apply bounds_abs hh (hp n hpn) hend
  induction n, hpn using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    have hd : ↑(k + 1) * h - s - (k * h - s) = h := by push_cast; ring
    have ha := hp k hk
    have hab : k * h - s < ↑(k + 1) * h - s := by linarith
    have hb : ↑(k + 1) * h - s < π := by linarith
    have he := bounds_step ha hab hb hd (ih (hab.le.trans hend))
    have heq := shift_cell s hs (k * h - s) (↑(k + 1) * h - s)
    rw [sub_add_cancel, sub_add_cancel, ← err_step] at heq
    rw [← heq, show err h k - err h p + (err h (k + 1) - err h k) =
      err h (k + 1) - err h p by ring] at he
    exact he

private lemma left_block {n : ℕ} {h : ℝ} (hh : 0 < h) (hπ : h < π)
    (hn : n * h ≤ π - h / 2) :
    |err h n| ≤ h * (1 + log (π / (h / 2))) := by
  have hz : err h 0 = 0 := by simp [err]
  by_cases hzero : n = 0
  · rw [hzero, hz, abs_zero]
    have hlog := log_nonneg ((one_le_div (half_pos hh)).mpr (by linarith : h / 2 ≤ π))
    positivity
  have hbase : bounds h (↑(0 + 1 : ℕ) * h - 0) (err h (0 + 1) - err h 0) := by
    rw [err_step]
    simp only [Nat.zero_add, Nat.cast_one, Nat.cast_zero, zero_mul, one_mul, sub_zero]
    constructor
    · simpa only [sub_zero] using cell_lower (le_refl (0 : ℝ)) hh hπ
    · apply (cell_zero hh hπ).trans
      have hl := log_le_log (half_pos hh) (half_le_self hh.le)
      linarith only [mul_le_mul_of_nonneg_left hl hh.le]
  have ht := block (p := 0) (s := 0) (n := n) hh (by simp) (by simpa using hh)
    hbase (by omega) (by simpa using hn)
  rwa [hz, sub_zero] at ht

private lemma right_block {m n : ℕ} {h : ℝ} (hh : 0 < h) (hπ : h < π)
    (hm : m * h = π - h / 2) (hmn : m < n) (hn : n * h ≤ 2 * π - h / 2) :
    |err h n - err h m| ≤ h * (1 + log (π / (h / 2))) := by
  have hnext : ↑(m + 1) * h = h / 2 + π := by push_cast; linarith
  have hbase : bounds h (↑(m + 1) * h - π) (err h (m + 1) - err h m) := by
    rw [err_step, hm, hnext, add_sub_cancel_right, center_cell]
    have hhalf : h / 2 < π := by linarith
    constructor
    · have hl := cell_lower (le_refl (0 : ℝ)) (half_pos hh) hhalf
      rw [sub_zero, sub_zero] at hl
      linarith only [hl]
    · linarith only [cell_zero (half_pos hh) hhalf]
  exact block hh periodF (by rw [hnext, add_sub_cancel_right]; exact half_pos hh)
    hbase hmn (by linarith)

private lemma grid_error {m n : ℕ} {h : ℝ} (hh : 0 < h) (hπ : h < π)
    (hm : m * h = π - h / 2) (hn : n * h ≤ 2 * π - h) :
    |err h n| ≤ h * (2 * (1 + log (π / (h / 2)))) := by
  rcases le_or_gt n m with hnm | hmn
  · have hn' := mul_le_mul_of_nonneg_right (show (n : ℝ) ≤ m by exact_mod_cast hnm) hh.le
    have hl := left_block (n := n) hh hπ (hn'.trans_eq hm)
    linarith only [hl, abs_nonneg (err h n)]
  · have hl := left_block (n := m) hh hπ hm.le
    have hr := right_block hh hπ hm hmn (by linarith)
    calc
      |err h n| = |(err h n - err h m) + err h m| := by rw [sub_add_cancel]
      _ ≤ |err h n - err h m| + |err h m| := abs_add_le _ _
      _ ≤ _ := by linarith only [hl, hr]

-- 从复数根幂的差恢复实数正弦因子。
private lemma factor_norm (h : ℝ) (k : ℕ) :
    ‖Complex.exp (↑h * Complex.I) ^ k - (Complex.exp (↑h * Complex.I) ^ k)⁻¹‖ =
      |2 * sin (k * h)| := by
  have hpow : Complex.exp (↑h * Complex.I) ^ k =
      Complex.exp (↑((k : ℝ) * h) * Complex.I) := by
    rw [← Complex.exp_nat_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [hpow, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  have heq (x : ℝ) :
      Complex.cos x + Complex.sin x * Complex.I -
        (Complex.cos x + -Complex.sin x * Complex.I) =
        ↑(2 * sin x) * Complex.I := by
    rw [Complex.ofReal_mul, Complex.ofReal_sin, Complex.ofReal_ofNat]
    ring
  rw [heq, Complex.norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]

private lemma sine_ne {m k : ℕ} {h : ℝ} (hh : 0 < h) (hm : m * h = π - h / 2)
    (hk : 0 < k) (hmax : k * h < 2 * π) : sin (k * h) ≠ 0 := by
  rcases le_or_gt k m with hkm | hmk
  · have hu := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ m by exact_mod_cast hkm) hh.le
    exact (sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  · have hl := mul_le_mul_of_nonneg_right
      (show (m : ℝ) + 1 ≤ k by exact_mod_cast hmk) hh.le
    have hs := sin_pos_of_pos_of_lt_pi (show 0 < k * h - π by linarith) (by linarith)
    rw [← sub_add_cancel ((k : ℝ) * h) π, sin_add_pi]
    exact neg_ne_zero.mpr hs.ne'

private lemma factorial_estimate (r n : ℕ) (hr : 3 ≤ r) (ho : Odd r) (hn : n < r) :
    quantumFactorial r n ≠ 0 ∧
    |(2 * π / r) * log ‖quantumFactorial r n‖ + lobachevsky (n * (2 * π / r))| ≤
      (2 * π / r) * (2 * (1 + log r)) := by
  obtain ⟨m, hm⟩ := ho
  let h := 2 * π / (r : ℝ)
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hrh : r * h = 2 * π := mul_div_cancel₀ _ hr0.ne'
  have hπ : h < π := by linarith [mul_le_mul_of_nonneg_right hr' hh.le]
  have hmid : m * h = π - h / 2 := by
    have hm' : (r : ℝ) = 2 * m + 1 := by exact_mod_cast hm
    linarith only [hrh, congrArg (fun x : ℝ => x * h) hm']
  have hend : n * h ≤ 2 * π - h := by
    have hu := mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ r by exact_mod_cast hn) hh.le
    linarith only [hu, hrh]
  have hnorm : ‖quantumFactorial r n‖ =
      ∏ k ∈ Finset.range n, |2 * sin (↑(k + 1) * h)| := by
    unfold quantumFactorial
    rw [Complex.norm_prod]
    exact Finset.prod_congr rfl fun k _ => factor_norm h (k + 1)
  have hne : ∀ k ∈ Finset.range n, |2 * sin (↑(k + 1) * h)| ≠ 0 := by
    intro k hk
    have hu := mul_le_mul_of_nonneg_right
      (show (↑(k + 1) : ℝ) ≤ n by exact_mod_cast Finset.mem_range.mp hk) hh.le
    exact abs_ne_zero.mpr (mul_ne_zero two_ne_zero
      (sine_ne hh hmid (Nat.succ_pos k) (by linarith)))
  constructor
  · apply norm_ne_zero_iff.mp
    rw [hnorm]
    exact Finset.prod_ne_zero_iff.mpr hne
  · rw [hnorm, Real.log_prod hne]
    have he := grid_error hh hπ hmid hend
    rw [show π / (h / 2) = r by apply (div_eq_iff (half_pos hh).ne').mpr; linarith] at he
    exact he

-- 确定 Lobachevsky 函数在一个周期中的极值。
private lemma L_add (a b : ℝ) :
    lobachevsky b = lobachevsky a - ∫ x in a..b, F x := by
  change -(∫ x in (0 : ℝ)..b, F x) = -(∫ x in (0 : ℝ)..a, F x) - ∫ x in a..b, F x
  rw [← intervalIntegral.integral_add_adjacent_intervals (integrableF 0 a) (integrableF a b)]
  ring

private lemma L_half : lobachevsky (π / 2) = 0 := by
  have he : (∫ x in (0 : ℝ)..π / 2, F x) =
      ∫ x in (0 : ℝ)..π / 2, log 2 + log (sin x) := by
    apply intervalIntegral.integral_congr_Ioo_of_le pi_div_two_pos.le
    intro x hx
    have hs := sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (half_lt_self pi_pos))
    simp only [F, Real.log_abs, Real.log_mul two_ne_zero hs.ne']
  change -(∫ x in (0 : ℝ)..π / 2, F x) = 0
  have hi : IntervalIntegrable (fun x => log (sin x)) volume 0 (π / 2) := intervalIntegrable_log_sin
  rw [he, intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const, smul_eq_mul, integral_log_sin_zero_pi_div_two]
  ring

private lemma L_reflect (x : ℝ) : lobachevsky (π - x) = -lobachevsky x := by
  have he := intervalIntegral.integral_comp_sub_left (a := x) (b := π / 2) F π
  simp only [reflectF, show π - π / 2 = π / 2 by ring] at he
  linarith only [L_add (π / 2) (π - x), L_add x (π / 2), L_half, he]

private lemma L_period (x : ℝ) : lobachevsky (x + π) = lobachevsky x := by
  have he := intervalIntegral.integral_comp_add_right (a := 0) (b := x) F π
  simp only [periodF, zero_add] at he
  have hp := L_reflect 0
  have hz : lobachevsky 0 = 0 := by simp [lobachevsky]
  rw [sub_zero, hz, neg_zero] at hp
  rw [L_add π, hp, ← he, zero_sub]
  rfl

private lemma L_inc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 6) :
    lobachevsky a ≤ lobachevsky b := by
  have hi : 0 ≤ ∫ x in a..b, -F x := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have hx0 := ha.trans hx.1
    have hxπ := hx.2.trans hb
    have hs := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π / 2) ≤ x by linarith [pi_pos]) (show π / 6 ≤ π / 2 by linarith [pi_pos]) hxπ
    rw [sin_pi_div_six] at hs
    have hs0 := sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith [pi_pos])
    exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) (abs_le.mpr (by constructor <;> linarith)))
  rw [intervalIntegral.integral_neg] at hi
  linarith only [hi, L_add a b]

private lemma L_dec {a b : ℝ} (ha : π / 6 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2) :
    lobachevsky b ≤ lobachevsky a := by
  have hi : 0 ≤ ∫ x in a..b, F x := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have hs := sin_le_sin_of_le_of_le_pi_div_two
      (show -(π / 2) ≤ π / 6 by linarith [pi_pos]) (hx.2.trans hb) (ha.trans hx.1)
    rw [sin_pi_div_six] at hs
    exact Real.log_nonneg (le_trans (by linarith : 1 ≤ 2 * sin x) (le_abs_self _))
  linarith only [hi, L_add a b]

private lemma L_bound (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 2 * π) :
    |lobachevsky x| ≤ lobachevsky (π / 6) := by
  have small (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π / 2) :
      |lobachevsky y| ≤ lobachevsky (π / 6) := by
    rcases le_total y (π / 6) with h | h
    · have hz : lobachevsky 0 = 0 := by simp [lobachevsky]
      rw [abs_of_nonneg (hz ▸ L_inc le_rfl hy h : 0 ≤ lobachevsky y)]
      exact L_inc hy h le_rfl
    · have hpos := L_dec h hy' le_rfl
      rw [L_half] at hpos
      rw [abs_of_nonneg hpos]
      exact L_dec le_rfl h hy'
  have half (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ π) :
      |lobachevsky y| ≤ lobachevsky (π / 6) := by
    rcases le_total y (π / 2) with h | h
    · exact small y hy h
    · simpa only [L_reflect, abs_neg] using small (π - y) (by linarith) (by linarith)
  rcases le_total x π with h | h
  · exact half x hx h
  · rw [← sub_add_cancel x π, L_period]
    exact half (x - π) (by linarith) (by linarith)

-- 用阶乘商表达每个展开项的模。
private def level (m : ℕ) := 2 * m + 1
private def step (m : ℕ) := 2 * π / level m
private def loss (m : ℕ) := step m * (2 * (1 + log (level m)))
private def term (m i j : ℕ) :=
  ‖quantumFactorial (level m) (i + j)‖ / ‖quantumFactorial (level m) (i - j - 1)‖
private def color (m i : ℕ) :=
  ∑ j ∈ Finset.range i, (-1 : ℝ) ^ min j (m - i) * term m i j

private lemma level_pos (m : ℕ) : 0 < (level m : ℝ) := by unfold level; positivity
private lemma step_pos (m : ℕ) : 0 < step m := div_pos (by positivity) (level_pos m)
private lemma level_step (m : ℕ) : level m * step m = 2 * π :=
  mul_div_cancel₀ _ (level_pos m).ne'

private lemma qbound {m k : ℕ} (hm : 0 < m) (hk : k < level m) :
    0 < ‖quantumFactorial (level m) k‖ ∧
    |step m * log ‖quantumFactorial (level m) k‖ + lobachevsky (k * step m)| ≤ loss m := by
  have h := factorial_estimate (level m) k (by unfold level; omega) ⟨m, rfl⟩ hk
  exact ⟨norm_pos_iff.mpr h.1, h.2⟩

private lemma term_bound {m i j : ℕ} (hi : i ≤ m) (hj : j < i) :
    0 < term m i j ∧
    |step m * log (term m i j) -
      (lobachevsky (↑(i - j - 1) * step m) - lobachevsky (↑(i + j) * step m))| ≤
      2 * loss m := by
  have hm : 0 < m := by omega
  obtain ⟨hp, ha⟩ := qbound (k := i + j) hm (by unfold level; omega)
  obtain ⟨hq, hb⟩ := qbound (k := i - j - 1) hm (by unfold level; omega)
  unfold term
  refine ⟨div_pos hp hq, ?_⟩
  rw [Real.log_div hp.ne' hq.ne']
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  exact abs_le.mpr ⟨by linarith only [ha₁, hb₂], by linarith only [ha₂, hb₁]⟩

private lemma term_upper {m i j : ℕ} (hi : i ≤ m) (hj : j < i) :
    step m * log (term m i j) ≤ 2 * lobachevsky (π / 6) + 2 * loss m := by
  have hl (k : ℕ) (hk : k ≤ level m) := abs_le.mp (L_bound (k * step m)
    (mul_nonneg (Nat.cast_nonneg _) (step_pos m).le)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (step_pos m).le).trans_eq (level_step m)))
  have hu := (hl (i - j - 1) (by unfold level; omega)).2
  have hv := (hl (i + j) (by unfold level; omega)).1
  linarith only [hu, hv, (abs_le.mp (term_bound hi hj).2).2]

-- 最高颜色 i=m 时符号全正，任取一项即可给出整个和的下界。
private lemma sum_lower {m j : ℕ} (hj : j < m) :
    term m m j ^ 2 / level m ≤ figureEightSum m := by
  have hc : color m m = ∑ k ∈ Finset.range m, term m m k := by simp [color]
  have ht : term m m j ≤ color m m := by
    rw [hc]
    exact Finset.single_le_sum (f := term m m)
      (fun k hk => (term_bound le_rfl (Finset.mem_range.mp hk)).1.le) (Finset.mem_range.mpr hj)
  change _ ≤ (∑ i ∈ Finset.Icc 1 m, color m i ^ 2) / level m
  apply div_le_div_of_nonneg_right _ (level_pos m).le
  exact (pow_le_pow_left₀ (term_bound le_rfl hj).1.le ht 2).trans
    (Finset.single_le_sum (f := fun i => color m i ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

private lemma sum_pos {m : ℕ} (hm : 0 < m) : 0 < figureEightSum m :=
  lt_of_lt_of_le (div_pos (pow_pos (term_bound le_rfl hm).1 2) (level_pos m)) (sum_lower hm)

private lemma sum_upper {m : ℕ} (hm : 0 < m) :
    ∃ i j : ℕ, i ≤ m ∧ j < i ∧ figureEightSum m ≤ ((level m : ℝ) * term m i j) ^ 2 := by
  obtain ⟨i, hi, hi'⟩ := Finset.exists_max_image (Finset.Icc 1 m) (fun i => color m i ^ 2)
    ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩⟩
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Icc.mp hi
  obtain ⟨j, hj, hj'⟩ := Finset.exists_max_image (Finset.range i) (term m i)
    ⟨0, Finset.mem_range.mpr hi₀⟩
  have hj₀ := Finset.mem_range.mp hj
  refine ⟨i, j, hi₁, hj₀, ?_⟩
  have hmr : (m : ℝ) ≤ level m := Nat.cast_le.mpr (by unfold level; omega)
  have hc : |color m i| ≤ (level m : ℝ) * term m i j := by
    unfold color
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range i, term m i j := by
        apply Finset.sum_le_sum
        intro k hk
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (term_bound hi₁ (Finset.mem_range.mp hk)).1]
        exact hj' k hk
      _ = i * term m i j := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hi₁).trans hmr)
        (term_bound hi₁ hj₀).1.le
  change (∑ i ∈ Finset.Icc 1 m, color m i ^ 2) / level m ≤ _
  apply (div_le_iff₀ (level_pos m)).mpr
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 m, color m i ^ 2 := Finset.sum_le_sum hi'
    _ = m * color m i ^ 2 := by simp
    _ ≤ level m * ((level m : ℝ) * term m i j) ^ 2 := by
      have hc' := pow_le_pow_left₀ (abs_nonneg _) hc 2
      rw [sq_abs] at hc'
      exact mul_le_mul hmr hc' (sq_nonneg _) (level_pos m).le
    _ = _ := mul_comm _ _

-- 令 d = ⌊r/12⌋，选择 j = m-d-1。阶乘商的两个端点分别趋于 π/6 和 11π/6。
private def angle (m : ℕ) := ↑(level m / 12) * step m
private def partner (m : ℕ) := 2 * π - 2 * step m - angle m
private def logCost (m : ℕ) := step m * log (level m)

private lemma growth_lower {m : ℕ} (hm : 0 < m) :
    2 * (lobachevsky (angle m) - lobachevsky (partner m)) - 4 * loss m - logCost m ≤
      step m * log (figureEightSum m) := by
  let j := m - level m / 12 - 1
  have hj : j < m := by unfold j; omega
  obtain ⟨ht, he⟩ := term_bound le_rfl hj
  have ha : ↑(m - j - 1) * step m = angle m := by
    rw [show m - j - 1 = level m / 12 by unfold j level; omega]
    rfl
  have hb : ↑(m + j) * step m = partner m := by
    have heq : (↑(m + j) : ℝ) + 2 + ↑(level m / 12) = level m := by
      exact_mod_cast (show m + j + 2 + level m / 12 = level m by unfold j level; omega)
    unfold partner angle
    linarith only [level_step m, congrArg (fun x : ℝ => x * step m) heq]
  rw [ha, hb] at he
  have hl := log_le_log (div_pos (pow_pos ht 2) (level_pos m)) (sum_lower hj)
  rw [Real.log_div (pow_pos ht 2).ne' (level_pos m).ne', Real.log_pow, Nat.cast_ofNat] at hl
  unfold logCost
  linarith only [(abs_le.mp he).1, mul_le_mul_of_nonneg_left hl (step_pos m).le]

private lemma growth_upper {m : ℕ} (hm : 0 < m) :
    step m * log (figureEightSum m) ≤ 4 * lobachevsky (π / 6) + 4 * loss m + 2 * logCost m := by
  obtain ⟨i, j, hi, hj, hu⟩ := sum_upper hm
  have hl := log_le_log (sum_pos hm) hu
  rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (level_pos m).ne'
    (term_bound hi hj).1.ne'] at hl
  unfold logCost
  linarith only [term_upper hi hj, mul_le_mul_of_nonneg_left hl (step_pos m).le]

open Filter Topology

private lemma level_top : Tendsto (fun m => (level m : ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop (R := ℝ))
  intro m
  exact Nat.cast_le.mpr (by unfold level; omega)

private lemma step_zero : Tendsto step atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop level_top

private lemma logCost_zero : Tendsto logCost atTop (𝓝 0) := by
  have hl : Tendsto (fun m => log (level m) / level m) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp level_top
  have ht := hl.const_mul (2 * π)
  rw [mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  unfold logCost step
  ring

private lemma loss_zero : Tendsto loss atTop (𝓝 0) := by
  have ht := (step_zero.add logCost_zero).const_mul 2
  rw [zero_add, mul_zero] at ht
  apply ht.congr'
  filter_upwards with m
  unfold loss logCost
  ring

private lemma angle_limit : Tendsto angle atTop (𝓝 (π / 6)) := by
  have hlo := step_zero.const_sub (π / 6)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds ?_ ?_
  · intro m
    have hq : (level m : ℝ) ≤ 12 * (↑(level m / 12) + 1 : ℝ) := by
      exact_mod_cast (show level m ≤ 12 * (level m / 12 + 1) by omega)
    unfold angle
    linarith only [level_step m, mul_le_mul_of_nonneg_right hq (step_pos m).le]
  · intro m
    have hq : 12 * (↑(level m / 12) : ℝ) ≤ level m := by
      exact_mod_cast (show 12 * (level m / 12) ≤ level m by omega)
    unfold angle
    linarith only [level_step m, mul_le_mul_of_nonneg_right hq (step_pos m).le]

private lemma growth_limit :
    Tendsto (fun m => step m * log (figureEightSum m)) atTop (𝓝 (4 * lobachevsky (π / 6))) := by
  have hc : Continuous lobachevsky := (intervalIntegral.continuous_primitive integrableF 0).neg
  have hp : Tendsto partner atTop (𝓝 ((π - π / 6) + π)) := by
    have ht := ((step_zero.const_mul 2).const_sub (2 * π)).sub angle_limit
    rw [show 2 * π - 2 * 0 - π / 6 = (π - π / 6) + π by ring] at ht
    exact ht
  have ha := (hc.tendsto _).comp angle_limit
  have hb := (hc.tendsto _).comp hp
  rw [L_period, L_reflect] at hb
  have lo := ((((ha.sub hb).const_mul 2).sub (loss_zero.const_mul 4)).sub logCost_zero)
  have hi := ((loss_zero.const_mul 4).const_add (4 * lobachevsky (π / 6))).add
    (logCost_zero.const_mul 2)
  rw [show 2 * (lobachevsky (π / 6) - -lobachevsky (π / 6)) - 4 * 0 - 0 =
    4 * lobachevsky (π / 6) by ring] at lo
  simp only [mul_zero, add_zero] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with m hm using growth_lower hm
  · filter_upwards [eventually_gt_atTop 0] with m hm using growth_upper hm

end QuantumEstimate

open QuantumEstimate

theorem OMA.solution : type_of% @OMA.S_chen_yang_hyperbolic_turaev_viro_volume.main := by
  exact ⟨fun _ hm => sum_pos hm, growth_limit⟩

end
