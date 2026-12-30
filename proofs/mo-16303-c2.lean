import OMAStatements.S_mo_16303_c2

open OMA.S_mo_16303_c2
open Real

noncomputable section

namespace GaussianShift

private def freq (T : ℝ) (a m : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m * a) * exp (-π ^ 2 * (m : ℝ) ^ 2 * T)

private def theta (T : ℝ) (a : ℤ) : ℝ := ∑' m : ℤ, freq T a m

private lemma sign_neg (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [← inv_zpow', inv_neg, inv_one]

-- 在频率一侧使用带线性项的 Poisson 公式，半整数平移产生奇偶符号。
private lemma poisson {T : ℝ} (hT : 0 < T) (a : ℤ) :
    (∑' k : ℤ, exp (-((k : ℝ) + (a : ℝ) / 2) ^ 2 / T)) =
      (π * T) ^ (1 / 2 : ℝ) * theta T a := by
  have hp : 0 < π * T := mul_pos pi_pos hT
  let b : ℂ := -Complex.I * a / 2
  have hb : Complex.I * b = (a : ℂ) / 2 := by
    dsimp [b]
    rw [← mul_div_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I]
    ring
  have left (m : ℤ) :
      Complex.exp (-π * ((π * T : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * π * b * m) =
        (freq T a m : ℂ) := by
    rw [show -π * ((π * T : ℝ) : ℂ) * (m : ℂ) ^ 2 + 2 * π * b * m =
      ((-(m * a) : ℤ) : ℂ) * (π * Complex.I) +
        ((-π ^ 2 * (m : ℝ) ^ 2 * T : ℝ) : ℂ) by dsimp [b]; push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    unfold freq
    rw [← sign_neg (m * a)]
    simp only [Complex.ofReal_mul, Complex.ofReal_zpow,
      Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_exp]
  have right (k : ℤ) :
      Complex.exp (-π / ((π * T : ℝ) : ℂ) * ((k : ℂ) + Complex.I * b) ^ 2) =
        (exp (-((k : ℝ) + (a : ℝ) / 2) ^ 2 / T) : ℂ) := by
    rw [hb, Complex.ofReal_exp]
    congr 1
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    have ht : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    field_simp
  have h := Complex.tsum_exp_neg_quadratic
    (show 0 < ((π * T : ℝ) : ℂ).re from hp) b
  simp_rw [left, right, ← Complex.ofReal_tsum] at h
  have hreal : theta T a = 1 / (π * T) ^ (1 / 2 : ℝ) *
      (∑' k : ℤ, exp (-((k : ℝ) + (a : ℝ) / 2) ^ 2 / T)) := by
    apply Complex.ofReal_injective
    unfold theta
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_cpow hp.le, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    exact h
  rw [hreal, one_div ((π * T) ^ (1 / 2 : ℝ)), mul_inv_cancel_left₀ (by positivity)]

private def factor (T : ℝ) (a k : ℤ) : ℝ :=
  exp (-((k : ℝ) ^ 2 + ((k : ℝ) + a) ^ 2) / (2 * T))

private lemma both_sides {f : ℤ → ℝ}
    (h : ∀ k : ℕ → ℤ, (∀ n, (k n : ℝ) ^ 2 = (n : ℝ) ^ 2) → Summable (fun n => f (k n))) :
    Summable f := by
  apply Summable.of_nat_of_neg
  · exact h (fun n : ℕ => (n : ℤ)) (by simp)
  · exact h (fun n : ℕ => -(n : ℤ)) (by simp)

private lemma factor_summable {T : ℝ} (hT : 0 < T) (a : ℤ) :
    Summable (factor T a) := by
  have hg : Summable (fun n : ℕ => exp (-1 / (2 * T)) ^ n) :=
    summable_geometric_of_lt_one (exp_pos _).le
      (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have bound (n : ℕ) (k : ℤ) (hk : (k : ℝ) ^ 2 = (n : ℝ) ^ 2) :
      factor T a k ≤ exp (-1 / (2 * T)) ^ n := by
    rw [factor, ← Real.exp_nat_mul, exp_le_exp,
      hk, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
    linarith only [hn, sq_nonneg ((k : ℝ) + a)]
  apply both_sides
  intro k hk
  refine Summable.of_nonneg_of_le (g := fun n : ℕ => factor T a (k n)) ?_ ?_ hg
  · intro n
    exact (exp_pos _).le
  · intro n
    exact bound n (k n) (hk n)

private lemma factor_sum {T : ℝ} (hT : 0 < T) (a : ℤ) :
    HasSum (factor T a)
      (exp (-(a : ℝ) ^ 2 / (4 * T)) * ((π * T) ^ (1 / 2 : ℝ) * theta T a)) := by
  rw [(factor_summable hT a).hasSum_iff, ← poisson hT a, ← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [factor, ← exp_add]
  congr 1
  ring

private lemma pair_sum {α β : Type} {f : α → ℝ} {g : β → ℝ} {s t : ℝ}
    (h : HasSum f s) (k : HasSum g t) (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) :
    HasSum (fun x : α × β => f x.1 * g x.2) (s * t) := by
  apply HasSum.mul h k
  exact Summable.mul_of_nonneg h.summable k.summable hf hg

private lemma tuple_sum {n : ℕ} (f : Fin n → ℤ → ℝ) (s : Fin n → ℝ)
    (h : ∀ i, HasSum (f i) (s i)) (hf : ∀ i j, 0 ≤ f i j) :
    HasSum (fun k : Fin n → ℤ => ∏ i, f i (k i)) (∏ i, s i) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have ht := ih (fun i => f i.succ) (fun i => s i.succ) (fun i => h i.succ) (fun i => hf i.succ)
    have hm := pair_sum (h 0) ht (hf 0)
      (fun k => Finset.prod_nonneg fun i _ => hf i.succ (k i))
    apply (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).hasSum_iff.mp
    simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ] using hm

private lemma lattice_sum {n : ℕ} {T : ℝ} (hT : 0 < T) (a : Fin n → ℤ) :
    HasSum (gaussTerm a T) (mainTerm a T * ∏ i, theta T (a i)) := by
  have hf : gaussTerm a T = fun k => ∏ i, factor T (a i) (k i) := by
    funext k
    unfold gaussTerm factor
    rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have hpow : (π * T) ^ ((n : ℝ) / 2) = ((π * T) ^ (1 / 2 : ℝ)) ^ n := by
    rw [← Real.rpow_mul_natCast (by positivity), show (1 / 2 : ℝ) * n = (n : ℝ) / 2 by ring]
  have h := tuple_sum (fun i => factor T (a i))
    (fun i => exp (-(a i : ℝ) ^ 2 / (4 * T)) * ((π * T) ^ (1 / 2 : ℝ) * theta T (a i)))
    (fun i => factor_sum hT (a i)) (fun _ _ => (exp_pos _).le)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum,
    ← Finset.sum_div, Finset.sum_neg_distrib, Fin.prod_const, ← hpow] at h
  rw [hf, mainTerm, mul_comm ((π * T) ^ ((n : ℝ) / 2)), mul_assoc]
  exact h

private lemma q_small {T : ℝ} (hT : 1 ≤ T) : exp (-π ^ 2 * T) ≤ 1 / 2 := by
  have h : 1 ≤ π ^ 2 * T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [Real.pi_gt_three] : 1 ≤ π)) hT
  rw [neg_mul, exp_neg, one_div]
  apply inv_anti₀ (by norm_num)
  linarith [Real.add_one_le_exp (π ^ 2 * T)]

-- 从第 d 项起，用公比 1/2 的几何级数同时控制两个尾和。
private lemma freq_bound {T : ℝ} (hT : 1 ≤ T) (a : ℤ) (d n : ℕ) :
    ‖freq T a (↑(n + d))‖ ≤ exp (-π ^ 2 * T) ^ d * (1 / 2 : ℝ) ^ n := by
  have hq := q_small hT
  have hq0 := (exp_pos (-π ^ 2 * T)).le
  rw [Real.norm_eq_abs, freq, abs_mul, abs_neg_one_zpow, one_mul, Real.abs_exp]
  calc
    _ = exp (-π ^ 2 * T) ^ ((n + d) ^ 2) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ exp (-π ^ 2 * T) ^ (n + d) :=
      pow_le_pow_of_le_one hq0 (hq.trans (by norm_num)) (Nat.le_self_pow two_ne_zero _)
    _ ≤ _ := by
      rw [add_comm n d, pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq0 hq n) (pow_nonneg hq0 _)

private lemma theta_bounds {T : ℝ} (hT : 1 ≤ T) (a : ℤ) :
    |theta T a - 1| ≤ 4 * exp (-π ^ 2 * T) ∧
    |theta T a - 1 - 2 * exp (-π ^ 2 * T) * (-1 : ℝ) ^ a| ≤
      4 * exp (-π ^ 2 * T) ^ 2 := by
  let q := exp (-π ^ 2 * T)
  have hb (d : ℕ) : |∑' n : ℕ, freq T a (↑(n + d))| ≤ q ^ d * 2 := by
    rw [← Real.norm_eq_abs]
    exact tsum_of_norm_bounded (hasSum_geometric_two.mul_left (q ^ d)) (freq_bound hT a d)
  have hs : Summable (fun n : ℕ => freq T a (↑n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Summable.of_norm_bounded (summable_geometric_two.mul_left (q ^ 1)) (freq_bound hT a 1))
  have he (m : ℤ) : freq T a (-m) = freq T a m := by
    rw [freq, freq, neg_mul, sign_neg, Int.cast_neg, neg_sq]
  have hn : Summable (fun n : ℕ => freq T a (-(↑n + 1))) := by
    simp_rw [he]
    exact hs
  have h0 : freq T a 0 = 1 := by simp [freq]
  have h1 : freq T a 1 = (-1 : ℝ) ^ a * q := by simp [freq, q]
  have ht : theta T a - 1 = 2 * ∑' n : ℕ, freq T a (↑n + 1) := by
    unfold theta
    rw [tsum_of_add_one_of_neg_add_one hs hn, h0]
    simp_rw [he]
    ring
  rw [ht]
  constructor
  · have h := hb 1
    simp only [Nat.cast_add, Nat.cast_one, pow_one] at h
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    change _ ≤ 4 * q
    linarith only [h]
  · have ht' : (∑' n : ℕ, freq T a (↑n + 1)) =
        (-1 : ℝ) ^ a * q + ∑' n : ℕ, freq T a (↑(n + 2)) := by
      rw [hs.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_add, h1, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat, add_assoc, one_add_one_eq_two]
    rw [ht']
    change |2 * (_ + _) - 2 * q * (-1 : ℝ) ^ a| ≤ 4 * q ^ 2
    rw [show 2 * ((-1 : ℝ) ^ a * q + ∑' n : ℕ, freq T a (↑(n + 2))) -
        2 * q * (-1 : ℝ) ^ a = 2 * ∑' n : ℕ, freq T a (↑(n + 2)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hb 2]

private lemma add_errors {x y z C t : ℝ} (hC : 1 ≤ C) (ht : 0 ≤ t)
    (hx : |x| ≤ 4 * t) (hy : |y| ≤ C * t) (hz : |z| ≤ 4 * C * t) :
    |x + y + z| ≤ C * 9 * t := by
  calc
    _ ≤ |x + y| + |z| := abs_add_le _ _
    _ ≤ (4 * t + C * t) + 4 * C * t :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hx hy)) hz
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hC ht]

-- 乘积的一次项逐坐标相加，两个误差的乘积归入二阶项。
private lemma product_step {x y r s C q : ℝ} (hC : 1 ≤ C) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hx : |x - 1| ≤ 4 * q ∧ |x - 1 - 2 * q * r| ≤ 4 * q ^ 2)
    (hy : |y - 1| ≤ C * q ∧ |y - 1 - 2 * q * s| ≤ C * q ^ 2) :
    |x * y - 1| ≤ C * 9 * q ∧
    |x * y - 1 - 2 * q * (r + s)| ≤ C * 9 * q ^ 2 := by
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hxy : |(x - 1) * (y - 1)| ≤ 4 * C * q ^ 2 := by
    rw [abs_mul, show 4 * C * q ^ 2 = 4 * q * (C * q) by ring]
    exact mul_le_mul hx.1 hy.1 (abs_nonneg _) (by positivity)
  constructor
  · rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by ring]
    exact add_errors hC hq hx.1 hy.1
      (hxy.trans (mul_le_mul_of_nonneg_left (sq_le hq hq') (by positivity)))
  · rw [show x * y - 1 - 2 * q * (r + s) =
        (x - 1 - 2 * q * r) + (y - 1 - 2 * q * s) + (x - 1) * (y - 1) by ring]
    exact add_errors hC (sq_nonneg _) hx.2 hy.2 hxy

private lemma product_bounds {T : ℝ} (hT : 1 ≤ T) {n : ℕ} (a : Fin n → ℤ) :
    |(∏ i, theta T (a i)) - 1| ≤ 9 ^ n * exp (-π ^ 2 * T) ∧
    |(∏ i, theta T (a i)) - 1 - 2 * exp (-π ^ 2 * T) * (∑ i, (-1 : ℝ) ^ (a i))| ≤
      9 ^ n * exp (-π ^ 2 * T) ^ 2 := by
  induction n with
  | zero => simp [le_of_lt (exp_pos _)]
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, pow_succ]
    exact product_step (one_le_pow₀ (by norm_num)) (exp_pos _).le
      ((q_small hT).trans (by norm_num)) (theta_bounds hT (a 0)) (ih fun i => a i.succ)

end GaussianShift

open GaussianShift

theorem OMA.solution : type_of% @OMA.S_mo_16303_c2.main := by
  intro n
  constructor
  · intro T hT a
    have h := lattice_sum hT a
    exact ⟨h.summable, h.tsum_eq⟩
  · refine ⟨(9 : ℝ) ^ n, ?_⟩
    intro T hT a
    have ht : 0 < T := zero_lt_one.trans_le hT
    have hm : 0 ≤ mainTerm a T := by unfold mainTerm; positivity
    have he : exp (-2 * π ^ 2 * T) = exp (-π ^ 2 * T) ^ 2 := by
      rw [sq (exp _), ← exp_add]
      congr 1
      ring
    have hd : latticeSum a T - mainTerm a T =
        ((∏ i, theta T (a i)) - 1) * mainTerm a T := by
      rw [latticeSum, (lattice_sum ht a).tsum_eq]
      ring
    have h := product_bounds hT a
    rw [hd, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hm, he]
    exact ⟨mul_le_mul_of_nonneg_right h.1 hm, mul_le_mul_of_nonneg_right h.2 hm⟩

end
