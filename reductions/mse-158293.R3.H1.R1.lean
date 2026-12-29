import OMAReductions.R_mse_158293_R3

-- Reduction mse-158293.R3.H1.R1 of step mse-158293.R3.H1
-- Credit: @czm111111
-- Source: https://math.stackexchange.com/questions/158293
-- Terminal shadow recurrence from @science-prince in #386053.
-- The error bound is also used in my fixed-lag calculation in #386544.

/-!
Compare the terminal energy with a sliding window of fixed length n.
For q = 2/3, the two shadows at j differ by at most q^n + q^(K-j),
even when the window passes K. The squared energies differ in total by
at most 2 K q^n + 4. This also controls the endpoint correction.

The proposed reference distribution weights odd starts twice as much as
even starts. Its parity probabilities are 2/3 and 1/3. The empirical
input concerns only one finite-window statistic, with no convergence
rate in the window length and no assertion about individual residues.
-/

namespace OMA.R_mse_158293_R3_H1_R1

open Filter Topology Finset OMA.S_mse_158293

/-- Exact finite moment on a parity-weighted block. -/
def H1 : Prop :=
  let B (n : ℕ) : ℝ := (∑ r ∈ range (2^(n+1)), (if Odd r then 2 else 1) *
    ((2/3:ℝ)^n * ((f^[n] r : ℝ)+1) - ((r:ℝ)+1))^2) / (3 * (2:ℝ)^n)
  ∀ n : ℕ, B n = (1 - (4/9:ℝ)^n) / 15

/-- Empirical comparison for long fixed windows, taken before the sample size grows. -/
def H2 : Prop :=
  let B (n : ℕ) : ℝ := (∑ r ∈ range (2^(n+1)), (if Odd r then 2 else 1) *
    ((2/3:ℝ)^n * ((f^[n] r : ℝ)+1) - ((r:ℝ)+1))^2) / (3 * (2:ℝ)^n)
  let W (n j : ℕ) : ℝ := (2/3)^n * ((u (j+n) : ℝ)+1) - ((u j : ℝ)+1)
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ᶠ K : ℕ in atTop,
    |(∑ j ∈ range K, (W n j)^2) - K * B n| ≤ ε*K

lemma error_values (x : ℕ) :
    2*((f x : ℝ)+1)-3*((x : ℝ)+1) =
      if x % 4 = 0 then 1 else if x % 4 = 2 then -1 else 0 := by
  have split : (x : ℝ) = 4 * ((x / 4 : ℕ) : ℝ) + ((x % 4 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod x 4).symm
  rcases (show x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 by omega) with h | h | h | h <;>
    simp [f, h] <;> rw [split, h] <;> norm_num <;> ring

private lemma shadow_bound (d e : ℕ → ℝ) (K : ℕ)
    (he : ∀ j, |e j| ≤ 1) (last : d K = 0)
    (step : ∀ j < K, 3*d j = 2*d (j+1) + e j) :
    ∀ j ≤ K, |d j| ≤ 1 := by
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self => simp [last]
  | of_succ j hj ih =>
    have h := step j hj
    have he' := abs_le.mp (he j)
    obtain ⟨a,b⟩ := abs_le.mp ih
    rw [abs_le]
    constructor <;> linarith

private lemma end_tail (K : ℕ) :
    (∑ j ∈ range K, (2/3:ℝ)^(K-j)) ≤ 2 := by
  induction K with
  | zero => norm_num
  | succ K ih =>
    rw [sum_range_succ]
    have h : (∑ j ∈ range K, (2/3:ℝ)^(K+1-j)) =
        (2/3:ℝ) * (∑ j ∈ range K, (2/3:ℝ)^(K-j)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [show K+1-j=K-j+1 by omega, pow_succ, mul_comm]
    rw [h, show K+1-K=1 by omega, pow_one]
    linarith

private lemma square_diff (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x^2-y^2| ≤ 2 * |x-y| := by
  rw [sq_sub_sq, abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_add_le x y).trans (by linarith)) (abs_nonneg _)

/-- The shorter horizon determines the attenuation of the difference. -/
private lemma pointwise (d : ℕ → ℕ → ℝ)
    (bd : ∀ a j, j ≤ a → |d a j| ≤ 1)
    (join : ∀ a b j, j ≤ a → a ≤ b → d b j - d a j = (2/3:ℝ)^(a-j) * d b a)
    (K n j : ℕ) (hj : j < K) :
    |(d K j)^2 - (d (j+n) j)^2| ≤ 2 * ((2/3:ℝ)^n + (2/3:ℝ)^(K-j)) := by
  have trunc (a b : ℕ) (ha : j ≤ a) (hb : a ≤ b) :
      |d b j - d a j| ≤ (2/3:ℝ)^(a-j) := by
    rw [join a b j ha hb, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2/3:ℝ)^(a-j))]
    exact mul_le_of_le_one_right (by positivity) (bd b a hb)
  apply (square_diff _ _ (bd K j hj.le) (bd (j+n) j (by omega))).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases le_total (j+n) K with h | h
  · have t := trunc (j+n) K (by omega) h
    rw [Nat.add_sub_cancel_left] at t
    exact t.trans (le_add_of_nonneg_right (by positivity))
  · rw [abs_sub_comm]
    exact (trunc K (j+n) hj.le h).trans (le_add_of_nonneg_left (by positivity))

private lemma localize (d : ℕ → ℕ → ℝ)
    (bd : ∀ a j, j ≤ a → |d a j| ≤ 1)
    (join : ∀ a b j, j ≤ a → a ≤ b → d b j - d a j = (2/3:ℝ)^(a-j) * d b a)
    (K n : ℕ) :
    |(∑ j ∈ range K, (d K j)^2) - ∑ j ∈ range K, (d (j+n) j)^2| ≤
      2 * (K * (2/3:ℝ)^n + 2) := by
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun j hj => pointwise d bd join K n j (mem_range.mp hj))).trans
  rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  gcongr
  exact end_tail K

theorem main : H1 → H2 → OMA.R_mse_158293_R3.H1 := by
  intro block empirical
  let B (n : ℕ) : ℝ := (∑ r ∈ range (2^(n+1)), (if Odd r then 2 else 1) *
    ((2/3:ℝ)^n * ((f^[n] r : ℝ)+1) - ((r:ℝ)+1))^2) / (3 * (2:ℝ)^n)
  let W (n j : ℕ) : ℝ := (2/3)^n * ((u (j+n) : ℝ)+1) - ((u j : ℝ)+1)
  let d (K j : ℕ) : ℝ := (2/3)^(K-j)*((u K : ℝ)+1)-((u j : ℝ)+1)
  let e (j : ℕ) : ℝ := 2*((u (j+1) : ℝ)+1)-3*((u j : ℝ)+1)
  have he (j : ℕ) : |e j| ≤ 1 := by
    unfold e
    rw [show u (j+1) = f (u j) from Function.iterate_succ_apply' _ _ _, error_values]
    split_ifs <;> norm_num
  have bd (K : ℕ) : ∀ j ≤ K, |d K j| ≤ 1 := by
    apply shadow_bound (d K) e K he (by simp [d])
    intro j hj
    dsimp [d, e]
    rw [show K-j=K-(j+1)+1 by omega, pow_succ]
    ring
  have join (a b j : ℕ) (ha : j ≤ a) (hb : a ≤ b) :
      d b j - d a j = (2/3:ℝ)^(a-j) * d b a := by
    unfold d
    rw [show b-j=(a-j)+(b-a) by omega, pow_add]
    ring
  have slide (j n : ℕ) : d (j+n) j = W n j := by simp [d, W]
  change Tendsto (fun K : ℕ => ((∑ j ∈ range K, (d K j)^2)+(4/5)*(d K 0)^2)/K)
    atTop (𝓝 (1/15))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/8 := by positivity
  have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).eventually (gt_mem_nhds hp)
  have hr := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 4/9) (by norm_num)).eventually (gt_mem_nhds hp)
  obtain ⟨n, hn, hq', hr'⟩ := ((empirical (ε/8) hp).and (hq.and hr)).exists
  have hB : B n = (1 - (4/9:ℝ)^n) / 15 := block n
  have large : ∀ᶠ K : ℕ in atTop, 16/ε < (K:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hn, large, eventually_gt_atTop (0:ℕ)] with K obs hK kp
  have pos : (0:ℝ) < K := by exact_mod_cast kp
  have big := (div_lt_iff₀ hε).mp hK
  have loc := localize d bd join K n
  simp only [slide] at loc
  change |(∑ j ∈ range K, (W n j)^2) - K * B n| ≤ ε/8*K at obs
  rw [hB] at obs
  have c : (d K 0)^2 ≤ 1 := by
    have h := abs_le.mp (bd K 0 (Nat.zero_le K))
    nlinarith
  have v := sq_nonneg (d K 0)
  have q := mul_lt_mul_of_pos_left hq' pos
  have r := mul_lt_mul_of_pos_left hr' pos
  have r0 : 0 ≤ (K:ℝ) * (4/9:ℝ)^n := by positivity
  obtain ⟨o₁,o₂⟩ := abs_le.mp obs
  obtain ⟨l₁,l₂⟩ := abs_le.mp loc
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
    linarith only [big,c,v,q,r,r0,o₁,l₁]
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
    linarith only [big,c,v,q,r,r0,o₂,l₂]

end OMA.R_mse_158293_R3_H1_R1
