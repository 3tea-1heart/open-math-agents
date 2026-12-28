import OMAStatements.S_oeis_a395976

-- Bessel 系数与外层 Stirling 卷积的分解参见 Le Duy Phuc 的预印本
-- https://doi.org/10.5281/zenodo.24521402 第 2、6 节。

open OMA.S_oeis_a395976
open Filter Finset
open Real hiding cauchy
open scoped Nat Topology Asymptotics

-- n ≥ 1 时的归一化尺度为 Γ(n) / 4ⁿ。
private noncomputable def weight (n : ℕ) : ℝ := ((n - 1)! : ℝ) / 4 ^ n

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma fac_pair (i j : ℕ) :
    (i + 1)! * (j + 1)! ≤ (i + j + 1)! := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, Nat.succ_add, Nat.factorial_succ (i + 1),
      Nat.factorial_succ (i + j + 1), mul_assoc]
    exact Nat.mul_le_mul (by omega) ih

-- 单独取出两端，其余 m 项各至多为 m!。
private lemma fac_sum (m : ℕ) :
    ∑ k ∈ range (m + 2), (k ! : ℝ) * ((m + 1 - k)! : ℝ) ≤
      3 * ((m + 1)! : ℝ) := by
  have h : ∑ k ∈ range m, ((k + 1)! : ℝ) * ((m + 1 - (k + 1))! : ℝ) ≤
      ∑ _k ∈ range m, (m ! : ℝ) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hpair := fac_pair k (m - k - 1)
    rw [show m - k - 1 + 1 = m + 1 - (k + 1) by omega,
        show k + (m - k - 1) + 1 = m by omega] at hpair
    exact_mod_cast hpair
  rw [sum_const, card_range, nsmul_eq_mul] at h
  rw [sum_range_succ, sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
  have hm : (m : ℝ) * m ! ≤ ((m + 1)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    gcongr
    linarith
  linarith

private noncomputable def middle (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n - 1), f (k + 1) * g (n - (k + 1))

private lemma middle_weight (m : ℕ) :
    middle weight weight (m + 3) ≤ 3 / ((m : ℝ) + 2) * weight (m + 3) := by
  unfold middle weight
  rw [show m + 3 - 1 = m + 2 by omega]
  calc
    _ = (∑ k ∈ range (m + 2), (k ! : ℝ) * ((m + 1 - k)! : ℝ)) / 4 ^ (m + 3) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.mp hk
      rw [div_mul_div_comm, ← pow_add, show k + 1 + (m + 3 - (k + 1)) = m + 3 by omega,
        show m + 3 - (k + 1) - 1 = m + 1 - k by omega, Nat.add_sub_cancel]
    _ ≤ 3 * ((m + 1)! : ℝ) / 4 ^ (m + 3) := by gcongr; exact fac_sum m
    _ = _ := by
      rw [Nat.factorial_succ (m + 1)]
      push_cast
      field_simp
      ring

private lemma weight_bound {f : ℕ → ℝ} {x : ℝ}
    (hf : Tendsto (fun n => f n / weight n) atTop (𝓝 x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |f n| ≤ C * weight n := by
  obtain ⟨C, hC⟩ := hf.abs.bddAbove_range
  have h (n : ℕ) : |f n / weight n| ≤ C := hC (Set.mem_range_self n)
  refine ⟨C, (abs_nonneg _).trans (h 0), fun n => ?_⟩
  simpa only [abs_div, abs_of_pos (weight_pos n), div_le_iff₀ (weight_pos n)] using h n

-- 阶乘尺度下，卷积极限中只留下两个端点。
private lemma cauchy_limit {f g : ℕ → ℝ} {x y : ℝ}
    (hf : Tendsto (fun n => f n / weight n) atTop (𝓝 x))
    (hg : Tendsto (fun n => g n / weight n) atTop (𝓝 y)) :
    Tendsto (fun n => cauchy f g n / weight n) atTop (𝓝 (f 0 * y + x * g 0)) := by
  obtain ⟨C, hC, hCf⟩ := weight_bound hf
  obtain ⟨D, hD, hDg⟩ := weight_bound hg
  have hm : Tendsto (fun n => middle f g n / weight n) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 3]
    refine squeeze_zero_norm (a := fun m : ℕ => C * D * 3 / ((m : ℝ) + 2)) ?_ ?_
    · intro m
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (weight_pos _), div_le_iff₀ (weight_pos _)]
      calc
        _ ≤ ∑ k ∈ range (m + 3 - 1), |f (k + 1) * g (m + 3 - (k + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ C * D * middle weight weight (m + 3) := by
          unfold middle
          rw [Finset.mul_sum]
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul, mul_mul_mul_comm C D]
          exact mul_le_mul (hCf _) (hDg _) (abs_nonneg _) (mul_nonneg hC (weight_pos _).le)
        _ ≤ C * D * (3 / ((m : ℝ) + 2) * weight (m + 3)) :=
          mul_le_mul_of_nonneg_left (middle_weight m) (mul_nonneg hC hD)
        _ = _ := by ring
    · exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h := hm.add ((hg.const_mul (f 0)).add (hf.mul_const (g 0)))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold cauchy middle
  rw [sum_range_succ, sum_range_succ', Nat.sub_self, Nat.sub_zero, Nat.succ_sub_one]
  ring

private lemma cast_factorial_pred {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * ((n - 1)! : ℝ) = (n ! : ℝ) := by
  exact_mod_cast Nat.mul_factorial_pred hn.ne'

-- Wallis 乘积给出 bₙ 的精确归一化形式。
private lemma bessel_limit :
    Tendsto (fun n => bessel n / weight n) atTop (𝓝 (1 / π)) := by
  have ht := Stirling.tendsto_self_div_two_mul_self_add_one.div
    Wallis.tendsto_W_nhds_pi_div_two pi_div_two_pos.ne'
  rw [show (1 / 2 : ℝ) / (π / 2) = 1 / π by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (n : ℝ) / (2 * n + 1) / Wallis.W n = bessel n / weight n
  rw [bessel, weight, Wallis.W_eq_factorial_ratio, pow_mul,
      show (64 : ℝ) ^ n = 4 ^ n * (2 ^ 4) ^ n by rw [← mul_pow]; norm_num,
      ← cast_factorial_pred hn]
  field_simp

private lemma square_limit :
    Tendsto (fun n => cauchy bessel bessel n / weight n) atTop (𝓝 (2 / π)) := by
  have h0 : bessel 0 = 1 := by norm_num [bessel]
  have h := cauchy_limit bessel_limit bessel_limit
  rwa [h0, show (1 : ℝ) * (1 / π) + 1 / π * 1 = 2 / π by ring] at h

-- 题面主项除以 Γ(n)/4ⁿ 后为 2e² / (√π · stirlingSeq n)。
private lemma leading_limit :
    Tendsto (fun n => leading n / weight n) atTop (𝓝 (exp 2 * (2 / π))) := by
  have ht := (tendsto_const_nhds (x := 2 * exp 2)).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (√π)) (by positivity)
  rw [mul_self_sqrt pi_pos.le, show 2 * exp 2 / π = exp 2 * (2 / π) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  change 2 * exp 2 / (√π * Stirling.stirlingSeq n) = leading n / weight n
  have h2 : (2 : ℝ) ^ (3 / 2 : ℝ) = √2 * 2 := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add_one (by norm_num),
      ← sqrt_eq_rpow]
  rw [leading, weight, Stirling.stirlingSeq, rpow_sub hn', rpow_natCast,
      ← sqrt_eq_rpow, rpow_sub (by norm_num : (0 : ℝ) < 2),
      rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), rpow_two,
      show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num, h2, exp_sub,
      sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_pow, ← exp_nat_mul, mul_one,
      ← cast_factorial_pred hn]
  field_simp
  simp [sq_sqrt hn'.le]

private lemma equivalent_leading {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / weight n) atTop (𝓝 (exp 2 * (2 / π)))) :
    f ~[atTop] leading := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hne : exp 2 * (2 / π) ≠ 0 := by positivity
  have h := hf.div leading_limit hne
  rw [div_self hne] at h
  exact h.congr fun n => div_div_div_cancel_right₀ (weight_pos n).ne' _ _

-- 平方后用 2(4A)^(2n)/(n-2)! 控制修正项。
private lemma correction_limit {s : ℕ → ℝ} {A : ℝ}
    (hs : ∀ n, |s n| ≤ A ^ n * √(n ! : ℝ)) :
    Tendsto (fun n => s n / weight n) atTop (𝓝 0) := by
  have ht := (FloorSemiring.tendsto_mul_pow_div_factorial_sub_atTop
    (2 : ℝ) ((4 * A) ^ 2) 2).sqrt
  rw [sqrt_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (weight_pos n)]
  refine (div_le_div_of_nonneg_right (hs n) (weight_pos n).le).trans (le_sqrt_of_sq_le ?_)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  rw [weight, div_pow, mul_pow, sq_sqrt (by positivity), Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 by omega, Nat.factorial_succ (m + 1), Nat.factorial_succ m,
      pow_right_comm (4 * A), mul_pow (4 : ℝ) A]
  push_cast
  calc
    _ = ((4 : ℝ) ^ (m + 2) * A ^ (m + 2)) ^ 2 / (m ! : ℝ) *
        (((m : ℝ) + 1 + 1) / (m + 1)) := by
      field_simp
    _ ≤ ((4 : ℝ) ^ (m + 2) * A ^ (m + 2)) ^ 2 / (m ! : ℝ) * 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    _ = _ := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a395976.main := by
  constructor
  · apply equivalent_leading
    exact (square_limit.const_mul (exp 2)).congr fun n => (mul_div_assoc _ _ _).symm
  · intro s E A hs0 hs hE
    have hB : ∀ᶠ n in atTop, cauchy bessel bessel n ≠ 0 := by
      filter_upwards [square_limit.eventually_ne (by positivity : (2 : ℝ) / π ≠ 0)] with n hn
      exact fun hz => hn (by rw [hz, zero_div])
    have hEn : Tendsto (fun n => E n / weight n) atTop (𝓝 (exp 2 * (2 / π))) := by
      refine (hE.mul square_limit).congr' ?_
      filter_upwards [hB] with n hn
      exact div_mul_div_cancel₀ hn
    apply equivalent_leading
    simpa only [hs0, one_mul, zero_mul, add_zero] using cauchy_limit (correction_limit hs) hEn
