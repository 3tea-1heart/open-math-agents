import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Interval.Finset.Nat

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2`.

Factors the double sum over `g` and `L`, bounds `∑_{g=1}^N 1 / (g √g) ≤ 3` by telescoping
`2 / √(g - 1) - 2 / √g`, bounds the harmonic sum `∑_{L=1}^N 1 / L ≤ 1 + log N ≤ 1 + log (2x)`,
and absorbs `1 + log (2x)` into the `x^(47κ/200)` excess power saving from `√(x^(κ/100) x^(-κ/2))`.
-/

open Filter Finset Real

private lemma sum_inv_mul_sqrt_le_sub (N : ℕ) (hN : 1 ≤ N) :
    (∑ g ∈ Icc 1 N, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) ≤ 3 - 2 / sqrt (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext a
        simp only [mem_Icc, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hs1 : (0 : ℝ) < sqrt (k : ℝ) := Real.sqrt_pos.mpr hkpos
      have hs2 : (0 : ℝ) < sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1pos
      have hstep :
          (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * sqrt ((k + 1 : ℕ) : ℝ)) ≤
            2 / sqrt (k : ℝ) - 2 / sqrt ((k + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hs1.ne' hs2.ne']
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hsq1 : sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hkpos.le
        have hsq2 : sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1pos.le
        have hsum_pos : (0 : ℝ) < sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ) := by positivity
        have hmul_le : sqrt (k : ℝ) * sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          have hle : sqrt (k : ℝ) ≤ sqrt ((k + 1 : ℕ) : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
          calc
            sqrt (k : ℝ) * sqrt ((k + 1 : ℕ) : ℝ)
                ≤ sqrt ((k + 1 : ℕ) : ℝ) * sqrt ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right hle hs2.le
            _ = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1pos.le
        have hdiff :
            (sqrt ((k + 1 : ℕ) : ℝ) - sqrt (k : ℝ)) *
              (sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ)) = 1 := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          nlinarith [hsq1, hsq2, hcast]
        have hkey :
            sqrt (k : ℝ) * (sqrt ((k + 1 : ℕ) : ℝ) + sqrt (k : ℝ)) ≤
              2 * ((k + 1 : ℕ) : ℝ) := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          nlinarith [hsq1, hmul_le, hcast]
        have hkey2 :
            sqrt (k : ℝ) ≤
              2 * ((k + 1 : ℕ) : ℝ) * (sqrt ((k + 1 : ℕ) : ℝ) - sqrt (k : ℝ)) := by
          nlinarith [hkey, hdiff, hsum_pos]
        have := mul_le_mul_of_nonneg_right hkey2 hs2.le
        linarith
      linarith

private lemma sum_inv_mul_sqrt_le (N : ℕ) :
    (∑ g ∈ Icc 1 N, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) ≤ 3 := by
  rcases eq_or_ne N 0 with rfl | hN
  · norm_num
  · have h1 := sum_inv_mul_sqrt_le_sub N (Nat.one_le_iff_ne_zero.mpr hN)
    have hpos : (0 : ℝ) ≤ 2 / sqrt (N : ℝ) := by positivity
    linarith

private lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ L ∈ Icc 1 N, (1 : ℝ) / (L : ℝ)) ≤ 1 + log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hsplit : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
        ext a
        simp only [mem_Icc, mem_insert]
        omega
      rw [hsplit, sum_insert (by simp)]
      have hih := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog : log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
      have hfrac : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        field_simp [hk1pos.ne']
        linarith
      linarith

private lemma sum_inv_le_of_le (N : ℕ) {y : ℝ} (hy : 1 ≤ y) (hNy : (N : ℝ) ≤ y) :
    (∑ L ∈ Icc 1 N, (1 : ℝ) / (L : ℝ)) ≤ 1 + log y := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hlog : 0 ≤ log y := Real.log_nonneg hy
    norm_num
    linarith
  · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
    have h1 := sum_inv_le_one_add_log N hN1
    have h2 : log (N : ℝ) ≤ log y := Real.log_le_log (by positivity) hNy
    linarith

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro κ A B hκ hA hB
  refine ⟨288 * sqrt (A * B), by positivity, ?_⟩
  have hε : (0 : ℝ) < 47 * κ / 200 := by positivity
  have h_asymp :=
    (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hε).bound (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h_asymp, eventually_gt_atTop (max 1 (Real.exp (1 + log 2)))] with x hlog_bd hx_big
  intro v r s hx1 hv _hr W m hm
  dsimp only
  have hx0 : (0 : ℝ) < x := zero_lt_one.trans hx1
  have hlog_pos : 0 < log x := Real.log_pos hx1
  have hexp_lt : Real.exp (1 + log 2) < x := lt_of_le_of_lt (le_max_right _ _) hx_big
  have h1log2_lt : 1 + log 2 < log x := by
    have := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rwa [Real.log_exp] at this
  have hlog_rpow : log x ≤ (1 / 2 : ℝ) * x ^ (47 * κ / 200) := by
    simpa only [Real.norm_eq_abs, rpow_one, abs_of_nonneg hlog_pos.le,
      abs_of_nonneg (rpow_nonneg hx0.le _)] using hlog_bd
  have hlog2x : 1 + log (2 * x) ≤ x ^ (47 * κ / 200) := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith
  have hfactor :
      (∑ g ∈ Icc 1 ⌊x ^ r⌋₊, ∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊,
        4 * ((24 * x ^ (1 - v) * (x ^ v) ^ 2 / (x ^ s * ((g : ℝ) * sqrt (g : ℝ)) * (L : ℝ))) *
          W ^ 2 * sqrt ((m : ℝ) * A * x ^ (-κ / 2)))) =
      (96 * x ^ (1 + v - s) * W ^ 2 * sqrt ((m : ℝ) * A * x ^ (-κ / 2))) *
        ((∑ g ∈ Icc 1 ⌊x ^ r⌋₊, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) *
          (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ))) := by
    have hxpow : x ^ (1 - v) * (x ^ v) ^ 2 / x ^ s = x ^ (1 + v - s) := by
      rw [sq, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
      congr 1
      ring
    rw [Finset.sum_mul, Finset.mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine sum_congr rfl fun L _ => ?_
    rw [← hxpow]
    ring
  rw [hfactor]
  have hm_bd : sqrt ((m : ℝ) * A * x ^ (-κ / 2)) ≤ sqrt (A * B) * x ^ (-(49 * κ / 200)) := by
    have h1 : (m : ℝ) * A * x ^ (-κ / 2) ≤ (A * B) * x ^ (-(49 * κ / 100)) := by
      have hmul : (m : ℝ) * A * x ^ (-κ / 2) ≤ (B * x ^ (κ / 100)) * A * x ^ (-κ / 2) := by
        gcongr
      calc
        (m : ℝ) * A * x ^ (-κ / 2) ≤ (B * x ^ (κ / 100)) * A * x ^ (-κ / 2) := hmul
        _ = (A * B) * (x ^ (κ / 100) * x ^ (-κ / 2)) := by ring
        _ = (A * B) * x ^ (-(49 * κ / 100)) := by
          rw [← Real.rpow_add hx0]
          congr 2
          ring
    calc
      sqrt ((m : ℝ) * A * x ^ (-κ / 2))
          ≤ sqrt ((A * B) * x ^ (-(49 * κ / 100))) := Real.sqrt_le_sqrt h1
      _ = sqrt (A * B) * sqrt (x ^ (-(49 * κ / 100))) := Real.sqrt_mul (by positivity) _
      _ = sqrt (A * B) * x ^ (-(49 * κ / 200)) := by
        rw [Real.sqrt_eq_rpow (x ^ (-(49 * κ / 100))), ← Real.rpow_mul hx0.le]
        congr 2
        ring
  have hg_bd : (∑ g ∈ Icc 1 ⌊x ^ r⌋₊, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) ≤ 3 :=
    sum_inv_mul_sqrt_le _
  have hL_bd : (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ)) ≤ 1 + log (2 * x) := by
    refine sum_inv_le_of_le _ (by linarith) ?_
    have hxv : x ^ v ≤ x := by
      simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le hx1.le hv
    calc
      (⌊2 * x ^ v⌋₊ : ℝ) ≤ 2 * x ^ v := Nat.floor_le (by positivity)
      _ ≤ 2 * x := by linarith
  have hsum_nonneg :
      0 ≤ (∑ g ∈ Icc 1 ⌊x ^ r⌋₊, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) :=
    sum_nonneg fun _ _ => by positivity
  have hL_nonneg :
      0 ≤ (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ)) :=
    sum_nonneg fun _ _ => by positivity
  have hprod_sums :
      (∑ g ∈ Icc 1 ⌊x ^ r⌋₊, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) *
        (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ)) ≤
      3 * x ^ (47 * κ / 200) := by
    have hL2 : (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ)) ≤ x ^ (47 * κ / 200) :=
      hL_bd.trans hlog2x
    exact mul_le_mul hg_bd hL2 hL_nonneg (by norm_num)
  have hpref :
      96 * x ^ (1 + v - s) * W ^ 2 * sqrt ((m : ℝ) * A * x ^ (-κ / 2)) ≤
      96 * x ^ (1 + v - s) * W ^ 2 * (sqrt (A * B) * x ^ (-(49 * κ / 200))) := by
    gcongr
  calc
    (96 * x ^ (1 + v - s) * W ^ 2 * sqrt ((m : ℝ) * A * x ^ (-κ / 2))) *
        ((∑ g ∈ Icc 1 ⌊x ^ r⌋₊, (1 : ℝ) / ((g : ℝ) * sqrt (g : ℝ))) *
          (∑ L ∈ Icc 1 ⌊2 * x ^ v⌋₊, (1 : ℝ) / (L : ℝ)))
        ≤ (96 * x ^ (1 + v - s) * W ^ 2 * (sqrt (A * B) * x ^ (-(49 * κ / 200)))) *
            (3 * x ^ (47 * κ / 200)) :=
      mul_le_mul hpref hprod_sums (mul_nonneg hsum_nonneg hL_nonneg) (by positivity)
    _ = 288 * sqrt (A * B) * W ^ 2 *
          (x ^ (1 + v - s) * (x ^ (-(49 * κ / 200)) * x ^ (47 * κ / 200))) := by ring
    _ = 288 * sqrt (A * B) * W ^ 2 * x ^ (1 + v - s - κ / 100) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      congr 2
      ring
