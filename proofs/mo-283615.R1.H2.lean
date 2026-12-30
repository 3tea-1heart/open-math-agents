import OMAReductions.R_mo_283615_R1

/-!
# Binary Expansion Convergence on (0, 1)

Proves that every real number `y ∈ (0, 1)` equals the infinite binary series
`∑ k, (binDigit y (k + 1) : ℝ) / 2 ^ (k + 1)`, where
`binDigit y n = ⌊2 ^ n * y⌋₊ % 2`.
-/

namespace MO283615R1H2

open OMA.S_mo_283615

private lemma floor_two_pow_succ {y : ℝ} (hy : 0 < y) (k : ℕ) :
    ⌊(2 : ℝ) ^ (k + 1) * y⌋₊ = 2 * ⌊(2 : ℝ) ^ k * y⌋₊ + binDigit y (k + 1) := by
  have hpow : (2 : ℝ) ^ (k + 1) * y = 2 * ((2 : ℝ) ^ k * y) := by
    rw [pow_succ]
    ring
  have hnonneg_k : 0 ≤ (2 : ℝ) ^ k * y := by positivity
  have hnonneg_succ : 0 ≤ (2 : ℝ) ^ (k + 1) * y := by positivity
  have hle : ((2 * ⌊(2 : ℝ) ^ k * y⌋₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 1) * y := by
    rw [hpow, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.floor_le hnonneg_k]
  have hlt : (2 : ℝ) ^ (k + 1) * y < ((2 * ⌊(2 : ℝ) ^ k * y⌋₊ + 2 : ℕ) : ℝ) := by
    rw [hpow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ k * y)]
  have h1 : 2 * ⌊(2 : ℝ) ^ k * y⌋₊ ≤ ⌊(2 : ℝ) ^ (k + 1) * y⌋₊ := Nat.le_floor hle
  have h2 : ⌊(2 : ℝ) ^ (k + 1) * y⌋₊ < 2 * ⌊(2 : ℝ) ^ k * y⌋₊ + 2 :=
    (Nat.floor_lt hnonneg_succ).mpr hlt
  unfold binDigit
  omega

private lemma partial_sum_eq {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, (binDigit y (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) =
      (⌊(2 : ℝ) ^ N * y⌋₊ : ℝ) / (2 : ℝ) ^ N := by
  induction N with
  | zero =>
    have h0 : ⌊y⌋₊ = 0 := Nat.floor_eq_zero.mpr hy1
    simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep := floor_two_pow_succ hy0 n
    have hstepR : (⌊(2 : ℝ) ^ (n + 1) * y⌋₊ : ℝ) =
        2 * (⌊(2 : ℝ) ^ n * y⌋₊ : ℝ) + (binDigit y (n + 1) : ℝ) := by
      exact_mod_cast hstep
    rw [hstepR, pow_succ]
    have hpos : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hpos]

end MO283615R1H2

theorem OMA.solution : OMA.R_mo_283615_R1.H2 := by
  intro y hy0 hy1
  have hnonneg : ∀ k : ℕ, 0 ≤ (OMA.S_mo_283615.binDigit y (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    intro k
    positivity
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg y]
  have heq : (fun N : ℕ => ∑ k ∈ Finset.range N,
        (OMA.S_mo_283615.binDigit y (k + 1) : ℝ) / (2 : ℝ) ^ (k + 1)) =
      (fun N : ℕ => (⌊(2 : ℝ) ^ N * y⌋₊ : ℝ) / (2 : ℝ) ^ N) := by
    funext N
    exact MO283615R1H2.partial_sum_eq hy0 hy1 N
  rw [heq]
  have hlow : ∀ N : ℕ, y - (1 / 2 : ℝ) ^ N ≤ (⌊(2 : ℝ) ^ N * y⌋₊ : ℝ) / (2 : ℝ) ^ N := by
    intro N
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ N * y)
    rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ hpos]
    linarith
  have hhigh : ∀ N : ℕ, (⌊(2 : ℝ) ^ N * y⌋₊ : ℝ) / (2 : ℝ) ^ N ≤ y := by
    intro N
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hle : (⌊(2 : ℝ) ^ N * y⌋₊ : ℝ) ≤ (2 : ℝ) ^ N * y := Nat.floor_le (by positivity)
    exact (div_le_iff₀ hpos).mpr (by linarith)
  have hlim_low : Filter.Tendsto (fun N : ℕ => y - (1 / 2 : ℝ) ^ N) Filter.atTop (nhds y) := by
    have h0 : Filter.Tendsto (fun N : ℕ => (1 / 2 : ℝ) ^ N) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [sub_zero] using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_low tendsto_const_nhds hlow hhigh
