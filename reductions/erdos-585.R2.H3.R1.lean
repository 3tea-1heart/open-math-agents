import OMAReductions.R_erdos_585_R2

/-!
# Dyadic Subsequence Reduction Eliminating `Real.log`, `Real.rpow`, and `IsBigO` for Erdős Problem 585 (`R2.H3`)

Reduces the polylogarithmic upper bound `∃ C : ℝ, maxEdges n =O[atTop] (n * (log n)^C)` in
`erdos-585.R2.H3` to:
- `H1`: monotonicity of `maxEdges n` (`∀ m n, m ≤ n → maxEdges m ≤ maxEdges n`);
- `H2`: a purely polynomial-in-`j` upper bound along dyadic scales `n = 2 ^ j`
  (`∃ k : ℕ, ∃ M : ℝ, 0 < M ∧ ∀ᶠ j : ℕ in atTop, (maxEdges (2 ^ j) : ℝ) ≤ M * (2 ^ j : ℝ) * (j : ℝ) ^ k`).

For sufficiently large `n`, setting `j := Nat.log 2 n + 1` gives `n ≤ 2 ^ j ≤ 2 * n` and
`j ≤ 3 * Real.log n` (using `Real.log_two_gt_d9`), lifting the dyadic bound directly into
`IsBigO` with integer exponent `(k : ℝ)`.
-/

namespace OMA.R_erdos_585_R2_H3_R1

open OMA.S_erdos_585 Filter Asymptotics

/-- Monotonicity of the maximum edge count `maxEdges n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, m ≤ n → maxEdges m ≤ maxEdges n

/-- Dyadic polylogarithmic upper bound along powers of two `n = 2 ^ j`, with integer exponent `k`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∃ M : ℝ, 0 < M ∧
    ∀ᶠ j : ℕ in atTop, (maxEdges (2 ^ j) : ℝ) ≤ M * (2 ^ j : ℝ) * (j : ℝ) ^ k

theorem main : H1 → H2 → OMA.R_erdos_585_R2.H3 := by
  rintro hmono ⟨k, M, hM, hdyadic⟩
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp hdyadic
  refine ⟨(k : ℝ), ?_⟩
  rw [Asymptotics.isBigO_iff]
  refine ⟨2 * 3 ^ k * M, ?_⟩
  filter_upwards [eventually_ge_atTop (max 4 (2 ^ J₀))] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnJ : 2 ^ J₀ ≤ n := le_trans (le_max_right _ _) hn
  let j : ℕ := Nat.log 2 n + 1
  have hjJ : J₀ ≤ j := by
    have hlog : J₀ ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hnJ
    omega
  have hn_le : n ≤ 2 ^ j := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have h2j_le : 2 ^ j ≤ 2 * n := by
    have hpow_le : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hmul : 2 ^ j = 2 * 2 ^ Nat.log 2 n := by
      dsimp [j]
      rw [pow_succ, mul_comm]
    omega
  have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have h4 : (Real.exp 1 : ℝ) ≤ (n : ℝ) := by
      have hexp : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hle := Real.log_le_log hpos h4
    rwa [Real.log_exp] at hle
  have hj_le_log : (j : ℝ) ≤ 3 * Real.log (n : ℝ) := by
    have hpow_le : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hpow_pos : (0 : ℝ) < ((2 ^ Nat.log 2 n : ℕ) : ℝ) := by positivity
    have hll := Real.log_le_log hpow_pos hpow_le
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hll
    have hmul : ((Nat.log 2 n : ℕ) : ℝ) * ((1 : ℝ) / 2) ≤ ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
    have hjR : (j : ℝ) = ((Nat.log 2 n : ℕ) : ℝ) + 1 := by
      dsimp [j]; push_cast; ring
    linarith
  have hmax_le : (maxEdges n : ℝ) ≤ (maxEdges (2 ^ j) : ℝ) := by
    exact_mod_cast hmono n (2 ^ j) hn_le
  have h2j_real : ((2 : ℝ) ^ j) ≤ 2 * (n : ℝ) := by
    have : ((2 ^ j : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2j_le
    simpa [Nat.cast_pow] using this
  have hjk_le : (j : ℝ) ^ k ≤ (3 * Real.log (n : ℝ)) ^ k :=
    pow_le_pow_left₀ (Nat.cast_nonneg j) hj_le_log k
  have hbound := hJ₀ j hjJ
  have hlog_nonneg : (0 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hrhs_nonneg : (0 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) ^ (k : ℝ) := by
    rw [Real.rpow_natCast]
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hrhs_nonneg, Real.rpow_natCast]
  calc (maxEdges n : ℝ)
      ≤ (maxEdges (2 ^ j) : ℝ) := hmax_le
    _ ≤ M * (2 ^ j : ℝ) * (j : ℝ) ^ k := hbound
    _ ≤ M * (2 * (n : ℝ)) * (3 * Real.log (n : ℝ)) ^ k := by
        have h1 : M * (2 ^ j : ℝ) ≤ M * (2 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h2j_real hM.le
        exact mul_le_mul h1 hjk_le (by positivity) (by positivity)
    _ = 2 * 3 ^ k * M * ((n : ℝ) * Real.log (n : ℝ) ^ k) := by
        rw [mul_pow]; ring

end OMA.R_erdos_585_R2_H3_R1
