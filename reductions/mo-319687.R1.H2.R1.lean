import OMAReductions.R_mo_319687_R1

/-!
# Dyadic `4^k` Reduction of the Upper Bound in mo-319687.R1.H2

Because `primePartitionCount` is monotone, establishing a `√`-free upper bound
`(primePartitionCount (4 ^ k) : ℝ) ≤ C₀ * 2 ^ k` along powers of four implies
`(primePartitionCount N : ℝ) ≤ (2 * C₀) * Real.sqrt N` for all `4 ^ K ≤ N`.
-/

namespace OMA.R_mo_319687_R1_H2_R1

open OMA.S_mo_319687 Filter

/-- Monotonicity of `primePartitionCount` and `4 ^ k` bracketing of positive integers via `Nat.log 4`. -/
def H1 : Prop :=
  Monotone primePartitionCount ∧
  ∀ N : ℕ, 1 ≤ N →
    4 ^ Nat.log 4 N ≤ N ∧ N < 4 ^ (Nat.log 4 N + 1) ∧
      ((2 : ℝ) ^ Nat.log 4 N) ≤ Real.sqrt N

/-- Square-root-free upper bound along the dyadic powers `N = 4 ^ k`. -/
def H2 : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    (primePartitionCount (4 ^ k) : ℝ) ≤ C₀ * (2 : ℝ) ^ k

theorem main : H1 → H2 → OMA.R_mo_319687_R1.H2 := by
  rintro ⟨hmono, hlog⟩ ⟨C₀, hC₀, K, hK⟩
  refine ⟨2 * C₀, by positivity, eventually_atTop.mpr ⟨4 ^ K, fun N hNK => ?_⟩⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow K 4 (by decide)) hNK
  obtain ⟨_, hlt, hsqrt⟩ := hlog N hN1
  have hKk : K ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by decide : 1 < 4) hNK
  have hle_cnt : (primePartitionCount N : ℝ) ≤ (primePartitionCount (4 ^ (Nat.log 4 N + 1)) : ℝ) := by
    exact_mod_cast hmono (Nat.le_of_lt hlt)
  have hdyad := hK (Nat.log 4 N + 1) (by omega)
  calc (primePartitionCount N : ℝ)
      ≤ C₀ * (2 : ℝ) ^ (Nat.log 4 N + 1) := le_trans hle_cnt hdyad
    _ = (2 * C₀) * (2 : ℝ) ^ Nat.log 4 N := by rw [pow_succ]; ring
    _ ≤ (2 * C₀) * Real.sqrt N := mul_le_mul_of_nonneg_left hsqrt (by positivity)

end OMA.R_mo_319687_R1_H2_R1
