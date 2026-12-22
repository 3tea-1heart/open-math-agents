import OMAStatements.S_mo_25661
import Mathlib

/-!
# Elimination of `m ≤ t + 1` in the Generalized Erdős–Moser Equation (mo-25661)

For every `0 < t`, `1 < m`, and `1 < k`, each summand `((a : ℝ) + 1) ^ k` (`a < m - 1`) is
strictly smaller than `(m : ℝ) ^ k`, so `∑_{a < m - 1} (a + 1)^k < (m - 1) * m^k`. Whenever
`m ≤ t + 1`, `(m - 1 : ℝ) ≤ t`, making equality impossible and reducing `mo-25661` strictly to
`t + 2 ≤ m`.
-/

namespace OMA.R_mo_25661_R1

open scoped BigOperators

/-- Strict inequality `∑_{a < m - 1} (a + 1)^k < t * m^k` for all `1 < m ≤ t + 1` and `1 < k`. -/
def H1 : Prop :=
  ∀ (t m : ℕ), 0 < t → 1 < m → m ≤ t + 1 → ∀ k : ℝ, 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) <
      (t : ℝ) * Real.rpow (m : ℝ) k

/-- Irrationality of `k / m` in the generalized Erdős–Moser equation restricted to `t + 2 ≤ m`. -/
def H2 : Prop :=
  ∀ (t m : ℕ), 0 < t → t + 2 ≤ m → ∀ k : ℝ, 1 < k →
    (∑ a ∈ Finset.range (m - 1), Real.rpow ((a : ℝ) + 1) k) =
      (t : ℝ) * Real.rpow (m : ℝ) k →
    ∀ r : ℚ, k / (m : ℝ) ≠ (r : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_25661.main := by
  intro h1 h2 t m ht hm k hk heq r
  by_cases hle : m ≤ t + 1
  · exact absurd heq (ne_of_lt (h1 t m ht hm hle k hk))
  · exact h2 t m ht (by omega) k hk heq r

end OMA.R_mo_25661_R1
