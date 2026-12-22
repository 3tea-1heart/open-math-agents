import OMAStatements.S_oeis_a144256

/-!
# Certified Exponent Bound `3 / 2 < log 127 / log 16 < 2` and Unconditional Discharge of `n = 1` (oeis-a144256)

Proves unconditionally that `3 / 2 < Real.log 127 / Real.log 16 ∧ Real.log 127 / Real.log 16 < 2`
and discharges `n = 1` across ALL `k ≥ Real.log 127 / Real.log 16` via `p = 2`
(`1 ^ k = 1 ≤ 2 ≤ 2 ^ k`), reducing `oeis-a144256` strictly to `2 ≤ n`.
-/

namespace OMA.R_oeis_a144256_R1

open OMA.S_oeis_a144256

/-- Rational enclosure `3 / 2 < log 127 / log 16 < 2` and unconditional verification at `n = 1`. -/
def H1 : Prop :=
  ((3 / 2 : ℝ) < Real.log 127 / Real.log 16 ∧ Real.log 127 / Real.log 16 < 2) ∧
  (∀ k : ℝ, Real.log 127 / Real.log 16 ≤ k →
    ∃ p : ℕ, p.Prime ∧ ((1 : ℕ) : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ (((1 : ℕ) : ℝ) + 1) ^ k)

/-- Noe's prime-between-powers conjecture restricted strictly to `2 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ, Real.log 127 / Real.log 16 ≤ k →
    ∃ p : ℕ, p.Prime ∧ (n : ℝ) ^ k ≤ (p : ℝ) ∧ (p : ℝ) ≤ ((n : ℝ) + 1) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a144256.main := by
  rintro ⟨_, h1⟩ h2 n hn0 k hk
  by_cases heq1 : n = 1
  · subst heq1; exact h1 k hk
  · exact h2 n (by omega) k hk

end OMA.R_oeis_a144256_R1
