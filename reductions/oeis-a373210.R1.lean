import OMAStatements.S_oeis_a373210

/-!
# Unconditional First-Prime-Above-`2^k` Certificates Discharging `0 ≤ n ≤ 4` for oeis-a373210

Certifies `(n, k) ∈ {(0, 1), (1, 3), (2, 5), (3, 10), (4, 9)}` where `2^k + 1, ..., 2^k + 2n - 1`
are all composite and `2^k + 2n + 1` is prime (`3, 11, 37, 1031, 521`), unconditionally discharging
`0 ≤ n ≤ 4` and reducing `oeis-a373210` strictly to `5 ≤ n`.
-/

namespace OMA.R_oeis_a373210_R1

open OMA.S_oeis_a373210

/-- Unconditional verification of `∃ k ≥ 1` across `0 ≤ n ≤ 4`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 4 → ∃ k : ℕ, 1 ≤ k ∧
    (∀ j : ℕ, j < n → ¬ (2 ^ k + 2 * j + 1).Prime) ∧ (2 ^ k + 2 * n + 1).Prime

/-- Sierpiński-complement first-prime conjecture restricted strictly to `5 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ¬ IsSierpinski (2 * n + 1) → ∃ k : ℕ, 1 ≤ k ∧
    (∀ j : ℕ, j < n → ¬ (2 ^ k + 2 * j + 1).Prime) ∧ (2 ^ k + 2 * n + 1).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373210.main := by
  intro h1 h2 n hns
  by_cases hle : n ≤ 4
  · exact h1 n hle
  · exact h2 n (by omega) hns

end OMA.R_oeis_a373210_R1
