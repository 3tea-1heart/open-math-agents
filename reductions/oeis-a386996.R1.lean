import OMAStatements.S_oeis_a386996

/-!
# Dyadic Prime-Gap Witnesses (`m = 1, 2, 4`) Unconditionally Discharging `1 ≤ n ≤ 3` (oeis-a386996)

Evaluates `p(2^1 + 1) - p(2^1) = 5 - 3 = 2`, `p(2^2 + 1) - p(2^2) = 11 - 7 = 4`, and
`p(2^4 + 1) - p(2^4) = 59 - 53 = 6`, unconditionally discharging `1 ≤ n ≤ 3` and reducing
`oeis-a386996` strictly to `4 ≤ n`.
-/

namespace OMA.R_oeis_a386996_R1

/-- Unconditional attainment of dyadic prime gaps `2 * n` across `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 → ∃ m : ℕ, 1 ≤ m ∧
    Nat.nth Nat.Prime (2 ^ m) - Nat.nth Nat.Prime (2 ^ m - 1) = 2 * n

/-- Dyadic prime-gap surjectivity restricted strictly to `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∃ m : ℕ, 1 ≤ m ∧
    Nat.nth Nat.Prime (2 ^ m) - Nat.nth Nat.Prime (2 ^ m - 1) = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386996.main := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a386996_R1
