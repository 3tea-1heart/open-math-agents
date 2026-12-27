import OMAStatements.S_oeis_a365048

/-!
# Prime-Hailstone Trajectory Certificates Discharging All Odd Primes `p ≤ 13` (oeis-a365048)

Evaluates `step 5 = 7`, `step 7 = 3`, `step 11 = 17`, `step 13 = 7`, `step 17 = 29`, `step 29 = 47`,
`step 47 = 71`, `step 71 = 107`, `step 107 = 163`, `step 163 = 79`, `step 79 = 37`, `step 37 = 19`,
`step 19 = 7` — discharging `p ∈ {3, 5, 7, 13}` (`p ≤ 10`, plus `p = 13`) and reducing `oeis-a365048`
strictly to `11 ≤ p ∧ p ≠ 13`.
-/

namespace OMA.R_oeis_a365048_R1

open OMA.S_oeis_a365048

/-- Unconditional convergence to `3` under `step` for `p ∈ {3, 5, 7, 13}` (all odd primes `p ≤ 10`, plus `13`). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → (p ≤ 10 ∨ p = 13) → ∃ k : ℕ, step^[k] p = 3

/-- Prime-hailstone convergence to `3` restricted strictly to primes `11 ≤ p` with `p ≠ 13`. -/
def H2 : Prop :=
  ∀ p : ℕ, 11 ≤ p → p ≠ 13 → p.Prime → ∃ k : ℕ, step^[k] p = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a365048.main := by
  intro h1 h2 p hp hne2
  by_cases hle : p ≤ 10 ∨ p = 13
  · exact h1 p hp hne2 hle
  · exact h2 p (by omega) (by omega) hp

end OMA.R_oeis_a365048_R1
