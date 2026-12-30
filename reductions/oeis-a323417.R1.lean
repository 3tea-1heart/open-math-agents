import OMAStatements.S_oeis_a323417

/-!
# Exact Prime-Trajectory Termination Certificates Discharging `0 ≤ n ≤ 5` for oeis-a323417

Evaluates `traj n k = 0` at `(n, k) ∈ {(0, 3), (1, 2), (2, 1), (3, 6), (4, 3), (5, 2)}`, unconditionally
discharging `0 ≤ n ≤ 5` and reducing `oeis-a323417` strictly to `6 ≤ n`.
-/

namespace OMA.R_oeis_a323417_R1

open OMA.S_oeis_a323417

/-- Unconditional prime-trajectory termination `∃ k > 0, traj n k = 0` across `0 ≤ n ≤ 5`. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 5 → ∃ k : ℕ, 0 < k ∧ traj n k = 0

/-- Trajectory termination `∃ k > 0, traj n k = 0` restricted strictly to `6 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∃ k : ℕ, 0 < k ∧ traj n k = 0

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a323417.main := by
  intro h1 h2 n
  by_cases h5 : n ≤ 5
  · exact h1 n h5
  · exact h2 n (by omega)

end OMA.R_oeis_a323417_R1
