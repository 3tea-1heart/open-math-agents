import OMAReductions.R_oeis_a165722_R1_H1_R1_H2_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A165722
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/63683f1319639871f4232ee3fc2f6aef9e448507/reductions/oeis-a165722.R1.H1.R1.H2.R1.lean

namespace DecimalTail165722

/-- Sum exactly d low digits, counting any leading zeros as zero. -/
private def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => x % 10 + low d (x / 10)

private theorem low_eq (d x : ℕ) (h : x < 10 ^ d) : low d x = (Nat.digits 10 x).sum := by
  induction d generalizing x with
  | zero =>
    rw [Nat.pow_zero] at h
    have hx : x = 0 := by omega
    simp [hx, low]
  | succ d ih =>
    rw [Nat.pow_succ] at h
    rw [low, ih (x / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr h)]
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz), List.sum_cons]

private def total (k : ℕ) : ℕ :=
  low (3 * k / 10) (16 ^ k % 10 ^ (3 * k / 10))

private theorem total_eq (k : ℕ) :
    total k = (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum :=
  low_eq _ _ (Nat.mod_lt _ (Nat.pow_pos (by decide)))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
private theorem check :
    (∀ i : Fin 300, total (i.val + 1201) + 25 ≤ 3 * (i.val + 1201) / 2) ∧
    total 1492 + 25 = 3 * 1492 / 2 := by
  decide +kernel

/-- The least slack in the interval is 25, attained at k = 1492. -/
theorem sharp :
    (∀ k : ℕ, 1200 < k → k ≤ 1500 →
      (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum + 25 ≤ 3 * k / 2) ∧
    (Nat.digits 10 (16 ^ 1492 % 10 ^ (3 * 1492 / 10))).sum + 25 = 3 * 1492 / 2 := by
  constructor
  · intro k hlo hhi
    rw [← total_eq]
    simpa only [Nat.sub_add_cancel (show 1201 ≤ k by omega)] using
      check.1 ⟨k - 1201, by omega⟩
  · rw [← total_eq]
    exact check.2

end DecimalTail165722

theorem OMA.solution : OMA.R_oeis_a165722_R1_H1_R1_H2_R1.H1 := by
  intro k hlo hhi
  exact (Nat.le_add_right _ 25).trans (DecimalTail165722.sharp.1 k hlo hhi)
