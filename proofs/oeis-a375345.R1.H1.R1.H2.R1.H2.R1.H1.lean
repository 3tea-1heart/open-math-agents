import OMAReductions.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1

/-!
Every summand is nonnegative. A single endpoint for each row certifies
the whole triangular region, including the initial entry.
-/
open OMA.S_oeis_a375345 (b)

private theorem growth (n : ℕ) : Monotone (b n) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [b]
  exact Nat.le_add_right _ _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem ends : ∀ n : Fin 601, 300 < n.val → b n.val (n.val-1) < 3*n.val := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a375345_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n m lo hi _ le
  exact lt_of_le_of_lt (growth n le) (ends ⟨n,by omega⟩ lo)
