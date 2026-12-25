import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H1.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H1.R1
-- Credit: @SultanovIlnur
-- Take k = 1. The window holds n = 1051, 1563 and 1819 (1307 has n % 3 = 2). Each reaches the
-- cycle 1, 4, 2 quickly: 653, 656 and 656 of the first 1955 iterates are odd, at most 755.
-- The count is computed by a step-by-step recursion, checked by the kernel.

open Function CollatzConjecture

private def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, n => (if n % 2 = 1 then 1 else 0) + oddCount m (collatzStep n)

private theorem oddCount_eq (m n : ℕ) :
    oddCount m n = ((Finset.range m).filter (fun i => collatzStep^[i] n % 2 = 1)).card := by
  induction m generalizing n with
  | zero => simp [oddCount]
  | succ m ih =>
    rw [oddCount, ih]
    simp only [Finset.card_filter]
    rw [show m + 1 = 1 + m by omega, Finset.sum_range_add, Finset.sum_range_one]
    simp only [Function.iterate_zero_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_one]

set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H1_R1.H1 := by
  intro n hlo hhi hr h3
  refine ⟨1, by norm_num, ?_⟩
  rw [Nat.mul_one, Nat.mul_one, ← oddCount_eq]
  have hn : n = 1051 ∨ n = 1307 ∨ n = 1563 ∨ n = 1819 := by omega
  rcases hn with rfl | rfl | rfl | rfl
  · decide +kernel
  · omega
  · decide +kernel
  · decide +kernel
