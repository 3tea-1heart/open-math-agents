import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1
import Mathlib.Tactic.IntervalCases

-- Step CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R2.H2.R2.H2.R2.H2.R1
-- Credit: @SultanovIlnur
-- Take k = 1. Every n in the window reaches the cycle 1, 4, 2 quickly, so at most 657 of the
-- first 1955 iterates are odd. The count is computed by a step-by-step recursion, checked by the kernel.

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

private abbrev Certified (n : ℕ) : Prop :=
    n % 256 ∈ ([31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
      223, 231, 239, 251, 255] : List ℕ) → n % 3 ≠ 2 → oddCount 1955 n ≤ 755

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem finite_certificate (n : ℕ) (hlo : 1000 ≤ n) (hhi : n ≤ 2000) :
    Certified n := by
  let q := n / 256
  let r : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by decide)⟩
  have hqlo : 3 ≤ q := by dsimp [q]; omega
  have hqhi : q ≤ 7 := by dsimp [q]; omega
  have hn : 256 * q + r.val = n := Nat.div_add_mod n 256
  suffices h : ∀ a : Fin 256, Certified (256 * q + a.val) by simpa only [hn] using h r
  interval_cases q <;> decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R2_H2_R1.H1 := by
  intro n hlo hhi hr h3
  refine ⟨1, by norm_num, ?_⟩
  rw [Nat.mul_one, Nat.mul_one, ← oddCount_eq]
  exact finite_certificate n hlo hhi hr h3
