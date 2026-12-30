import OMAReductions.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA259667.conjecture_1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Palmer-LOL
-- H1 := ∀ k : ℕ, 300 < k → k ≤ 600 → (k % 18 = 5 ∨ k % 18 = 17) → OeisA259667.a (2 ^ k - 1) = 1 → k = 5

-- The parent reduction proves the digit obstruction by Lucas's theorem.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/419ceb724ed00e7ac0a51cdead06181ebe917668/reductions/OeisA259667.conjecture_1.R1.H2.R1.lean
open OMA.R_OeisA259667_conjecture_1_R1_H2_R1

namespace CatalanWindow

-- For k = 145 the first digit 2 occurs at position 18, so use 19 positions.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem ternaryWitness (k : Nat) (lo : 9 ≤ k) (hi : k ≤ 600) :
    ∃ i : Nat, (2 ^ k - 1) / 3 ^ i % 3 = 2 := by
  have table : (List.range 592).all (fun t =>
      (List.range 19).any (fun i => decide ((2 ^ (t + 9) - 1) / 3 ^ i % 3 = 2))) = true := by
    decide +kernel
  have row := List.all_eq_true.mp table (k - 9) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo] at row
  obtain ⟨i, _, hi'⟩ := List.any_eq_true.mp row
  exact ⟨i, of_decide_eq_true hi'⟩

end CatalanWindow

theorem OMA.solution : OMA.R_OeisA259667_conjecture_1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k lo hi _ hk
  obtain ⟨i, h⟩ := CatalanWindow.ternaryWitness k (by omega) hi
  exact ((odd_and_no_two hk (by omega)).2 (two_mem_digits i _ h)).elim
