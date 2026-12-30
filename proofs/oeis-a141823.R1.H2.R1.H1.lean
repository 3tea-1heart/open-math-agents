import OMAReductions.R_oeis_a141823_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a141823_R1_H2_R1.H1 := by
  intro n hn2 hn35 hodd
  interval_cases n <;> first
    | omega
    | exact ⟨3, by decide, by decide, [], by decide, rfl⟩
    | exact ⟨5, by decide, by decide, [], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [2], by decide, rfl⟩
    | exact ⟨4, by decide, by decide, [2], by decide, rfl⟩
    | exact ⟨5, by decide, by decide, [2], by decide, rfl⟩
    | exact ⟨4, by decide, by decide, [3], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [3, 1], by decide, rfl⟩
    | exact ⟨4, by decide, by decide, [4], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [1, 5], by decide, rfl⟩
    | exact ⟨5, by decide, by decide, [4], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [2, 3], by decide, rfl⟩
    | exact ⟨4, by decide, by decide, [1, 5], by decide, rfl⟩
    | exact ⟨5, by decide, by decide, [2, 2], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [2, 4], by decide, rfl⟩
    | exact ⟨5, by decide, by decide, [1, 5], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [3, 3], by decide, rfl⟩
    | exact ⟨3, by decide, by decide, [2, 5], by decide, rfl⟩
