import OMAReductions.R_OeisA229969_conjecture_4_R2_H1_R1
import Mathlib

namespace OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ n : ℕ, 801 ≤ n → n ≤ 1300 → n % 5 ≠ 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 3 ∧ (2 * y + 1).Prime ∧ (6 * y * (n - 3 - y) - 1).Prime ∧ (6 * y * (n - 3 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨21, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨9, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨35, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨56, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨51, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨33, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨119, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨69, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨68, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨65, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨75, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨86, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨44, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨176, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨99, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨95, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨89, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨113, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨393, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨131, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨135, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨153, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨495, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨155, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨74, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨105, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨261, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨125, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2

open OMA.Sol_OeisA229969_conjecture_4_R2_H1_R1_H2 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H1_R1.H2 := by
  intro n h1 h2 x0
  exact C801 n (by omega) h2 x0
