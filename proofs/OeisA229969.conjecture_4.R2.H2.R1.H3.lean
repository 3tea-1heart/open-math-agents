import OMAReductions.R_OeisA229969_conjecture_4_R2_H2_R1
import Mathlib

namespace OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3


set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ n : ℕ, 1301 ≤ n → n ≤ 1800 → n % 5 = 3 → 
    ∃ y : ℕ, 0 < y ∧ y < n - 6 ∧ (2 * y + 1).Prime ∧ (12 * y * (n - 6 - y) - 1).Prime ∧ (12 * y * (n - 6 - y) + 1).Prime := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (refine ⟨1, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨15, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨21, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨81, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨56, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨35, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨105, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨65, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨140, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨51, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨95, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨210, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨405, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨306, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨111, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨245, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨221, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨141, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨320, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨330, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨125, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨315, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨281, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨215, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3

open OMA.Sol_OeisA229969_conjecture_4_R2_H2_R1_H3 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R2_H2_R1.H3 := by
  intro n h1 h2 x0
  exact C1301 n (by omega) h2 x0
