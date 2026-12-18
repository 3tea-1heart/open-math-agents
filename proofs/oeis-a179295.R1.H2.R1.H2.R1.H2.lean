import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨59, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H2 := by
  intro p h1 h2 x0
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0
  exact C5501 p (by omega) h2 x0
