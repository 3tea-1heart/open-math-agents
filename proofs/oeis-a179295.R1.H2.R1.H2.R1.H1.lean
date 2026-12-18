import OMAReductions.R_oeis_a179295_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C551 : ∀ p : ℕ, 551 ≤ p → p ≤ 1050 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1051 : ∀ p : ℕ, 1051 ≤ p → p ≤ 1550 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1551 : ∀ p : ℕ, 1551 ≤ p → p ≤ 2050 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2051 : ∀ p : ℕ, 2051 ≤ p → p ≤ 2550 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2551 : ∀ p : ℕ, 2551 ≤ p → p ≤ 3000 → p.Prime → 
    ∃ q : ℕ, q.Prime ∧ (p + q + 1).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨53, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a179295_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a179295_R1_H2_R1_H2_R1.H1 := by
  intro p h1 h2 x0
  by_cases c551 : p ≤ 1050
  · exact C551 p (by omega) c551 x0
  by_cases c1051 : p ≤ 1550
  · exact C1051 p (by omega) c1051 x0
  by_cases c1551 : p ≤ 2050
  · exact C1551 p (by omega) c1551 x0
  by_cases c2051 : p ≤ 2550
  · exact C2051 p (by omega) c2051 x0
  exact C2551 p (by omega) h2 x0
