import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a240130_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_⟩ <;> norm_num; done)
    | (refine ⟨58, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a240130_R1_H2_R1_H3

open OMA.Sol_oeis_a240130_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H3 := by
  intro p h1 h2 x0
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0
  exact C4501 p (by omega) h2 x0
