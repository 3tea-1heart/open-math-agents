import OMAReductions.R_oeis_a240130_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a240130_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ p : ℕ, 2001 ≤ p → p ≤ 2500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_⟩ <;> norm_num; done)
    | (refine ⟨44, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ p : ℕ, 2501 ≤ p → p ≤ 3000 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨26, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_⟩ <;> norm_num; done)
    | (refine ⟨38, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → p.Prime → 
    ∃ k : ℕ, (p ^ 2 + k ^ 2).Prime := by
  intro p h1 h2 x0
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (refine ⟨10, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_⟩ <;> norm_num; done)
    | (refine ⟨2, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_⟩ <;> norm_num; done)
    | (refine ⟨20, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_⟩ <;> norm_num; done)
    | (refine ⟨44, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a240130_R1_H2_R1_H2

open OMA.Sol_oeis_a240130_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a240130_R1_H2_R1.H2 := by
  intro p h1 h2 x0
  by_cases c2001 : p ≤ 2500
  · exact C2001 p (by omega) c2001 x0
  by_cases c2501 : p ≤ 3000
  · exact C2501 p (by omega) c2501 x0
  exact C3001 p (by omega) h2 x0
