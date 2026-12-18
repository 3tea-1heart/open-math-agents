import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ k : ℕ, 3001 ≤ k → k ≤ 3500 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ k : ℕ, 3501 ≤ k → k ≤ 4000 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨62, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ k : ℕ, 4001 ≤ k → k ≤ 4500 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ k : ℕ, 4501 ≤ k → k ≤ 5000 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ k : ℕ, 5001 ≤ k → k ≤ 5500 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ k : ℕ, 5501 ≤ k → k ≤ 6000 → 
    ∃ a ≤ k, (24 * a + 1).Prime ∧ (24 * (k - a) + 13).Prime := by
  intro k h1 h2 
  interval_cases k <;> first
    | (refine ⟨3, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨8, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨13, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨14, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨17, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H2

open OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro k h1 h2 
  by_cases c3001 : k ≤ 3500
  · exact C3001 k (by omega) c3001 
  by_cases c3501 : k ≤ 4000
  · exact C3501 k (by omega) c3501 
  by_cases c4001 : k ≤ 4500
  · exact C4001 k (by omega) c4001 
  by_cases c4501 : k ≤ 5000
  · exact C4501 k (by omega) c4501 
  by_cases c5001 : k ≤ 5500
  · exact C5001 k (by omega) c5001 
  exact C5501 k (by omega) h2 
