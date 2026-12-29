import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ k : ℕ, 6001 ≤ k → k ≤ 6500 → 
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
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ k : ℕ, 6501 ≤ k → k ≤ 7000 → 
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
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ k : ℕ, 7001 ≤ k → k ≤ 7500 → 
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
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨62, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨67, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ k : ℕ, 7501 ≤ k → k ≤ 8000 → 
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
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨62, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨69, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨55, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ k : ℕ, 8001 ≤ k → k ≤ 8500 → 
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
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨62, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ k : ℕ, 8501 ≤ k → k ≤ 9000 → 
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
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨73, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H3

open OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro k h1 h2 
  by_cases c6001 : k ≤ 6500
  · exact C6001 k (by omega) c6001 
  by_cases c6501 : k ≤ 7000
  · exact C6501 k (by omega) c6501 
  by_cases c7001 : k ≤ 7500
  · exact C7001 k (by omega) c7001 
  by_cases c7501 : k ≤ 8000
  · exact C7501 k (by omega) c7501 
  by_cases c8001 : k ≤ 8500
  · exact C8001 k (by omega) c8001 
  exact C8501 k (by omega) h2 
