import OMAReductions.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C162 : ∀ k : ℕ, 162 ≤ k → k ≤ 661 → 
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
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C662 : ∀ k : ℕ, 662 ≤ k → k ≤ 1161 → 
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
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1162 : ∀ k : ℕ, 1162 ≤ k → k ≤ 1661 → 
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
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1662 : ∀ k : ℕ, 1662 ≤ k → k ≤ 2161 → 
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
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨50, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨47, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2162 : ∀ k : ℕ, 2162 ≤ k → k ≤ 2661 → 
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
    | (refine ⟨25, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨19, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨39, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2662 : ∀ k : ℕ, 2662 ≤ k → k ≤ 3000 → 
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
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨32, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨43, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.Sol_oeis_a071636_R1_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a071636_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 
  by_cases c162 : k ≤ 661
  · exact C162 k (by omega) c162 
  by_cases c662 : k ≤ 1161
  · exact C662 k (by omega) c662 
  by_cases c1162 : k ≤ 1661
  · exact C1162 k (by omega) c1162 
  by_cases c1662 : k ≤ 2161
  · exact C1662 k (by omega) c1662 
  by_cases c2162 : k ≤ 2661
  · exact C2162 k (by omega) c2162 
  exact C2662 k (by omega) h2 
