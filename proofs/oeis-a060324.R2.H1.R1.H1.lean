import OMAReductions.R_oeis_a060324_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a060324_R2_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2001 : ∀ n : ℕ, 2001 ≤ n → n ≤ 2500 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2501 : ∀ n : ℕ, 2501 ≤ n → n ≤ 3000 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ n : ℕ, 3001 ≤ n → n ≤ 3500 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ n : ℕ, 3501 ≤ n → n ≤ 4000 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨113, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨101, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨173, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨167, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a060324_R2_H1_R1_H1

open OMA.Sol_oeis_a060324_R2_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1.H1 := by
  intro n h1 h2 x0
  by_cases c2001 : n ≤ 2500
  · exact C2001 n (by omega) c2001 x0
  by_cases c2501 : n ≤ 3000
  · exact C2501 n (by omega) c2501 x0
  by_cases c3001 : n ≤ 3500
  · exact C3001 n (by omega) c3001 x0
  by_cases c3501 : n ≤ 4000
  · exact C3501 n (by omega) c3501 x0
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001 x0
  exact C4501 n (by omega) h2 x0
