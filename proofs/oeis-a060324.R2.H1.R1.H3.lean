import OMAReductions.R_oeis_a060324_R2_H1_R1
import Mathlib

namespace OMA.Sol_oeis_a060324_R2_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ n : ℕ, 8001 ≤ n → n ≤ 8500 → Even n → 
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
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨137, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ n : ℕ, 8501 ≤ n → n ≤ 9000 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9001 : ∀ n : ℕ, 9001 ≤ n → n ≤ 9500 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨73, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C9501 : ∀ n : ℕ, 9501 ≤ n → n ≤ 10000 → Even n → 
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
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10001 : ∀ n : ℕ, 10001 ≤ n → n ≤ 10500 → Even n → 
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
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨73, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨269, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C10501 : ∀ n : ℕ, 10501 ≤ n → n ≤ 11000 → Even n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨2, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a060324_R2_H1_R1_H3

open OMA.Sol_oeis_a060324_R2_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H1_R1.H3 := by
  intro n h1 h2 x0
  by_cases c8001 : n ≤ 8500
  · exact C8001 n (by omega) c8001 x0
  by_cases c8501 : n ≤ 9000
  · exact C8501 n (by omega) c8501 x0
  by_cases c9001 : n ≤ 9500
  · exact C9001 n (by omega) c9001 x0
  by_cases c9501 : n ≤ 10000
  · exact C9501 n (by omega) c9501 x0
  by_cases c10001 : n ≤ 10500
  · exact C10001 n (by omega) c10001 x0
  exact C10501 n (by omega) h2 x0
