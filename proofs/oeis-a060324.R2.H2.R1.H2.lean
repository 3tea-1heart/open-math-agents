import OMAReductions.R_oeis_a060324_R2_H2_R1
import Mathlib

namespace OMA.Sol_oeis_a060324_R2_H2_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨107, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨101, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ n : ℕ, 5501 ≤ n → n ≤ 6000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨61, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨149, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨137, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ n : ℕ, 6001 ≤ n → n ≤ 6500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨239, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨89, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨149, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨73, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨113, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ n : ℕ, 6501 ≤ n → n ≤ 7000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ n : ℕ, 7001 ≤ n → n ≤ 7500 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨53, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨43, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨131, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨101, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ n : ℕ, 7501 ≤ n → n ≤ 8000 → Odd n → 
    ∃ q : ℕ, OMA.S_oeis_a060324.Good n q := by
  intro n h1 h2 x0
  interval_cases n <;> first
    | (absurd x0; decide)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨5, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨3, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨11, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨7, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨17, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨13, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨29, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨41, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨23, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨19, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨31, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨47, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨101, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨67, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨59, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨37, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨149, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨83, ?_, ?_⟩ <;> norm_num; done)
    | (unfold OMA.S_oeis_a060324.Good; refine ⟨71, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a060324_R2_H2_R1_H2

open OMA.Sol_oeis_a060324_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a060324_R2_H2_R1.H2 := by
  intro n h1 h2 x0
  by_cases c5001 : n ≤ 5500
  · exact C5001 n (by omega) c5001 x0
  by_cases c5501 : n ≤ 6000
  · exact C5501 n (by omega) c5501 x0
  by_cases c6001 : n ≤ 6500
  · exact C6001 n (by omega) c6001 x0
  by_cases c6501 : n ≤ 7000
  · exact C6501 n (by omega) c6501 x0
  by_cases c7001 : n ≤ 7500
  · exact C7001 n (by omega) c7001 x0
  exact C7501 n (by omega) h2 x0
