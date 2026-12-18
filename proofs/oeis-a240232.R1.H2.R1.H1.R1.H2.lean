import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3001 : ∀ p : ℕ, 3001 ≤ p → p ≤ 3500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨46, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C3501 : ∀ p : ℕ, 3501 ≤ p → p ≤ 4000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4001 : ∀ p : ℕ, 4001 ≤ p → p ≤ 4500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨108, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨132, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨210, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C4501 : ∀ p : ℕ, 4501 ≤ p → p ≤ 5000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨210, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨58, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨76, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨106, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨46, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5001 : ∀ p : ℕ, 5001 ≤ p → p ≤ 5500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨180, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨228, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨70, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨190, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C5501 : ∀ p : ℕ, 5501 ≤ p → p ≤ 6000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨150, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨222, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨100, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H2 := by
  intro p h1 h2 x0 x1
  by_cases c3001 : p ≤ 3500
  · exact C3001 p (by omega) c3001 x0 x1
  by_cases c3501 : p ≤ 4000
  · exact C3501 p (by omega) c3501 x0 x1
  by_cases c4001 : p ≤ 4500
  · exact C4001 p (by omega) c4001 x0 x1
  by_cases c4501 : p ≤ 5000
  · exact C4501 p (by omega) c4501 x0 x1
  by_cases c5001 : p ≤ 5500
  · exact C5001 p (by omega) c5001 x0 x1
  exact C5501 p (by omega) h2 x0 x1
