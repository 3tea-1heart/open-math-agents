import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6001 : ∀ p : ℕ, 6001 ≤ p → p ≤ 6500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨88, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨132, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨72, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C6501 : ∀ p : ℕ, 6501 ≤ p → p ≤ 7000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨180, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨166, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7001 : ∀ p : ℕ, 7001 ≤ p → p ≤ 7500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨336, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨108, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C7501 : ∀ p : ℕ, 7501 ≤ p → p ≤ 8000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨286, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨136, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨132, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8001 : ∀ p : ℕ, 8001 ≤ p → p ≤ 8500 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨102, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨150, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨148, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C8501 : ∀ p : ℕ, 8501 ≤ p → p ≤ 9000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨360, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨138, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨96, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨76, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨46, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨276, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H3 := by
  intro p h1 h2 x0 x1
  by_cases c6001 : p ≤ 6500
  · exact C6001 p (by omega) c6001 x0 x1
  by_cases c6501 : p ≤ 7000
  · exact C6501 p (by omega) c6501 x0 x1
  by_cases c7001 : p ≤ 7500
  · exact C7001 p (by omega) c7001 x0 x1
  by_cases c7501 : p ≤ 8000
  · exact C7501 p (by omega) c7501 x0 x1
  by_cases c8001 : p ≤ 8500
  · exact C8001 p (by omega) c8001 x0 x1
  exact C8501 p (by omega) h2 x0 x1
