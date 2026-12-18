import OMAReductions.R_oeis_a240232_R1_H2_R1_H1_R1

namespace OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C301 : ∀ p : ℕ, 301 ≤ p → p ≤ 800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C801 : ∀ p : ℕ, 801 ≤ p → p ≤ 1300 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨34, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨76, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1301 : ∀ p : ℕ, 1301 ≤ p → p ≤ 1800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨66, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨160, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨52, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨78, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C1801 : ∀ p : ℕ, 1801 ≤ p → p ≤ 2300 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨48, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨126, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨270, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨76, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨16, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨120, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2301 : ∀ p : ℕ, 2301 ≤ p → p ≤ 2800 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨6, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨30, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨54, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨10, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨18, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨88, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨114, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨22, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨60, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨156, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨84, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨90, ?_, ?_, ?_⟩ <;> norm_num)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem C2801 : ∀ p : ℕ, 2801 ≤ p → p ≤ 3000 → Nat.Prime p → p % 4 = 1 → 
    ∃ a : ℕ, 0 < a ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a ^ 2) := by
  intro p h1 h2 x0 x1
  interval_cases p <;> first
    | (absurd x0; norm_num; done)
    | (absurd x1; decide)
    | (refine ⟨40, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨42, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨210, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨28, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨24, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨36, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨12, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨102, ?_, ?_, ?_⟩ <;> norm_num; done)
    | (refine ⟨4, ?_, ?_, ?_⟩ <;> norm_num)

end OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1

open OMA.Sol_oeis_a240232_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a240232_R1_H2_R1_H1_R1.H1 := by
  intro p h1 h2 x0 x1
  by_cases c301 : p ≤ 800
  · exact C301 p (by omega) c301 x0 x1
  by_cases c801 : p ≤ 1300
  · exact C801 p (by omega) c801 x0 x1
  by_cases c1301 : p ≤ 1800
  · exact C1301 p (by omega) c1301 x0 x1
  by_cases c1801 : p ≤ 2300
  · exact C1801 p (by omega) c1801 x0 x1
  by_cases c2301 : p ≤ 2800
  · exact C2301 p (by omega) c2301 x0 x1
  exact C2801 p (by omega) h2 x0 x1
