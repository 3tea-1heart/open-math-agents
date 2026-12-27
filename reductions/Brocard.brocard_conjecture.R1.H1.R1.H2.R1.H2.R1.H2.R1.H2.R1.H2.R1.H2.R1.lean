import OMAReductions.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of Brocard.brocard_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1: explicit witnesses for x up to 1863. -/

namespace OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem block_1714 (x : ℕ) (hlo : 1714 ≤ x) (hhi : x ≤ 1738) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨27, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1739 (x : ℕ) (hlo : 1739 ≤ x) (hhi : x ≤ 1763) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨10, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_1764 (x : ℕ) (hlo : 1764 ≤ x) (hhi : x ≤ 1788) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1789 (x : ℕ) (hlo : 1789 ≤ x) (hhi : x ≤ 1813) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨41, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_1814 (x : ℕ) (hlo : 1814 ≤ x) (hhi : x ≤ 1838) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨35, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_1839 (x : ℕ) (hlo : 1839 ≤ x) (hhi : x ≤ 1863) :
    Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime := by
  interval_cases x
  · intro h0; exact ⟨1, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨9, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨14, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨6, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨26, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

def H1 : Prop := ∀ x : ℕ, 1713 < x → x ≤ 1863 → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

def H2 : Prop := ∀ x : ℕ, 1863 < x → Odd x → ∃ j : ℕ, 0 < j ∧ 2*j < x ∧ (x^2+2*j).Prime

theorem H1_holds : H1 := by
  intro x hlo hhi h0
  rcases Nat.lt_or_ge x 1739 with g1738 | g1738
  · exact block_1714 x (by omega) (by omega) h0
  rcases Nat.lt_or_ge x 1764 with g1763 | g1763
  · exact block_1739 x (by omega) (by omega) h0
  rcases Nat.lt_or_ge x 1789 with g1788 | g1788
  · exact block_1764 x (by omega) (by omega) h0
  rcases Nat.lt_or_ge x 1814 with g1813 | g1813
  · exact block_1789 x (by omega) (by omega) h0
  rcases Nat.lt_or_ge x 1839 with g1838 | g1838
  · exact block_1814 x (by omega) (by omega) h0
  exact block_1839 x (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB x s0 s1
  by_cases hle : x ≤ 1863
  · exact hA x (by omega) hle s1
  · exact hB x (by omega) s1

end OMA.R_Brocard_brocard_conjecture_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
