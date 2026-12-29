import OMAReductions.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of OeisA228425.conjecture_1.R1.H2.R1.H1.R1.H2.R1.H2.R1: explicit witnesses for m up to 1000. -/

namespace OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1

private theorem block_851 (m : ℕ) (hlo : 851 ≤ m) (hhi : m ≤ 875) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨24, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨16, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨47, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_876 (m : ℕ) (hlo : 876 ≤ m) (hhi : m ≤ 900) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨24, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_901 (m : ℕ) (hlo : 901 ≤ m) (hhi : m ≤ 925) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨24, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨20, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_926 (m : ℕ) (hlo : 926 ≤ m) (hhi : m ≤ 950) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨16, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨60, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨27, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨28, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_951 (m : ℕ) (hlo : 951 ≤ m) (hhi : m ≤ 975) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨20, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨35, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_976 (m : ℕ) (hlo : 976 ≤ m) (hhi : m ≤ 1000) :
    ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2)) := by
  interval_cases m
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨24, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨27, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨4, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨43, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨15, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨27, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨0, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨12, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨8, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

def H1 : Prop := ∀ m : ℕ, 850 < m → m ≤ 1000 → ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2))

def H2 : Prop := ∀ m : ℕ, 1000 < m → ∃ t : ℕ, t < 2 * m ∧ Nat.Prime (3 * m * (m + 1) + 1 + 3 * (t * (t + 1) / 2))

theorem H1_holds : H1 := by
  intro m hlo hhi
  rcases Nat.lt_or_ge m 876 with g875 | g875
  · exact block_851 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 901 with g900 | g900
  · exact block_876 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 926 with g925 | g925
  · exact block_901 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 951 with g950 | g950
  · exact block_926 m (by omega) (by omega)
  rcases Nat.lt_or_ge m 976 with g975 | g975
  · exact block_951 m (by omega) (by omega)
  exact block_976 m (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hA hB m s0
  by_cases hle : m ≤ 1000
  · exact hA m (by omega) hle
  · exact hB m (by omega)

end OMA.R_OeisA228425_conjecture_1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
