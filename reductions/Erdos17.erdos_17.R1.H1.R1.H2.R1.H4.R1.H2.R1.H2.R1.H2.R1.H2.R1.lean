import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! H2 of Erdos17.erdos_17.R1.H1.R1.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1: explicit witnesses for i up to 13050. -/

namespace OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

private theorem block_12901 (i : ℕ) (hlo : 12901 ≤ i) (hhi : i ≤ 12925) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_12926 (i : ℕ) (hlo : 12926 ≤ i) (hhi : i ≤ 12950) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_12951 (i : ℕ) (hlo : 12951 ≤ i) (hhi : i ≤ 12975) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨61, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_12976 (i : ℕ) (hlo : 12976 ≤ i) (hhi : i ≤ 13000) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨43, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_13001 (i : ℕ) (hlo : 13001 ≤ i) (hhi : i ≤ 13025) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨67, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨67, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_13026 (i : ℕ) (hlo : 13026 ≤ i) (hhi : i ≤ 13050) :
    ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime := by
  interval_cases i
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨29, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨43, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨41, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨19, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨31, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨23, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨11, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨17, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨5, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨3, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨13, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · exact ⟨7, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

def H1 : Prop := ∀ i : ℕ, 12900 < i → i ≤ 13050 → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

def H2 : Prop := ∀ i : ℕ, 13050 < i → ∃ r : ℕ, r.Prime ∧ (2 * i + r).Prime

theorem H1_holds : H1 := by
  intro i hlo hhi
  rcases Nat.lt_or_ge i 12926 with g12925 | g12925
  · exact block_12901 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12951 with g12950 | g12950
  · exact block_12926 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 12976 with g12975 | g12975
  · exact block_12951 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13001 with g13000 | g13000
  · exact block_12976 i (by omega) (by omega)
  rcases Nat.lt_or_ge i 13026 with g13025 | g13025
  · exact block_13001 i (by omega) (by omega)
  exact block_13026 i (by omega) (by omega)

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hB i s0
  by_cases hle : i ≤ 13050
  · exact hA i (by omega) hle
  · exact hB i (by omega)

end OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1
