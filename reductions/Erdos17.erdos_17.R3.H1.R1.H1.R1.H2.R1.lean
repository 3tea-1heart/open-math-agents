import OMAReductions.R_Erdos17_erdos_17_R3_H1_R1_H1_R1
import Mathlib

/-! H2 of Erdos17.erdos_17.R3.H1.R1.H1.R1: explicit witnesses for t up to 202. -/

namespace OMA.R_Erdos17_erdos_17_R3_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos17_erdos_17_R3_H1_R1_H1_R1

private theorem block_53 (t : ℕ) (hlo : 53 ≤ t) (hhi : t ≤ 77) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact ⟨0, 53, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 53, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 37, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 59, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 61, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 61, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 59, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 67, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 67, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 71, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 73, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 73, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 71, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_78 (t : ℕ) (hlo : 78 ≤ t) (hhi : t ≤ 102) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 83, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 83, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 67, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 89, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 89, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 73, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 89, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 97, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 97, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 101, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_103 (t : ℕ) (hlo : 103 ≤ t) (hhi : t ≤ 127) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact ⟨0, 103, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 103, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 107, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 109, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 109, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 113, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 113, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 97, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 113, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 109, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 103, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 113, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 127, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_128 (t : ℕ) (hlo : 128 ≤ t) (hhi : t ≤ 152) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 127, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 131, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 131, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨7, 79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 137, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 139, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 139, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 137, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 139, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 127, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 149, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 151, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

private theorem block_153 (t : ℕ) (hlo : 153 ≤ t) (hhi : t ≤ 177) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact ⟨1, 151, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 149, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 157, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 157, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨3, 149, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 163, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 163, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 167, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 167, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 151, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 173, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 173, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨4, 157, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩

private theorem block_178 (t : ℕ) (hlo : 178 ≤ t) (hhi : t ≤ 202) :
    Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p := by
  interval_cases t
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 179, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 181, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 181, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 179, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨2, 181, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨10, 79, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 191, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 193, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 193, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 197, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨0, 199, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)
  · intro h0; exact ⟨1, 199, (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done)), (by first | (norm_num; done) | decide +kernel | (simp; done) | (norm_num [Nat.ModEq]; done))⟩
  · intro h0; exact absurd h0 (by first | (norm_num; done) | decide +kernel)

def H1 : Prop := ∀ t : ℕ, 52 < t → t ≤ 202 → Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p

def H2 : Prop := ∀ t : ℕ, 202 < t → Odd t → ∃ j p : ℕ, p.Prime ∧ t = j * (j + 1) + p

theorem H1_holds : H1 := by
  intro t hlo hhi h0
  rcases Nat.lt_or_ge t 78 with g77 | g77
  · exact block_53 t (by omega) (by omega) h0
  rcases Nat.lt_or_ge t 103 with g102 | g102
  · exact block_78 t (by omega) (by omega) h0
  rcases Nat.lt_or_ge t 128 with g127 | g127
  · exact block_103 t (by omega) (by omega) h0
  rcases Nat.lt_or_ge t 153 with g152 | g152
  · exact block_128 t (by omega) (by omega) h0
  rcases Nat.lt_or_ge t 178 with g177 | g177
  · exact block_153 t (by omega) (by omega) h0
  exact block_178 t (by omega) (by omega) h0

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R3_H1_R1_H1_R1.H2 := by
  intro hA hB t s0 s1
  by_cases hle : t ≤ 202
  · exact hA t (by omega) hle s1
  · exact hB t (by omega) s1

end OMA.R_Erdos17_erdos_17_R3_H1_R1_H1_R1_H2_R1
