import OMAReductions.R_Erdos364_erdos_364_R1_H3_R1_H1_R1
import Mathlib

/-! For each n = 36m + 7 up to 300 one of the three numbers has a prime divisor whose square does not divide it. -/

open OMA.R_Erdos364_erdos_364_R1_H3_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos364_erdos_364_R1_H3_R1_H1_R1.H1 := by
  intro n hn h0 _ _ ⟨a, b, c⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = 36 * m + 7 := ⟨n / 36, by omega⟩
  have hm : m ≤ 8 := by omega
  interval_cases m
  · exact absurd (a 7 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (c 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (b 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (a 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (c 17 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (c 7 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (b 7 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (b 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
  · exact absurd (a 5 (Nat.mem_primeFactors.2 ⟨by norm_num, by norm_num, by norm_num⟩)) (by norm_num)
