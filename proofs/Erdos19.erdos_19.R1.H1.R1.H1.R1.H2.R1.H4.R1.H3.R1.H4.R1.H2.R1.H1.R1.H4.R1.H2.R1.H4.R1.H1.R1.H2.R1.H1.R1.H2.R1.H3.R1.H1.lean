import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H3.R1.H1. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1

open A0E0Decide

private def d0 : checkT0 0 0 8 = false := by decide +kernel
private def d1 : checkT1 0 1 2 false = false := by decide +kernel
private def d2 : checkT2 0 1 2 true false = false := by decide +kernel
private def d3 : checkT2 0 1 2 true true = false := by decide +kernel
private def d4 : checkT1 0 1 10 false = false := by decide +kernel
private def d5 : checkT2 0 1 10 true false = false := by decide +kernel
private def d6 : checkT3 0 1 10 true true false = false := by decide +kernel
private def d7 : checkT3 0 1 10 true true true = false := by decide +kernel
private def d8 : checkT1 0 4 8 false = false := by decide +kernel
private def d9 : checkT2 0 4 8 true false = false := by decide +kernel
private def d10 : checkT2 0 4 8 true true = false := by decide +kernel
private def d11 : checkT3 0 5 3 false false false = false := by decide +kernel
private def d12 : checkT3 0 5 3 false false true = false := by decide +kernel
private def d13 : checkT0 0 5 11 = false := by decide +kernel
private def d14 : checkT0 0 8 11 = false := by decide +kernel
private def d15 : checkT0 0 8 19 = false := by decide +kernel
private def d16 : checkT0 0 9 19 = false := by decide +kernel
private def d17 : checkT0 0 12 19 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
  have ht_0 : checkT0 0 0 8 = false := d0
  have ht_1 : checkT0 0 1 2 = false := c0F rfl d1 (c1F rfl d2 d3)
  have ht_2 : checkT0 0 1 10 = false := c0F rfl d4 (c1F rfl d5 (c2F rfl d6 d7))
  have ht_3 : checkT0 0 4 8 = false := c0F rfl d8 (c1F rfl d9 d10)
  have ht_4 : checkT0 0 5 3 = false := c0T rfl (c1T rfl (c2F rfl d11 d12))
  have ht_5 : checkT0 0 5 11 = false := d13
  have ht_6 : checkT0 0 8 11 = false := d14
  have ht_7 : checkT0 0 8 19 = false := d15
  have ht_8 : checkT0 0 9 19 = false := d16
  have ht_9 : checkT0 0 12 19 = false := d17
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7, ht_8, ht_9]
  rfl
