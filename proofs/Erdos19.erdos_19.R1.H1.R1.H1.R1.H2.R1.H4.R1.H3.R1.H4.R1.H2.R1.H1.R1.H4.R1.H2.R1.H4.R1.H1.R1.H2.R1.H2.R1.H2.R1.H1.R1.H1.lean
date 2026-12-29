import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1. -/
open private checkTripleNy
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT1 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open A0Ny23Decide

private def d0 : checkT0 0 0 8 = false := by decide +kernel
private def d1 : checkT0 0 0 11 = false := by decide +kernel
private def d2 : checkT1 0 1 8 false = false := by decide +kernel
private def d3 : checkT2 0 1 8 true false = false := by decide +kernel
private def d4 : checkT2 0 1 8 true true = false := by decide +kernel
private def d5 : checkT1 0 8 10 false = false := by decide +kernel
private def d6 : checkT2 0 8 10 true false = false := by decide +kernel
private def d7 : checkT3 0 8 10 true true false = false := by decide +kernel
private def d8 : checkT3 0 8 10 true true true = false := by decide +kernel
private def d9 : checkT0 0 8 11 = false := by decide +kernel
private def d10 : checkT0 0 12 19 = false := by decide +kernel
private def d11 : checkT2 2 1 8 false false = false := by decide +kernel
private def d12 : checkT3 2 1 8 false true false = false := by decide +kernel
private def d13 : checkT3 2 1 8 false true true = false := by decide +kernel
private def d14 : checkT3 2 1 8 true false false = false := by decide +kernel
private def d15 : checkT3 2 1 8 true false true = false := by decide +kernel
private def d16 : checkT4 2 1 8 true true false false = false := by decide +kernel
private def d17 : checkT4 2 1 8 true true false true = false := by decide +kernel
private def d18 : checkT4 2 1 8 true true true false = false := by decide +kernel
private def d19 : checkT4 2 1 8 true true true true = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  have ht_0 : checkT0 0 0 8 = false := d0
  have ht_1 : checkT0 0 0 11 = false := d1
  have ht_2 : checkT0 0 1 8 = false := c0F rfl d2 (c1F rfl d3 d4)
  have ht_3 : checkT0 0 8 10 = false := c0F rfl d5 (c1F rfl d6 (c2F rfl d7 d8))
  have ht_4 : checkT0 0 8 11 = false := d9
  have ht_5 : checkT0 0 12 19 = false := d10
  have ht_6 : checkT0 2 1 8 = false := c0F rfl (c1F rfl d11 (c2F rfl d12 d13)) (c1F rfl (c2F rfl d14 d15) (c2F rfl (c3F rfl d16 d17) (c3F rfl d18 d19)))
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.subT1, List.all_cons, List.all_nil, Bool.and_true, checkTripleNy, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6]
  rfl
