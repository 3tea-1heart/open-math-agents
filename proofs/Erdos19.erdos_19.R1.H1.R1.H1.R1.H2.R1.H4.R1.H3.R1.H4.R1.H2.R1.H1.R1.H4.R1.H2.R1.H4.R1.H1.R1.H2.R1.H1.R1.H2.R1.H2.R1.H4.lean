import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
/-! Balanced finite-check leaf Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4. -/
open private checkTripleE0
  checkT0 checkT1 checkT2 checkT3
  checkT4 checkT5 checkT6 checkT7
  c0T c0F c1T c1F c2T c2F c3T c3F c4T c4F c5T c5F c6T c6F from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
open private OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT4 from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open A0E0Decide

private def d0 : checkT2 8 8 17 false false = false := by decide +kernel
private def d1 : checkT3 8 8 17 false true false = false := by decide +kernel
private def d2 : checkT3 8 8 17 false true true = false := by decide +kernel
private def d3 : checkT3 8 8 17 true false false = false := by decide +kernel
private def d4 : checkT3 8 8 17 true false true = false := by decide +kernel
private def d5 : checkT5 8 8 17 true true false false false = false := by decide +kernel
private def d6 : checkT5 8 8 17 true true false false true = false := by decide +kernel
private def d7 : checkT5 8 8 17 true true true false false = false := by decide +kernel
private def d8 : checkT5 8 8 17 true true true false true = false := by decide +kernel
private def d9 : checkT2 8 9 17 false false = false := by decide +kernel
private def d10 : checkT2 8 9 17 false true = false := by decide +kernel
private def d11 : checkT2 8 9 17 true false = false := by decide +kernel
private def d12 : checkT2 8 9 17 true true = false := by decide +kernel
private def d13 : checkT2 8 12 11 false false = false := by decide +kernel
private def d14 : checkT4 8 12 11 false true false false = false := by decide +kernel
private def d15 : checkT4 8 12 11 false true false true = false := by decide +kernel
private def d16 : checkT2 8 12 19 false false = false := by decide +kernel
private def d17 : checkT2 8 12 19 false true = false := by decide +kernel
private def d18 : checkT0 8 13 19 = false := by decide +kernel
private def d19 : checkT1 10 9 17 false = false := by decide +kernel
private def d20 : checkT2 10 9 17 true false = false := by decide +kernel
private def d21 : checkT2 10 9 17 true true = false := by decide +kernel
private def d22 : checkT1 10 12 18 false = false := by decide +kernel
private def d23 : checkT2 10 12 18 true false = false := by decide +kernel
private def d24 : checkT2 10 12 18 true true = false := by decide +kernel
private def d25 : checkT0 10 13 19 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  have ht_0 : checkT0 8 8 17 = false := c0F rfl (c1F rfl d0 (c2F rfl d1 d2)) (c1F rfl (c2F rfl d3 d4) (c2F rfl (c3T rfl (c4F rfl d5 d6)) (c3T rfl (c4F rfl d7 d8))))
  have ht_1 : checkT0 8 9 17 = false := c0F rfl (c1F rfl d9 d10) (c1F rfl d11 d12)
  have ht_2 : checkT0 8 12 11 = false := c0T rfl (c1F rfl d13 (c2T rfl (c3F rfl d14 d15)))
  have ht_3 : checkT0 8 12 19 = false := c0T rfl (c1F rfl d16 d17)
  have ht_4 : checkT0 8 13 19 = false := d18
  have ht_5 : checkT0 10 9 17 = false := c0F rfl d19 (c1F rfl d20 d21)
  have ht_6 : checkT0 10 12 18 = false := c0F rfl d22 (c1F rfl d23 d24)
  have ht_7 : checkT0 10 13 19 = false := d25
  simp only [OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H4, OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.subT4, List.all_cons, List.all_nil, Bool.and_true, checkTripleE0, ht_0, ht_1, ht_2, ht_3, ht_4, ht_5, ht_6, ht_7]
  rfl
