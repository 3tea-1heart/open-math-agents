import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1

/-! Verify or split nine-block potential windows via pure-GMP checkFast. -/

open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_0 : checkFast 4 0 10 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_11 : checkFast 4 0 10 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_22 : checkFast 4 0 10 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_33 : checkFast 4 0 10 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_10_44 : checkFast 4 0 10 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_0 : checkFast 4 0 11 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_11 : checkFast 4 0 11 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_22 : checkFast 4 0 11 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_33 : checkFast 4 0 11 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_11_44 : checkFast 4 0 11 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_0 : checkFast 4 0 12 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_11 : checkFast 4 0 12 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_22 : checkFast 4 0 12 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_33 : checkFast 4 0 12 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_12_44 : checkFast 4 0 12 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_0 : checkFast 4 0 13 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_11 : checkFast 4 0 13 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_22 : checkFast 4 0 13 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_33 : checkFast 4 0 13 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_13_44 : checkFast 4 0 13 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_0 : checkFast 4 0 14 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_11 : checkFast 4 0 14 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_22 : checkFast 4 0 14 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_33 : checkFast 4 0 14 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_14_44 : checkFast 4 0 14 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_0 : checkFast 4 0 15 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_11 : checkFast 4 0 15 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_22 : checkFast 4 0 15 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_33 : checkFast 4 0 15 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_15_44 : checkFast 4 0 15 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_0 : checkFast 4 0 16 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_11 : checkFast 4 0 16 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_22 : checkFast 4 0 16 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_33 : checkFast 4 0 16 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_16_44 : checkFast 4 0 16 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_0 : checkFast 4 0 17 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_11 : checkFast 4 0 17 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_22 : checkFast 4 0 17 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_33 : checkFast 4 0 17 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_17_44 : checkFast 4 0 17 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_0 : checkFast 4 0 18 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_11 : checkFast 4 0 18 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_22 : checkFast 4 0 18 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_33 : checkFast 4 0 18 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_18_44 : checkFast 4 0 18 1 44 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_0 : checkFast 4 0 19 1 0 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_11 : checkFast 4 0 19 1 11 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_22 : checkFast 4 0 19 1 22 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_33 : checkFast 4 0 19 1 33 11 = true := by decide +kernel

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 20000000 in
private theorem c_19_44 : checkFast 4 0 19 1 44 11 = true := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1.H2 := by
  intro b hb0 hb1 hbLen i hi55
  by_cases hb_10 : b = 10
  · subst hb_10
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_10_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_10_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_10_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_10_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_10_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_11 : b = 11
  · subst hb_11
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_11_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_11_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_11_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_11_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_11_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_12 : b = 12
  · subst hb_12
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_12_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_12_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_12_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_12_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_12_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_13 : b = 13
  · subst hb_13
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_13_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_13_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_13_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_13_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_13_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_14 : b = 14
  · subst hb_14
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_14_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_14_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_14_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_14_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_14_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_15 : b = 15
  · subst hb_15
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_15_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_15_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_15_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_15_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_15_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_16 : b = 16
  · subst hb_16
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_16_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_16_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_16_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_16_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_16_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_17 : b = 17
  · subst hb_17
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_17_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_17_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_17_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_17_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_17_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  by_cases hb_18 : b = 18
  · subst hb_18
    by_cases ht_0 : i < 11
    · exact checkFast_of_range c_18_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
    by_cases ht_11 : i < 22
    · exact checkFast_of_range c_18_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
    by_cases ht_22 : i < 33
    · exact checkFast_of_range c_18_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
    by_cases ht_33 : i < 44
    · exact checkFast_of_range c_18_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
    exact checkFast_of_range c_18_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
  have hb_19 : b = 19 := by omega
  subst hb_19
  by_cases ht_0 : i < 11
  · exact checkFast_of_range c_19_0 (by omega) (by omega) hbLen (by omega) ht_0 hi55
  by_cases ht_11 : i < 22
  · exact checkFast_of_range c_19_11 (by omega) (by omega) hbLen (by omega) ht_11 hi55
  by_cases ht_22 : i < 33
  · exact checkFast_of_range c_19_22 (by omega) (by omega) hbLen (by omega) ht_22 hi55
  by_cases ht_33 : i < 44
  · exact checkFast_of_range c_19_33 (by omega) (by omega) hbLen (by omega) ht_33 hi55
  exact checkFast_of_range c_19_44 (by omega) (by omega) hbLen (by omega) (by omega) hi55
