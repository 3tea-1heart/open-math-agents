import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Split the certificate into four consecutive windows. -/

open C00H1CachedGeometry (sound_window appendWindows repeatWindows)
open private C00H1QuadGeometryCheck.checkCase C00H1FastGeometry.eligibleSingletons
  C00H1CachedGeometry.fastWindow from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
open C00H1QuadGeometryCheck (checkCase)
open C00H1FastGeometry (eligibleSingletons)
open C00H1CachedGeometry (fastWindow)


private theorem q1_m12_s3_0_0_length : (eligibleSingletons false false 1 3).length ≤ 98 := by
  decide +kernel

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := fastWindow false false 1 3 [2, 2, 2] 0 25 = true
def H2 : Prop := fastWindow false false 1 3 [2, 2, 2] 25 24 = true
def H3 : Prop := fastWindow false false 1 3 [2, 2, 2] 49 25 = true
def H4 : Prop := fastWindow false false 1 3 [2, 2, 2] 74 24 = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  have first := appendWindows (start := 0) (n := 25) (m := 24) h1 h2
  have last := appendWindows (start := 49) (n := 25) (m := 24) h3 h4
  have allWindows := appendWindows (start := 0) (n := 49) (m := 49) first last
  exact sound_window q1_m12_s3_0_0_length allWindows

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
