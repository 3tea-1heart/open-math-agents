import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H3_R1_H4_R1_H3_R1_H1_R1

/-! Split the checked prefixes into four groups. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1

private def range1 : List (List Nat) := [[10, 48, 640, 4244, 4258]]
private def range2 : List (List Nat) := [[40, 144, 576, 4370, 4740]]
private def range3 : List (List Nat) := [[10, 48, 640, 4172, 4432], [40, 144, 576, 4370, 5440]]
private def range4 : List (List Nat) := [[10, 36, 2176, 4620, 5264], [10, 48, 640, 4236, 7176], [10, 48, 640, 4364, 5156], [10, 48, 640, 4432, 5256]]

def H1 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec range1
def H2 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec range2
def H3 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec range3
def H4 : Prop := Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec range4

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4
  unfold OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H3_R1_H4_R1_H3_R1_H1_R1.H1
  rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec]
  intro xs hxs
  change xs ∈ [[10, 36, 2176, 4620, 5264], [10, 48, 640, 4172, 4432], [10, 48, 640, 4236, 7176], [10, 48, 640, 4244, 4258], [10, 48, 640, 4364, 5156], [10, 48, 640, 4432, 5256], [40, 144, 576, 4370, 4740], [40, 144, 576, 4370, 5440]] at hxs
  have h : ([[10, 36, 2176, 4620, 5264], [10, 48, 640, 4172, 4432], [10, 48, 640, 4236, 7176], [10, 48, 640, 4244, 4258], [10, 48, 640, 4364, 5156], [10, 48, 640, 4432, 5256], [40, 144, 576, 4370, 4740], [40, 144, 576, 4370, 5440]] : List (List Nat)).all
      (fun key => (range1 ++ range2 ++ range3 ++ range4).contains key) = true := by
    decide +kernel
  have hc := List.contains_iff_mem.mp (List.all_eq_true.mp h xs hxs)
  simp only [List.mem_append,or_assoc] at hc
  rcases hc with h1m | h2m | h3m | h4m
  · unfold H1 at h1
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec] at h1
    exact h1 xs h1m
  · unfold H2 at h2
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec] at h2
    exact h2 xs h2m
  · unfold H3 at h3
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec] at h3
    exact h3 xs h3m
  · unfold H4 at h4
    rw [Classical.choose_spec OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6.range_spec] at h4
    exact h4 xs h4m

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R6_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
