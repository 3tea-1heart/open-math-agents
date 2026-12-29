import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1

/-! Split the inside-star certificates by the next low mask. -/

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := ∀ m ∈ [322], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 140] ++ [m])

def H2 : Prop := ∀ m ∈ [580], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 140] ++ [m])

def H3 : Prop := ∀ m ∈ [176], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 140] ++ [m])

def H4 : Prop := ∀ m ∈ [328, 2368], Classical.choose OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.path_spec 1 1 ([42, 140] ++ [m])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
private theorem partition : ([322, 580, 176, 328, 2368] : List Nat).all (fun m => (([322] : List Nat).contains m || (([580] : List Nat).contains m || (([176] : List Nat).contains m || ([328, 2368] : List Nat).contains m)))) = true := by
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 26000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  intro m hm
  change m ∈ ([322, 580, 176, 328, 2368] : List Nat) at hm
  have hc := List.all_eq_true.mp partition _ hm
  simp only [Bool.or_eq_true,List.contains_iff_mem] at hc
  rcases hc with hr | hr | hr | hr
  · exact h1 m hr
  · exact h2 m hr
  · exact h3 m hr
  · exact h4 m hr

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
