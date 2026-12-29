import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H3_R2

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [322, 2180])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [324])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [52] [580])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [52] [832])

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [322, 324, 580, 832, 2180])).mpr
  intro m hm ht
  have hlist : ([322, 2180] ++ [324] ++ [580] ++ [832] : List Nat).contains m = true := by
    have hcheck : ([322, 324, 580, 832, 2180] : List Nat).all (fun x => ([322, 2180] ++ [324] ++ [580] ++ [832] : List Nat).contains x) = true := by
      decide +kernel
    exact List.all_eq_true.mp hcheck m hm
  have hmem := List.contains_iff_mem.mp hlist
  simp only [List.mem_append,or_assoc] at hmem
  rcases hmem with hm1 | hm2 | hm3 | hm4
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [322, 2180])).mp h1 m hm1 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [324])).mp h2 m hm2 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [580])).mp h3 m hm3 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [832])).mp h4 m hm4 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H3_R2

/-! Erdős 19 degree-five star branch. -/
