import OMAStatements.S_mo_27217_c2

namespace OMA.P_mo_27217_c2

def edge : Fin 5 → Fin 5 → ℕ
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 1
  | 1, 2 => 1
  | 1, 3 => 1
  | 1, 4 => 1
  | 2, 4 => 1
  | 3, 0 => 1
  | 4, 0 => 1
  | _, _ => 0

def objs : Finset (Fin 5) := {0, 1}

lemma objs_card : objs.card = 2 := by decide

lemma edge_loopless : ∀ v : Fin 5, edge v v = 0 := by decide

lemma edge_out_objs : ∀ v ∈ objs, ∑ w : Fin 5, edge v w = 3 := by decide

lemma edge_args : ∀ v : Fin 5, v ∉ objs → ∑ u : Fin 5, edge u v = 2 ∧ ∑ w : Fin 5, edge v w = 1 := by
  decide

lemma edge_01_pos : 0 < edge 0 1 := by decide

lemma zero_mem_objs : (0 : Fin 5) ∈ objs := by decide

lemma one_mem_objs : (1 : Fin 5) ∈ objs := by decide

end OMA.P_mo_27217_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_27217_c2.main) := by
  intro h
  have hbip := h 2 OMA.P_mo_27217_c2.edge OMA.P_mo_27217_c2.objs
    OMA.P_mo_27217_c2.objs_card
    OMA.P_mo_27217_c2.edge_loopless
    OMA.P_mo_27217_c2.edge_out_objs
    OMA.P_mo_27217_c2.edge_args
    0 1 OMA.P_mo_27217_c2.edge_01_pos
  have h1 : (1 : Fin 5) ∉ OMA.P_mo_27217_c2.objs := hbip.mp OMA.P_mo_27217_c2.zero_mem_objs
  exact h1 OMA.P_mo_27217_c2.one_mem_objs
