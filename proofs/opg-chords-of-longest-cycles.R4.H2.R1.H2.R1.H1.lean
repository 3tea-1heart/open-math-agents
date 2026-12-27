import OMAReductions.R_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1

/-!
# Proof of opg-chords-of-longest-cycles.R4.H2.R1.H2.R1.H1

Shows the branch is vacuous by vertex counting:
1. A cycle `c` of length at least 8 has at least 8 distinct vertices in
   `c.support` (since `c.support.tail.Nodup` and `c.support.tail.length = c.length`).
2. Outside `c.support`, the induced graph is nonempty, disconnected, and has no
   isolated vertices, so it has at least two distinct connected components, each
   containing at least two vertices, giving at least 4 vertices outside `c.support`.
3. Together `Fintype.card V >= 8 + 4 = 12`, contradicting `Fintype.card V <= 10`.
-/

namespace OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1_H1

open OMA.S_opg_chords_of_longest_cycles SimpleGraph
open scoped Classical

theorem main : OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1.H1 := by
  intro V _ G hle _ u c hlong hlen hex_out hdisconn hno_iso
  exfalso
  -- At least 8 vertices on the cycle
  have hcyc : c.IsCycle := hlong.1
  have hnodup : c.support.tail.Nodup := hcyc.support_nodup
  let C : Finset V := c.support.tail.toFinset
  have hC_card : 8 ≤ C.card := by
    have : C.card = c.support.tail.length := List.toFinset_card_of_nodup hnodup
    rw [this, List.length_tail, SimpleGraph.Walk.length_support]
    omega
  have hC_sub : ∀ v ∈ C, v ∈ c.support := fun v hv =>
    List.mem_of_mem_tail (List.mem_toFinset.mp hv)
  -- At least 4 vertices outside the cycle (two components, each of size >= 2)
  let O := {v : V | v ∉ c.support}
  let H := G.induce O
  obtain ⟨v1, hv1⟩ := hex_out
  let x1 : O := ⟨v1, hv1⟩
  have hex_x2 : ∃ x2 : O, ¬ H.Reachable x1 x2 := by
    by_contra h
    push Not at h
    haveI : Nonempty O := ⟨x1⟩
    exact hdisconn ⟨fun a b => (h a).symm.trans (h b)⟩
  obtain ⟨x2, hnot_reach⟩ := hex_x2
  obtain ⟨w1, hw1O, hadj1⟩ := hno_iso v1 hv1
  obtain ⟨w2, hw2O, hadj2⟩ := hno_iso x2.val x2.property
  let y1 : O := ⟨w1, hw1O⟩
  let y2 : O := ⟨w2, hw2O⟩
  have hr1 : H.Reachable x1 y1 := SimpleGraph.Adj.reachable (show H.Adj x1 y1 from hadj1)
  have hr2 : H.Reachable x2 y2 := SimpleGraph.Adj.reachable (show H.Adj x2 y2 from hadj2)
  have hv1w1 : v1 ≠ w1 := G.ne_of_adj hadj1
  have hv2w2 : x2.val ≠ w2 := G.ne_of_adj hadj2
  have hv1v2 : v1 ≠ x2.val := fun heq => hnot_reach (by
    have : x1 = x2 := Subtype.ext heq; rw [this])
  have hv1w2 : v1 ≠ w2 := fun heq => hnot_reach (by
    have : x1 = y2 := Subtype.ext heq; exact this ▸ hr2.symm)
  have hw1v2 : w1 ≠ x2.val := fun heq => hnot_reach (by
    have : y1 = x2 := Subtype.ext heq; exact this ▸ hr1)
  have hw1w2 : w1 ≠ w2 := fun heq => hnot_reach (by
    have : y1 = y2 := Subtype.ext heq; exact hr1.trans (this ▸ hr2.symm))
  let S4 : Finset V := {v1, w1, x2.val, w2}
  have hS4_card : S4.card = 4 := by
    simp [S4, hv1w1, hv1v2, hv1w2, hw1v2, hw1w2, hv2w2]
  have hdisj : Disjoint C S4 := by
    rw [Finset.disjoint_left]
    intro v hvC hvS
    have hmem := hC_sub v hvC
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hvS
    rcases hvS with rfl | rfl | rfl | rfl
    · exact hv1 hmem
    · exact hw1O hmem
    · exact x2.property hmem
    · exact hw2O hmem
  have htot := Finset.card_le_univ (C ∪ S4)
  rw [Finset.card_union_of_disjoint hdisj, hS4_card] at htot
  omega

end OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1.H1 :=
  OMA.P_opg_chords_of_longest_cycles_R4_H2_R1_H2_R1_H1.main
