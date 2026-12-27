import OMAReductions.R_opg_acyclic_edge_coloring_R2_H1_R1

open Finset SimpleGraph

private lemma getLast_edges_of_mem_end {V : Type} {G : SimpleGraph V} {e : Sym2 V} :
    ∀ {a b : V} (r : G.Walk a b),
      b ∉ r.support.dropLast → e ∈ r.edges → b ∈ e → r.edges.getLast? = some e := by
  intro a b r
  induction r with
  | nil => intro _ hmem _; simp at hmem
  | @cons a1 a2 b1 ha r' ih =>
    intro hnb hmem hbe
    cases r' with
    | nil =>
      rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil] at hmem ⊢
      rcases List.mem_cons.mp hmem with rfl | hnil
      · simp
      · simp at hnil
    | @cons _ a3 _ ha' r'' =>
      rw [SimpleGraph.Walk.edges_cons] at hmem
      have hdl : (Walk.cons ha (Walk.cons ha' r'')).support.dropLast =
          a1 :: a2 :: r''.support.dropLast := by
        simp [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil]
      rw [hdl] at hnb
      have hb_ne1 : b1 ≠ a1 := fun h => hnb (by simp [h])
      have hb_ne2 : b1 ≠ a2 := fun h => hnb (by simp [h])
      have hnb' : b1 ∉ (Walk.cons ha' r'').support.dropLast := by
        intro hmem_b
        apply hnb
        have hdl2 : (Walk.cons ha' r'').support.dropLast = a2 :: r''.support.dropLast := by
          simp [SimpleGraph.Walk.support_cons, List.dropLast_cons_of_ne_nil]
        rw [hdl2] at hmem_b
        exact List.mem_cons_of_mem _ hmem_b
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exfalso
        rcases Sym2.mem_iff.mp hbe with h1 | h2
        · exact hb_ne1 h1
        · exact hb_ne2 h2
      · have hgl := ih hnb' hmem' hbe
        rw [SimpleGraph.Walk.edges_cons, List.getLast?_cons_of_ne_nil]
        · exact hgl
        · simp [SimpleGraph.Walk.edges_cons]

theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H1_R1.H1 := by
  intro V _ G _ proper x p hp e he c hc
  classical
  have he_mem : e ∈ p.edges := List.mem_toFinset.mp he
  obtain ⟨u, hu_e, hu_sup⟩ : ∃ u ∈ e, u ∈ p.support := by
    induction e using Sym2.ind with
    | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b, SimpleGraph.Walk.fst_mem_support_of_mem_edges p he_mem⟩
  let q0 : G.Walk u u := p.rotate u hu_sup
  have hq0_cyc : q0.IsCycle := hp.rotate hu_sup
  have hq0_edges : q0.edges.toFinset = p.edges.toFinset := by
    have hspec : (p.takeUntil u hu_sup).append (p.dropUntil u hu_sup) = p :=
      SimpleGraph.Walk.take_spec p hu_sup
    ext z
    simp only [List.mem_toFinset, q0, SimpleGraph.Walk.rotate, SimpleGraph.Walk.edges_append,
      List.mem_append]
    have hmem := congrArg (fun w : G.Walk x x => z ∈ w.edges) hspec
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at hmem
    rw [← hmem, or_comm]
  have hpair : ∀ (q : G.Walk u u), q.IsCycle → q.edges.toFinset = p.edges.toFinset →
      q.edges.head? = some e →
      2 ≤ ((p.edges.toFinset.erase e).image c).card := by
    intro q hq hqe hhead
    cases q with
    | nil =>
      have := hq.three_le_length
      simp at this
    | @cons _ w1 _ h1 q1 =>
      cases q1 with
      | nil =>
        have := hq.three_le_length
        simp at this
      | @cons _ w2 _ h2 q2 =>
        cases q2 with
        | nil =>
          have := hq.three_le_length
          simp at this
        | @cons _ w3 _ h3 q3 =>
          have he1 : s(u, w1) = e := by simpa [SimpleGraph.Walk.edges_cons] using hhead
          have hnodup_e : (s(u, w1) :: s(w1, w2) :: s(w2, w3) :: q3.edges).Nodup := by
            simpa [SimpleGraph.Walk.edges_cons] using hq.edges_nodup
          rw [List.nodup_cons] at hnodup_e
          have he_not_tail : s(u, w1) ∉ s(w1, w2) :: s(w2, w3) :: q3.edges := hnodup_e.1
          have hne_12 : s(w1, w2) ≠ e := fun hEq => he_not_tail (by rw [he1, ← hEq]; simp)
          have hne_23 : s(w2, w3) ≠ e := fun hEq => he_not_tail (by rw [he1, ← hEq]; simp)
          have hm12 : s(w2, w1) ∈ p.edges.toFinset.erase e := by
            rw [Sym2.eq_swap]
            refine Finset.mem_erase.mpr ⟨hne_12, ?_⟩
            rw [← hqe, List.mem_toFinset]
            simp [SimpleGraph.Walk.edges_cons]
          have hm23 : s(w2, w3) ∈ p.edges.toFinset.erase e := by
            refine Finset.mem_erase.mpr ⟨hne_23, ?_⟩
            rw [← hqe, List.mem_toFinset]
            simp [SimpleGraph.Walk.edges_cons]
          have hnodup_sup : (w1 :: w2 :: w3 :: q3.support.tail).Nodup := by
            have := hq.support_nodup
            simpa [SimpleGraph.Walk.support_cons] using this
          have hw13 : w1 ≠ w3 := by
            rw [List.nodup_cons] at hnodup_sup
            intro hEq; subst hEq
            exact hnodup_sup.1 (by simp)
          have hcol_ne : c s(w2, w1) ≠ c s(w2, w3) :=
            hc w2 w1 w3 h2.symm h3 hw13 hm12 hm23
          exact Finset.one_lt_card.mpr
            ⟨c s(w2, w1), Finset.mem_image_of_mem c hm12,
             c s(w2, w3), Finset.mem_image_of_mem c hm23, hcol_ne⟩
  have hmem_q0 : e ∈ q0.edges := by
    rw [← List.mem_toFinset, hq0_edges]
    exact he
  have hfst_or_last : q0.edges.head? = some e ∨ q0.reverse.edges.head? = some e := by
    cases hq : q0 with
    | nil =>
      have := hq0_cyc.three_le_length
      rw [hq] at this; simp at this
    | @cons _ w1 _ h1 q1 =>
      rw [hq, SimpleGraph.Walk.edges_cons] at hmem_q0
      rcases List.mem_cons.mp hmem_q0 with rfl | htail
      · left; simp [SimpleGraph.Walk.edges_cons]
      · right
        have hnb1 : u ∉ q1.support.dropLast := by
          have hnd : q1.support.Nodup := by
            have := hq0_cyc.support_nodup
            rw [hq, SimpleGraph.Walk.support_cons, List.tail_cons] at this
            exact this
          have hne : q1.support ≠ [] := SimpleGraph.Walk.support_ne_nil q1
          have hsup_eq : q1.support = q1.support.dropLast ++ [u] := by
            have hlast : q1.support.getLast hne = u := SimpleGraph.Walk.getLast_support q1
            calc
              q1.support = q1.support.dropLast ++ [q1.support.getLast hne] :=
                (List.dropLast_append_getLast hne).symm
              _ = q1.support.dropLast ++ [u] := by rw [hlast]
          rw [hsup_eq, List.nodup_append] at hnd
          intro hmem_u
          exact hnd.2.2 u hmem_u u (by simp) rfl
        have hgl1 : q1.edges.getLast? = some e :=
          getLast_edges_of_mem_end q1 hnb1 htail hu_e
        have hgl0 : (Walk.cons h1 q1).edges.getLast? = some e := by
          rw [SimpleGraph.Walk.edges_cons, List.getLast?_cons_of_ne_nil]
          · exact hgl1
          · cases q1 with
            | nil => simp at htail
            | cons _ _ => simp [SimpleGraph.Walk.edges_cons]
        rw [SimpleGraph.Walk.edges_reverse, List.head?_reverse]
        exact hgl0
  rcases hfst_or_last with hf | hl
  · exact hpair q0 hq0_cyc hq0_edges hf
  · have hrev_edges : q0.reverse.edges.toFinset = p.edges.toFinset := by
      rw [← hq0_edges]
      ext z
      simp [SimpleGraph.Walk.edges_reverse]
    exact hpair q0.reverse hq0_cyc.reverse hrev_edges hl
