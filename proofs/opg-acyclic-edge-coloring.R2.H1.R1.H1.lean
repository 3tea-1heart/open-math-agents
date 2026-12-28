import OMAReductions.R_opg_acyclic_edge_coloring_R2_H1_R1

/-!
Proof of opg-acyclic-edge-coloring.R2.H1.R1.H1.
Any cycle p has length >= 3 and distinct edges. Pattern-matching the first four steps of p
immediately yields two distinct remaining edges sharing a common endpoint u, so any proper
edge-coloring of p.edges.toFinset.erase e assigns them two distinct colors.
-/

open SimpleGraph Finset

open Classical in
theorem OMA.solution : OMA.R_opg_acyclic_edge_coloring_R2_H1_R1.H1 := by
  intro V _ G _ proper x p hp e _ c hprop
  dsimp only [proper] at hprop
  have hlen : 3 ≤ p.length := hp.three_le_length
  have hnodup : p.edges.Nodup := hp.edges_nodup
  have hfinish : ∀ (u v w : V), G.Adj u v → G.Adj u w → v ≠ w →
      s(u, v) ∈ p.edges.toFinset.erase e → s(u, w) ∈ p.edges.toFinset.erase e →
      2 ≤ ((p.edges.toFinset.erase e).image c).card := by
    intro u v w huv huw hvw hsv hsw
    have hne : c s(u, v) ≠ c s(u, w) := hprop u v w huv huw hvw hsv hsw
    have hsub : ({c s(u, v), c s(u, w)} : Finset _) ⊆ (p.edges.toFinset.erase e).image c := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_image_of_mem c hsv
      · exact Finset.mem_image_of_mem c hsw
    calc 2 = ({c s(u, v), c s(u, w)} : Finset _).card := (Finset.card_pair hne).symm
      _ ≤ ((p.edges.toFinset.erase e).image c).card := Finset.card_le_card hsub
  cases p with
  | nil => simp at hlen
  | @cons _ v1 _ h1 p1 =>
    cases p1 with
    | nil => simp at hlen
    | @cons _ v2 _ h2 p2 =>
      cases p2 with
      | nil => simp at hlen
      | @cons _ v3 _ h3 p3 =>
        simp only [Walk.edges_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
        rcases hnodup with ⟨⟨h12, h13, h1rest⟩, ⟨h23, h2rest⟩, h3rest, hrest⟩
        have hmem1 : s(x, v1) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset := by
          simp
        have hmem2 : s(v1, v2) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset := by
          simp
        have hmem3 : s(v2, v3) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset := by
          simp
        by_cases he1 : e = s(x, v1)
        · have he2 : s(v2, v1) ≠ e := by rw [he1, Sym2.eq_swap]; exact Ne.symm h12
          have he3 : s(v2, v3) ≠ e := by rw [he1]; exact Ne.symm h13
          have hne : v1 ≠ v3 := by
            intro h
            subst h
            exact h23 (by rw [Sym2.eq_swap])
          have hm2 : s(v2, v1) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset.erase e := by
            rw [Finset.mem_erase, Sym2.eq_swap]
            exact ⟨by rw [Sym2.eq_swap] at he2; exact he2, hmem2⟩
          have hm3 : s(v2, v3) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset.erase e :=
            Finset.mem_erase.mpr ⟨he3, hmem3⟩
          exact hfinish v2 v1 v3 h2.symm h3 hne hm2 hm3
        · by_cases he2 : e = s(v1, v2)
          · cases p3 with
            | nil =>
              have hne1 : s(x, v1) ≠ e := by rw [he2]; exact h12
              have hne3 : s(x, v2) ≠ e := by rw [he2, Sym2.eq_swap]; exact Ne.symm h23
              have hne : v1 ≠ v2 := by
                intro h
                subst h
                exact h13 (by rw [Sym2.eq_swap])
              have hm1 : s(x, v1) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).edges.toFinset.erase e :=
                Finset.mem_erase.mpr ⟨hne1, hmem1⟩
              have hm3 : s(x, v2) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))).edges.toFinset.erase e := by
                rw [Finset.mem_erase, Sym2.eq_swap]
                exact ⟨by rw [Sym2.eq_swap] at hne3; exact hne3, hmem3⟩
              exact hfinish x v1 v2 h1 h3.symm hne hm1 hm3
            | @cons _ v4 _ h4 p4 =>
              simp only [Walk.edges_cons, List.mem_cons, not_or] at h2rest h3rest
              have h24 : s(v1, v2) ≠ s(v3, v4) := h2rest.1
              have h34 : s(v2, v3) ≠ s(v3, v4) := h3rest.1
              have hne3 : s(v3, v2) ≠ e := by rw [he2, Sym2.eq_swap]; exact Ne.symm h23
              have hne4 : s(v3, v4) ≠ e := by rw [he2]; exact Ne.symm h24
              have hne : v2 ≠ v4 := by
                intro h
                subst h
                exact h34 (by rw [Sym2.eq_swap])
              have hmem4 : s(v3, v4) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 p4)))).edges.toFinset := by
                simp
              have hm3 : s(v3, v2) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 p4)))).edges.toFinset.erase e := by
                rw [Finset.mem_erase, Sym2.eq_swap]
                exact ⟨by rw [Sym2.eq_swap] at hne3; exact hne3, hmem3⟩
              have hm4 : s(v3, v4) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 (Walk.cons h4 p4)))).edges.toFinset.erase e :=
                Finset.mem_erase.mpr ⟨hne4, hmem4⟩
              exact hfinish v3 v2 v4 h3.symm h4 hne hm3 hm4
          · have hne1 : s(v1, x) ≠ e := by rw [Sym2.eq_swap]; exact Ne.symm he1
            have hne2 : s(v1, v2) ≠ e := Ne.symm he2
            have hne : x ≠ v2 := by
              intro h
              subst h
              exact h12 (by rw [Sym2.eq_swap])
            have hm1 : s(v1, x) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset.erase e := by
              rw [Finset.mem_erase, Sym2.eq_swap]
              exact ⟨by rw [Sym2.eq_swap] at hne1; exact hne1, hmem1⟩
            have hm2 : s(v1, v2) ∈ (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 p3))).edges.toFinset.erase e :=
              Finset.mem_erase.mpr ⟨hne2, hmem2⟩
            exact hfinish v1 x v2 h1.symm h2 hne hm1 hm2
