import OMAReductions.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1

-- Step opg-double-critical-graph-conjecture.R1.H3.R2.H2.R1.H1: hypothesis H1 of reduction opg-double-critical-graph-conjecture.R1.H3.R2.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/153439
open Finset
open scoped Classical

theorem OMA.solution : OMA.R_opg_double_critical_graph_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro V _ G k hn hk hdc _ hcl hd hw
  obtain ⟨x⟩ := hdc.1.nonempty
  have hc : G.IsClique ((univ.filter (G.Adj x) : Finset V) : Set V) := by
    intro y hy z hz hyz
    have hxy := (mem_filter.mp hy).2
    have hxz := (mem_filter.mp hz).2
    by_contra h
    obtain ⟨t, hty, _, hyt, hzt⟩ := (hw x y hxy).2 z hyz.symm hxz h
    have sub : ({y, z, t} : Finset V) ⊆ univ.filter (fun w => ¬ G.Adj y w) := by
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact G.loopless.irrefl _
      · exact h
      · exact hyt
    have h3 : ({y, z, t} : Finset V).card = 3 := by simp [hyz, hty.symm, hzt.ne]
    have hb := card_le_card sub
    have hb' := card_filter_add_card_filter_not (s := (univ : Finset V)) (G.Adj y)
    rw [card_univ] at hb'
    have := hd y
    omega
  have hl := hcl _ hc
  have hu := hd x
  omega
