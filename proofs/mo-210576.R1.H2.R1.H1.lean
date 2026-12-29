import OMAReductions.R_mo_210576_R1_H2_R1

-- Credit: @remuonageru
-- Credit: @bigdegenenergy for walkFlux.
-- Source: https://mathoverflow.net/questions/210576

open OMA.R_mo_210576_R1_H2_R1 Finset

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1.H1 := by
  classical
  intro V _ G hG h
  obtain ⟨r⟩ := hG.nonempty
  let p (x : V) : G.Walk x r := Classical.choice (hG.preconnected x r)
  choose f skew flux edges _ using fun x => walkFlux (p x)
  refine ⟨fun u v => ∑ x, f x u v, ⟨?_, ?_⟩, ?_⟩
  · intro u v huv
    obtain ⟨x, _, hx⟩ := exists_ne_zero_of_sum_ne_zero huv
    exact (p x).adj_of_mem_edges (edges x u v hx)
  · intro u v
    simp only [skew _ u v, sum_neg_distrib]
  · intro v
    rw [sum_comm]
    have hc := (ZMod.natCast_eq_zero_iff _ 3).2 h
    simp [flux, sum_sub_distrib, nsmul_eq_mul, hc]
    decide
