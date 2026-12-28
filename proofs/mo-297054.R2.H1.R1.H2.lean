import OMAReductions.R_mo_297054_R2_H1_R1

theorem OMA.solution : OMA.R_mo_297054_R2_H1_R1.H2 := by
  intro f h1 h2 h3 n h4 h5
  have h0 : (0 : ℂ) ∈ Metric.ball 0 1 := by
    rw [Metric.mem_ball, dist_self]
    norm_num
  have hf0 := (h3 0 h0).2
  exfalso
  linarith
