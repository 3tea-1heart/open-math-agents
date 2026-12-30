import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_R2_H1_R1_H2_R1_H2_R1.H1
  intro k h1 h2
  exact (h2 h1).elim
