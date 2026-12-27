import OMAReductions.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1

-- Credit: @bear20252026 (statement), @para1lel (reduction)
-- Source: https://oeis.org/A190638

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a190638_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro p e hlo hhi hp he _ hd
  have h : ∀ q ∈ Finset.Icc 301 600, q.Prime → ¬ q^2 ∣ 2^(q-1)-1 := by decide
  exact False.elim (h p (Finset.mem_Icc.mpr ⟨by omega, hhi⟩) hp
    ((pow_dvd_pow p he).trans hd))
