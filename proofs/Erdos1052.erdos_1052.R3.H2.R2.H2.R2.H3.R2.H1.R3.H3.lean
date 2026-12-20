import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3.lean (via LTS Wiki)
-- adapted from proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H3.lean by @dogaozden

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R2.H2.R3
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := by
  intro a p r ha hp hr hpr hdvd
  have hodd (x : ℕ) (hx : x.Prime) (hxd : x ∣ p * r) : 3 ≤ x := by
    have := hx.two_le
    by_contra h
    obtain rfl : x = 2 := by omega
    have := (Nat.dvd_add_right (dvd_pow_self 2 (by omega))).1 (hxd.trans hdvd)
    omega
  have := Nat.le_of_dvd (by positivity) hdvd
  have := hodd p hp (dvd_mul_right p r)
  have := hodd r hr (dvd_mul_left r p)
  refine ⟨by omega, ?_⟩
  rcases lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]
    nlinarith
  · rw [min_eq_right h.le]
    nlinarith
