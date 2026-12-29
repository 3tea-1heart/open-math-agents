import OMAReductions.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1_H2_R1

-- Credit: @Rahpaka
-- Source: https://math.stackexchange.com/questions/3587363
-- The finite test adapts the method of small_screen in the earlier reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-3587363.R1.H2.R1.H1.R2.lean#L86

-- On this interval the cube alone suffices, even without the condition on j!.
-- The exponent is sharp since 307² divides 308! + 307.
set_option maxHeartbeats 0 in
set_option maxRecDepth 120000 in
private theorem cube_screen :
    ∀ i : Fin 300, let p := i.val + 301
      p.Prime → ∀ j : Fin p, 0 < j.val → ¬ p ^ 3 ∣ (p + j.val).factorial + p := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_3587363_R1_H2_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro p j a q lo hi hp _ hj hjp _ _ hq hd _
  obtain ⟨i, hi', rfl⟩ : ∃ i : ℕ, i < 300 ∧ p = i + 301 := ⟨p - 301, by omega, by omega⟩
  exact False.elim (cube_screen ⟨i, hi'⟩ hp ⟨j, hjp⟩ hj
    ((pow_dvd_pow (i + 301) (show 3 ≤ q by omega)).trans hd))
