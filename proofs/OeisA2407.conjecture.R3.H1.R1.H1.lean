import OMAReductions.R_OeisA2407_conjecture_R3_H1_R1

-- Step OeisA2407.conjecture.R3.H1.R1.H1: B = 300 and k = 303: 3k(k+1)+1 = 276337 is prime, so its minFac is itself and v < v^3.

theorem OMA.solution : OMA.R_OeisA2407_conjecture_R3_H1_R1.H1 := by
  intro N hN
  refine ⟨300, by omega, 303, by simp, ?_⟩
  rw [show 3 * 303 * (303 + 1) + 1 = 276337 from by norm_num, Nat.Prime.minFac_eq (show Nat.Prime 276337 by norm_num)]
  norm_num
