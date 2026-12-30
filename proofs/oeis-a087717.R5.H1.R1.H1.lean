import OMAReductions.R_oeis_a087717_R5_H1_R1

-- Step oeis-a087717.R5.H1.R1.H1: hypothesis H1 of reduction oeis-a087717.R5.H1.R1
-- Credit: @seionwon

private lemma no_triple_mod1 :
    (List.range 301).all (fun p =>
      !(Nat.beq (p % 4) 1 && decide p.Prime && decide (2 * p - 1).Prime && decide (4 * p - 3).Prime)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a087717_R5_H1_R1.H1 := by
  intro p hle hp h2p h4p hmod _ _
  exfalso
  have h := List.all_eq_true.mp no_triple_mod1 p (List.mem_range.mpr (by omega))
  simp [hmod, hp, h2p, h4p] at h
