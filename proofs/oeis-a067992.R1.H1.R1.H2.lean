import OMAReductions.R_oeis_a067992_R1_H1_R1

-- Credit: @Aranduil
-- Source: https://oeis.org/A067992 (John W. Layman, conjecture by Franklin T. Adams-Watters)
-- In this branch the prefix cannot include the first greedy choice.

theorem OMA.solution : OMA.R_oeis_a067992_R1_H1_R1.H2 := by
  intro a n hlarge _ hgreedy _ x y _ hy _ _
  have hn : n ≤ 1 := by
    by_contra! h
    apply (hgreedy 1 (by decide) h).2.2 1 (by decide) hlarge
    intro k hk hlt
    omega
  refine ⟨1, by decide, by omega, Nat.coprime_one_right _, ?_⟩
  intro k hk hlt
  omega
