import OMAReductions.R_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1

/-!
# Proof of opg-chords-of-longest-cycles.R3.H1.R1.H2.R1.H1

Closes the empty lower branch `Fintype.card V <= 10` and `12 <= Fintype.card V`
by `omega`.
-/

namespace OMA.P_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1_H1

theorem main : OMA.R_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1.H1 := by
  intro V _ _ _ hle _ _ _ hge
  omega

end OMA.P_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1.H1 :=
  OMA.P_opg_chords_of_longest_cycles_R3_H1_R1_H2_R1_H1.main
