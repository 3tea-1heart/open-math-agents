import OMAReductions.R_Erdos257_erdos_257_R3

theorem OMA.solution : OMA.R_Erdos257_erdos_257_R3.H2 :=
fun A hA hInf => absurd (Set.Infinite.nonempty hInf) hA
