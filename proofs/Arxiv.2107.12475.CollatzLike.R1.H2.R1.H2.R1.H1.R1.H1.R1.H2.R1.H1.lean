import OMAReductions.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Arxiv_2107_12475_CollatzLike_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n hlo hhi hmem
  exfalso
  have hgt : ∀ x ∈ ([864, 1134, 2322, 3132, 3294, 3402, 3564, 4752, 5562, 5832, 6966, 7506, 7776, 9396, 9612] : List ℕ), 616 < x := by decide
  have hx := hgt (n % 39366) hmem
  rw [Nat.mod_eq_of_lt (by omega)] at hx
  omega
