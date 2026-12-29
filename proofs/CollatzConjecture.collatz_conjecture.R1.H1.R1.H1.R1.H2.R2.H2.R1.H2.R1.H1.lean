import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n h2 _ hmem
  exfalso
  have hodd : ∀ x ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479, 487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743, 751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007, 1019, 1023] : List ℕ), x % 2 = 1 := by decide
  have hx := hodd (n % 1024) hmem
  omega
