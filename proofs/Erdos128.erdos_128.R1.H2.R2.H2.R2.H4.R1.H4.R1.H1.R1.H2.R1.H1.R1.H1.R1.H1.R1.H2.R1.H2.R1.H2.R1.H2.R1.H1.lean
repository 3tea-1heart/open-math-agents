import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b s
  dsimp only
  intro hn hn23 hab hb ha hheavy hsum hpart hpos hpairs htrip hpair hcut
  have hb7 : b ≤ 7 := by omega
  have hc : n = 22 ∧ a = 5 ∧ b = 7 := by
    interval_cases n <;> interval_cases b <;> interval_cases a <;>
      norm_num at * <;> omega
  obtain ⟨rfl, rfl, rfl⟩ := hc
  norm_num [Fin.sum_univ_seven] at hpart
  have p0 := hpos 0
  have p1 := hpos 1
  have p2 := hpos 2
  have p3 := hpos 3
  have p4 := hpos 4
  have p5 := hpos 5
  have p6 := hpos 6
  have h02 := hpair 0 2 (by decide) (by decide) (by decide)
  have h03 := hpair 0 3 (by decide) (by decide) (by decide)
  have h04 := hpair 0 4 (by decide) (by decide) (by decide)
  have h05 := hpair 0 5 (by decide) (by decide) (by decide)
  have h13 := hpair 1 3 (by decide) (by decide) (by decide)
  have h14 := hpair 1 4 (by decide) (by decide) (by decide)
  have h15 := hpair 1 5 (by decide) (by decide) (by decide)
  have h16 := hpair 1 6 (by decide) (by decide) (by decide)
  have h24 := hpair 2 4 (by decide) (by decide) (by decide)
  have h25 := hpair 2 5 (by decide) (by decide) (by decide)
  have h26 := hpair 2 6 (by decide) (by decide) (by decide)
  have h35 := hpair 3 5 (by decide) (by decide) (by decide)
  have h36 := hpair 3 6 (by decide) (by decide) (by decide)
  have h46 := hpair 4 6 (by decide) (by decide) (by decide)
  omega
