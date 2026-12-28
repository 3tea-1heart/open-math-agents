import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Three choices of cycle vertices cover the possible class sizes at order 23. -/

open scoped BigOperators

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a b s hab hord ha hb hp hs h0 h1 hcap
  simp only [Fin.sum_univ_seven] at hs
  have p2 := hp 2
  have p3 := hp 3
  have p4 := hp 4
  have p5 := hp 5
  have p6 := hp 6
  have c0 : b+s 6+s 1+(if s 0=1 then 1 else 0)≤11 := hcap 0
  have c1 : b+s 0+s 2+(if s 1=1 then 1 else 0)≤11 := hcap 1
  have c2 : b+s 1+s 3+(if s 2=1 then 1 else 0)≤11 := hcap 2
  have c3 : b+s 2+s 4+(if s 3=1 then 1 else 0)≤11 := hcap 3
  have c4 : b+s 3+s 5+(if s 4=1 then 1 else 0)≤11 := hcap 4
  have c5 : b+s 4+s 6+(if s 5=1 then 1 else 0)≤11 := hcap 5
  have c6 : b+s 5+s 0+(if s 6=1 then 1 else 0)≤11 := hcap 6
  clear hp hcap
  change
    (a=5 ∧ 16≤(s 6+s 1)+(s 0+s 2)+(s 1+s 3)+(s 3+s 5)+(s 4+s 6)) ∨
    (a=6 ∧ (12≤(s 6+s 1)+(s 1+s 3)+(s 2+s 4)+(s 4+s 6) ∨
      14≤(s 0+s 2)+(s 1+s 3)+(s 3+s 5)+(s 5+s 0)))
  split at c0 <;> split at c1 <;> try omega
  split at c2 <;> split at c3 <;> split at c4 <;> split at c5 <;> split at c6 <;> omega
