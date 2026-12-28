import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1

/-! Verify the cut for the ten-vertex residual by enumerating the root sizes and class sizes. -/

open scoped BigOperators

set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n a b s hn hpart hheavy hsum hab ha hb hs hsumS h0 h1 hcap
  have hn' : n ≤ 26 := by omega
  simp only [Fin.sum_univ_seven] at hsumS
  have p2 := hs 2
  have p3 := hs 3
  have p4 := hs 4
  have p5 := hs 5
  have p6 := hs 6
  have c0 : b+s 6+s 1+(if s 0=1 then 1 else 0)≤(n-1)/2 := hcap 0
  have c1 : b+s 0+s 2+(if s 1=1 then 1 else 0)≤(n-1)/2 := hcap 1
  have c2 : b+s 1+s 3+(if s 2=1 then 1 else 0)≤(n-1)/2 := hcap 2
  have c3 : b+s 2+s 4+(if s 3=1 then 1 else 0)≤(n-1)/2 := hcap 3
  have c4 : b+s 3+s 5+(if s 4=1 then 1 else 0)≤(n-1)/2 := hcap 4
  have c5 : b+s 4+s 6+(if s 5=1 then 1 else 0)≤(n-1)/2 := hcap 5
  have c6 : b+s 5+s 0+(if s 6=1 then 1 else 0)≤(n-1)/2 := hcap 6
  have roots : (n=21 ∧ a=5 ∧ b=6) ∨
      (n=21 ∧ a=4 ∧ b=7) ∨
      (n=22 ∧ a=6 ∧ b=6) ∨
      (n=22 ∧ a=5 ∧ b=7) ∨
      (n=23 ∧ a=6 ∧ b=7) ∨
      (n=24 ∧ a=7 ∧ b=7) ∨
      (n=24 ∧ a=6 ∧ b=8) ∨
      (n=25 ∧ a=7 ∧ b=8) ∨
      (n=26 ∧ a=8 ∧ b=8) := by
    clear hsumS h0 h1 p2 p3 p4 p5 p6 c0 c1 c2 c3 c4 c5 c6 hs hcap
    interval_cases n <;> norm_num <;> omega
  have profiles : (s 0=3 ∧ s 1=2 ∧ s 2=1 ∧ s 3=1 ∧ s 4=1 ∧ s 5=1 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=3 ∧ s 2=1 ∧ s 3=1 ∧ s 4=1 ∧ s 5=1 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=2 ∧ s 2=2 ∧ s 3=1 ∧ s 4=1 ∧ s 5=1 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=2 ∧ s 2=1 ∧ s 3=2 ∧ s 4=1 ∧ s 5=1 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=2 ∧ s 2=1 ∧ s 3=1 ∧ s 4=2 ∧ s 5=1 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=2 ∧ s 2=1 ∧ s 3=1 ∧ s 4=1 ∧ s 5=2 ∧ s 6=1) ∨
      (s 0=2 ∧ s 1=2 ∧ s 2=1 ∧ s 3=1 ∧ s 4=1 ∧ s 5=1 ∧ s 6=2) := by
    clear hn hpart hheavy hsum hab ha hb hcap hn' c0 c1 c2 c3 c4 c5 c6 hs roots
    by_cases he0 : s 0≠2
    · exact Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    by_cases he1 : s 1≠2
    · exact Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)
    by_cases he2 : s 2≠1
    · exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))
    by_cases he3 : s 3≠1
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))
    by_cases he4 : s 4≠1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))
    by_cases he5 : s 5≠1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩)))))
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩))))))
  rcases roots with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 6, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 6+s 1+s 3 ∧
        50*(5-s 5-s 0+(5-s 0-s 2)+
          (5-s 2-s 4)+1*3) ≤ 441
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨true, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 441
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 5, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 5+s 0+s 2 ∧
        50*(5-s 4-s 6+(5-s 6-s 1)+
          (5-s 1-s 3)+1*3) ≤ 441
      norm_num [e0,e1,e2,e3,e4,e5,e6]
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e1, e0, e2] at c1
    · norm_num [e0, e6, e1] at c0
    · norm_num [e1, e0, e2] at c1
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e0, e6, e1] at c0
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 484
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 484
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 4, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 4+s 6+s 1 ∧
        50*(4-s 3-s 5+(4-s 5-s 0)+
          (4-s 0-s 2)+2*2) ≤ 484
      norm_num [e0,e1,e2,e3,e4,e5,e6]
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e1, e0, e2] at c1
    · norm_num [e0, e6, e1] at c0
    · norm_num [e1, e0, e2] at c1
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e0, e6, e1] at c0
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 529
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 529
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 529
      norm_num [e0,e1,e2,e3,e4,e5,e6]
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 576
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 576
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 4, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 4+s 6+s 1 ∧
        50*(4-s 3-s 5+(4-s 5-s 0)+
          (4-s 0-s 2)+2*2) ≤ 576
      norm_num [e0,e1,e2,e3,e4,e5,e6]
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e1, e0, e2] at c1
    · norm_num [e0, e6, e1] at c0
    · norm_num [e1, e0, e2] at c1
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e2, e1, e3] at c2
    · norm_num [e0, e6, e1] at c0
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 625
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 625
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 4 ∧ 4 ≤ s 0+s 2+s 4 ∧
        50*(5-s 6-s 1+(5-s 1-s 3)+
          (5-s 3-s 5)+1*3) ≤ 625
      norm_num [e0,e1,e2,e3,e4,e5,e6]
  · rcases profiles with ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩ | ⟨e0,e1,e2,e3,e4,e5,e6⟩
    · norm_num [e6, e5, e0] at c6
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 676
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e2, e1, e3] at c2
    · refine ⟨false, 0, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 0+s 2+s 4 ∧
        50*(4-s 6-s 1+(4-s 1-s 3)+
          (4-s 3-s 5)+2*2) ≤ 676
      norm_num [e0,e1,e2,e3,e4,e5,e6]
    · norm_num [e6, e5, e0] at c6
    · refine ⟨false, 4, ?_⟩
      change 3 ≤ 5 ∧ 5 ≤ s 4+s 6+s 1 ∧
        50*(4-s 3-s 5+(4-s 5-s 0)+
          (4-s 0-s 2)+2*2) ≤ 676
      norm_num [e0,e1,e2,e3,e4,e5,e6]
