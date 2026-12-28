import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! Enumerate the class profiles at order 24 using the representative degree caps. -/

open scoped BigOperators

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b s hn hpart hheavy hsum hab ha hb hs hsumS h0 h1 hcap
  subst n
  simp only [Fin.sum_univ_seven] at hsumS
  have p2 := hs 2
  have p3 := hs 3
  have p4 := hs 4
  have p5 := hs 5
  have p6 := hs 6
  have c0 : b+s 6+s 1+(if s 0=1 then 1 else 0)≤11 := hcap 0
  have c1 : b+s 0+s 2+(if s 1=1 then 1 else 0)≤11 := hcap 1
  have c2 : b+s 1+s 3+(if s 2=1 then 1 else 0)≤11 := hcap 2
  have c3 : b+s 2+s 4+(if s 3=1 then 1 else 0)≤11 := hcap 3
  have c4 : b+s 3+s 5+(if s 4=1 then 1 else 0)≤11 := hcap 4
  have c5 : b+s 4+s 6+(if s 5=1 then 1 else 0)≤11 := hcap 5
  have c6 : b+s 5+s 0+(if s 6=1 then 1 else 0)≤11 := hcap 6
  clear hs hcap
  have hn0 : s 0≠1 := by omega
  have hn1 : s 1≠1 := by omega
  simp only [if_neg hn0, if_neg hn1, Nat.add_zero] at c0 c1
  have hb8 : b≤8 := by omega
  have hb7 : b≠8 := by
    intro h8
    subst b
    have h2 : s 2=1 := by omega
    simp only [if_pos h2] at c2
    omega
  have ha6 : a=6 := by omega
  have hb' : b=7 := by omega
  subst a
  subst b
  by_cases e2 : s 2=1
  · simp only [if_pos e2] at c2
    have e1 : s 1=2 := by omega
    have e3 : s 3=1 := by omega
    simp only [if_pos e3] at c3
    have h4le : s 4≤2 := by omega
    have e6 : s 6=2 := by
      by_contra h6
      have h61 : s 6=1 := by omega
      simp only [if_pos h61] at c6
      omega
    have e4 : s 4=1 := by
      by_contra h4
      have h42 : s 4=2 := by omega
      have e5 : s 5=1 := by omega
      simp only [if_pos e5] at c5
      omega
    by_cases e0 : s 0=2
    · have e5 : s 5=2 := by omega
      refine ⟨false,4,?_⟩
      change 3≤5 ∧ 5≤ s 4+s 6+s 1 ∧
        50*((5-s 3-s 5)+(5-s 5-s 0)+(5-s 0-s 2)+2*3)≤576
      norm_num [e0, e1, e2, e3, e4, e5, e6]
    · have e0' : s 0=3 := by omega
      have e5 : s 5=1 := by omega
      refine ⟨false,4,?_⟩
      change 3≤5 ∧ 5≤ s 4+s 6+s 1 ∧
        50*((5-s 3-s 5)+(5-s 5-s 0)+(5-s 0-s 2)+2*3)≤576
      norm_num [e0', e1, e2, e3, e4, e5, e6]
  · have e0 : s 0=2 := by omega
    have e2' : s 2=2 := by omega
    by_cases e1 : s 1=2
    · have e4 : s 4=1 := by
        by_contra h4
        have e3 : s 3=1 := by omega
        simp only [if_pos e3] at c3
        omega
      have e5 : s 5=1 := by
        by_contra h5
        have e6 : s 6=1 := by omega
        simp only [if_pos e6] at c6
        omega
      by_cases e3 : s 3=1
      · have e6 : s 6=2 := by omega
        refine ⟨false,5,?_⟩
        change 3≤5 ∧ 5≤ s 5+s 0+s 2 ∧
          50*((5-s 4-s 6)+(5-s 6-s 1)+(5-s 1-s 3)+2*3)≤576
        norm_num [e0, e1, e2', e3, e4, e5, e6]
      · have e3' : s 3=2 := by omega
        have e6 : s 6=1 := by omega
        refine ⟨false,0,?_⟩
        change 3≤5 ∧ 5≤ s 0+s 2+s 4 ∧
          50*((5-s 6-s 1)+(5-s 1-s 3)+(5-s 3-s 5)+2*3)≤576
        norm_num [e0, e1, e2', e3', e4, e5, e6]
    · have e1' : s 1=3 := by omega
      have e3 : s 3=1 := by omega
      have e4 : s 4=1 := by omega
      have e5 : s 5=1 := by omega
      have e6 : s 6=1 := by omega
      refine ⟨false,0,?_⟩
      change 3≤5 ∧ 5≤ s 0+s 2+s 4 ∧
        50*((5-s 6-s 1)+(5-s 1-s 3)+(5-s 3-s 5)+2*3)≤576
      norm_num [e0, e1', e2', e3, e4, e5, e6]
