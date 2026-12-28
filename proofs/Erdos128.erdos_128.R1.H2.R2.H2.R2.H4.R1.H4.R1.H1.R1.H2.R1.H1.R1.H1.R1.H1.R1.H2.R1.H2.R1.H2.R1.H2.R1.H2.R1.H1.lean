import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b s
  dsimp only
  intro hn hn25 hab hb ha hheavy hsum hpart hpos ht hpair
  have hn12 : n/2=12 := by clear * - hn hn25; omega
  rw [hn12] at ht hpair
  have hn' : n=24∨n=25 := by clear * - hn hn25; omega
  have hlower : 13≤a+b := by clear * - hheavy hn; omega
  have hrest : 10≤n-(a+b) := by clear * - hn' hsum; rcases hn' with rfl|rfl <;> omega
  have hb7 : 7≤b := by clear * - hlower hab; omega
  have hb8 : b≤8 := by clear * - hb hn25; omega
  clear hb ha hheavy hsum hn12
  rw [Fin.sum_univ_seven] at hpart
  have p0 := hpos 0
  have t0 : a+s 0+s 2+s 4<12 := ht 0
  have p1 := hpos 1
  have t1 : a+s 1+s 3+s 5<12 := ht 1
  have p2 := hpos 2
  have t2 : a+s 2+s 4+s 6<12 := ht 2
  have p3 := hpos 3
  have t3 : a+s 3+s 5+s 0<12 := ht 3
  have p4 := hpos 4
  have t4 : a+s 4+s 6+s 1<12 := ht 4
  have p5 := hpos 5
  have t5 : a+s 5+s 0+s 2<12 := ht 5
  have p6 := hpos 6
  have t6 : a+s 6+s 1+s 3<12 := ht 6
  have p02 := hpair 0 2 (by decide) (by decide) (by decide)
  have p03 := hpair 0 3 (by decide) (by decide) (by decide)
  have p04 := hpair 0 4 (by decide) (by decide) (by decide)
  have p05 := hpair 0 5 (by decide) (by decide) (by decide)
  have p13 := hpair 1 3 (by decide) (by decide) (by decide)
  have p14 := hpair 1 4 (by decide) (by decide) (by decide)
  have p15 := hpair 1 5 (by decide) (by decide) (by decide)
  have p16 := hpair 1 6 (by decide) (by decide) (by decide)
  have p24 := hpair 2 4 (by decide) (by decide) (by decide)
  have p25 := hpair 2 5 (by decide) (by decide) (by decide)
  have p26 := hpair 2 6 (by decide) (by decide) (by decide)
  have p35 := hpair 3 5 (by decide) (by decide) (by decide)
  have p36 := hpair 3 6 (by decide) (by decide) (by decide)
  have p46 := hpair 4 6 (by decide) (by decide) (by decide)
  clear ht hpair
  have hsmall : n=24 ∧ a=6 ∧ b=7 := by
    by_cases hbcase : b=7
    · have ha6 : a=6 := by clear * - hlower hab hbcase; omega
      have hn24 : n=24 := by
        have hs0 : s 0+s 2+s 4≤5 := by clear * - t0 ha6; omega
        have hs1 : s 1+s 3+s 5≤5 := by clear * - t1 ha6; omega
        have hs2 : s 2+s 4+s 6≤5 := by clear * - t2 ha6; omega
        have hs3 : s 3+s 5+s 0≤5 := by clear * - t3 ha6; omega
        have hs4 : s 4+s 6+s 1≤5 := by clear * - t4 ha6; omega
        have hs5 : s 5+s 0+s 2≤5 := by clear * - t5 ha6; omega
        have hs6 : s 6+s 1+s 3≤5 := by clear * - t6 ha6; omega
        clear * - hpart ha6 hbcase hs0 hs1 hs2 hs3 hs4 hs5 hs6 hn
        omega
      exact ⟨hn24,ha6,hbcase⟩
    · have hb' : b=8 := by clear * - hb7 hb8 hbcase; omega
      have hr : 10 ≤ s 0+s 1+s 2+s 3+s 4+s 5+s 6 := by
        clear * - hpart hrest
        omega
      clear hn hn25 hab hn' hlower hrest hpart hb7 hb8 hbcase
      have c0 : s 0≤2 := by clear * - hb' p02 p2; omega
      have c1 : s 1≤2 := by clear * - hb' p13 p3; omega
      have c2 : s 2≤2 := by clear * - hb' p24 p4; omega
      have c3 : s 3≤2 := by clear * - hb' p35 p5; omega
      have c4 : s 4≤2 := by clear * - hb' p46 p6; omega
      have c5 : s 5≤2 := by clear * - hb' p05 p0; omega
      have c6 : s 6≤2 := by clear * - hb' p16 p1; omega
      by_cases hi0 : s 0=2
      · clear * - hr hb' hi0 p02 p03 p04 p05 p16; omega
      by_cases hi1 : s 1=2
      · clear * - hr hb' hi1 p13 p14 p15 p16 p02; omega
      by_cases hi2 : s 2=2
      · clear * - hr hb' hi2 p02 p24 p25 p26 p13; omega
      by_cases hi3 : s 3=2
      · clear * - hr hb' hi3 p03 p13 p35 p36 p24; omega
      by_cases hi4 : s 4=2
      · clear * - hr hb' hi4 p04 p14 p24 p46 p35; omega
      by_cases hi5 : s 5=2
      · clear * - hr hb' hi5 p05 p15 p25 p35 p46; omega
      by_cases hi6 : s 6=2
      · clear * - hr hb' hi6 p16 p26 p36 p46 p05; omega
      clear * - hr c0 c1 c2 c3 c4 c5 c6 hi0 hi1 hi2 hi3 hi4 hi5 hi6
      omega
  obtain ⟨rfl,rfl,rfl⟩ := hsmall
  refine ⟨rfl,rfl,rfl,?_⟩
  change (s 0*(4-s 6-s 1)+s 2*(4-s 1-s 3)+s 4*(4-s 3-s 5)+s 6*(4-s 5-s 0)+s 6*s 0≤11) ∨
    (s 1*(4-s 0-s 2)+s 3*(4-s 2-s 4)+s 5*(4-s 4-s 6)+s 0*(4-s 6-s 1)+s 0*s 1≤11)
  have hm0 : s 6+s 1≤4 := by clear * - p16; omega
  have hm2 : s 1+s 3≤4 := by clear * - p13; omega
  have hm4 : s 3+s 5≤4 := by clear * - p35; omega
  have hm6 : s 5+s 0≤4 := by clear * - p05; omega
  let x (i : Fin 7) : ℤ := (s i : ℤ)-1
  have hx (i : Fin 7) : 0≤x i := by
    have hi := hpos i
    dsimp [x]
    clear * - hi
    omega
  have hxs : x 0+x 1+x 2+x 3+x 4+x 5+x 6=4 := by
    dsimp [x]
    clear * - hpart
    omega
  have htr0 : x 0+x 2+x 4≤2 := by
    dsimp [x]
    clear * - t0
    omega
  have htr2 : x 2+x 4+x 6≤2 := by
    dsimp [x]
    clear * - t2
    omega
  let X := x 0+x 2+x 4+x 6
  let P := x 0*x 6+x 0*x 1+x 2*x 1+x 2*x 3+x 4*x 3+x 4*x 5+x 6*x 5
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hx3 := hx 3
  have hx4 := hx 4
  have hx5 := hx 5
  have hx6 := hx 6
  have hp : 0 ≤ P := by
    dsimp [P]
    positivity
  have HE :
      ((↑(s 0*(4-s 6-s 1)+s 2*(4-s 1-s 3)+s 4*(4-s 3-s 5)+s 6*(4-s 5-s 0)+s 6*s 0) : ℤ)) =
        1+4*X-P := by
    simp only [Nat.sub_sub, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm0, Nat.cast_sub hm2,
      Nat.cast_sub hm4, Nat.cast_sub hm6, Nat.cast_ofNat, P, X, x]
    have hsum' : (s 0:ℤ)+s 1+s 2+s 3+s 4+s 5+s 6=11 := by clear * - hpart; omega
    ring_nf
    linarith only [hsum']
  have hX : X≤4 := by
    dsimp [X]
    linarith only [hxs,hx 1,hx 3,hx 5]
  by_cases hX2 : X≤2
  · left
    exact_mod_cast (show ((↑(s 0*(4-s 6-s 1)+s 2*(4-s 1-s 3)+s 4*(4-s 3-s 5)+s 6*(4-s 5-s 0)+s 6*s 0) : ℤ))≤11 by
      rw [HE]
      linarith only [hX2,hp])
  · by_cases hX3 : X=3
    · have hx0 : 1≤x 0 := by dsimp [X] at hX3; clear * - hX3 htr2; omega
      have hx6 : 1≤x 6 := by dsimp [X] at hX3; clear * - hX3 htr0; omega
      have hP : 2≤P := by
        by_cases hbig : 2≤x 0 ∨ 2≤x 6
        · have hmul : 2≤x 0*x 6 := by
            rcases hbig with h | h
            · simpa using mul_le_mul h hx6 (by decide : (0:ℤ)≤1) (hx 0)
            · simpa using mul_le_mul hx0 h (by decide : (0:ℤ)≤2) (hx 0)
          dsimp [P]
          have hp1 : 0≤x 0*x 1+x 2*x 1+x 2*x 3+x 4*x 3+x 4*x 5+x 6*x 5 := by positivity
          linarith only [hmul,hp1]
        · have h0 : x 0=1 := by clear * - hbig hx0; omega
          have h6 : x 6=1 := by clear * - hbig hx6; omega
          have h24 : x 2+x 4=1 := by dsimp [X] at hX3; clear * - hX3 h0 h6; omega
          have h135 : x 1+x 3+x 5=1 := by
            dsimp [X] at hX3
            clear * - hxs hX3
            omega
          simp only [P,h0,h6,one_mul]
          have hp1 : 0≤x 2*x 1+x 4*x 5 := by positivity
          nlinarith only [hp1,h135,congrArg (fun y : ℤ => y*x 3) h24]
      left
      exact_mod_cast (show ((↑(s 0*(4-s 6-s 1)+s 2*(4-s 1-s 3)+s 4*(4-s 3-s 5)+s 6*(4-s 5-s 0)+s 6*s 0) : ℤ))≤11 by
        rw [HE,hX3]
        linarith only [hP])
    · have hX4 : X=4 := by clear * - hX hX2 hX3; omega
      dsimp [X] at hX4
      have h0' : 2≤x 0 := by clear * - hX4 htr2; omega
      have h6' : 2≤x 6 := by clear * - hX4 htr0; omega
      dsimp [x] at h0' h6'
      obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ :
          s 0=3 ∧ s 1=1 ∧ s 2=1 ∧ s 3=1 ∧ s 4=1 ∧ s 5=1 ∧ s 6=3 := by
        clear * - hpart h0' h6' p1 p2 p3 p4 p5
        omega
      right
      norm_num [h0,h1,h2,h3,h4,h5,h6]
