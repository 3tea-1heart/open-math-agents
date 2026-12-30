import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Orders 24 and 25 reduce to two four-class cuts. At larger orders,
divide masses by the order and edge counts by its square. The resulting
cut test uses only weights with at most one fractional coordinate.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n a b : ℕ) (s : Fin 7 → ℕ),
  let c j := s j*(4-s (j-1)-s (j+1))
  24≤n → n≤25 → a<b → 200*b<69*n → 93*n<500*a → n<2*(a+b) → 8*(a+b)<5*n →
  a+b+(∑ j,s j)=n → (∀ j,0<s j) →
  (∀ j,a+s j+s (j+2)+s (j+4)<n/2) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<n/2) →
  n=24 ∧ a=6 ∧ b=7 ∧
    (c 0+c 2+c 4+c 6+s 6*s 0≤11 ∨ c 1+c 3+c 5+c 0+s 0*s 1≤11)

def H2 : Prop :=
  ∀ (h a b : ℚ) (s : Fin 7 → ℚ) (q : Sum (Fin 7) Bool → Sum (Fin 7) Bool → ℚ),
  let L : Fin 7 → Sum (Fin 7) Bool := Sum.inl
  let A : Sum (Fin 7) Bool := Sum.inr false
  let B : Sum (Fin 7) Bool := Sum.inr true
  let m := Sum.elim s (fun k : Bool => if k then b else a)
  let t j := s j+s (j+2)+s (j+4)
  13/27≤h → h≤1/2 → a<b → 200*b<69 → 93<500*a → 1<2*(a+b) → 8*(a+b)<5 →
  a+b+(∑ j,s j)=1 → (∀ j,0<s j) →
  197/1000<(∑ j,∑ k,q j k) → 9*(∑ j,∑ k,q j k)≤2 →
  3<500*(∑ j,s j*s (j+1)) → 250*(∑ j,s j*s (j+1))<11 →
  (∀ j k,0≤q j k) → (∀ j k,q j k=q k j) → q A A=0 → q B B=0 → q A B≤a*b →
  (∀ j k,q (L j) (L k)=if j+1=k∨k+1=j then s j*s k else 0) →
  (∀ j,q (L j) A≤ s j * max 0 (h-b-s (j+1)-s (j-1))) →
  (∀ j,q (L j) B≤ s j * max 0 (h-a-s (j+1)-s (j-1))) →
  (∀ j,a+t j<h) →
  (∀ j k : Fin 7,j≠k → j+1≠k → k+1≠j → b+s j+s k<h) →
  (∃ i,(∀ j,t j≤t i) ∧ h≤b+t i) →
  (∀ w : Sum (Fin 7) Bool → ℚ,(∀ j,0≤w j∧w j≤1) →
    (∀ j k,j≠k → (w j=0∨w j=1)∨(w k=0∨w k=1)) →
    h≤∑ j,m j*w j → 1<25*∑ j,∑ k,w j*w k*q j k) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge n a b e s q
  dsimp only
  intro hn hab hb ha hheavy hsum hpart hpos helo hehi hcount hClo hChi
    hsym hAA hBB hAB hcycle hca hcb ht hpair htop hcuts
  have hab' : a<b := by
    obtain ⟨i,_,hi⟩ := htop
    have hj := ht i
    omega
  by_cases hs : n≤25
  · obtain ⟨rfl,rfl,rfl,hcase⟩ :=
      hsmall n a b s hn (by omega) hab' hb ha hheavy hsum hpart hpos (by
        intro j
        simpa only [add_assoc] using ht j) hpair
    have hpart' : 6+7+(∑ j,s j)=24 := hpart
    rw [Fin.sum_univ_seven] at hpart'
    rcases hcase with hcase | hcase
    · let u (i : Fin 7) : ℚ := if i=0 ∨ i=2 ∨ i=4 ∨ i=6 then 1 else 0
      have u0 : u 0 = 1 := by decide
      have u1 : u 1 = 0 := by decide
      have u2 : u 2 = 1 := by decide
      have u3 : u 3 = 0 := by decide
      have u4 : u 4 = 1 := by decide
      have u5 : u 5 = 0 := by decide
      have u6 : u 6 = 1 := by decide
      let w : Sum (Fin 7) Bool → ℚ := Sum.elim u (fun k => if k then 0 else 1)
      have hw (x : Sum (Fin 7) Bool) : 0≤w x ∧ w x≤1 := by
        cases x with
        | inl i => fin_cases i <;> decide
        | inr k => cases k <;> decide
      have hm : (12:ℚ)≤∑ j,(↑(Sum.elim s (fun k : Bool => if k then 7 else 6) j) : ℚ)*w j := by
        norm_num [w, u0, u1, u2, u3, u4, u5, u6, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_seven]
        have htri := ht 1
        change 6+(s 1+s 3+s 5)<12 at htri
        exact_mod_cast (show 12≤(s 0 + s 2 + s 4 + s 6)+6 by omega)
      have hh := hcuts w hw hm
      norm_num [w, u0, u1, u2, u3, u4, u5, u6, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_seven, hAA] at hh
      rw [hsym (Sum.inr false) (Sum.inl 0)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 2)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 4)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 6)] at hh
      rw [hsym (Sum.inl 0) (Sum.inl 6)] at hh
      have hc00 : q (Sum.inl 0) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc02 : q (Sum.inl 0) (Sum.inl 2) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc04 : q (Sum.inl 0) (Sum.inl 4) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc20 : q (Sum.inl 2) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc22 : q (Sum.inl 2) (Sum.inl 2) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc24 : q (Sum.inl 2) (Sum.inl 4) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc26 : q (Sum.inl 2) (Sum.inl 6) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc40 : q (Sum.inl 4) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc42 : q (Sum.inl 4) (Sum.inl 2) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc44 : q (Sum.inl 4) (Sum.inl 4) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc46 : q (Sum.inl 4) (Sum.inl 6) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc60 : q (Sum.inl 6) (Sum.inl 0) = s 6*s 0 := by
        rw [hcycle]
        rw [if_pos (by decide)]
      have hc62 : q (Sum.inl 6) (Sum.inl 2) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc64 : q (Sum.inl 6) (Sum.inl 4) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc66 : q (Sum.inl 6) (Sum.inl 6) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      simp only [hc00, hc02, hc04, hc20, hc22, hc24, hc26, hc40, hc42, hc44, hc46, hc60, hc62, hc64, hc66, Nat.cast_zero, add_zero, zero_add] at hh
      have h0 : q (Sum.inl 0) (Sum.inr false) ≤ s 0*(4-s 6-s 1) := by
        have hi := hca 0
        change _ ≤ s 0*(4-s 1-s 6) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 1) (s 6)] using hi
      have h2 : q (Sum.inl 2) (Sum.inr false) ≤ s 2*(4-s 1-s 3) := by
        have hi := hca 2
        change _ ≤ s 2*(4-s 3-s 1) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 3) (s 1)] using hi
      have h4 : q (Sum.inl 4) (Sum.inr false) ≤ s 4*(4-s 3-s 5) := by
        have hi := hca 4
        change _ ≤ s 4*(4-s 5-s 3) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 5) (s 3)] using hi
      have h6 : q (Sum.inl 6) (Sum.inr false) ≤ s 6*(4-s 5-s 0) := by
        have hi := hca 6
        change _ ≤ s 6*(4-s 0-s 5) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 0) (s 5)] using hi
      have hbnd : (q (Sum.inl 0) (Sum.inr false) + q (Sum.inl 2) (Sum.inr false) + q (Sum.inl 4) (Sum.inr false) + q (Sum.inl 6) (Sum.inr false)+s 6*s 0 : ℕ) ≤ 11 := by
        change s 0*(4-s 6-s 1)+s 2*(4-s 1-s 3)+s 4*(4-s 3-s 5)+s 6*(4-s 5-s 0)+s 6*s 0≤11 at hcase
        omega
      have hbnd' : ((↑(q (Sum.inl 0) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 2) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 4) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 6) (Sum.inr false)) : ℚ)+(s 6:ℚ)*(s 0:ℚ)) ≤ 11 := by exact_mod_cast hbnd
      push_cast at hh
      linarith
    · let u (i : Fin 7) : ℚ := if i=0 ∨ i=1 ∨ i=3 ∨ i=5 then 1 else 0
      have u0 : u 0 = 1 := by decide
      have u1 : u 1 = 1 := by decide
      have u2 : u 2 = 0 := by decide
      have u3 : u 3 = 1 := by decide
      have u4 : u 4 = 0 := by decide
      have u5 : u 5 = 1 := by decide
      have u6 : u 6 = 0 := by decide
      let w : Sum (Fin 7) Bool → ℚ := Sum.elim u (fun k => if k then 0 else 1)
      have hw (x : Sum (Fin 7) Bool) : 0≤w x ∧ w x≤1 := by
        cases x with
        | inl i => fin_cases i <;> decide
        | inr k => cases k <;> decide
      have hm : (12:ℚ)≤∑ j,(↑(Sum.elim s (fun k : Bool => if k then 7 else 6) j) : ℚ)*w j := by
        norm_num [w, u0, u1, u2, u3, u4, u5, u6, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_seven]
        have htri := ht 2
        change 6+(s 2+s 4+s 6)<12 at htri
        exact_mod_cast (show 12≤(s 0 + s 1 + s 3 + s 5)+6 by omega)
      have hh := hcuts w hw hm
      norm_num [w, u0, u1, u2, u3, u4, u5, u6, Fintype.sum_sum_type, Fintype.sum_bool, Fin.sum_univ_seven, hAA] at hh
      rw [hsym (Sum.inr false) (Sum.inl 0)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 1)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 3)] at hh
      rw [hsym (Sum.inr false) (Sum.inl 5)] at hh
      rw [hsym (Sum.inl 1) (Sum.inl 0)] at hh
      have hc00 : q (Sum.inl 0) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc01 : q (Sum.inl 0) (Sum.inl 1) = s 0*s 1 := by
        rw [hcycle]
        rw [if_pos (by decide)]
      have hc03 : q (Sum.inl 0) (Sum.inl 3) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc05 : q (Sum.inl 0) (Sum.inl 5) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc11 : q (Sum.inl 1) (Sum.inl 1) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc13 : q (Sum.inl 1) (Sum.inl 3) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc15 : q (Sum.inl 1) (Sum.inl 5) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc30 : q (Sum.inl 3) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc31 : q (Sum.inl 3) (Sum.inl 1) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc33 : q (Sum.inl 3) (Sum.inl 3) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc35 : q (Sum.inl 3) (Sum.inl 5) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc50 : q (Sum.inl 5) (Sum.inl 0) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc51 : q (Sum.inl 5) (Sum.inl 1) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc53 : q (Sum.inl 5) (Sum.inl 3) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      have hc55 : q (Sum.inl 5) (Sum.inl 5) = 0 := by
        rw [hcycle]
        rw [if_neg (by decide)]
      simp only [hc00, hc01, hc03, hc05, hc11, hc13, hc15, hc30, hc31, hc33, hc35, hc50, hc51, hc53, hc55, Nat.cast_zero, add_zero, zero_add] at hh
      have h0 : q (Sum.inl 0) (Sum.inr false) ≤ s 0*(4-s 6-s 1) := by
        have hi := hca 0
        change _ ≤ s 0*(4-s 1-s 6) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 1) (s 6)] using hi
      have h1 : q (Sum.inl 1) (Sum.inr false) ≤ s 1*(4-s 0-s 2) := by
        have hi := hca 1
        change _ ≤ s 1*(4-s 2-s 0) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 2) (s 0)] using hi
      have h3 : q (Sum.inl 3) (Sum.inr false) ≤ s 3*(4-s 2-s 4) := by
        have hi := hca 3
        change _ ≤ s 3*(4-s 4-s 2) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 4) (s 2)] using hi
      have h5 : q (Sum.inl 5) (Sum.inr false) ≤ s 5*(4-s 4-s 6) := by
        have hi := hca 5
        change _ ≤ s 5*(4-s 6-s 4) at hi
        simpa only [Nat.sub_sub, Nat.add_comm (s 6) (s 4)] using hi
      have hbnd : (q (Sum.inl 0) (Sum.inr false) + q (Sum.inl 1) (Sum.inr false) + q (Sum.inl 3) (Sum.inr false) + q (Sum.inl 5) (Sum.inr false)+s 0*s 1 : ℕ) ≤ 11 := by
        change s 1*(4-s 0-s 2)+s 3*(4-s 2-s 4)+s 5*(4-s 4-s 6)+s 0*(4-s 6-s 1)+s 0*s 1≤11 at hcase
        omega
      have hbnd' : ((↑(q (Sum.inl 0) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 1) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 3) (Sum.inr false)) : ℚ) + (↑(q (Sum.inl 5) (Sum.inr false)) : ℚ)+(s 0:ℚ)*(s 1:ℚ)) ≤ 11 := by exact_mod_cast hbnd
      push_cast at hh
      linarith
  · let N : ℚ := n
    have hN : 0 < N := by
      change (0:ℚ)<(n:ℚ)
      exact_mod_cast (show 0<n by omega)
    have hN2 : 0 < N^2 := sq_pos_of_pos hN
    let f (x : ℕ) : ℚ := (x : ℚ)/N
    let g (x : ℕ) : ℚ := (x : ℚ)/N^2
    have fadd (x y : ℕ) : f (x+y)=f x+f y := by simp [f, add_div]
    have fmul (x y : ℕ) : g (x*y)=f x*f y := by
      simp [g, f, div_mul_div_comm, pow_two]
    have fsum {I : Type} [Fintype I] (v : I → ℕ) : f (∑ j,v j)=∑ j,f (v j) := by
      simp [f, Finset.sum_div]
    have gsum {I : Type} [Fintype I] (v : I → ℕ) : g (∑ j,v j)=∑ j,g (v j) := by
      simp [g, Finset.sum_div]
    have fle {x y : ℕ} (h : x≤y) : f x≤f y :=
      (div_le_div_iff_of_pos_right hN).2 (by exact_mod_cast h)
    have flt {x y : ℕ} (h : x<y) : f x<f y :=
      (div_lt_div_iff_of_pos_right hN).2 (by exact_mod_cast h)
    have gle {x y : ℕ} (h : x≤y) : g x≤g y :=
      (div_le_div_iff_of_pos_right hN2).2 (by exact_mod_cast h)
    have fsub (x y : ℕ) (h : y≤x) : f (x-y)=f x-f y := by
      simp [f, Nat.cast_sub h, sub_div]
    have cap (u v z : ℕ) :
        f ((n-1)/2-u-v-z) ≤ max 0 (f (n/2)-f u-f v-f z) := by
      by_cases hh : u+v+z≤(n-1)/2
      · rw [fsub _ _ (by omega), fsub _ _ (by omega), fsub _ _ (by omega)]
        exact le_trans (by linarith [fle (show (n-1)/2≤n/2 by omega)]) (le_max_right _ _)
      · rw [show (n-1)/2-u-v-z=0 by omega]
        exact (show f 0=0 by simp [f]).le.trans (le_max_left _ _)
    have hscl (j k : Sum (Fin 7) Bool) : 0≤g (q j k) := by
      exact div_nonneg (Nat.cast_nonneg _) hN2.le
    have hpos' (j : Fin 7) : 0 < f (s j) := by
      exact div_pos (by exact_mod_cast hpos j) hN
    refine hlarge (f (n/2)) (f a) (f b) (f ∘ s) (fun j k => g (q j k))
      ?_ ?_ (flt hab') ?_ ?_ ?_ ?_ ?_ hpos' ?_ ?_ ?_ ?_ hscl
      (fun j k => congrArg g (hsym j k)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · change (13/27 : ℚ)≤(↑(n/2) : ℚ)/N
      apply (le_div_iff₀ hN).2
      have hh : 13*n≤27*(n/2) := by omega
      have hh' : (13:ℚ)*N≤27*(↑(n/2) : ℚ) := by
        dsimp [N]
        exact_mod_cast hh
      linarith
    · change (↑(n/2) : ℚ)/N≤1/2
      apply (div_le_iff₀ hN).2
      have hh : 2*(n/2)≤n := by omega
      have hh' : (2:ℚ)*(↑(n/2) : ℚ)≤N := by
        dsimp [N]
        exact_mod_cast hh
      linarith
    · have hh : (200:ℚ)*(b:ℚ)<69*N := by
        dsimp [N]
        exact_mod_cast hb
      change 200*((b:ℚ)/N)<69
      rw [← mul_div_assoc, div_lt_iff₀ hN]
      exact hh
    · have hh : (93:ℚ)*N<500*(a:ℚ) := by
        dsimp [N]
        exact_mod_cast ha
      change 93<500*((a:ℚ)/N)
      rw [← mul_div_assoc, lt_div_iff₀ hN]
      exact hh
    · have hh : N<2*((a:ℚ)+(b:ℚ)) := by
        dsimp [N]
        exact_mod_cast hheavy
      change 1<2*((a:ℚ)/N+(b:ℚ)/N)
      rw [← add_div, ← mul_div_assoc, lt_div_iff₀ hN, one_mul]
      exact hh
    · have hh : (8:ℚ)*((a:ℚ)+(b:ℚ))<5*N := by
        dsimp [N]
        exact_mod_cast hsum
      change 8*((a:ℚ)/N+(b:ℚ)/N)<5
      rw [← add_div, ← mul_div_assoc, div_lt_iff₀ hN]
      exact hh
    · simp only [Function.comp_apply, ← fsum, ← fadd, hpart]
      exact div_self hN.ne'
    · simp only [← gsum, hcount, g]
      apply (lt_div_iff₀ hN2).2
      have hh : (197:ℚ)*N^2<2000*(e:ℚ) := by
        dsimp [N]
        exact_mod_cast helo
      push_cast
      linarith
    · simp only [← gsum, hcount, g, ← mul_div_assoc]
      apply (div_le_iff₀ hN2).2
      have hh : (9:ℚ)*(e:ℚ)≤N^2 := by
        dsimp [N]
        exact_mod_cast hehi
      push_cast
      linarith
    · simp only [Function.comp_apply, ← fmul, ← gsum, g, ← mul_div_assoc]
      apply (lt_div_iff₀ hN2).2
      have hh : (3:ℚ)*N^2<500*(↑(∑ j,s j*s (j+1)) : ℚ) := by
        dsimp [N]
        exact_mod_cast hClo
      exact hh
    · simp only [Function.comp_apply, ← fmul, ← gsum, g, ← mul_div_assoc]
      apply (div_lt_iff₀ hN2).2
      have hh : (250:ℚ)*(↑(∑ j,s j*s (j+1)) : ℚ)<11*N^2 := by
        dsimp [N]
        exact_mod_cast hChi
      exact hh
    · simp [hAA, g]
    · simp [hBB, g]
    · simpa only [fmul] using gle hAB
    · intro j k
      by_cases hj : j+1=k ∨ k+1=j
      · simpa only [hcycle, if_pos hj, Function.comp_apply] using fmul (s j) (s k)
      · simp only [hcycle, if_neg hj, g, Nat.cast_zero, zero_div]
    · intro j
      exact (by simpa only [fmul] using gle (hca j) :
        g (q (Sum.inl j) (Sum.inr false))≤f (s j)*f ((n-1)/2-b-s (j+1)-s (j-1))).trans
          (mul_le_mul_of_nonneg_left (cap b (s (j+1)) (s (j-1))) (hpos' j).le)
    · intro j
      exact (by simpa only [fmul] using gle (hcb j) :
        g (q (Sum.inl j) (Sum.inr true))≤f (s j)*f ((n-1)/2-a-s (j+1)-s (j-1))).trans
          (mul_le_mul_of_nonneg_left (cap a (s (j+1)) (s (j-1))) (hpos' j).le)
    · intro j
      simpa only [Function.comp_apply, ← fadd] using flt (ht j)
    · intro j k hne hjk hkj
      simpa only [Function.comp_apply, ← fadd] using flt (hpair j k hne hjk hkj)
    · obtain ⟨i,hmax,htop⟩ := htop
      refine ⟨i,fun j => ?_,?_⟩
      · simpa only [Function.comp_apply, ← fadd] using fle (hmax j)
      · simpa only [Function.comp_apply, ← fadd] using fle htop
    · intro w hw _ hmass
      have hm (j : Sum (Fin 7) Bool) :
          Sum.elim (f ∘ s) (fun k : Bool => if k then f b else f a) j =
            (↑(Sum.elim s (fun k : Bool => if k then b else a) j) : ℚ)/N := by
        cases j with
        | inl j => rfl
        | inr k => cases k <;> rfl
      have hmass' : (↑(n/2) : ℚ)≤
          ∑ j,(↑(Sum.elim s (fun k : Bool => if k then b else a) j) : ℚ)*w j := by
        simp only [hm, f, div_mul_eq_mul_div, ← Finset.sum_div] at hmass
        exact (div_le_div_iff_of_pos_right hN).1 hmass
      have hh := hcuts w hw hmass'
      change (1:ℚ) < 25*∑ j,∑ k,w j*w k*((q j k : ℚ)/N^2)
      simp only [← mul_div_assoc, ← Finset.sum_div]
      rw [lt_div_iff₀ hN2, one_mul]
      exact hh

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
