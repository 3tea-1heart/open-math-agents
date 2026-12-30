import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Bound the cuts through the maximal triple and through the cycle with
one cell removed. Split the mass of cell 2 at 13/100. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  6/25 < a → a ≤ b → a ≤ 1/4 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 11/100 < s 2 ∧ s 2 ≤ 13/100 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  1/50 < E+(9/50)*(a+b-1/2) → E<11/250 →
  1/50+(2/25)*(a+b-1/2)<z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  1/4 < b → 1/20 < s 0 → s 5 ≤ s 4 → s 6 ≤ s 0 →
  (a+b)/50 < (1/2-K 0)*(1/9-z-E) →
  b/50 < b*E+(a*b-z)*(a+b-1/2) →
  (∀ j, b/50 < b*(E-s j*Q j)+(a*b-z)*(a+b-1/2+s j)) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  6/25 < a → a ≤ b → a ≤ 1/4 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 13/100 < s 2 ∧ s 2 ≤ 3/20 →
  (∀ j,0<s j) → 1/2 ≤ a+K 0 → b<K 0 → K 0<9/25 → (∀ j,K j ≤ K 0) →
  1/50 < E+(9/50)*(a+b-1/2) → E<11/250 →
  1/50+(2/25)*(a+b-1/2)<z → z+X ≤ a*b → z+Y ≤ a*b →
  197/2000<z+X+Y+E → z+X+Y+E ≤ 1/9 →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ a*s j ∧ R j ≤ b*s j) →
  (∀ j,L j ≤ s j*max 0 (1/2-b-Q j) ∧ R j ≤ s j*max 0 (1/2-a-Q j)) →
  (∀ j,L j+R j+s j*Q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-K j) ∧
       L (j+3)+R (j+3) ≤ s (j+3)*(1/2-K j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    L j ≤ s j*(1/2-b-Q j) ∧ R j ≤ s j*(1/2-a-Q j)) →
  (1/50)*a < z*(1/2-b) → (1/50)*b < z*(1/2-a) →
  (∀ j, 1/2 ≤ a+K j → (1/50)*a < (1/2-K j)*(L j+L (j+2)+L (j+4))) →
  (∀ j, 1/2 ≤ b+K j → (1/50)*b < (1/2-K j)*(R j+R (j+2)+R (j+4))) →
  (∀ u v : ℚ, ∀ w : Fin 7 → ℚ, (0 ≤ u ∧ u ≤ 1) → (0 ≤ v ∧ v ≤ 1) →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50<z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1) +
    (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  1/4 < b → 1/20 < s 0 → s 5 ≤ s 4 → s 6 ≤ s 0 →
  (a+b)/50 < (1/2-K 0)*(1/9-z-E) →
  b/50 < b*E+(a*b-z)*(a+b-1/2) →
  (∀ j, b/50 < b*(E-s j*Q j)+(a*b-z)*(a+b-1/2+s j)) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro low high a b z s L R
  dsimp only
  intro aLo ab aHi b27 abLo hsum bHi ord s0 s2 sp cover bk kHi top eLo eHi
    zn za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  let E : ℚ := ∑ i,s i*s (i+1)
  let X : ℚ := ∑ i,L i
  let Y : ℚ := ∑ i,R i
  let K : Fin 7 → ℚ := fun j => s j+s (j+2)+s (j+4)
  let t : ℚ := a+b-1/2
  have hb : 0 < b := by linarith only [aLo,ab]
  have haTight : 6/25 < a := by linarith only [abLo,bHi]
  have hbTight : 1/4 < b := by linarith only [abLo,ab]
  have hs5 : s 5 ≤ s 4 := by
    have h : s 5+s 0+s 2 ≤ s 0+s 2+s 4 := top 5
    linarith only [h]
  have hs6 : s 6 ≤ s 0 := by
    have h : s 2+s 4+s 6 ≤ s 0+s 2+s 4 := top 2
    linarith only [h]
  have ht : 0 ≤ t := by dsimp [t]; linarith only [abLo]
  have htB : t ≤ b := by dsimp [t]; linarith only [aHi]
  change 1/2 ≤ a+K 0 at cover
  have hs0 : 1/20 < s 0 := by
    have cv : 1/2 ≤ a+(s 0+s 2+s 4) := cover
    have bt : b < s 0+s 2+s 4 := bk
    by_contra! h0
    linarith only [cv,bt,aHi,s2.2,ord,h0,abLo]
  have hk : 0 ≤ (1/2:ℚ)-K 0 := by
    change K 0 < 9/25 at kHi
    linarith only [kHi]
  have triple : (a+b)/50 < (1/2-K 0)*(1/9-z-E) := by
    have ca : (1/50)*a < (1/2-K 0)*(L 0+L (0+2)+L (0+4)) := tA 0 cover
    have cb : (1/50)*b < (1/2-K 0)*(R 0+R (0+2)+R (0+4)) :=
      tB 0 (by linarith only [cover,ab])
    have hL : L 0+L (0+2)+L (0+4) ≤ X := by
      dsimp [X]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).1,(nn 3).1,(nn 5).1,(nn 6).1]
    have hR : R 0+R (0+2)+R (0+4) ≤ Y := by
      dsimp [Y]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).2,(nn 3).2,(nn 5).2,(nn 6).2]
    have htotal : X+Y ≤ 1/9-z-E := by
      change z+X+Y+E ≤ 1/9 at totalHi
      linarith only [totalHi]
    have h := mul_le_mul_of_nonneg_left ((add_le_add hL hR).trans htotal) hk
    rw [mul_add] at h
    linarith only [ca,cb,h]
  have cycle : b/50 < b*E+(a*b-z)*t := by
    have hfrac : 0 ≤ t/b := div_nonneg ht hb.le
    have hc := cut 0 (t/b) (fun _ => 1) ⟨le_rfl,by norm_num⟩
      ⟨hfrac,(div_le_one₀ hb).mpr htB⟩ (fun _ => ⟨by norm_num,le_rfl⟩)
    have heq : b*(t/b)+∑ i,s i = 1/2 := by
      rw [show b*(t/b)=t by field_simp [hb.ne']]
      dsimp [t]
      linarith only [hsum]
    have he : 1/50 < Y*(t/b)+E := by
      simpa only [mul_zero,zero_mul,zero_add,mul_one,heq,sub_self,max_self,add_zero] using hc
    have hh := mul_lt_mul_of_pos_left he hb
    rw [mul_add, show b*(Y*(t/b))=Y*t by field_simp [hb.ne']] at hh
    change z+Y ≤ a*b at zb
    have hcap' := mul_le_mul_of_nonneg_right (show Y ≤ a*b-z by linarith only [zb]) ht
    linarith only [hh,hcap']
  have room (j : Fin 7) : t+s j ≤ b := by
    have cv : 1/2 ≤ a+(s 0+s 2+s 4) := cover
    rw [Fin.sum_univ_seven] at hsum
    dsimp [t]
    fin_cases j
    · exact (by linarith only [aHi,s0] : a+b-1/2+s 0 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 3).le,(sp 5).le,(sp 6).le] :
        a+b-1/2+s 1 ≤ b)
    · exact (by linarith only [aHi,s2.2] : a+b-1/2+s 2 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 5).le,(sp 6).le] :
        a+b-1/2+s 3 ≤ b)
    · exact (by linarith only [aHi,ord,s0] : a+b-1/2+s 4 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 3).le,(sp 6).le] :
        a+b-1/2+s 5 ≤ b)
    · exact (by linarith only [aHi,hbTight,cv,hsum,(sp 1).le,(sp 3).le,(sp 5).le] :
        a+b-1/2+s 6 ≤ b)
  have removed (j : Fin 7) :
      b/50 < b*(E-s j*(s (j-1)+s (j+1)))+(a*b-z)*(t+s j) := by
    classical
    let w : Fin 7 → ℚ := fun i => if i = j then 0 else 1
    let u := t+s j
    have hu : 0 ≤ u := add_nonneg ht (sp j).le
    have hf : 0 ≤ u/b := div_nonneg hu hb.le
    have hw (i : Fin 7) : 0 ≤ w i ∧ w i ≤ 1 := by
      dsimp [w]
      split <;> norm_num
    have mass : (∑ i,s i*w i) = (∑ i,s i)-s j := by
      fin_cases j <;> simp [w,Fin.sum_univ_seven] <;> ring
    have link : (∑ i,R i*w i) = Y-R j := by
      fin_cases j <;> simp [w,Y,Fin.sum_univ_seven] <;> ring
    have edges : (∑ i,s i*s (i+1)*w i*w (i+1)) = E-s j*(s (j-1)+s (j+1)) := by
      fin_cases j <;> simp [E,w,Fin.sum_univ_seven,show (-1 : Fin 7) = 6 by decide] <;> ring
    have hfill : b*(u/b)+(∑ i,s i*w i) = 1/2 := by
      rw [mass,show b*(u/b)=u by field_simp [hb.ne']]
      dsimp [u,t]
      linarith only [hsum]
    have hc := cut 0 (u/b) w ⟨le_rfl,by norm_num⟩ ⟨hf,(div_le_one₀ hb).mpr (room j)⟩ hw
    have he : 1/50 < (Y-R j)*(u/b)+(E-s j*(s (j-1)+s (j+1))) := by
      simpa only [mul_zero,zero_mul,zero_add,link,edges,hfill,sub_self,max_self,add_zero] using hc
    have hh := mul_lt_mul_of_pos_left he hb
    rw [mul_add, show b*((Y-R j)*(u/b))=(Y-R j)*u by field_simp [hb.ne']] at hh
    change z+Y ≤ a*b at zb
    have hcap' := mul_le_mul_of_nonneg_right
      (show Y-R j ≤ a*b-z by linarith only [zb,(nn j).2]) hu
    linarith only [hh,hcap']
  by_cases h : s 2 ≤ 13/100
  · exact low a b z s L R haTight ab aHi abLo hsum bHi ord s0 ⟨s2.1,h⟩
      sp cover bk kHi top eLo eHi zn za zb totalLo totalHi nn caps hcap hd hp hlin
      haZ hbZ tA tB cut hbTight hs0 hs5 hs6 triple cycle removed
  · exact high a b z s L R haTight ab aHi abLo hsum bHi ord s0 ⟨lt_of_not_ge h,s2.2⟩
      sp cover bk kHi top eLo eHi zn za zb totalLo totalHi nn caps hcap hd hp hlin
      haZ hbZ tA tB cut hbTight hs0 hs5 hs6 triple cycle removed

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
