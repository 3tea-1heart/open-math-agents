import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Use a partial cut through one root and the full cycle to bound the cycle edge mass. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → s 2 ≤ 11/100 →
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
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 11/100 < s 2 ∧ s 2 ≤ 3/20 →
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
  False

def H3 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 3/20 < s 2 →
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
  False

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro low mid high a b z s L R
  dsimp only
  intro aLo ab aHi b27 abLo hsum bHi ord s0 sp cover bk kHi top rLo rHi zn za zb totalLo totalHi
    nn caps hcap hd hp hlin haZ hbZ tA tB cut
  have ha : 0 < a := by linarith only [aLo]
  have hb : 0 < b := ha.trans_le ab
  have hsmall : 1/4 ≤ b := by linarith only [abLo,ab]
  let t : ℚ := a+b-1/2
  let E : ℚ := ∑ j,s j*s (j+1)
  let X : ℚ := ∑ j,L j
  let Y : ℚ := ∑ j,R j
  let K : ℚ := s 0+s (0+2)+s (0+4)
  have ht : 0 ≤ t := by dsimp [t]; linarith only [abLo]
  have htu : t ≤ 1/100 := by dsimp [t]; linarith only [aHi,bHi]
  have hZsum : (t+1/2)/50 < z*(1/2-t) := by
    dsimp [t]
    nlinarith only [haZ,hbZ]
  have zNew : 1/50+(2/25)*t < z := by
    by_contra! hz
    have h := mul_le_mul_of_nonneg_right hz (show 0 ≤ (1/2:ℚ)-t by linarith only [htu])
    nlinarith only [h,hZsum,sq_nonneg t]
  have habU : a*b ≤ 13/200 := by
    have h1 := mul_le_mul_of_nonneg_right aHi hb.le
    linarith only [h1,bHi]
  have hY : Y ≤ 9/200 := by
    change z+Y ≤ a*b at zb
    linarith only [zb,habU,zNew,ht]
  have hfrac0 : 0 ≤ t/b := div_nonneg ht hb.le
  have hfrac1 : t/b ≤ 1 := (div_le_one₀ hb).mpr (by dsimp [t]; linarith only [aHi])
  have hcut := cut 0 (t/b) (fun _ => 1) ⟨le_rfl,by norm_num⟩ ⟨hfrac0,hfrac1⟩
    (fun _ => ⟨by norm_num,le_rfl⟩)
  have heq : b*(t/b)+∑ j,s j = 1/2 := by
    have hc : b*(t/b) = t := by field_simp
    rw [hc]
    dsimp [t]
    linarith only [hsum]
  have he : 1/50 < Y*(t/b)+E := by
    simp only [mul_zero,zero_mul,zero_add,mul_one,heq,sub_self,max_self,add_zero] at hcut
    exact hcut
  have eNew : 1/50 < E+(9/50)*t := by
    have h₁ := mul_le_mul_of_nonneg_right hY hfrac0
    have h₂ : t/b ≤ 4*t := by
      apply (div_le_iff₀ hb).mpr
      nlinarith only [mul_nonneg ht (sub_nonneg.mpr hsmall)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℚ) ≤ 9/200)
    linarith only [he,h₁,h₃]
  have kNew : K < 9/25 := by
    by_contra! hk
    have ca : 1/2 ≤ a+K := cover
    have cb : 1/2 ≤ b+K := by linarith only [ca,ab]
    let A := L 0+L (0+2)+L (0+4)
    let B := R 0+R (0+2)+R (0+4)
    have an : 0 ≤ A := add_nonneg (add_nonneg (nn 0).1 (nn (0+2)).1) (nn (0+4)).1
    have bn : 0 ≤ B := add_nonneg (add_nonneg (nn 0).2 (nn (0+2)).2) (nn (0+4)).2
    have kt : 1/2-K ≤ (7/50:ℚ) := by linarith only [hk]
    have hca : (1/50)*a < (1/2-K)*A := tA 0 ca
    have hcb : (1/50)*b < (1/2-K)*B := tB 0 cb
    have ha' := mul_le_mul_of_nonneg_right kt an
    have hb' := mul_le_mul_of_nonneg_right kt bn
    have aX : A ≤ X := by
      dsimp [A,X]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).1,(nn 3).1,(nn 5).1,(nn 6).1]
    have bY : B ≤ Y := by
      dsimp [B,Y]
      rw [Fin.sum_univ_seven]
      linarith only [(nn 1).2,(nn 3).2,(nn 5).2,(nn 6).2]
    have hxy : X+Y ≤ 16/225+t/10 := by
      change z+X+Y+E ≤ 1/9 at totalHi
      linarith only [totalHi,zNew,eNew]
    dsimp only [t] at ht hxy
    linarith only [ha',hb',hca,hcb,aX,bY,hxy,ht]
  by_cases hs1 : s 2 ≤ 11/100
  · exact low a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 hs1 sp cover bk kNew top eNew rHi zNew za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hs2 : s 2 ≤ 3/20
  · exact mid a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hs1,hs2⟩ sp cover bk kNew top eNew rHi zNew za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  · exact high a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 (lt_of_not_ge hs2) sp cover bk kNew top eNew rHi zNew za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
