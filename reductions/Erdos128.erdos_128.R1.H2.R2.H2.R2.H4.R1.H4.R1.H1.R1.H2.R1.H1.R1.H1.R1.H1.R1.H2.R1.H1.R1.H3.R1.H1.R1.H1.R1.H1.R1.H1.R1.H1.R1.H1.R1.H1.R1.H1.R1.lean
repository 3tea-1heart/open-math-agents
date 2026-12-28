import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-! Split the middle cycle cell into four intervals and bound the other cells using the maximal triple. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → s 2 ≤ 1/25 →
  (24/100 ≤ a ∧ 1/4 ≤ b ∧ (1/4-s 2)/2 ≤ s 0 ∧ 1/8-s 2 ≤ s 4 ∧ s 1+s 3+s 5+s 6 ≤ 1/4) →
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
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 1/25 < s 2 ∧ s 2 ≤ 7/100 →
  (24/100 ≤ a ∧ 1/4 ≤ b ∧ (1/4-s 2)/2 ≤ s 0 ∧ 1/8-s 2 ≤ s 4 ∧ s 1+s 3+s 5+s 6 ≤ 1/4) →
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
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 7/100 < s 2 ∧ s 2 ≤ 9/100 →
  (24/100 ≤ a ∧ 1/4 ≤ b ∧ (1/4-s 2)/2 ≤ s 0 ∧ 1/8-s 2 ≤ s 4 ∧ s 1+s 3+s 5+s 6 ≤ 1/4) →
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

def H4 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 9/100 < s 2 ∧ s 2 ≤ 11/100 →
  (24/100 ≤ a ∧ 1/4 ≤ b ∧ (1/4-s 2)/2 ≤ s 0 ∧ 1/8-s 2 ≤ s 4 ∧ s 1+s 3+s 5+s 6 ≤ 1/4) →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 a b z s L R
  dsimp only
  intro aLo ab aHi b27 abLo hsum bHi ord s0 s2 sp cover bk kHi top rLo rHi zLo za zb
    totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  change 1/2 ≤ a+(s 0+s 2+s 4) at cover
  have hk : (1/4:ℚ) ≤ s 0+s 2+s 4 := by linarith only [aHi,cover]
  have hm : a+b+(s 0+s 1+s 2+s 3+s 4+s 5+s 6)=1 := by
    rw [Fin.sum_univ_seven] at hsum
    linarith only [hsum]
  have bounds : 24/100 ≤ a ∧ 1/4 ≤ b ∧ (1/4-s 2)/2 ≤ s 0 ∧ 1/8-s 2 ≤ s 4 ∧ s 1+s 3+s 5+s 6 ≤ 1/4 := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · linarith only [abLo,bHi]
    · linarith only [abLo,ab]
    · linarith only [hk,ord]
    · linarith only [hk,s0]
    · linarith only [hm,hk,abLo]
  by_cases hlo : s 2 ≤ 1/25
  · exact h1 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 hlo bounds sp cover bk
      kHi top rLo rHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hmid : s 2 ≤ 7/100
  · exact h2 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hlo,hmid⟩ bounds sp cover bk
      kHi top rLo rHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hhi : s 2 ≤ 9/100
  · exact h3 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hmid,hhi⟩ bounds sp cover bk
      kHi top rLo rHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  · exact h4 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hhi,s2⟩ bounds sp cover bk
      kHi top rLo rHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
