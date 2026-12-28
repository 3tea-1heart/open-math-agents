import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Credit @bigdegenenergy. Bisect the initial interval for the cycle mass s 0.
The bound b + q 1 < 1/2 and positivity give 0 < s 0 < 9/50. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 8/25 < b → b ≤ 103/320 → s 0 ≤ 9/100 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

def H2 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let t j := s j+s (j+2)+s (j+4); let k := t 0
  let q j := s (j+1)+s (j-1)
  let r := ∑ j,s j*s (j+1)
  let J := r-s 5*s 6
  let S (U : Fin 7 → ℚ) j := U j+U (j+2)+U (j+4)
  let X := ∑ j,L j; let Y := ∑ j,R j
  1/4 < a → a ≤ 13/50 → 8/25 < b → b ≤ 103/320 → 9/100 < s 0 →
  a+b+∑ j,s j=1 → a < k → k ≤ b → 15/31 ≤ a+k → (∀ j,t j ≤ k) →
  (∀ j,0<s j) → (∀ j,b+q j < 1/2) →
  3/500 < r → r < 11/250 → 197/2000 < z+X+Y+r → z+X+Y+r ≤ 1/9 →
  0 ≤ z → z+X ≤ a*b → z+Y ≤ a*b →
  (∀ j,0 ≤ L j ∧ 0 ≤ R j) →
  (∀ j,L j ≤ s j*(1/2-b-q j) ∧ R j ≤ s j*(1/2-a-q j)) →
  (∀ j,L j+R j+s j*q j ≤ (69/200)*s j) →
  (∀ j,L (j+1)+R (j+1) ≤ s (j+1)*(1/2-t j) ∧ L (j+3)+R (j+3) ≤ s (j+3)*(1/2-t j)) →
  (∀ j,s (j+1)*L j+s j*L (j+1) ≤ a*s j*s (j+1) ∧ s (j+1)*R j+s j*R (j+1) ≤ b*s j*s (j+1)) →
  a < 50*(1/2-b)*z → b < 50*(1/2-a)*z →
  k < 50*(1/2-b)*S R 0 → S L 0 ≤ S R 0 →
  S L 0+J ≤ k*(1/2-b) → S R 0+J ≤ k*(1/2-a) →
  (∀ j, j=0 ∨ 1/2 ≤ a+t j → a < 50*(1/2-t j)*S L j) →
  (∀ j, j=0 ∨ 1/2 ≤ b+t j → b < 50*(1/2-t j)*S R j) →
  (∀ (u v : ℚ) (w : Fin 7 → ℚ), 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 →
    (∀ j,0 ≤ w j ∧ w j ≤ 1) →
    1/50 < z*u*v+(∑ j,L j*w j)*u+(∑ j,R j*w j)*v+∑ j,s j*s (j+1)*w j*w (j+1)
      + (69/200)*max 0 (1/2-(a*u+b*v+∑ j,s j*w j))) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro low high a b z s L R
  dsimp only
  intro ha haHi hb hbHi
  by_cases h : s 0 ≤ (9/100 : ℚ)
  · exact low a b z s L R ha haHi hb hbHi h
  · exact high a b z s L R ha haHi hb hbHi (lt_of_not_ge h)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
