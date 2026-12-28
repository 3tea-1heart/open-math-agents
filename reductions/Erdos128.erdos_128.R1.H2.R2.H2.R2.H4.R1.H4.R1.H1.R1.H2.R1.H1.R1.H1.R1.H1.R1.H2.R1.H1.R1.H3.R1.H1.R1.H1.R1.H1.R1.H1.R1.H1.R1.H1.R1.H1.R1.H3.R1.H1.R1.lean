import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Split the mass of cell 2 into four rational intervals. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ (a b z : ℚ) (s L R : Fin 7 → ℚ),
  let S := ∑ j,s j
  let E := ∑ j,s j*s (j+1)
  let K (j : Fin 7) := s j+s (j+2)+s (j+4)
  let Q (j : Fin 7) := s (j-1)+s (j+1)
  let X := ∑ j,L j
  let Y := ∑ j,R j
  23/100 < a → a ≤ b → a ≤ 1/4 → b ≤ 27/100 → 1/2 < a+b → a+b+S=1 →
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 3/20 < s 2 ∧ s 2 ≤ 5/32 →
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
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 5/32 < s 2 ∧ s 2 ≤ 13/80 →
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
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 13/80 < s 2 ∧ s 2 ≤ 27/160 →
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
  b ≤ 13/50 → s 4 ≤ s 0 → s 0 ≤ 1/8 → 27/160 < s 2 ∧ s 2 ≤ 7/40 →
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 a b z s L R
  dsimp only
  intro aLo ab aHi b27 abLo hsum bHi ord s0 s2 sp cover bk kHi top eLo eHi zLo za zb
    totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hUpper1 : s 2 ≤ 5/32
  · exact h1 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨s2.1, hUpper1⟩ sp cover bk
      kHi top eLo eHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hUpper2 : s 2 ≤ 13/80
  · exact h2 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hUpper1, hUpper2⟩ sp cover bk
      kHi top eLo eHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  by_cases hUpper3 : s 2 ≤ 27/160
  · exact h3 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hUpper2, hUpper3⟩ sp cover bk
      kHi top eLo eHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut
  · exact h4 a b z s L R aLo ab aHi b27 abLo hsum bHi ord s0 ⟨lt_of_not_ge hUpper3, s2.2⟩ sp cover bk
      kHi top eLo eHi zLo za zb totalLo totalHi nn caps hcap hd hp hlin haZ hbZ tA tB cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
