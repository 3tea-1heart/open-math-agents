import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-! Exclude order 27 using the four cells outside the selected triple.
Split the larger root mass at 13/40 and 33/100 of the order. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

def H1 : Prop :=
  let C := Fin 2 ⊕ Fin 7
  ∀ (n e : ℕ) (m : C → ℕ) (B : C → C → ℕ),
  let A (x : Fin 2) := m (.inl x)
  let a := A 0; let b := A 1; let s (j : Fin 7) := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let q j := s (j+1)+s (j-1); let r := ∑ j,s j*s (j+1)
  let E (x : Fin 2) (j : Fin 7) := B (.inl x) (.inr j)
  let F (j : Fin 7) (x : Fin 2) := B (.inr j) (.inl x)
  let D x := ∑ y,B x y
  let S x j := E x j+E x (j+2)+E x (j+4); let P x := S x 0
  let J := s 0*q 0+s 2*q 2+s 4*q 4
  (31 ≤ n ∧ 40*b ≤ 13*n) → 50*a ≤ 13*n → 8*n < 25*b →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
  15*n ≤ 31*(a+k) → (∀ j,2*(b+q j) ≤ n-1) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j+1 = l ∨ l+1 = j then s j*s l else 0) →
  (∑ x,D x) = 2*e → (∀ x,200*D x ≤ 69*n*m x) → (∀ x : Fin 2,D (.inl x) ≤ a*b) →
  (∀ j,2*F j 0+2*s j*(b+q j) ≤ s j*(n-1) ∧ 2*F j 1+2*s j*(a+q j) ≤ s j*(n-1)) →
  (∀ j l,l = j+1 ∨ l = j+3 → 2*(∑ x,F l x)+2*s l*f j ≤ s l*(n-1)) →
  (∀ x j,s (j+1)*E x j+s j*E x (j+1) ≤ A x*s j*s (j+1)) →
  (∀ j,let l:=j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j x,let l:=j+1; let t:=j+3; 2*(s t*F l x+s l*F t (1-x)) ≤ s l*s t*(n-1-2*f j)) →
  (∀ j,b*E 0 j+a*E 1 j+s j*B (.inl 0) (.inl 1) ≤ 2*a*b*s j) →
  n^2*a < 50*P 0*(n/2-k) → n^2*k < 50*P 1*(n/2-b) → P 0 ≤ P 1 →
  P 0+J ≤ k*((n-1)/2-b) → P 1+J ≤ k*((n-1)/2-a) → 2*k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2 ≤ A x+f j → (n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-f j)*S x j) →
  (∀ w : C → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y)+(69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False

def H2 : Prop :=
  let C := Fin 2 ⊕ Fin 7
  ∀ (n e : ℕ) (m : C → ℕ) (B : C → C → ℕ),
  let A (x : Fin 2) := m (.inl x)
  let a := A 0; let b := A 1; let s (j : Fin 7) := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let q j := s (j+1)+s (j-1); let r := ∑ j,s j*s (j+1)
  let E (x : Fin 2) (j : Fin 7) := B (.inl x) (.inr j)
  let F (j : Fin 7) (x : Fin 2) := B (.inr j) (.inl x)
  let D x := ∑ y,B x y
  let S x j := E x j+E x (j+2)+E x (j+4); let P x := S x 0
  let J := s 0*q 0+s 2*q 2+s 4*q 4
  (31 ≤ n ∧ 13*n < 40*b ∧ 100*b ≤ 33*n) → 50*a ≤ 13*n → 8*n < 25*b →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
  15*n ≤ 31*(a+k) → (∀ j,2*(b+q j) ≤ n-1) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j+1 = l ∨ l+1 = j then s j*s l else 0) →
  (∑ x,D x) = 2*e → (∀ x,200*D x ≤ 69*n*m x) → (∀ x : Fin 2,D (.inl x) ≤ a*b) →
  (∀ j,2*F j 0+2*s j*(b+q j) ≤ s j*(n-1) ∧ 2*F j 1+2*s j*(a+q j) ≤ s j*(n-1)) →
  (∀ j l,l = j+1 ∨ l = j+3 → 2*(∑ x,F l x)+2*s l*f j ≤ s l*(n-1)) →
  (∀ x j,s (j+1)*E x j+s j*E x (j+1) ≤ A x*s j*s (j+1)) →
  (∀ j,let l:=j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j x,let l:=j+1; let t:=j+3; 2*(s t*F l x+s l*F t (1-x)) ≤ s l*s t*(n-1-2*f j)) →
  (∀ j,b*E 0 j+a*E 1 j+s j*B (.inl 0) (.inl 1) ≤ 2*a*b*s j) →
  n^2*a < 50*P 0*(n/2-k) → n^2*k < 50*P 1*(n/2-b) → P 0 ≤ P 1 →
  P 0+J ≤ k*((n-1)/2-b) → P 1+J ≤ k*((n-1)/2-a) → 2*k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2 ≤ A x+f j → (n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-f j)*S x j) →
  (∀ w : C → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y)+(69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False

def H3 : Prop :=
  let C := Fin 2 ⊕ Fin 7
  ∀ (n e : ℕ) (m : C → ℕ) (B : C → C → ℕ),
  let A (x : Fin 2) := m (.inl x)
  let a := A 0; let b := A 1; let s (j : Fin 7) := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let q j := s (j+1)+s (j-1); let r := ∑ j,s j*s (j+1)
  let E (x : Fin 2) (j : Fin 7) := B (.inl x) (.inr j)
  let F (j : Fin 7) (x : Fin 2) := B (.inr j) (.inl x)
  let D x := ∑ y,B x y
  let S x j := E x j+E x (j+2)+E x (j+4); let P x := S x 0
  let J := s 0*q 0+s 2*q 2+s 4*q 4
  (31 ≤ n ∧ 33*n < 100*b) → 50*a ≤ 13*n → 8*n < 25*b →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
  15*n ≤ 31*(a+k) → (∀ j,2*(b+q j) ≤ n-1) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j+1 = l ∨ l+1 = j then s j*s l else 0) →
  (∑ x,D x) = 2*e → (∀ x,200*D x ≤ 69*n*m x) → (∀ x : Fin 2,D (.inl x) ≤ a*b) →
  (∀ j,2*F j 0+2*s j*(b+q j) ≤ s j*(n-1) ∧ 2*F j 1+2*s j*(a+q j) ≤ s j*(n-1)) →
  (∀ j l,l = j+1 ∨ l = j+3 → 2*(∑ x,F l x)+2*s l*f j ≤ s l*(n-1)) →
  (∀ x j,s (j+1)*E x j+s j*E x (j+1) ≤ A x*s j*s (j+1)) →
  (∀ j,let l:=j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j x,let l:=j+1; let t:=j+3; 2*(s t*F l x+s l*F t (1-x)) ≤ s l*s t*(n-1-2*f j)) →
  (∀ j,b*E 0 j+a*E 1 j+s j*B (.inl 0) (.inl 1) ≤ 2*a*b*s j) →
  n^2*a < 50*P 0*(n/2-k) → n^2*k < 50*P 1*(n/2-b) → P 0 ≤ P 1 →
  P 0+J ≤ k*((n-1)/2-b) → P 1+J ≤ k*((n-1)/2-a) → 2*k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2 ≤ A x+f j → (n:ℚ)^2*A x < 50*((↑(n/2):ℚ)-f j)*S x j) →
  (∀ w : C → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y)+(69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro lo mid hi n e m B
  dsimp only
  intro hn ha hb helo hehi hmass hs ha4 hlo hhi hbmax hrlo hrhi hcover hk hgap hmax
    hsym hdiag hcycle hedge hdeg hroot hcap hpair hadj hdc hcross hbudget
    hP0 hP1 hP hJ0 hJ1 hJ hrootCut htripleCut hpad
  have hnLarge : 31 ≤ n := by
    clear * - hn ha ha4 hb hbmax hk hgap
    omega
  have hhalf : 15*n ≤ 31*(m (.inl 0) + (m (.inr 0)+m (.inr (0+2))+m (.inr (0+4)))) := by
    clear * - hnLarge hcover
    omega
  have htwo (j : Fin 7) : 2*(m (.inl 1)+(m (.inr (j+1))+m (.inr (j-1)))) ≤ n-1 := by
    have h' := (hcap j).1
    have hmul :
        m (.inr j)*(2*(m (.inl 1)+(m (.inr (j+1))+m (.inr (j-1))))) ≤ m (.inr j)*(n-1) := by
      rw [← Nat.mul_left_comm]
      rw [Nat.mul_assoc] at h'
      clear * - h'
      omega
    exact Nat.le_of_mul_le_mul_left hmul (hs j)
  by_cases h : 40 * m (.inl 1) ≤ 13*n
  · exact lo n e m B ⟨hnLarge,h⟩ ha hb helo hehi hmass hs ha4 hlo hhi hbmax
      hrlo hrhi hcover hk hgap hmax hhalf htwo hsym hdiag hcycle hedge hdeg hroot hcap hpair hadj hdc
      hcross hbudget hP0 hP1 hP hJ0 hJ1 hJ hrootCut htripleCut hpad
  · by_cases h' : 100 * m (.inl 1) ≤ 33*n
    · exact mid n e m B ⟨hnLarge,lt_of_not_ge h,h'⟩ ha hb helo hehi hmass hs ha4 hlo hhi hbmax
        hrlo hrhi hcover hk hgap hmax hhalf htwo hsym hdiag hcycle hedge hdeg hroot hcap hpair hadj hdc
        hcross hbudget hP0 hP1 hP hJ0 hJ1 hJ hrootCut htripleCut hpad
    · exact hi n e m B ⟨hnLarge,lt_of_not_ge h'⟩ ha hb helo hehi hmass hs ha4 hlo hhi hbmax
        hrlo hrhi hcover hk hgap hmax hhalf htwo hsym hdiag hcycle hedge hdeg hroot hcap hpair hadj hdc
        hcross hbudget hP0 hP1 hP hJ0 hJ1 hJ hrootCut htripleCut hpad

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1

