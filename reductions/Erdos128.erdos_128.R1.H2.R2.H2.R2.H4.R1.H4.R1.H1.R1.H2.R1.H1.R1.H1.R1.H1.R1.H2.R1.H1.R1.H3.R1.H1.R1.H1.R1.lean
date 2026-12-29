import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

/-! Split at three tenths of the order for the larger root mass.
The three independent cycle cells have untruncated root caps. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  26 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 10*b ≤ 3*n →
  3*n^2 < 500*r → 250*r < 11*n^2 →
  n/2 ≤ a+k → b < k → 8*k < 3*n → (∀ j,f j ≤ k) →
  (∀ x y,B x y=B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ x,200*(∑ y,B x y) ≤ 69*n*m x) →
  (∑ y,B (.inl 0) y) ≤ a*b → (∑ y,B (.inl 1) y) ≤ a*b →
  (∀ j,2*B (.inr j) (.inl 0) ≤ s j*(n-2*(b+q j)) ∧
       2*B (.inr j) (.inl 1) ≤ s j*(n-2*(a+q j))) →
  (∀ j,2*(∑ x : Fin 2,B (.inr (j+1)) (.inl x)) ≤ s (j+1)*(n-2*f j) ∧
       2*(∑ x : Fin 2,B (.inr (j+3)) (.inl x)) ≤ s (j+3)*(n-2*f j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    2*B (.inr j) (.inl 0)+2*s j*(b+q j) ≤ n*s j ∧
    2*B (.inr j) (.inl 1)+2*s j*(a+q j) ≤ n*s j) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False
def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  26 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 3*n < 10*b →
  3*n^2 < 500*r → 250*r < 11*n^2 →
  n/2 ≤ a+k → b < k → 8*k < 3*n → (∀ j,f j ≤ k) →
  (∀ x y,B x y=B y x ∧ B x y ≤ m x*m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x)=0) →
  (∀ j l,B (.inr j) (.inr l)=if j+1=l∨l+1=j then s j*s l else 0) →
  (∑ x,∑ y,B x y)=2*e →
  (∀ x,200*(∑ y,B x y) ≤ 69*n*m x) →
  (∑ y,B (.inl 0) y) ≤ a*b → (∑ y,B (.inl 1) y) ≤ a*b →
  (∀ j,2*B (.inr j) (.inl 0) ≤ s j*(n-2*(b+q j)) ∧
       2*B (.inr j) (.inl 1) ≤ s j*(n-2*(a+q j))) →
  (∀ j,2*(∑ x : Fin 2,B (.inr (j+1)) (.inl x)) ≤ s (j+1)*(n-2*f j) ∧
       2*(∑ x : Fin 2,B (.inr (j+3)) (.inl x)) ≤ s (j+3)*(n-2*f j)) →
  (∀ j : Fin 7,j=0∨j=2∨j=4 →
    2*B (.inr j) (.inl 0)+2*s j*(b+q j) ≤ n*s j ∧
    2*B (.inr j) (.inl 1)+2*s j*(a+q j) ≤ n*s j) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro lo hi n e m B
  dsimp only
  intro hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hrlo hrhi
    hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap hpair hcut
  have bymass : m (.inl 0)+m (.inl 1)+(∑ j : Fin 7,m (.inr j))=n := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using hmass
  change n/2 ≤ m (.inl 0)+(m (.inr 0)+m (.inr 2)+m (.inr 4)) at hcover
  have hcover' : n ≤ 2*(m (.inl 0)+(m (.inr 0)+m (.inr 2)+m (.inr 4))) := by omega
  have room (j : Fin 7) (hj : j=0∨j=2∨j=4) :
      2*(m (.inl 1)+(m (.inr (j+1))+m (.inr (j-1)))) ≤ n := by
    rw [Fin.sum_univ_seven] at bymass
    rcases hj with rfl | rfl | rfl
    · change 2*(m (.inl 1)+(m (.inr 1)+m (.inr 6))) ≤ n
      omega
    · change 2*(m (.inl 1)+(m (.inr 3)+m (.inr 1))) ≤ n
      omega
    · change 2*(m (.inl 1)+(m (.inr 5)+m (.inr 3))) ≤ n
      omega
  have lift_cap (s t u : ℕ) (ht : 2*t ≤ n) (h : 2*u ≤ s*(n-2*t)) :
      2*u+2*s*t ≤ n*s := by
    have hh := Nat.add_le_add_right h (s*(2*t))
    rw [← Nat.mul_add, Nat.sub_add_cancel ht] at hh
    simpa [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hh
  have caps (j : Fin 7) (hj : j=0∨j=2∨j=4) :
      2*B (.inr j) (.inl 0)+2*m (.inr j)*(m (.inl 1)+(m (.inr (j+1))+m (.inr (j-1)))) ≤
        n*m (.inr j) ∧
      2*B (.inr j) (.inl 1)+2*m (.inr j)*(m (.inl 0)+(m (.inr (j+1))+m (.inr (j-1)))) ≤
        n*m (.inr j) := by
    have hr := room j hj
    exact ⟨lift_cap _ _ _ hr (hcap j).1, lift_cap _ _ _ (by omega) (hcap j).2⟩
  by_cases band : 10*m (.inl 1) ≤ 3*n
  · exact lo n e m B hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb band
      hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap hpair caps hcut
  · exact hi n e m B hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb
      (Nat.lt_of_not_ge band) hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg
      hroot0 hroot1 hcap hpair caps hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

