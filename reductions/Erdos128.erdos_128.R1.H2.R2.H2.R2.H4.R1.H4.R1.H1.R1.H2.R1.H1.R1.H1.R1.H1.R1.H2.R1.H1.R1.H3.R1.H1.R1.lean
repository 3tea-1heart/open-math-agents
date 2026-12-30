import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1

/-!
Four positive residual cells outside the chosen independent triple force
the even order to be at least 26. Rotate the triple to cells 0, 2, and 4.
Split at one quarter of the order for the smaller root neighborhood.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1

private lemma small_even (n a b : ℕ) (s : Fin 7 → ℕ) (i : Fin 7)
    (heven : 2 * (n / 2) = n) (hn : n ≤ 24)
    (hsum : a + b + (∑ j, s j) = n) (hs : ∀ j, 0 < s j)
    (hab : a ≤ b) (hroot : n < 2 * (a + b))
    (hk : b < s i + s (i+2) + s (i+4)) : False := by
  have rot : (∑ j : Fin 7, s (i+j)) = ∑ j, s j :=
    Equiv.sum_comp (Equiv.addLeft i) s
  rw [← rot, Fin.sum_univ_seven] at hsum
  simp only [add_zero] at hsum
  have h1 := hs (i+1)
  have h3 := hs (i+3)
  have h5 := hs (i+5)
  have h6 := hs (i+6)
  omega

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let q j := s (j+1)+s (j-1)
  26 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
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
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → n < 4*a →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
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
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro low high n e m B i
  dsimp only
  intro _hn heven helo hehi hmass hpos ha hab hroot hrootHi hb hrlo hrhi
    hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap hpair hcut
  have hmass' : m (.inl 0) + m (.inl 1) + (∑ j : Fin 7, m (.inr j)) = n := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two] using hmass
  by_cases hnSmall : n ≤ 24
  · exact small_even n (m (.inl 0)) (m (.inl 1)) (fun j => m (.inr j)) i
      heven hnSmall hmass' hpos hab hroot hk
  have hnLarge : 26 ≤ n := by omega
  let shift : (Fin 2 ⊕ Fin 7) ≃ (Fin 2 ⊕ Fin 7) :=
    Equiv.sumCongr (Equiv.refl (Fin 2)) (Equiv.addLeft i)
  let m' (x : Fin 2 ⊕ Fin 7) := m (shift x)
  let B' (x y : Fin 2 ⊕ Fin 7) := B (shift x) (shift y)
  have hl (x : Fin 2) : shift (.inl x) = .inl x := rfl
  have hr (j : Fin 7) : shift (.inr j) = .inr (i+j) := rfl
  have mL (x : Fin 2) : m' (.inl x) = m (.inl x) := rfl
  have mR (j : Fin 7) : m' (.inr j) = m (.inr (i+j)) := rfl
  have hplus (j k : Fin 7) : i+(j+k) = (i+j)+k := (add_assoc i j k).symm
  have hminus (j : Fin 7) : i+(j-1) = (i+j)-1 := by rw [← add_sub_assoc]
  have mass : (∑ x,m' x)=n := (Equiv.sum_comp shift m).trans hmass
  have res : (∑ j : Fin 7,m' (.inr j)*m' (.inr (j+1))) =
      ∑ j : Fin 7,m (.inr j)*m (.inr (j+1)) := by
    simp only [mR, hplus]
    exact Equiv.sum_comp (Equiv.addLeft i) (fun j => m (.inr j)*m (.inr (j+1)))
  have row (x : Fin 2 ⊕ Fin 7) : (∑ y,B' x y) = ∑ y,B (shift x) y :=
    Equiv.sum_comp shift _
  have total : (∑ x,∑ y,B' x y) = 2*e := by
    simp only [row]
    exact (Equiv.sum_comp shift (fun x => ∑ y,B x y)).trans hedge
  have cycle (j l : Fin 7) :
      B' (.inr j) (.inr l) =
        if j+1=l∨l+1=j then m' (.inr j)*m' (.inr l) else 0 := by
    have adj (x y : Fin 7) : i+x+1 = i+y ↔ x+1 = y := by
      rw [add_assoc i x 1]
      exact ⟨add_left_cancel, congrArg (i + ·)⟩
    simpa only [B', hr, mR, adj] using hcycle (i+j) (i+l)
  have cut (w : Fin 2 ⊕ Fin 7 → ℚ) (hw : ∀ x,0 ≤ w x ∧ w x ≤ 1)
      (hmw : (↑(n/2) : ℚ) ≤ ∑ x,(m' x : ℚ)*w x) :
      (n : ℚ)^2 < 25*∑ x,∑ y,(B' x y : ℚ)*w x*w y := by
    let v (x : Fin 2 ⊕ Fin 7) := w (shift.symm x)
    have hv (x : Fin 2 ⊕ Fin 7) : v (shift x) = w x := by
      simp only [v, Equiv.symm_apply_apply]
    have hmassw : (∑ x,(m' x : ℚ)*w x) = ∑ x,(m x : ℚ)*v x := by
      simpa only [hv, m'] using Equiv.sum_comp shift (fun x => (m x : ℚ)*v x)
    have h := hcut v (fun x => hw (shift.symm x)) (by rwa [← hmassw])
    have inner (x : Fin 2 ⊕ Fin 7) :
        (∑ y,(B' x y : ℚ)*w x*w y) = ∑ y,(B (shift x) y : ℚ)*v (shift x)*v y := by
      simpa only [hv, B'] using
        Equiv.sum_comp shift (fun y => (B (shift x) y : ℚ)*v (shift x)*v y)
    rw [show (∑ x,∑ y,(B' x y : ℚ)*w x*w y) = ∑ x,∑ y,(B x y : ℚ)*v x*v y by
      simp only [inner]
      exact Equiv.sum_comp shift (fun x => ∑ y,(B x y : ℚ)*v x*v y)]
    exact h
  by_cases hsmall : 4*m (.inl 0) ≤ n
  <;> first
    | refine low n e m' B' hnLarge heven helo hehi mass ?_ ha hab hsmall hroot hrootHi hb
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cycle total ?_ ?_ ?_ ?_ ?_ cut
    | refine high n e m' B' hnLarge heven helo hehi mass ?_ ha hab (Nat.lt_of_not_ge hsmall) hroot hrootHi hb
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ cycle total ?_ ?_ ?_ ?_ ?_ cut
  all_goals
    try dsimp only
    first
    | exact fun j => hpos (i+j)
    | rwa [res]
    | simpa only [mL, mR, zero_add, add_zero] using hcover
    | simpa only [mL, mR, zero_add, add_zero] using hk
    | simpa only [mR, zero_add, add_zero] using hkHi
    | intro j; simpa only [mR, zero_add, add_zero, hplus] using hmax (i+j)
    | exact fun x y => hsym (shift x) (shift y)
    | exact hdiag
    | intro x; rw [row]; exact hdeg (shift x)
    | rwa [row, hl]
    | intro j; simpa only [B', hl, hr, mL, mR, hplus, hminus] using hcap (i+j)
    | intro j; simpa only [B', hl, hr, mR, hplus] using hpair (i+j)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
