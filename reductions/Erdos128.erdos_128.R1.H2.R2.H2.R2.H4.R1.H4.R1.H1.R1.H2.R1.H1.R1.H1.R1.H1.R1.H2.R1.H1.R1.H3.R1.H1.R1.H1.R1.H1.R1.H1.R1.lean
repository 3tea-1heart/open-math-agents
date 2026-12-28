import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

/-! Split the larger root mass at 27 percent. Each child uses the exact
half-cut inequality for a set of full cells and one partially filled cell. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1

private lemma partialCut {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) (m : C → ℕ) (B : C → C → ℕ) (x : C) (T : Finset C)
    (hx : x ∉ T) (hdiag : B x x = 0) (hsym : ∀ y, B y x = B x y)
    (hm : 0 < m x) (hT : (∑ y ∈ T, m y) ≤ n/2)
    (hhalf : n/2 ≤ m x + ∑ y ∈ T, m y)
    (hcut : ∀ w : C → ℚ, (∀ y, 0 ≤ w y ∧ w y ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ y, (m y : ℚ)*w y →
      (n : ℚ)^2 < 25*∑ y, ∑ z, (B y z : ℚ)*w y*w z) :
    (n : ℚ)^2 * m x <
      25 * (m x * (∑ y ∈ T, ∑ z ∈ T, (B y z : ℚ)) +
        2 * ((↑(n/2) : ℚ) - ∑ y ∈ T, (m y : ℚ)) * (∑ y ∈ T, (B x y : ℚ))) := by
  let d : ℚ := (↑(n/2) : ℚ) - ∑ y ∈ T, (m y : ℚ)
  let t : ℚ := d / m x
  have hm' : 0 < (m x : ℚ) := by exact_mod_cast hm
  have hT' : (∑ y ∈ T, (m y : ℚ)) ≤ (↑(n/2) : ℚ) := by exact_mod_cast hT
  have hh' : (↑(n/2) : ℚ) ≤ (m x : ℚ) + ∑ y ∈ T, (m y : ℚ) := by exact_mod_cast hhalf
  have ht : t * m x = d := div_mul_cancel₀ _ hm'.ne'
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hT') hm'.le
  have ht1 : t ≤ 1 := (div_le_iff₀ hm').2 (by dsimp [d]; linarith)
  let w (y : C) : ℚ := (if y = x then t else 0) + if y ∈ T then 1 else 0
  have hw (y : C) : 0 ≤ w y ∧ w y ≤ 1 := by
    by_cases h : y = x
    · subst y
      simpa [w, hx] using And.intro ht0 ht1
    · by_cases h' : y ∈ T <;> simp [w, h, h']
  have wsum (g : C → ℚ) : ∑ y, g y * w y = g x * t + ∑ y ∈ T, g y := by
    simp [w, mul_add, Finset.sum_add_distrib, mul_ite]
  have hmass : (↑(n/2) : ℚ) ≤ ∑ y, (m y : ℚ) * w y := by
    rw [wsum (fun y => (m y : ℚ)), mul_comm (m x : ℚ), ht]
    dsimp [d]
    linarith
  have hE : (∑ y, ∑ z, (B y z : ℚ) * w y * w z) =
      (∑ y ∈ T, ∑ z ∈ T, (B y z : ℚ)) + 2 * (∑ y ∈ T, (B x y : ℚ)) * t := by
    calc
      _ = ∑ y, (∑ z, (B y z : ℚ) * w z) * w y := by
        simp only [Finset.sum_mul, mul_right_comm]
      _ = (∑ z ∈ T, (B x z : ℚ)) * t +
          ∑ y ∈ T, ((B x y : ℚ) * t + ∑ z ∈ T, (B y z : ℚ)) := by
        rw [wsum, wsum (fun z => (B x z : ℚ)), hdiag]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        congr 1
        exact Finset.sum_congr rfl (fun y _ => by rw [wsum, hsym y])
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
  have hh := mul_lt_mul_of_pos_right (hcut w hw hmass) hm'
  rw [hE] at hh
  change (n : ℚ)^2 * m x < 25 * (m x * _ + 2 * d * _)
  calc
    _ < (25 * (_ + 2 * _ * t)) * m x := hh
    _ = _ := by rw [mul_assoc, add_mul, mul_assoc (2 * _), ht]; ring

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let A (x : Fin 2) := m (.inl x)
  let P (x : Fin 2) j := (B (.inl x) (.inr j) : ℚ)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let q j := s (j+1)+s (j-1)
  52 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 10*b ≤ 3*n → 25*b ≤ 7*n → 100*b ≤ 27*n →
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
  (∀ x : Fin 2,(n : ℚ)^2*A x < 50*((↑(n/2) : ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2 ≤ A x+f j → (n : ℚ)^2*A x < 50*((↑(n/2) : ℚ)-f j)*P x j) →
  (∀ x (T : Finset (Fin 2 ⊕ Fin 7)), x∉T → (∑ y∈T,m y) ≤ n/2 →
    n/2 ≤ m x+∑ y∈T,m y → (n : ℚ)^2*m x <
    25*(m x*(∑ y∈T,∑ z∈T,(B y z : ℚ))+
    2*((↑(n/2) : ℚ)-∑ y∈T,(m y : ℚ))*(∑ y∈T,(B x y : ℚ)))) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let A (x : Fin 2) := m (.inl x)
  let P (x : Fin 2) j := (B (.inl x) (.inr j) : ℚ)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let q j := s (j+1)+s (j-1)
  36 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 10*b ≤ 3*n → 25*b ≤ 7*n → 27*n < 100*b →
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
  (∀ x : Fin 2,(n : ℚ)^2*A x < 50*((↑(n/2) : ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2 ≤ A x+f j → (n : ℚ)^2*A x < 50*((↑(n/2) : ℚ)-f j)*P x j) →
  (∀ x (T : Finset (Fin 2 ⊕ Fin 7)), x∉T → (∑ y∈T,m y) ≤ n/2 →
    n/2 ≤ m x+∑ y∈T,m y → (n : ℚ)^2*m x <
    25*(m x*(∑ y∈T,∑ z∈T,(B y z : ℚ))+
    2*((↑(n/2) : ℚ)-∑ y∈T,(m y : ℚ))*(∑ y∈T,(B x y : ℚ)))) →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro lo hi n e m B
  dsimp only
  intro hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband hband'
    hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap
    hpair htab hrootCuts htripleCuts hcut
  have hdiagAll (x : Fin 2 ⊕ Fin 7) : B x x = 0 := by
    cases x with
    | inl i => exact hdiag i
    | inr j =>
      have hj : ¬ (j+1=j ∨ j+1=j) := (by decide : ∀ i : Fin 7, ¬ (i+1=i ∨ i+1=i)) j
      rw [hcycle, if_neg hj]
  have hposAll (x : Fin 2 ⊕ Fin 7) : 0 < m x := by
    cases x with
    | inl i =>
      fin_cases i
      · change 0 < m (.inl 0)
        omega
      · change 0 < m (.inl 1)
        omega
    | inr j => exact hpos j
  have hpartial (x : Fin 2 ⊕ Fin 7) (T : Finset (Fin 2 ⊕ Fin 7))
      (hx : x ∉ T) (hT : (∑ y ∈ T, m y) ≤ n/2)
      (hhalf : n/2 ≤ m x + ∑ y ∈ T, m y) :=
    partialCut n m B x T hx (hdiagAll x) (fun y => (hsym y x).1)
      (hposAll x) hT hhalf hcut
  by_cases hsplit : 100*m (.inl 1) ≤ 27*n
  · have hn' : 52 ≤ n := by
      by_contra! h
      interval_cases n <;> omega
    exact lo n e m B hn' heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband
      hband' hsplit hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0
      hroot1 hcap hpair htab hrootCuts htripleCuts hpartial hcut
  · have hn' : 36 ≤ n := by
      by_contra! h
      interval_cases n <;> omega
    exact hi n e m B hn' heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband
      hband' (Nat.lt_of_not_ge hsplit) hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle
      hedge hdeg hroot0 hroot1 hcap hpair htab hrootCuts htripleCuts hpartial hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
