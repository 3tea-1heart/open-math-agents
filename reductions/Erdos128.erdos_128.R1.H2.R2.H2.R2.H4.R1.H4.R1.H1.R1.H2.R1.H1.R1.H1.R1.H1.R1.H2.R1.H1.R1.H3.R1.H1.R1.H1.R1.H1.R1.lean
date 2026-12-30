import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-! Split the larger root mass at seven twenty-fifths of the order.
Each branch includes the cut bounds for the two roots and all cycle triples. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1

private lemma cutSingleton {C : Type} [Fintype C] [DecidableEq C]
    (n : ℕ) (m : C → ℕ) (B : C → C → ℕ) (x : C) (T : Finset C)
    (hx : x ∉ T) (hdiag : B x x = 0)
    (hind : ∀ y ∈ T, ∀ z ∈ T, B y z = 0)
    (hsym : ∀ y, B y x = B x y)
    (hm : 0 < m x) (hT : (∑ y ∈ T, m y) ≤ n/2)
    (hhalf : n/2 ≤ m x + ∑ y ∈ T, m y)
    (hcut : ∀ w : C → ℚ, (∀ y, 0 ≤ w y ∧ w y ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ y, (m y : ℚ)*w y →
      (n : ℚ)^2 < 25*∑ y, ∑ z, (B y z : ℚ)*w y*w z) :
    (n : ℚ)^2 * m x <
      50 * ((↑(n/2) : ℚ) - ∑ y ∈ T, (m y : ℚ)) * (∑ y ∈ T, (B x y : ℚ)) := by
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
  have hxsum : (∑ z, (B x z : ℚ) * w z) = ∑ z ∈ T, (B x z : ℚ) := by
    rw [wsum (fun z => (B x z : ℚ)), hdiag]
    simp
  have hysum (y : C) (hy : y ∈ T) : (∑ z, (B y z : ℚ) * w z) = (B x y : ℚ) * t := by
    rw [wsum (fun z => (B y z : ℚ)), hsym y, Finset.sum_eq_zero (fun z hz => by simp [hind y hy z hz])]
    simp
  have hE : (∑ y, ∑ z, (B y z : ℚ) * w y * w z) = 2 * (∑ y ∈ T, (B x y : ℚ)) * t := by
    calc
      _ = ∑ y, (∑ z, (B y z : ℚ) * w z) * w y := by
        simp only [Finset.sum_mul, mul_right_comm]
      _ = (∑ y ∈ T, (B x y : ℚ)) * t + ∑ y ∈ T, (B x y : ℚ) * t := by
        rw [wsum, hxsum]
        congr 1
        exact Finset.sum_congr rfl hysum
      _ = _ := by rw [← Finset.sum_mul]; ring
  have hh := mul_lt_mul_of_pos_right (hcut w hw hmass) hm'
  rw [hE] at hh
  change (n : ℚ)^2 * m x < 50 * d * (∑ y ∈ T, (B x y : ℚ))
  calc
    _ < (25 * (2 * (∑ y ∈ T, (B x y : ℚ)) * t)) * m x := hh
    _ = _ := by rw [mul_assoc, mul_assoc, ht]; ring

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ)
    (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j+s (j+2)+s (j+4); let k := f 0
  let r := ∑ j,s j*s (j+1)
  let A (x : Fin 2) := m (.inl x)
  let P (x : Fin 2) j := (B (.inl x) (.inr j) : ℚ)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let q j := s (j+1)+s (j-1)
  26 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 10*b ≤ 3*n → 25*b ≤ 7*n →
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
  26 ≤ n → 2*(n/2)=n → 197*n^2 < 2000*e → 9*e ≤ n^2 →
  (∑ j,m j)=n → (∀ j,0 < s j) → 93*n < 500*a → a ≤ b → 4*a ≤ n →
  n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n → 10*b ≤ 3*n → 7*n < 25*b →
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
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x∧w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
    (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y) →
  False


theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro lo hi n e m B
  dsimp only
  intro hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband hrlo hrhi
    hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap hpair htab hcut
  let a (x : Fin 2) := m (.inl x)
  let f (j : Fin 7) := m (.inr j)+m (.inr (j+2))+m (.inr (j+4))
  let p (x : Fin 2) (j : Fin 7) :=
    (B (.inl x) (.inr j) : ℚ)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let T (j : Fin 7) : Finset (Fin 2 ⊕ Fin 7) := {.inr j, .inr (j+2), .inr (j+4)}
  have hapos (x : Fin 2) : 0 < a x := by
    fin_cases x <;> dsimp [a] <;> omega
  have hrootRoom (x : Fin 2) : a x ≤ n/2 := by
    fin_cases x <;> dsimp [a] <;> omega
  have hrootMass (x : Fin 2) : n/2 ≤ a x + a (1-x) := by
    fin_cases x
    · change n/2 ≤ m (.inl 0)+m (.inl 1)
      omega
    · change n/2 ≤ m (.inl 1)+m (.inl 0)
      omega
  have hrootNe : ∀ x : Fin 2, x ≠ 1-x := by decide
  have hrootCuts (x : Fin 2) :
      (n : ℚ)^2 * a x <
      50 * ((↑(n/2) : ℚ) - a (1-x)) * B (.inl x) (.inl (1-x)) := by
    simpa using cutSingleton n m B (.inl x) {Sum.inl (1-x)}
      (by simpa using hrootNe x) (hdiag x)
      (by intro y hy z hz; simp only [Finset.mem_singleton] at hy hz; subst y; subst z; exact hdiag _)
      (fun y => (hsym y (.inl x)).1) (hapos x)
      (by simpa [a] using hrootRoom (1-x)) (by simpa [a] using hrootMass x) hcut
  have h02 : ∀ j : Fin 7, j ≠ j+2 := by decide
  have h04 : ∀ j : Fin 7, j ≠ j+4 := by decide
  have h24 : ∀ j : Fin 7, j+2 ≠ j+4 := by decide
  have sumT {A : Type} [AddCommMonoid A] (g : Fin 2 ⊕ Fin 7 → A) (j : Fin 7) :
      ∑ y ∈ T j, g y = g (.inr j)+g (.inr (j+2))+g (.inr (j+4)) := by
    simp [T, Finset.sum_insert, h02, h04, h24, add_assoc]
  have hTind : ∀ j i l : Fin 7, (Sum.inr i : Fin 2 ⊕ Fin 7) ∈ T j →
      (Sum.inr l : Fin 2 ⊕ Fin 7) ∈ T j → ¬ (i+1=l ∨ l+1=i) := by decide
  have hind (j : Fin 7) : ∀ y ∈ T j, ∀ z ∈ T j, B y z = 0 := by
    intro y hy z hz
    cases y with
    | inl i => simp [T] at hy
    | inr i =>
      cases z with
      | inl l => simp [T] at hz
      | inr l => rw [hcycle, if_neg (hTind j i l hy hz)]
  have tripleRoom (j : Fin 7) : f j ≤ n/2 := by
    have hm := hmax j
    change f j ≤ f 0 at hm
    change 8*f 0 < 3*n at hkHi
    omega
  have htripleCuts (x : Fin 2) (j : Fin 7) (h : n/2 ≤ a x + f j) :
      (n : ℚ)^2 * a x < 50 * ((↑(n/2) : ℚ) - f j) * p x j := by
    have hh := cutSingleton n m B (.inl x) (T j) (by simp [T]) (hdiag x) (hind j)
      (fun y => (hsym y (.inl x)).1) (hapos x)
      (by simpa [sumT, f] using tripleRoom j) (by simpa [sumT, a, f] using h) hcut
    simpa [sumT, p, f] using hh
  by_cases hb' : 25*m (.inl 1) ≤ 7*n
  · exact lo n e m B hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband
      hb' hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg hroot0 hroot1 hcap
      hpair htab hrootCuts htripleCuts hcut
  · exact hi n e m B hn heven helo hehi hmass hpos ha hab hsmall hroot hrootHi hb hband
      (Nat.lt_of_not_ge hb') hrlo hrhi hcover hk hkHi hmax hsym hdiag hcycle hedge hdeg
      hroot0 hroot1 hcap hpair htab hrootCuts htripleCuts hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
