import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-! Rotate the selected largest cycle triple to index zero.
Split by the larger root mass at 3/10 and 8/25 of the graph order.
Keep the exact edge counts and add root and triple half-cut inequalities.
A degree bound controls the cost of padding an undersized cut. -/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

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

private lemma paddedCut {C : Type} [Fintype C]
    (n : ℕ) (m : C → ℕ) (B : C → C → ℕ)
    (hmass : (∑ x,m x) = n) (hsym : ∀ x y, B x y = B y x)
    (hdeg : ∀ x,200*(∑ y,B x y) ≤ 69*n*m x)
    (hcut : ∀ w : C → ℚ, (∀ x,0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ)*w x →
      (n : ℚ)^2 < 25*∑ x,∑ y,(B x y : ℚ)*w x*w y)
    (w : C → ℚ) (hw : ∀ x,0 ≤ w x ∧ w x ≤ 1) :
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y) +
      (69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x) := by
  let h : ℚ := (n/2 : ℕ)
  let W (v : C → ℚ) : ℚ := ∑ x,(m x : ℚ)*v x
  let E (v : C → ℚ) : ℚ := ∑ x,∑ y,(B x y : ℚ)*v x*v y
  change (n:ℚ)^2 < 25*E w + (69/4)*(n:ℚ)*max 0 (h-W w)
  by_cases hwMass : h ≤ W w
  · simpa [max_eq_left (sub_nonpos.mpr hwMass), E] using hcut w hw hwMass
  have hwMass' := lt_of_not_ge hwMass
  have hh : h ≤ (n : ℚ) := by
    dsimp [h]
    exact_mod_cast (Nat.div_le_self n 2)
  have hn : 0 < (n:ℚ)-W w := sub_pos.mpr (hwMass'.trans_le hh)
  let t : ℚ := (h-W w)/((n:ℚ)-W w)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hwMass'.le) hn.le
  have ht1 : t ≤ 1 := (div_le_one₀ hn).2 (sub_le_sub_right hh _)
  let v (x : C) : ℚ := w x + t*(1-w x)
  let d (x : C) : ℚ := v x-w x
  have hd (x : C) : 0 ≤ d x := by
    have eq : d x = t*(1-w x) := by dsimp [d, v]; ring
    rw [eq]
    exact mul_nonneg ht0 (sub_nonneg.mpr (hw x).2)
  have hv (x : C) : 0 ≤ v x ∧ v x ≤ 1 := by
    have h0 := hd x
    change 0 ≤ v x-w x at h0
    have h1 := mul_le_mul_of_nonneg_right ht1 (sub_nonneg.mpr (hw x).2)
    constructor
    · linarith [(hw x).1]
    · dsimp [v]
      linarith
  have hm : (∑ x,(m x:ℚ)) = n := by exact_mod_cast hmass
  have hW : W v = h := by
    calc
      W v = W w + t*((n:ℚ)-W w) := by
        simp only [W, v, mul_add, Finset.sum_add_distrib]
        have key : (∑ x,(m x:ℚ)*(t*(1-w x))) = t*((n:ℚ)-W w) := by
          calc
            _ = ∑ x, t*((m x:ℚ)*(1-w x)) :=
              Finset.sum_congr rfl (fun x _ => mul_left_comm _ _ _)
            _ = _ := by
              rw [← Finset.mul_sum]
              simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hm, W]
        rw [key]
      _ = h := by rw [div_mul_cancel₀ _ hn.ne']; ring
  have hD : (∑ x,(m x : ℚ)*d x) = h-W w := by
    simp only [d, mul_sub, Finset.sum_sub_distrib]
    change W v - W w = h-W w
    rw [hW]
  have hDiff (x y : C) : (B x y:ℚ)*v x*v y ≤
      (B x y:ℚ)*w x*w y + (B x y:ℚ)*d x + (B x y:ℚ)*d y := by
    have h1 := mul_le_mul_of_nonneg_left (hv y).2 (hd x)
    have h2 := mul_le_mul_of_nonneg_right (hw x).2 (hd y)
    have hxy : v x*v y ≤ w x*w y+d x+d y := by
      have heq : v x*v y = w x*w y+d x*v y+w x*d y := by dsimp [d]; ring
      linarith
    calc
      _ = (B x y:ℚ)*(v x*v y) := by ring
      _ ≤ (B x y:ℚ)*(w x*w y+d x+d y) := mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = _ := by ring
  let D (x : C) : ℚ := ∑ y,(B x y:ℚ)
  have hE : E v ≤ E w + 2*(∑ x,D x*d x) := by
    calc
      E v ≤ ∑ x, ∑ y, ((B x y:ℚ)*w x*w y+(B x y:ℚ)*d x+(B x y:ℚ)*d y) :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hDiff x y))
      _ = E w + 2*(∑ x,D x*d x) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, E]
        rw [Finset.sum_comm (f := fun x y => (B x y : ℚ)*d y)]
        simp only [hsym _ _, ← Finset.sum_mul, D]
        ring
  have hdeg' (x : C) : D x ≤ (69/200)*(n:ℚ)*m x := by
    have hh' : 200*D x ≤ 69*(n:ℚ)*m x := by
      dsimp [D]
      exact_mod_cast hdeg x
    linarith
  have hsum : (∑ x,D x*d x) ≤ (69/200)*(n:ℚ)*(h-W w) := by
    calc
      _ ≤ ∑ x, ((69/200)*(n:ℚ)*m x)*d x :=
        Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hdeg' x) (hd x))
      _ = _ := by simp only [mul_assoc, ← Finset.mul_sum, hD]
  have hstrict := hcut v hv (by exact hW.ge)
  change (n:ℚ)^2 < 25*E v at hstrict
  rw [max_eq_right (sub_nonneg.mpr hwMass'.le)]
  linarith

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
  (n = 27 ∨ 31 ≤ n) → 50*a ≤ 13*n → 10*b ≤ 3*n →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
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
  (n = 27 ∨ 31 ≤ n) → 50*a ≤ 13*n → (3*n < 10*b ∧ 25*b ≤ 8*n) →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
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
  (n = 27 ∨ 31 ≤ n) → 50*a ≤ 13*n → 8*n < 25*b →
  197*n^2 < 2000*e → 9*e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 4*a → n < 2*(a+b) → 8*(a+b) < 5*n → 200*b < 69*n →
  3*n^2 < 500*r → 250*r < 11*n^2 → n/2 ≤ a+k → a < k ∧ k ≤ b → a+b+k+4 ≤ n → (∀ j,f j ≤ k) →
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro low mid high n e m B i
  dsimp only
  intro hn ha helo hehi hmass hpos haLo hroot hrootHi hb hrlo hrhi
    hcover hk hroom hmax hsym hdiag hcycle hedge hdeg hrootCap hq hcap hpair hadj
    hsum hcross htriangle hPa hPb hPle hP0 hP1 hJ hcut
  have hn' : n = 27 ∨ 31 ≤ n := by omega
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
  let a (x : Fin 2) := m' (.inl x)
  let f (j : Fin 7) := m' (.inr j)+m' (.inr (j+2))+m' (.inr (j+4))
  let p (x : Fin 2) (j : Fin 7) :=
    B' (.inl x) (.inr j)+B' (.inl x) (.inr (j+2))+B' (.inl x) (.inr (j+4))
  let T (j : Fin 7) : Finset (Fin 2 ⊕ Fin 7) := {.inr j, .inr (j+2), .inr (j+4)}
  have hmax' (j : Fin 7) : f j ≤ f 0 := by
    simpa only [f, mR, hplus, add_zero, zero_add] using hmax (i+j)
  have hk' : f 0 ≤ a 1 := by
    simpa only [f, a, mL, mR, add_zero, zero_add] using hk.2
  have hapos (x : Fin 2) : 0 < a x := by
    fin_cases x
    · change 0 < m (.inl 0)
      omega
    · change 0 < m (.inl 1)
      omega
  have hrootRoom (x : Fin 2) : a x ≤ n/2 := by
    fin_cases x
    · change m (.inl 0) ≤ n/2
      omega
    · change m (.inl 1) ≤ n/2
      omega
  have hrootMass (x : Fin 2) : n/2 ≤ a x + a (1-x) := by
    fin_cases x
    · change n/2 ≤ m (.inl 0)+m (.inl 1)
      omega
    · change n/2 ≤ m (.inl 1)+m (.inl 0)
      omega
  have hrootNe : ∀ x : Fin 2, x ≠ 1-x := by decide
  have hrootCuts (x : Fin 2) :
      (n : ℚ)^2 * a x <
      50 * ((↑(n/2) : ℚ) - a (1-x)) * B' (.inl x) (.inl (1-x)) := by
    simpa using cutSingleton n m' B' (.inl x) {Sum.inl (1-x)}
      (by simpa using hrootNe x) (hdiag x)
      (by intro y hy z hz; simp only [Finset.mem_singleton] at hy hz; subst y; subst z; exact hdiag _)
      (fun y => (hsym (shift y) (.inl x)).1) (hapos x)
      (by simpa [a] using hrootRoom (1-x)) (by simpa [a] using hrootMass x) cut
  have h02 : ∀ j : Fin 7, j ≠ j+2 := by decide
  have h04 : ∀ j : Fin 7, j ≠ j+4 := by decide
  have h24 : ∀ j : Fin 7, j+2 ≠ j+4 := by decide
  have sumT {M : Type} [AddCommMonoid M] (g : Fin 2 ⊕ Fin 7 → M) (j : Fin 7) :
      ∑ y ∈ T j, g y = g (.inr j)+g (.inr (j+2))+g (.inr (j+4)) := by
    simp [T, Finset.sum_insert, h02, h04, h24, add_assoc]
  have hTind : ∀ j u v : Fin 7, (Sum.inr u : Fin 2 ⊕ Fin 7) ∈ T j →
      (Sum.inr v : Fin 2 ⊕ Fin 7) ∈ T j → ¬ (u+1=v ∨ v+1=u) := by decide
  have hind (j : Fin 7) : ∀ y ∈ T j, ∀ z ∈ T j, B' y z = 0 := by
    intro y hy z hz
    cases y with
    | inl u => simp [T] at hy
    | inr u =>
      cases z with
      | inl v => simp [T] at hz
      | inr v => rw [cycle, if_neg (hTind j u v hy hz)]
  have htripleCuts (x : Fin 2) (j : Fin 7) (h : n/2 ≤ a x+f j) :
      (n : ℚ)^2*a x < 50*((↑(n/2):ℚ)-f j)*p x j := by
    have room := (hmax' j).trans (hk'.trans (hrootRoom 1))
    have hh := cutSingleton n m' B' (.inl x) (T j) (by simp [T]) (hdiag x) (hind j)
      (fun y => (hsym (shift y) (.inl x)).1) (hapos x)
      (by simpa [sumT, f] using room) (by simpa [sumT, a, f] using h) cut
    simpa [sumT, p, f, Nat.cast_add] using hh
  have capAdd {s u v : ℕ} (hv : v ≤ n-1) (hu : u ≤ s*(n-1-v)) :
      u+s*v ≤ s*(n-1) := by
    calc
      u+s*v ≤ s*(n-1-v)+s*v := Nat.add_le_add_right hu _
      _ = s*(n-1) := by rw [← Nat.mul_add, Nat.sub_add_cancel hv]
  have cap (j : Fin 7) :
      2*B (.inr j) (.inl 0)+2*m (.inr j)*(m (.inl 1)+(m (.inr (j+1))+m (.inr (j-1)))) ≤ m (.inr j)*(n-1) ∧
      2*B (.inr j) (.inl 1)+2*m (.inr j)*(m (.inl 0)+(m (.inr (j+1))+m (.inr (j-1)))) ≤ m (.inr j)*(n-1) := by
    have hqj := hq j
    have hab := hk.1.trans_le hk.2
    constructor
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm 2] using capAdd (by omega) (hcap j).1
    · simpa only [Nat.mul_assoc, Nat.mul_left_comm 2] using capAdd (by omega) (hcap j).2
  have pair (j l : Fin 7) (h : l = j+1 ∨ l = j+3) :
      2*(∑ x : Fin 2,B (.inr l) (.inl x))+2*m (.inr l)*(m (.inr j)+m (.inr (j+2))+m (.inr (j+4))) ≤
        m (.inr l)*(n-1) := by
    have hfj := (hmax j).trans hk.2
    simpa only [Nat.mul_assoc, Nat.mul_left_comm 2] using capAdd (by omega) (hpair j l h)
  have hpad := paddedCut n m' B' mass (fun x y => (hsym (shift x) (shift y)).1)
    (fun x => by rw [row]; exact hdeg (shift x)) cut
  have hsplit : 10*m (.inl 1) ≤ 3*n ∨
      (3*n < 10*m (.inl 1) ∧ 25*m (.inl 1) ≤ 8*n) ∨ 8*n < 25*m (.inl 1) := by
    omega
  rcases hsplit with hband | hband | hband
  all_goals
    first
    | refine low n e m' B' hn' ha hband helo hehi mass ?_ haLo hroot hrootHi hb
        ?_ ?_ ?_ ?_ ?_ hmax' ?_ hdiag cycle total ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCuts htripleCuts hpad
    | refine mid n e m' B' hn' ha hband helo hehi mass ?_ haLo hroot hrootHi hb
        ?_ ?_ ?_ ?_ ?_ hmax' ?_ hdiag cycle total ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCuts htripleCuts hpad
    | refine high n e m' B' hn' ha hband helo hehi mass ?_ haLo hroot hrootHi hb
        ?_ ?_ ?_ ?_ ?_ hmax' ?_ hdiag cycle total ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCuts htripleCuts hpad
  all_goals
    try dsimp only
    first
    | exact fun j => hpos (i+j)
    | rwa [res]
    | simpa only [mL, mR, add_zero, zero_add] using hcover
    | simpa only [mL, mR, add_zero, zero_add] using hk
    | simpa only [mL, mR, add_zero, zero_add] using hroom
    | exact fun x y => hsym (shift x) (shift y)
    | intro x; rw [row]; exact hdeg (shift x)
    | intro x; rw [row, hl]; exact hrootCap x
    | intro j; simpa only [B', hl, hr, mL, mR, hplus, hminus] using cap (i+j)
    | intro j l h
      have hs : i+l = i+j+1 ∨ i+l = i+j+3 := by
        rcases h with h | h <;> simp only [h, hplus, true_or, or_true]
      simpa only [B', hl, hr, mR, hplus] using pair (i+j) (i+l) hs
    | intro x j; simpa only [B', hl, hr, mL, mR, hplus] using hadj x (i+j)
    | intro j; simp only [row, hr]; simpa only [mL, mR, hplus] using hsum (i+j)
    | intro j x; simpa only [B', hl, hr, mR, hplus] using hcross (i+j) x
    | intro j; simpa only [B', hl, hr, mL, mR] using htriangle (i+j)
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hPa
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hPb
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hPle
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add, hplus, hminus] using hP0
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add, hplus, hminus] using hP1
    | simpa only [mL, mR, add_zero, zero_add, hplus, hminus] using hJ

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
