import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Exclude orders 21 and 23. Fix the largest cycle triple at index zero. Split by the larger root mass.
Express the edge count using the root rows and the cycle. Bound the cost of completing an undersized cut.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f 0
  let r := ∑ j,s j * s (j + 1)
  let D x := ∑ y,B x y
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s 0 * q 0 + s 2 * q 2 + s 4 * q 4
  (24≤n ∧ n≠26) → a+b+k+4≤n → 40*b≤11*n →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 5 * a → 4 * a ≤ n → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  e = B (.inl 0) (.inl 1) + (∑ x : Fin 2,∑ j : Fin 7,B (.inl x) (.inr j)) + r → (∀ x,200 * D x ≤ 69 * n * m x) →
  (∀ x : Fin 2,D (.inl x) ≤ a * b) →
  (∀ j, let l := j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 0*(n/2-k) → n^2*k<50*P 1 0*(n/2-b) → P 0 0≤P 1 0 →
  P 0 0 + J ≤ k * ((n-1)/2-b) → P 1 0 + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  e + B (.inl 0) (.inl 1) ≤ 2*a*b+r →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y) +
      (69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f 0
  let r := ∑ j,s j * s (j + 1)
  let D x := ∑ y,B x y
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s 0 * q 0 + s 2 * q 2 + s 4 * q 4
  (24≤n ∧ n≠26) → a+b+k+4≤n → (11*n<40*b ∧ 80*b≤23*n) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 5 * a → 4 * a ≤ n → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  e = B (.inl 0) (.inl 1) + (∑ x : Fin 2,∑ j : Fin 7,B (.inl x) (.inr j)) + r → (∀ x,200 * D x ≤ 69 * n * m x) →
  (∀ x : Fin 2,D (.inl x) ≤ a * b) →
  (∀ j, let l := j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 0*(n/2-k) → n^2*k<50*P 1 0*(n/2-b) → P 0 0≤P 1 0 →
  P 0 0 + J ≤ k * ((n-1)/2-b) → P 1 0 + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  e + B (.inl 0) (.inl 1) ≤ 2*a*b+r →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y) +
      (69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False

def H3 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f 0
  let r := ∑ j,s j * s (j + 1)
  let D x := ∑ y,B x y
  let q j := s (j + 1) + s (j-1)
  let A (x : Fin 2) := m (.inl x)
  let P x j := B (.inl x) (.inr j)+B (.inl x) (.inr (j+2))+B (.inl x) (.inr (j+4))
  let J := s 0 * q 0 + s 2 * q 2 + s 4 * q 4
  (24≤n ∧ n≠26) → a+b+k+4≤n → (23*n<80*b ∧ 10*b≤3*n) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  n < 5 * a → 4 * a ≤ n → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  e = B (.inl 0) (.inl 1) + (∑ x : Fin 2,∑ j : Fin 7,B (.inl x) (.inr j)) + r → (∀ x,200 * D x ≤ 69 * n * m x) →
  (∀ x : Fin 2,D (.inl x) ≤ a * b) →
  (∀ j, let l := j+1; s l*D (.inr j)+s j*D (.inr l) ≤ s j*s l*(a+b)) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  n^2*a<50*P 0 0*(n/2-k) → n^2*k<50*P 1 0*(n/2-b) → P 0 0≤P 1 0 →
  P 0 0 + J ≤ k * ((n-1)/2-b) → P 1 0 + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  (∀ x : Fin 2,(n:ℚ)^2*A x<50*((↑(n/2):ℚ)-A (1-x))*B (.inl x) (.inl (1-x))) →
  (∀ x j,n/2≤A x+f j → (n:ℚ)^2*A x<50*((↑(n/2):ℚ)-f j)*P x j) →
  e + B (.inl 0) (.inl 1) ≤ 2*a*b+r →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) →
    (n:ℚ)^2 < 25*(∑ x,∑ y,(B x y:ℚ)*w x*w y) +
      (69/4)*(n:ℚ)*max 0 ((↑(n/2):ℚ)-∑ x,(m x:ℚ)*w x)) →
  False
section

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

set_option maxHeartbeats 1200000 in
private theorem edge_accounting
    (e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ)
    (hs : ∀ x y, B x y = B y x)
    (hd : ∀ x : Fin 2, B (.inl x) (.inl x) = 0)
    (hc : ∀ j l : Fin 7, B (.inr j) (.inr l) =
      if j + 1 = l ∨ l + 1 = j then m (.inr j) * m (.inr l) else 0)
    (he : (∑ x, ∑ y, B x y) = 2 * e)
    (hr : ∀ x : Fin 2, (∑ y, B (.inl x) y) ≤ m (.inl 0) * m (.inl 1)) :
    e + B (.inl 0) (.inl 1) ≤
      2 * (m (.inl 0) * m (.inl 1)) + (∑ j : Fin 7, m (.inr j) * m (.inr (j+1))) ∧
    e = B (.inl 0) (.inl 1) + (∑ x : Fin 2, ∑ j : Fin 7, B (.inl x) (.inr j)) +
      (∑ j : Fin 7, m (.inr j) * m (.inr (j+1))) := by
  let t := B (.inl 0) (.inl 1)
  let s (j : Fin 7) := m (.inr j)
  let r := ∑ j, s j * s (j+1)
  let D (x : Fin 2) := ∑ j : Fin 7, B (.inl x) (.inr j)
  have h0 : t + D 0 ≤ m (.inl 0) * m (.inl 1) := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two, hd, t, D] using hr 0
  have h1 : t + D 1 ≤ m (.inl 0) * m (.inl 1) := by
    simpa [Fintype.sum_sum_type, Fin.sum_univ_two, hd, hs (.inl 1) (.inl 0), t, D] using hr 1
  have hrr : (∑ j : Fin 7, ∑ l : Fin 7, B (.inr j) (.inr l)) = 2 * r := by
    have row (j : Fin 7) : (∑ l, B (.inr j) (.inr l)) = s j*s (j+1) + s (j-1)*s j := by
      have pred (l : Fin 7) : l+1=j ↔ l=j-1 := by
        constructor
        · exact fun h => eq_sub_of_add_eq h
        · exact fun h => add_eq_of_eq_sub h
      have sep : j+1 ≠ j-1 := by
        fin_cases j <;> decide
      calc
        (∑ l, B (.inr j) (.inr l)) =
            ∑ l, ((if j+1=l then s j*s l else 0) + (if j-1=l then s j*s l else 0)) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h₀ : j+1=l
          · have h₁ : j-1 ≠ l := fun h => sep (h₀.trans h.symm)
            simp [hc, h₀, h₁, s]
          · simp [hc, pred, eq_comm (a := l) (b := j-1), h₀, s]
        _ = _ := by rw [Finset.sum_add_distrib]; simp [mul_comm (s j) (s (j-1))]
    simp only [r, row, Finset.sum_add_distrib, two_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.subRight (1 : Fin 7)) _ _ (by
      intro j
      change s (j-1) * s j = s (j-1) * s (j-1+1)
      rw [sub_add_cancel])
  have hrev : (∑ j : Fin 7, (B (.inr j) (.inl 0) + B (.inr j) (.inl 1))) = D 0 + D 1 := by
    rw [Finset.sum_add_distrib]
    simp only [D, hs (.inr _) (.inl _)]
  have htot : (t + D 0) + (t + D 1) + (D 0 + D 1 + 2*r) = 2*e := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at he
    have hleft (x : Fin 2) : (∑ y, B (.inl x) y) =
        B (.inl x) (.inl 0) + B (.inl x) (.inl 1) + D x := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, D]
    have hright :
        (∑ j : Fin 7, ∑ y, B (.inr j) y) = D 0 + D 1 + 2*r := by
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Finset.sum_add_distrib] at hrev ⊢
      rw [hrr, hrev]
    rw [hleft, hleft, hright, hd, hd, hs (.inl 1) (.inl 0)] at he
    simpa only [zero_add, add_zero, t] using he
  change e + t ≤ 2 * (m (.inl 0) * m (.inl 1)) + r ∧ e = t + (∑ x : Fin 2, D x) + r
  rw [Fin.sum_univ_two]
  exact ⟨by omega, by omega⟩
end

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro low mid high n e m B i
  dsimp only
  intro hn hgap hb helo hehi hmass hpos ha haHi hroot hrootHi hbHi hrlo hrhi
    hcover hk hmax hsym hdiag hcycle hedge hdeg hrootCap hadj hcap hpair hdisj
    hP0 hP1 hPorder hJ0 hJ1 hJ hrootCut htripCut hcut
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
  have haLo : n < 5 * m (.inl 0) := by omega
  have sb (x y : Fin 2 ⊕ Fin 7) : B' x y = B' y x ∧ B' x y ≤ m' x * m' y :=
    hsym (shift x) (shift y)
  have db (x : Fin 2 ⊕ Fin 7) : 200*(∑ y,B' x y) ≤ 69*n*m' x := by
    rw [row]
    exact hdeg (shift x)
  have rb (x : Fin 2) : (∑ y,B' (.inl x) y) ≤ m' (.inl 0)*m' (.inl 1) := by
    rw [row, hl]
    exact hrootCap x
  have adjRows (j : Fin 7) :
      m' (.inr (j+1))*(∑ y,B' (.inr j) y) + m' (.inr j)*(∑ y,B' (.inr (j+1)) y) ≤
        m' (.inr j)*m' (.inr (j+1))*(m' (.inl 0)+m' (.inl 1)) := by
    rw [row (.inr j), row (.inr (j+1))]
    simp only [hr, mL, mR, hplus]
    exact hadj (i+j)
  obtain ⟨eb, edgeEq⟩ := edge_accounting e m' B' (fun x y => (sb x y).1) hdiag cycle total rb
  have hn24 : 24 ≤ n ∧ n ≠ 26 := by
    rcases hn with h21 | hlarge
    · rw [h21] at hehi hP0 hP1
      let a := m' (.inl 0)
      let b := m' (.inl 1)
      let s (j : Fin 7) := m' (.inr j)
      let x (j : Fin 7) := B' (.inl 0) (.inr j)
      let y (j : Fin 7) := B' (.inl 1) (.inr j)
      let t := B' (.inl 0) (.inl 1)
      let k := s 0+s 2+s 4
      let J := s 0*(s 1+s 6)+s 2*(s 3+s 1)+s 4*(s 5+s 3)
      let r := ∑ j : Fin 7,s j*s (j+1)
      have h5 : a = 5 := by change m (.inl 0) = 5; omega
      have h6 : b = 6 := by change m (.inl 1) = 6; omega
      have hkb : k ≤ b := by
        simpa only [a, b, k, s, mL, mR, add_zero, zero_add] using hk.2
      have hstrict : a < k := by
        simpa only [a, k, s, mL, mR, add_zero, zero_add] using hk.1
      have hk6 : k = 6 := by omega
      have h00 : 21^2*a < 50*(x 0+x 2+x 4)*(21/2-k) := by
        simpa only [a, x, k, s, B', hl, hr, mL, mR, add_zero, zero_add] using hP0
      have h10 : 21^2*k < 50*(y 0+y 2+y 4)*(21/2-b) := by
        simpa only [b, y, k, s, B', hl, hr, mL, mR, add_zero, zero_add] using hP1
      have htq : ((21:ℕ):ℚ)^2*(a:ℚ) < 50*((↑(21/2 : ℕ):ℚ)-(b:ℚ))*(t:ℚ) := by
        have h := hrootCut 0
        rw [h21] at h
        simpa only [a, b, t, mL, B', hl, sub_zero] using h
      have ht : 12 ≤ t := by
        rw [h5, h6] at htq
        norm_num at htq
        by_contra hh
        have hup : t ≤ 11 := by omega
        have huq : (t : ℚ) ≤ 11 := by exact_mod_cast hup
        linarith
      have h0 : 12 ≤ x 0+x 2+x 4 := by rw [h5, hk6] at h00; omega
      have h1 : 14 ≤ y 0+y 2+y 4 := by rw [hk6, h6] at h10; omega
      have hd (g : Fin 7 → ℕ) : g 0+g 2+g 4 ≤ ∑ j,g j := by
        calc
          _ = ∑ j ∈ ({0,2,4} : Finset (Fin 7)),g j := by
            simp [Finset.sum_insert, add_assoc]
          _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have hJlower : 2*k ≤ J := by
        change 2*k ≤ s 0*(s (0+1)+s (0-1))+s 2*(s (2+1)+s (2-1))+s 4*(s (4+1)+s (4-1))
        simpa only [k, J, s, mR, hplus, hminus, add_zero, zero_add] using hJ
      have hJupper : J ≤ r := by
        have hr' : r = s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 5+s 5*s 6+s 6*s 0 := by
          simp only [r, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
          change s 0*s 1+(s 1*s 2+(s 2*s 3+(s 3*s 4+(s 4*s 5+(s 5*s 6+s 6*s 0))))) = _
          ring
        rw [hr']
        simp only [J, Nat.mul_add, mul_comm (s 0) (s 6), mul_comm (s 2) (s 1),
          mul_comm (s 4) (s 3)]
        omega
      rw [Fin.sum_univ_two] at edgeEq
      change e = t + ((∑ j,x j)+(∑ j,y j)) + r at edgeEq
      have hx := (hd x).trans' h0
      have hy := (hd y).trans' h1
      omega
    · exact ⟨by omega, hlarge.2⟩
  have hpad := paddedCut n m' B' mass (fun x y => (sb x y).1) db cut
  have split : 40*m (.inl 1) ≤ 11*n ∨ (11*n < 40*m (.inl 1) ∧ 80*m (.inl 1) ≤ 23*n) ∨
      (23*n < 80*m (.inl 1) ∧ 10*m (.inl 1) ≤ 3*n) := by omega
  rcases split with band | band | band
  all_goals
    first
    | refine low n e m' B' hn24 ?_ band helo hehi mass ?_ haLo haHi hroot ?_ ?_ ?_ ?_ ?_
        sb hdiag cycle edgeEq db rb adjRows ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCut ?_ ?_ hpad
    | refine mid n e m' B' hn24 ?_ band helo hehi mass ?_ haLo haHi hroot ?_ ?_ ?_ ?_ ?_
        sb hdiag cycle edgeEq db rb adjRows ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCut ?_ ?_ hpad
    | refine high n e m' B' hn24 ?_ band helo hehi mass ?_ haLo haHi hroot ?_ ?_ ?_ ?_ ?_
        sb hdiag cycle edgeEq db rb adjRows ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hrootCut ?_ ?_ hpad
  all_goals
    dsimp only
    first
    | exact fun j => hpos (i+j)
    | rwa [res]
    | simpa only [mL, mR, add_zero, zero_add] using hgap
    | simpa only [mL, mR, add_zero, zero_add] using hcover
    | simpa only [mL, mR, add_zero, zero_add] using hk
    | intro j; simpa only [mR, hplus, add_zero, zero_add] using hmax (i+j)
    | intro j; simpa only [B', hl, hr, mL, mR, hplus, hminus] using hcap (i+j)
    | intro j l h
      have hs : i+l = i+j+1 ∨ i+l = i+j+3 := by
        rcases h with h | h <;> simp only [h, hplus, true_or, or_true]
      simpa only [B', hl, hr, mR, hplus] using hpair (i+j) (i+l) hs
    | intro x j; simpa only [B', hl, hr, mL, mR, hplus] using hdisj x (i+j)
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hP0
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hP1
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add] using hPorder
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add, hplus, hminus] using hJ0
    | simpa only [B', hl, hr, mL, mR, add_zero, zero_add, hplus, hminus] using hJ1
    | simpa only [mL, mR, add_zero, zero_add, hplus, hminus] using hJ
    | intro x j h
      simpa only [B', hl, hr, mL, mR, hplus] using
        htripCut x (i+j) (by simpa only [mL, mR, hplus] using h)
    | simpa only [mul_assoc] using eb

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
