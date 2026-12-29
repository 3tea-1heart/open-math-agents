import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
Split the nine-cell inequalities at `25 * b = 7 * n`. Use the half cut
supported on the two root cells to bound the edges between them. Bound those
edges from above using the total edge count and the two root degrees.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1


def H1 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let t := B (.inl 0) (.inl 1)
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let P x := B (.inl x) (.inr i) + B (.inl x) (.inr (i + 2)) + B (.inl x) (.inr (i + 4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  (n = 25 ∨ n = 28 ∨ n = 29 ∨ 31 ≤ n) → 25 * b ≤ 7 * n →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  93 * n < 500 * a → 4 * a ≤ n → n < 2 * (a + b) → 8 * (a + b) < 5 * n →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  (∑ x,∑ y,B x y) = 2 * e → (∀ x,200 * (∑ y,B x y) ≤ 69 * n * m x) →
  (∀ x : Fin 2,(∑ y,B (.inl x) y) ≤ a * b) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  (∀ x,n^2 * k < 50 * P x * (n/2-b)) → P 1 < P 0 →
  P 0 + J ≤ k * ((n-1)/2-b) → P 1 + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  n^2 * a < 50 * t * (n/2-b) → e + t ≤ 2 * (a*b) + r →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ) * w x →
    (n : ℚ)^2 < 25 * ∑ x,∑ y,(B x y : ℚ) * w x * w y) →
  False

def H2 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let t := B (.inl 0) (.inl 1)
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let P x := B (.inl x) (.inr i) + B (.inl x) (.inr (i + 2)) + B (.inl x) (.inr (i + 4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  (n = 25 ∨ n = 28 ∨ n = 29 ∨ 31 ≤ n) → (7 * n < 25 * b ∧ 10 * b ≤ 3 * n) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  93 * n < 500 * a → 4 * a ≤ n → n < 2 * (a + b) → 8 * (a + b) < 5 * n →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k) →
  (∀ x y,B x y = B y x ∧ B x y ≤ m x * m y) →
  (∀ x : Fin 2,B (.inl x) (.inl x) = 0) →
  (∀ j l,B (.inr j) (.inr l) = if j + 1 = l ∨ l + 1 = j then s j * s l else 0) →
  (∑ x,∑ y,B x y) = 2 * e → (∀ x,200 * (∑ y,B x y) ≤ 69 * n * m x) →
  (∀ x : Fin 2,(∑ y,B (.inl x) y) ≤ a * b) →
  (∀ j,2 * B (.inr j) (.inl 0) ≤ s j * (n-2 * (b + q j)) ∧ 2 * B (.inr j) (.inl 1) ≤ s j * (n-2 * (a + q j))) →
  (∀ j l,l = j + 1 ∨ l = j + 3 → 2 * (∑ x : Fin 2,B (.inr l) (.inl x)) ≤ s l * (n-2 * f j)) →
  (∀ x j,s (j + 1) * B (.inl x) (.inr j) + s j * B (.inl x) (.inr (j + 1)) ≤ m (.inl x) * s j * s (j + 1)) →
  (∀ x,n^2 * k < 50 * P x * (n/2-b)) → P 1 < P 0 →
  P 0 + J ≤ k * ((n-1)/2-b) → P 1 + J ≤ k * ((n-1)/2-a) → 2 * k ≤ J →
  n^2 * a < 50 * t * (n/2-b) → e + t ≤ 2 * (a*b) + r →
  (∀ w : Fin 2 ⊕ Fin 7 → ℚ,(∀ x,0 ≤ w x ∧ w x ≤ 1) → (↑(n/2) : ℚ) ≤ ∑ x,(m x : ℚ) * w x →
    (n : ℚ)^2 < 25 * ∑ x,∑ y,(B x y : ℚ) * w x * w y) →
  False

section

private theorem root_pair_cut
    (n : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ)
    (ha : 0 < m (.inl 0)) (hh : m (.inl 1) ≤ n/2)
    (hab : n/2 ≤ m (.inl 0) + m (.inl 1))
    (hdiag : ∀ x : Fin 2, B (.inl x) (.inl x) = 0)
    (hsym : B (.inl 1) (.inl 0) = B (.inl 0) (.inl 1))
    (hcut : ∀ w : Fin 2 ⊕ Fin 7 → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, (m x : ℚ) * w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, (B x y : ℚ) * w x * w y) :
    n^2 * m (.inl 0) < 50 * B (.inl 0) (.inl 1) * (n/2 - m (.inl 1)) := by
  let a : ℚ := m (.inl 0)
  let b : ℚ := m (.inl 1)
  let h : ℚ := (n/2 : ℕ)
  have ha' : 0 < a := by dsimp only [a]; exact_mod_cast ha
  have hh' : b ≤ h := by dsimp only [b, h]; exact_mod_cast hh
  have hab' : h ≤ a + b := by dsimp only [a, b, h]; exact_mod_cast hab
  let v := (h - b) / a
  have hv₀ : 0 ≤ v := div_nonneg (sub_nonneg.mpr hh') ha'.le
  have hv₁ : v ≤ 1 := (div_le_iff₀ ha').mpr (by linarith)
  have hv : v * a = h - b := div_mul_cancel₀ _ ha'.ne'
  let w : Fin 2 ⊕ Fin 7 → ℚ := Sum.elim (fun x => if x = 0 then v else 1) (fun _ => 0)
  have hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1 := by
    intro x
    rcases x with x | x
    · fin_cases x
      · exact ⟨hv₀, hv₁⟩
      · exact ⟨by norm_num [w], by norm_num [w]⟩
    · exact ⟨by norm_num [w], by norm_num [w]⟩
  have hmass : (∑ x, (m x : ℚ) * w x) = h := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, w]
    change a * v + b = h
    linarith only [hv, mul_comm a v]
  have hquad : (∑ x, ∑ y, (B x y : ℚ) * w x * w y) =
      2 * (B (.inl 0) (.inl 1) : ℚ) * v := by
    simp [Fintype.sum_sum_type, Fin.sum_univ_two, w, hdiag, hsym]
    ring
  have hlt := hcut w hw hmass.ge
  rw [hquad] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt ha'
  have hhprod : (n : ℚ)^2 * a < 50 * (B (.inl 0) (.inl 1) : ℚ) * (h-b) := by
    calc
      (n : ℚ)^2 * a < (25 * (2 * (B (.inl 0) (.inl 1) : ℚ) * v)) * a := hmul
      _ = 50 * (B (.inl 0) (.inl 1) : ℚ) * (v*a) := by ring
      _ = 50 * (B (.inl 0) (.inl 1) : ℚ) * (h-b) := by rw [hv]
  unfold a b h at hhprod
  exact_mod_cast (show (n : ℚ)^2 * (m (.inl 0) : ℚ) <
      50 * (B (.inl 0) (.inl 1) : ℚ) * ((n/2 - m (.inl 1) : ℕ) : ℚ) by
    rw [Nat.cast_sub hh]; exact hhprod)

set_option maxHeartbeats 1200000 in
private theorem edge_budget
    (e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ)
    (hs : ∀ x y, B x y = B y x)
    (hd : ∀ x : Fin 2, B (.inl x) (.inl x) = 0)
    (hc : ∀ j l : Fin 7, B (.inr j) (.inr l) =
      if j + 1 = l ∨ l + 1 = j then m (.inr j) * m (.inr l) else 0)
    (he : (∑ x, ∑ y, B x y) = 2 * e)
    (hr : ∀ x : Fin 2, (∑ y, B (.inl x) y) ≤ m (.inl 0) * m (.inl 1)) :
    e + B (.inl 0) (.inl 1) ≤
      2 * (m (.inl 0) * m (.inl 1)) + ∑ j : Fin 7, m (.inr j) * m (.inr (j+1)) := by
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
  change e + t ≤ 2 * (m (.inl 0) * m (.inl 1)) + r
  omega

end

theorem main : H1 → H2 →
    OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n e m B i
  dsimp only
  intro hn hb he₀ he₁ hm hpos ha ha₁ hab hab₁ _hrdeg hr₀ hr₁ hk₀ hk₁ hmax
    hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ hcut
  have ha' : 0 < m (.inl 0) := by omega
  have hb' : m (.inl 1) ≤ n/2 := by omega
  have hab' : n/2 ≤ m (.inl 0) + m (.inl 1) := by omega
  have hrootCut := root_pair_cut n m B ha' hb' hab' hdiag (hB _ _).1 hcut
  have hbudget := edge_budget e m B (fun x y => (hB x y).1) hdiag hcycle htotal hroots
  by_cases hlow : 25 * m (.inl 1) ≤ 7 * n
  · exact h1 n e m B i hn hlow he₀ he₁ hm hpos ha ha₁ hab hab₁ hr₀ hr₁ hk₀ hk₁ hmax
      hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
      hrootCut hbudget hcut
  · exact h2 n e m B i hn ⟨by omega, hb⟩ he₀ he₁ hm hpos ha ha₁ hab hab₁ hr₀ hr₁ hk₀ hk₁ hmax
      hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
      hrootCut hbudget hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
