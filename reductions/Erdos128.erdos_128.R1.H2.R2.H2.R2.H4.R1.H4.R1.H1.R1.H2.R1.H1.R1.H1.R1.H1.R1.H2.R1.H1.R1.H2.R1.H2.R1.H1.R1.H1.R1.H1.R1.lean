import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! Bound the root masses and isolate the two smallest orders. The remaining
cases split at 27 percent for the larger root mass. Each child uses the
integer inequality for a half cut with one partially filled cell. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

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
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let t := B (.inl 0) (.inl 1)
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let P x := B (.inl x) (.inr i) + B (.inl x) (.inr (i + 2)) + B (.inl x) (.inr (i + 4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  41 ≤ n → 100 * b ≤ 27 * n →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  11 * n < 50 * a → 4 * a ≤ n → n < 4 * b → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k ∧ s j ≤ b) →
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
  (∀ x (T : Finset (Fin 2 ⊕ Fin 7)), x ∉ T →
    (∑ y ∈ T,m y) ≤ n/2 → n/2 ≤ m x + ∑ y ∈ T,m y →
    n^2 * m x < 25 * (m x * (∑ y ∈ T,∑ z ∈ T,B y z) +
      2 * (n/2 - ∑ y ∈ T,m y) * (∑ y ∈ T,B x y))) →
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
  33 ≤ n → (27 * n < 100 * b ∧ 25 * b ≤ 7 * n) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  11 * n < 50 * a → 4 * a ≤ n → n < 4 * b → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k ∧ s j ≤ b) →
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
  (∀ x (T : Finset (Fin 2 ⊕ Fin 7)), x ∉ T →
    (∑ y ∈ T,m y) ≤ n/2 → n/2 ≤ m x + ∑ y ∈ T,m y →
    n^2 * m x < 25 * (m x * (∑ y ∈ T,∑ z ∈ T,B y z) +
      2 * (n/2 - ∑ y ∈ T,m y) * (∑ y ∈ T,B x y))) →
  False

def H3 : Prop :=
  ∀ (n e : ℕ) (m : Fin 2 ⊕ Fin 7 → ℕ) (B : (Fin 2 ⊕ Fin 7) → (Fin 2 ⊕ Fin 7) → ℕ) (i : Fin 7),
  let a := m (.inl 0); let b := m (.inl 1); let s j := m (.inr j)
  let f j := s j + s (j + 2) + s (j + 4); let k := f i
  let t := B (.inl 0) (.inl 1)
  let r := ∑ j,s j * s (j + 1)
  let q j := s (j + 1) + s (j-1)
  let P x := B (.inl x) (.inr i) + B (.inl x) (.inr (i + 2)) + B (.inl x) (.inr (i + 4))
  let J := s i * q i + s (i + 2) * q (i + 2) + s (i + 4) * q (i + 4)
  ((n = 25 ∧ a = 6 ∧ b = 7 ∧ k = 7) ∨
   (n = 29 ∧ a = 7 ∧ b = 8 ∧ k = 8)) →
  197 * n^2 < 2000 * e → 9 * e ≤ n^2 → (∑ j,m j) = n → (∀ j,0 < s j) →
  11 * n < 50 * a → 4 * a ≤ n → n < 4 * b → n < 2 * (a + b) →
  3 * n^2 < 500 * r → 250 * r < 11 * n^2 → n/2 ≤ a + k → a < k ∧ k ≤ b → (∀ j,f j ≤ k ∧ s j ≤ b) →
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
  (∀ x (T : Finset (Fin 2 ⊕ Fin 7)), x ∉ T →
    (∑ y ∈ T,m y) ≤ n/2 → n/2 ≤ m x + ∑ y ∈ T,m y →
    n^2 * m x < 25 * (m x * (∑ y ∈ T,∑ z ∈ T,B y z) +
      2 * (n/2 - ∑ y ∈ T,m y) * (∑ y ∈ T,B x y))) →
  False


theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro low high small n e m B i
  dsimp only
  intro hn hb he₀ he₁ hm hpos ha ha₁ hab _hab₁ hr₀ hr₁ hk₀ hk₁ hmax
    hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
    ht hbudget hcut
  let a := m (.inl 0)
  let b := m (.inl 1)
  let s (j : Fin 7) := m (.inr j)
  let f (j : Fin 7) := s j + s (j+2) + s (j+4)
  let k := f i
  change 25*b ≤ 7*n at hb
  change 4*a ≤ n at ha₁
  change n < 2*(a+b) at hab
  change n/2 ≤ a+k at hk₀
  change a < k ∧ k ≤ b at hk₁
  have ha' : 11*n < 50*a := by omega
  have hb' : n < 4*b := by omega
  have hmax' (j : Fin 7) : f j ≤ k ∧ s j ≤ b := by
    have hj : f j ≤ k := hmax j
    have hs : s j ≤ f j := by dsimp [f]; omega
    exact ⟨hj, hs.trans (hj.trans hk₁.2)⟩
  have hposAll (x : Fin 2 ⊕ Fin 7) : 0 < m x := by
    cases x with
    | inl x =>
      fin_cases x
      · change 0 < a
        omega
      · change 0 < b
        omega
    | inr j => exact hpos j
  have hdiagAll (x : Fin 2 ⊕ Fin 7) : B x x = 0 := by
    cases x with
    | inl x => exact hdiag x
    | inr j =>
      have hne : ¬ (j + 1 = j ∨ j + 1 = j) :=
        (by decide : ∀ z : Fin 7, ¬ (z + 1 = z ∨ z + 1 = z)) j
      rw [hcycle, if_neg hne]
  have hpartial (x : Fin 2 ⊕ Fin 7) (T : Finset (Fin 2 ⊕ Fin 7))
      (hx : x ∉ T) (hT : (∑ y ∈ T,m y) ≤ n/2)
      (hhalf : n/2 ≤ m x + ∑ y ∈ T,m y) :
      n^2 * m x < 25 * (m x * (∑ y ∈ T,∑ z ∈ T,B y z) +
        2 * (n/2 - ∑ y ∈ T,m y) * (∑ y ∈ T,B x y)) := by
    have hq := partialCut n m B x T hx (hdiagAll x) (fun y => (hB y x).1)
      (hposAll x) hT hhalf hcut
    exact_mod_cast (show (n : ℚ)^2 * m x <
        25 * ((m x : ℚ) * (∑ y ∈ T,∑ z ∈ T,(B y z : ℚ)) +
          2 * ((n/2 - ∑ y ∈ T,m y : ℕ) : ℚ) * (∑ y ∈ T,(B x y : ℚ))) by
      simpa only [Nat.cast_sub hT, Nat.cast_sum] using hq)
  by_cases hlow : 100*b ≤ 27*n
  · have hlarge : 41 ≤ n := by
      by_contra! h
      interval_cases n <;> omega
    exact low n e m B i hlarge hlow he₀ he₁ hm hpos ha' ha₁ hb' hab hr₀ hr₁ hk₀ hk₁ hmax'
      hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
      ht hbudget hpartial
  · by_cases hlarge : 33 ≤ n
    · exact high n e m B i hlarge ⟨by omega, hb⟩ he₀ he₁ hm hpos ha' ha₁ hb' hab hr₀ hr₁ hk₀ hk₁ hmax'
        hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
        ht hbudget hpartial
    · have hs : (n = 25 ∧ a = 6 ∧ b = 7 ∧ k = 7) ∨
          (n = 29 ∧ a = 7 ∧ b = 8 ∧ k = 8) := by
        have hn' : 25 ≤ n := by omega
        interval_cases n <;> omega
      exact small n e m B i hs he₀ he₁ hm hpos ha' ha₁ hb' hab hr₀ hr₁ hk₀ hk₁ hmax'
        hB hdiag hcycle htotal hdegrees hroots hrcaps htrcaps hpair hP hPorder hJ₀ hJ₁ hJ
        ht hbudget hpartial

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
