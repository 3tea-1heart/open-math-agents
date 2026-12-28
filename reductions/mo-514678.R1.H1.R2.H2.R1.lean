import OMAReductions.R_mo_514678_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_514678_R1_H1_R2_H2_R1

def H1 : Prop :=
  let row (i : ℕ) : ℤ :=
    let k := (i / 3 : ℕ)
    if i % 3 = 0 then 93 + 6 * (k : ℤ)
    else if i % 3 = 1 then 91 + 6 * (k : ℤ)
    else 190 + 12 * (k : ℤ)
  let armA (i : ℕ) : ℤ :=
    if i < 5 then ([8,4,24,28,20] : List ℤ)[i]?.getD 0 else row (i-5)
  let armB (i : ℕ) : ℤ :=
    if i < 7 then ([78,25,2,23,11,34,40] : List ℤ)[i]?.getD 0 else 2 * row (i-7)
  let maxA (n : ℕ) := (n-190)/12+1
  let maxB (n : ℕ) := (n-380)/24+1
  let sizeA (r : ℕ) := 5+3*r
  let sizeB (s : ℕ) := 7+3*s
  let counts (n r s : ℕ) : Prop :=
    r ≤ maxA n ∧ s ≤ maxB n ∧ maxA n ≤ r+6 ∧ maxB n ≤ s+6
  let inside (n : ℕ) (x : ℤ) : Prop := 1 ≤ x ∧ x ≤ n ∧ ¬ (32 : ℤ) ∣ x
  ∀ n r s : ℕ, 960 < n → counts n r s →
    n/4 ≤ sizeA r + sizeB s ∧ sizeA r + sizeB s + 2 ≤ n-n/32 ∧
    Set.InjOn armA (Set.Iio (sizeA r)) ∧ Set.InjOn armB (Set.Iio (sizeB s)) ∧
    (∀ i < sizeA r, ∀ j < sizeB s, armA i ≠ armB j) ∧
    (∀ i < sizeA r, inside n (armA i)) ∧ (∀ j < sizeB s, inside n (armB j))

-- The arms already order at least n/4 distinct labels. The remaining
-- search has at most n - n/32 - n/4 free labels, with adjustable row counts.
def H2 : Prop :=
  let turn (x y z : ℤ) : Prop :=
    IsSquare (y ^ 2 - 4 * x * z) ∨ IsSquare (y ^ 2 + 4 * x * z)
  let row (i : ℕ) : ℤ :=
    let k := (i / 3 : ℕ)
    if i % 3 = 0 then 93 + 6 * (k : ℤ)
    else if i % 3 = 1 then 91 + 6 * (k : ℤ)
    else 190 + 12 * (k : ℤ)
  let armA (i : ℕ) : ℤ :=
    if i < 5 then ([8,4,24,28,20] : List ℤ)[i]?.getD 0 else row (i-5)
  let armB (i : ℕ) : ℤ :=
    if i < 7 then ([78,25,2,23,11,34,40] : List ℤ)[i]?.getD 0 else 2 * row (i-7)
  let maxA (n : ℕ) := (n-190)/12+1
  let maxB (n : ℕ) := (n-380)/24+1
  let sizeA (r : ℕ) := 5+3*r
  let sizeB (s : ℕ) := 7+3*s
  let counts (n r s : ℕ) : Prop :=
    r ≤ maxA n ∧ s ≤ maxB n ∧ maxA n ≤ r+6 ∧ maxB n ≤ s+6
  let inside (n : ℕ) (x : ℤ) : Prop := 1 ≤ x ∧ x ≤ n ∧ ¬ (32 : ℤ) ∣ x
  ∀ n : ℕ, 960 < n →
    ∃ r s : ℕ, counts n r s ∧
    let l := sizeA r
    let t := sizeB s
    let m := n-n/32-l-t
    ∃ b : ℕ → ℤ,
      b 0 = armA (l-2) ∧ b 1 = armA (l-1) ∧
      b (m+2) = armB (t-1) ∧ b (m+3) = armB (t-2) ∧
      (∀ x, inside n x → (∀ i < l, armA i ≠ x) → (∀ j < t, armB j ≠ x) →
        ∃ k < m, b (k+2) = x) ∧
      ∀ i, i+2 < m+4 → turn (b i) (b (i+1)) (b (i+2))

theorem main : H1 → H2 → OMA.R_mo_514678_R1_H1_R2.H2 := by
  intro h1 h2 n hn
  classical
  let turn (x y z : ℤ) : Prop :=
    IsSquare (y ^ 2 - 4 * x * z) ∨ IsSquare (y ^ 2 + 4 * x * z)
  let row (i : ℕ) : ℤ :=
    let k := (i / 3 : ℕ)
    if i % 3 = 0 then 93 + 6 * (k : ℤ)
    else if i % 3 = 1 then 91 + 6 * (k : ℤ)
    else 190 + 12 * (k : ℤ)
  let armA (i : ℕ) : ℤ :=
    if i < 5 then ([8,4,24,28,20] : List ℤ)[i]?.getD 0 else row (i-5)
  let armB (i : ℕ) : ℤ :=
    if i < 7 then ([78,25,2,23,11,34,40] : List ℤ)[i]?.getD 0 else 2 * row (i-7)
  let sizeA (r : ℕ) := 5+3*r
  let sizeB (s : ℕ) := 7+3*s
  have row_zero (k : ℕ) : row (3*k) = 93 + 6*(k : ℤ) := by
    simp [row, show (3*k) % 3 = 0 by omega]
  have row_one (k : ℕ) : row (3*k+1) = 91 + 6*(k : ℤ) := by
    simp [row, show (3*k+1) % 3 = 1 by omega]; omega
  have row_two (k : ℕ) : row (3*k+2) = 190 + 12*(k : ℤ) := by
    simp [row, show (3*k+2) % 3 = 2 by omega]; omega
  have row_turn (i : ℕ) : turn (row i) (row (i+1)) (row (i+2)) := by
    let k := i/3
    have hk : i/3 = k := rfl
    rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h | h | h
    · rw [show i = 3*k by omega, row_zero, row_one, row_two]
      exact Or.inr ⟨281 + 18*(k : ℤ), by ring⟩
    · rw [show i = 3*k+1 by omega, row_one,
        show 3*k+1+1 = 3*k+2 by omega, row_two,
        show 3*k+1+2 = 3*(k+1) by omega, row_zero]
      exact Or.inl ⟨8, by push_cast; ring⟩
    · rw [show i = 3*k+2 by omega, row_two,
        show 3*k+2+1 = 3*(k+1) by omega, row_zero,
        show 3*k+2+2 = 3*(k+1)+1 by omega, row_one]
      exact Or.inr ⟨289 + 18*(k : ℤ), by push_cast; ring⟩
  have armA_row {i : ℕ} (h : 5 ≤ i) : armA i = row (i-5) := if_neg (by omega)
  have armB_row {i : ℕ} (h : 7 ≤ i) : armB i = 2 * row (i-7) := if_neg (by omega)
  have armA_turn (i : ℕ) : turn (armA i) (armA (i+1)) (armA (i+2)) := by
    by_cases hi : i < 5
    · interval_cases i
      · exact Or.inr ⟨28, by decide⟩
      · exact Or.inr ⟨32, by decide⟩
      · exact Or.inr ⟨52, by decide⟩
      · exact Or.inr ⟨104, by decide⟩
      · exact Or.inl ⟨37, by decide⟩
    · rw [armA_row (by omega), armA_row (by omega), armA_row (by omega),
        show i+1-5 = i-5+1 by omega, show i+2-5 = i-5+2 by omega]
      exact row_turn (i-5)
  have turn_double (x y z : ℤ) (h : turn x y z) : turn (2*x) (2*y) (2*z) := by
    rcases h with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl ⟨2*s, by linear_combination 4*hs⟩
    · exact Or.inr ⟨2*s, by linear_combination 4*hs⟩
  have armB_turn (i : ℕ) : turn (armB i) (armB (i+1)) (armB (i+2)) := by
    by_cases hi : i < 7
    · interval_cases i
      · exact Or.inl ⟨1, by decide⟩
      · exact Or.inr ⟨48, by decide⟩
      · exact Or.inl ⟨21, by decide⟩
      · exact Or.inr ⟨57, by decide⟩
      · exact Or.inr ⟨54, by decide⟩
      · exact Or.inr ⟨164, by decide⟩
      · exact Or.inl ⟨74, by decide⟩
    · rw [armB_row (by omega), armB_row (by omega), armB_row (by omega),
        show i+1-7 = i-7+1 by omega, show i+2-7 = i-7+2 by omega]
      exact turn_double _ _ _ (row_turn (i-7))
  have turn_rev {x y z : ℤ} (h : turn x y z) : turn z y x := by
    unfold turn at *
    simpa only [show 4*z*x = 4*x*z by ring] using h
  obtain ⟨p,q,hcnt,b,hb0,hb1,hb2,hb3,cov,tr⟩ := h2 n hn
  let l := sizeA p
  let t := sizeB q
  let e := n-n/32
  let m := e-l-t
  have hsum : l+t+2 ≤ e := (h1 n p q hn hcnt).2.1
  have hl : 5 ≤ l := by dsimp [l,sizeA]; omega
  have ht : 7 ≤ t := by dsimp [t,sizeB]; omega
  have total : l+m+t=e := by dsimp [m]; omega
  change b 0 = armA (l-2) at hb0
  change b 1 = armA (l-1) at hb1
  change b (m+2) = armB (t-1) at hb2
  change b (m+3) = armB (t-2) at hb3
  let c (i : ℕ) := if i < l-2 then armA i
    else if i < l+m+2 then b (i-(l-2)) else armB (e-1-i)
  have cm (j : ℕ) (hj : j < m+4) : c (l-2+j) = b j := by
    dsimp only [c]; rw [if_neg (by omega), if_pos (by omega), show l-2+j-(l-2) = j by omega]
  have cl (i : ℕ) (hi : i < l) : c i = armA i := by
    by_cases small : i < l-2
    · exact if_pos small
    · rcases (show i = l-2 ∨ i = l-1 by omega) with rfl | rfl
      · dsimp only [c]; rw [if_neg (by omega), if_pos (by omega), Nat.sub_self, hb0]
      · dsimp only [c]; rw [if_neg (by omega), if_pos (by omega), show l-1-(l-2) = 1 by omega, hb1]
  have cr (i : ℕ) (hi : l+m ≤ i) (top : i < e) : c i = armB (e-1-i) := by
    by_cases big : i ≥ l+m+2
    · dsimp only [c]; rw [if_neg (by omega), if_neg (by omega)]
    · rcases (show i = l+m ∨ i = l+m+1 by omega) with rfl | rfl
      · dsimp only [c]; rw [if_neg (by omega), if_pos (by omega),
          show l+m-(l-2) = m+2 by omega, hb2, show e-1-(l+m) = t-1 by omega]
      · dsimp only [c]; rw [if_neg (by omega), if_pos (by omega),
          show l+m+1-(l-2) = m+3 by omega, hb3, show e-1-(l+m+1) = t-2 by omega]
  refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [cl 0 (by omega)]
    rfl
  · rw [cl 1 (by omega)]
    rfl
  · change c (e-2) = 25
    rw [cr (e-2) (by omega) (by omega), show e-1-(e-2) = 1 by omega]
    rfl
  · change c (e-1) = 78
    rw [cr (e-1) (by omega) (by omega), Nat.sub_self]
    rfl
  · intro x hx1 hxn hx32
    change ∃ i, i < e ∧ c i = x
    by_cases hasA : ∃ i < l, armA i = x
    · obtain ⟨i,hi,eq⟩ := hasA
      exact ⟨i, by omega, (cl i hi).trans eq⟩
    · by_cases hasB : ∃ j < t, armB j = x
      · obtain ⟨j,hj,eq⟩ := hasB
        refine ⟨e-1-j, by omega, ?_⟩
        rw [cr (e-1-j) (by omega) (by omega), show e-1-(e-1-j) = j by omega, eq]
      · obtain ⟨j,hj,eq⟩ := cov x ⟨hx1,hxn,hx32⟩
          (fun i hi h => hasA ⟨i,hi,h⟩) (fun i hi h => hasB ⟨i,hi,h⟩)
        change j < m at hj
        refine ⟨l+j, by omega, ?_⟩
        rw [show l+j = l-2+(j+2) by omega, cm (j+2) (by omega), eq]
  · intro i hi
    change i+2 < e at hi
    by_cases low : i+2 < l
    · rw [cl i (by omega), cl (i+1) (by omega), cl (i+2) low]
      exact armA_turn i
    · by_cases high : l+m ≤ i
      · let j := e-1-(i+2)
        have h0 : e-1-i = j+2 := by dsimp [j]; omega
        have h1 : e-1-(i+1) = j+1 := by dsimp [j]; omega
        rw [cr i high (by omega), cr (i+1) (by omega) (by omega),
          cr (i+2) (by omega) hi, h0, h1]
        exact turn_rev (armB_turn j)
      · let j := i-(l-2)
        have h0 : l-2+j = i := by dsimp [j]; omega
        have h1 : l-2+(j+1) = i+1 := by dsimp [j]; omega
        have h2 : l-2+(j+2) = i+2 := by dsimp [j]; omega
        have cm0 := cm j (by omega)
        have cm1 := cm (j+1) (by omega)
        have cm2 := cm (j+2) (by omega)
        rw [h0] at cm0
        rw [h1] at cm1
        rw [h2] at cm2
        rw [cm0,cm1,cm2]
        exact tr j (by change j+2 < m+4; omega)

end OMA.R_mo_514678_R1_H1_R2_H2_R1
