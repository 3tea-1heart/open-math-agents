import OMAStatements.S_oeis_a283713_c2
import Mathlib

namespace OMA.OEISA283713C2

open OMA.S_oeis_a283713_c2

open OMA.S_oeis_a283713_c2

open PowerSeries

def tb (c l r d u : Bool) : Bool :=
  Nat.testBit 758 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem state_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    tb (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

theorem tb_swap : ∀ c l r d u : Bool, tb c l r u d = tb c l r d u := by decide

theorem tb_swap' : ∀ c l r d u : Bool, tb c r l d u = tb c l r d u := by decide

theorem sym_y : ∀ (n : ℕ) (x y : ℤ), state n x (-y) = state n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (x = 0 ∧ -y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih (x - 1) y, ih (x + 1) y,
      show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih x (y + 1), ih x (y - 1)]
    exact tb_swap _ _ _ _ _

theorem sym_x : ∀ (n : ℕ) (x y : ℤ), state n (-x) y = state n x y := by
  intro n
  induction n with
  | zero =>
    intro x y
    show decide (-x = 0 ∧ y = 0) = decide (x = 0 ∧ y = 0)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    intro x y
    rw [state_succ, state_succ, ih x y, ih x (y - 1), ih x (y + 1),
      show -x - 1 = -(x + 1) by ring, show -x + 1 = -(x - 1) by ring, ih (x + 1) y, ih (x - 1) y]
    exact tb_swap' _ _ _ _ _

theorem toT {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : p) : b = true := by
  rw [h]
  exact decide_eq_true hp

theorem toF {p : Prop} [Decidable p] {b : Bool} (h : b = decide p) (hp : ¬ p) : b = false := by
  rw [h]
  exact decide_eq_false hp

theorem goT {p : Prop} [Decidable p] {b : Bool} (hp : p) (h : b = true) : b = decide p := by
  rw [h]
  exact (decide_eq_true hp).symm

theorem goF {p : Prop} [Decidable p] {b : Bool} (hp : ¬ p) (h : b = false) : b = decide p := by
  rw [h]
  exact (decide_eq_false hp).symm

def S (n j x : ℕ) : Bool := state n (x : ℤ) (j : ℤ)

theorem S_step (n j x xl xr jd ju : ℕ) (hl : xl + 1 = x ∨ (x = 0 ∧ xl = 1)) (hr : xr = x + 1)
    (hd : jd + 1 = j ∨ (j = 0 ∧ jd = 1)) (hu : ju = j + 1) :
    S (n + 1) j x = tb (S n j x) (S n j xl) (S n j xr) (S n jd x) (S n ju x) := by
  have e1 : state n ((x : ℤ) - 1) (j : ℤ) = S n j xl := by
    rcases hl with h | ⟨h1, h2⟩
    · rw [show (x : ℤ) - 1 = (xl : ℤ) by omega]
      rfl
    · rw [show (x : ℤ) - 1 = -((xl : ℕ) : ℤ) by omega, sym_x]
      rfl
  have e2 : state n ((x : ℤ) + 1) (j : ℤ) = S n j xr := by
    rw [show (x : ℤ) + 1 = (xr : ℤ) by omega]
    rfl
  have e3 : state n (x : ℤ) ((j : ℤ) - 1) = S n jd x := by
    rcases hd with h | ⟨h1, h2⟩
    · rw [show (j : ℤ) - 1 = (jd : ℤ) by omega]
      rfl
    · rw [show (j : ℤ) - 1 = -((jd : ℕ) : ℤ) by omega, sym_y]
      rfl
  have e4 : state n (x : ℤ) ((j : ℤ) + 1) = S n ju x := by
    rw [show (j : ℤ) + 1 = (ju : ℤ) by omega]
    rfl
  show state (n + 1) (x : ℤ) (j : ℤ) = _
  rw [state_succ, e1, e2, e3, e4]
  rfl

theorem ext_all : ∀ (n x j : ℕ), n + 1 ≤ x + j → S n j x = false := by
  intro n
  induction n with
  | zero =>
    intro x j h
    show decide ((x : ℤ) = 0 ∧ (j : ℤ) = 0) = false
    exact decide_eq_false (by omega)
  | succ n ih =>
    intro x j h
    obtain ⟨xl, hl⟩ : ∃ xl : ℕ, xl + 1 = x ∨ (x = 0 ∧ xl = 1) := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨x - 1, Or.inl (by omega)⟩
    obtain ⟨jd, hd⟩ : ∃ jd : ℕ, jd + 1 = j ∨ (j = 0 ∧ jd = 1) := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · exact ⟨1, Or.inr ⟨h0, rfl⟩⟩
      · exact ⟨j - 1, Or.inl (by omega)⟩
    rw [S_step n j x xl (x + 1) jd (j + 1) hl rfl hd rfl, ih x j (by omega), ih xl j (by omega),
      ih (x + 1) j (by omega), ih x jd (by omega), ih x (j + 1) (by omega)]
    rfl

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

def tabS (rows : List ℕ) (s x y : ℕ) : Bool :=
  decide (x + y ≤ s) && Nat.testBit (rows.getD y 0) x

def tabZ (rows : List ℕ) (s : ℕ) (X Y : ℤ) : Bool := tabS rows s X.natAbs Y.natAbs

def stepf (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tb (f x y) (f (x - 1) y) (f (x + 1) y) (f x (y - 1)) (f x (y + 1))

theorem state_abs (n : ℕ) (X Y : ℤ) : state n X Y = S n Y.natAbs X.natAbs := by
  have hx : ∀ Y' : ℤ, state n X Y' = state n (X.natAbs : ℤ) Y' := by
    intro Y'
    rcases Int.natAbs_eq X with h | h
    · rw [← h]
    · have := sym_x n (X.natAbs : ℤ) Y'
      rw [← h] at this
      exact this
  have hy : ∀ X' : ℤ, state n X' Y = state n X' (Y.natAbs : ℤ) := by
    intro X'
    rcases Int.natAbs_eq Y with h | h
    · rw [← h]
    · have := sym_y n X' (Y.natAbs : ℤ)
      rw [← h] at this
      exact this
  rw [hx, hy]
  rfl

theorem fin0 : ∀ x : ℕ, x < 2 → ∀ y : ℕ, y < 2 → S 0 y x = tabS [1] 0 x y := by
  decide +kernel

theorem tabN0 (x y : ℕ) : S 0 y x = tabS [1] 0 x y := by
  by_cases h : x + y ≤ 0
  · exact fin0 x (by omega) y (by omega)
  · rw [ext_all 0 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF0 : state 0 = tabZ [1] 0 := by
  funext X Y
  rw [state_abs]
  exact tabN0 X.natAbs Y.natAbs

theorem fin1 : ∀ x : ℕ, x < 3 → ∀ y : ℕ, y < 3 →
    stepf (tabZ [1] 0) (x : ℤ) (y : ℤ) =
      tabS [3, 1] 1 x y := by
  decide +kernel

theorem tabN1 (x y : ℕ) : S 1 y x = tabS [3, 1] 1 x y := by
  by_cases h : x + y ≤ 1
  · have e : S 1 y x = stepf (state 0) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF0]
    exact fin1 x (by omega) y (by omega)
  · rw [ext_all 1 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF1 : state 1 = tabZ [3, 1] 1 := by
  funext X Y
  rw [state_abs]
  exact tabN1 X.natAbs Y.natAbs

theorem fin2 : ∀ x : ℕ, x < 4 → ∀ y : ℕ, y < 4 →
    stepf (tabZ [3, 1] 1) (x : ℤ) (y : ℤ) =
      tabS [5, 2, 1] 2 x y := by
  decide +kernel

theorem tabN2 (x y : ℕ) : S 2 y x = tabS [5, 2, 1] 2 x y := by
  by_cases h : x + y ≤ 2
  · have e : S 2 y x = stepf (state 1) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF1]
    exact fin2 x (by omega) y (by omega)
  · rw [ext_all 2 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF2 : state 2 = tabZ [5, 2, 1] 2 := by
  funext X Y
  rw [state_abs]
  exact tabN2 X.natAbs Y.natAbs

theorem fin3 : ∀ x : ℕ, x < 5 → ∀ y : ℕ, y < 5 →
    stepf (tabZ [5, 2, 1] 2) (x : ℤ) (y : ℤ) =
      tabS [13, 6, 3, 1] 3 x y := by
  decide +kernel

theorem tabN3 (x y : ℕ) : S 3 y x = tabS [13, 6, 3, 1] 3 x y := by
  by_cases h : x + y ≤ 3
  · have e : S 3 y x = stepf (state 2) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF2]
    exact fin3 x (by omega) y (by omega)
  · rw [ext_all 3 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF3 : state 3 = tabZ [13, 6, 3, 1] 3 := by
  funext X Y
  rw [state_abs]
  exact tabN3 X.natAbs Y.natAbs

theorem fin4 : ∀ x : ℕ, x < 6 → ∀ y : ℕ, y < 6 →
    stepf (tabZ [13, 6, 3, 1] 3) (x : ℤ) (y : ℤ) =
      tabS [21, 14, 7, 2, 1] 4 x y := by
  decide +kernel

theorem tabN4 (x y : ℕ) : S 4 y x = tabS [21, 14, 7, 2, 1] 4 x y := by
  by_cases h : x + y ≤ 4
  · have e : S 4 y x = stepf (state 3) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF3]
    exact fin4 x (by omega) y (by omega)
  · rw [ext_all 4 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF4 : state 4 = tabZ [21, 14, 7, 2, 1] 4 := by
  funext X Y
  rw [state_abs]
  exact tabN4 X.natAbs Y.natAbs

theorem fin5 : ∀ x : ℕ, x < 7 → ∀ y : ℕ, y < 7 →
    stepf (tabZ [21, 14, 7, 2, 1] 4) (x : ℤ) (y : ℤ) =
      tabS [53, 22, 15, 4, 3, 1] 5 x y := by
  decide +kernel

theorem tabN5 (x y : ℕ) : S 5 y x = tabS [53, 22, 15, 4, 3, 1] 5 x y := by
  by_cases h : x + y ≤ 5
  · have e : S 5 y x = stepf (state 4) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF4]
    exact fin5 x (by omega) y (by omega)
  · rw [ext_all 5 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF5 : state 5 = tabZ [53, 22, 15, 4, 3, 1] 5 := by
  funext X Y
  rw [state_abs]
  exact tabN5 X.natAbs Y.natAbs

theorem fin6 : ∀ x : ℕ, x < 8 → ∀ y : ℕ, y < 8 →
    stepf (tabZ [53, 22, 15, 4, 3, 1] 5) (x : ℤ) (y : ℤ) =
      tabS [93, 46, 23, 11, 5, 2, 1] 6 x y := by
  decide +kernel

theorem tabN6 (x y : ℕ) : S 6 y x = tabS [93, 46, 23, 11, 5, 2, 1] 6 x y := by
  by_cases h : x + y ≤ 6
  · have e : S 6 y x = stepf (state 5) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF5]
    exact fin6 x (by omega) y (by omega)
  · rw [ext_all 6 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF6 : state 6 = tabZ [93, 46, 23, 11, 5, 2, 1] 6 := by
  funext X Y
  rw [state_abs]
  exact tabN6 X.natAbs Y.natAbs

theorem fin7 : ∀ x : ℕ, x < 9 → ∀ y : ℕ, y < 9 →
    stepf (tabZ [93, 46, 23, 11, 5, 2, 1] 6) (x : ℤ) (y : ℤ) =
      tabS [205, 110, 55, 27, 12, 6, 3, 1] 7 x y := by
  decide +kernel

theorem tabN7 (x y : ℕ) : S 7 y x = tabS [205, 110, 55, 27, 12, 6, 3, 1] 7 x y := by
  by_cases h : x + y ≤ 7
  · have e : S 7 y x = stepf (state 6) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF6]
    exact fin7 x (by omega) y (by omega)
  · rw [ext_all 7 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF7 : state 7 = tabZ [205, 110, 55, 27, 12, 6, 3, 1] 7 := by
  funext X Y
  rw [state_abs]
  exact tabN7 X.natAbs Y.natAbs

theorem fin8 : ∀ x : ℕ, x < 10 → ∀ y : ℕ, y < 10 →
    stepf (tabZ [205, 110, 55, 27, 12, 6, 3, 1] 7) (x : ℤ) (y : ℤ) =
      tabS [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 x y := by
  decide +kernel

theorem tabN8 (x y : ℕ) : S 8 y x = tabS [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 x y := by
  by_cases h : x + y ≤ 8
  · have e : S 8 y x = stepf (state 7) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF7]
    exact fin8 x (by omega) y (by omega)
  · rw [ext_all 8 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF8 : state 8 = tabZ [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 := by
  funext X Y
  rw [state_abs]
  exact tabN8 X.natAbs Y.natAbs

theorem fin9 : ∀ x : ℕ, x < 11 → ∀ y : ℕ, y < 11 →
    stepf (tabZ [381, 254, 119, 59, 31, 15, 7, 2, 1] 8) (x : ℤ) (y : ℤ) =
      tabS [893, 382, 247, 123, 63, 31, 15, 4, 3, 1] 9 x y := by
  decide +kernel

theorem tabN9 (x y : ℕ) : S 9 y x = tabS [893, 382, 247, 123, 63, 31, 15, 4, 3, 1] 9 x y := by
  by_cases h : x + y ≤ 9
  · have e : S 9 y x = stepf (state 8) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF8]
    exact fin9 x (by omega) y (by omega)
  · rw [ext_all 9 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF9 : state 9 = tabZ [893, 382, 247, 123, 63, 31, 15, 4, 3, 1] 9 := by
  funext X Y
  rw [state_abs]
  exact tabN9 X.natAbs Y.natAbs

theorem fin10 : ∀ x : ℕ, x < 12 → ∀ y : ℕ, y < 12 →
    stepf (tabZ [893, 382, 247, 123, 63, 31, 15, 4, 3, 1] 9) (x : ℤ) (y : ℤ) =
      tabS [1533, 766, 375, 251, 127, 63, 31, 11, 5, 2, 1] 10 x y := by
  decide +kernel

theorem tabN10 (x y : ℕ) : S 10 y x = tabS [1533, 766, 375, 251, 127, 63, 31, 11, 5, 2, 1] 10 x y := by
  by_cases h : x + y ≤ 10
  · have e : S 10 y x = stepf (state 9) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF9]
    exact fin10 x (by omega) y (by omega)
  · rw [ext_all 10 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF10 : state 10 = tabZ [1533, 766, 375, 251, 127, 63, 31, 11, 5, 2, 1] 10 := by
  funext X Y
  rw [state_abs]
  exact tabN10 X.natAbs Y.natAbs

theorem fin11 : ∀ x : ℕ, x < 13 → ∀ y : ℕ, y < 13 →
    stepf (tabZ [1533, 766, 375, 251, 127, 63, 31, 11, 5, 2, 1] 10) (x : ℤ) (y : ℤ) =
      tabS [3325, 1790, 887, 379, 255, 127, 63, 19, 12, 6, 3, 1] 11 x y := by
  decide +kernel

theorem tabN11 (x y : ℕ) : S 11 y x = tabS [3325, 1790, 887, 379, 255, 127, 63, 19, 12, 6, 3, 1] 11 x y := by
  by_cases h : x + y ≤ 11
  · have e : S 11 y x = stepf (state 10) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF10]
    exact fin11 x (by omega) y (by omega)
  · rw [ext_all 11 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF11 : state 11 = tabZ [3325, 1790, 887, 379, 255, 127, 63, 19, 12, 6, 3, 1] 11 := by
  funext X Y
  rw [state_abs]
  exact tabN11 X.natAbs Y.natAbs

theorem fin12 : ∀ x : ℕ, x < 14 → ∀ y : ℕ, y < 14 →
    stepf (tabZ [3325, 1790, 887, 379, 255, 127, 63, 19, 12, 6, 3, 1] 11) (x : ℤ) (y : ℤ) =
      tabS [6141, 4094, 2039, 763, 383, 255, 127, 47, 23, 15, 7, 2, 1] 12 x y := by
  decide +kernel

theorem tabN12 (x y : ℕ) : S 12 y x = tabS [6141, 4094, 2039, 763, 383, 255, 127, 47, 23, 15, 7, 2, 1] 12 x y := by
  by_cases h : x + y ≤ 12
  · have e : S 12 y x = stepf (state 11) (x : ℤ) (y : ℤ) := rfl
    rw [e, tabF11]
    exact fin12 x (by omega) y (by omega)
  · rw [ext_all 12 x y (by omega)]
    unfold tabS
    rw [decide_eq_false h]
    rfl

theorem tabF12 : state 12 = tabZ [6141, 4094, 2039, 763, 383, 255, 127, 47, 23, 15, 7, 2, 1] 12 := by
  funext X Y
  rw [state_abs]
  exact tabN12 X.natAbs Y.natAbs

theorem tf0 : tb true false false false false = true := by decide

theorem tf1 : tb false true true true true = false := by decide

theorem tf2 : tb true false true true true = true := by decide

theorem tf3 : tb true true true true true = true := by decide

theorem tf4 : tb true true false true true = true := by decide

theorem tf5 : tb false true false false false = true := by decide

theorem tf6 : tb true false true false true = true := by decide

theorem tf7 : ∀ b1 : Bool, tb true true true true b1 = true := by decide

theorem tf8 : tb true true false false false = false := by decide

theorem tf9 : tb false true false true false = true := by decide

theorem tf10 : ∀ b1 : Bool, tb true true true false b1 = true := by decide

theorem tf11 : ∀ b1 b2 : Bool, tb true true b1 true b2 = true := by decide

theorem tf12 : tb true true false true false = true := by decide

theorem tf13 : tb false true true false false = true := by decide

theorem tf14 : tb false true true false true = true := by decide

theorem tf15 : tb true false false true false = false := by decide

theorem tf16 : tb false false true true true = true := by decide

theorem tf17 : ∀ b1 : Bool, tb true true false true b1 = true := by decide

theorem step0 (n : ℕ) (hn : n % 4 = 0) (h0 : 8 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 1) (by omega)
      have k1 := toT (H0 0) (by omega)
      have k2 := toT (H0 2) (by omega)
      have k3 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 2 1 3 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 2) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toT (H0 3) (by omega)
      have k3 := toT (H1 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goF (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      have k3 := toT (H2 0 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 1) (by omega)
      have k1 := toF (H1 0) (by omega)
      have k2 := toT (H1 2) (by omega)
      have k3 := toF (H0 1) (by omega)
      have k4 := toT (H2 1 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 2 1 3 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 2) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H1 3) (by omega)
      have k3 := toT (H0 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf3
    · refine goF (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 0 (by omega)) (by omega)
      have k1 := toT (H2 1 (by omega)) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf10 _
    · refine goT (by omega) ?_
      have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 1 (by omega)) (by omega)
      have k1 := toT (H2 0 (by omega)) (by omega)
      have k2 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2]
      exact tf11 _ _
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf12
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step1 (n : ℕ) (hn : n % 4 = 1) (h0 : 8 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x = 0 ∨ x = 1 ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 1) (by omega)
      have k1 := toT (H0 0) (by omega)
      have k2 := toT (H0 2) (by omega)
      have k3 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 2 1 3 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 2) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toT (H0 3) (by omega)
      have k3 := toT (H1 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toF (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf13
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goF (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      have k3 := toT (H2 0 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 1) (by omega)
      have k1 := toF (H1 0) (by omega)
      have k2 := toT (H1 2) (by omega)
      have k3 := toF (H0 1) (by omega)
      have k4 := toT (H2 1 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 2 1 3 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 2) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H1 3) (by omega)
      have k3 := toT (H0 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toF (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf4
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf14
    · refine goF (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toF (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf15
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 0 (by omega)) (by omega)
      have k1 := toT (H2 1 (by omega)) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf10 _
    · refine goT (by omega) ?_
      have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 1 (by omega)) (by omega)
      have k1 := toT (H2 0 (by omega)) (by omega)
      have k2 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2]
      exact tf11 _ _
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goF (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toF (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step2 (n : ℕ) (hn : n % 4 = 2) (h0 : 8 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 1 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 1) (by omega)
      have k1 := toT (H0 0) (by omega)
      have k2 := toT (H0 2) (by omega)
      have k3 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 2 1 3 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 2) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toT (H0 3) (by omega)
      have k3 := toT (H1 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toF (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf8
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goF (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      have k3 := toT (H2 0 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 1) (by omega)
      have k1 := toF (H1 0) (by omega)
      have k2 := toT (H1 2) (by omega)
      have k3 := toF (H0 1) (by omega)
      have k4 := toT (H2 1 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 2 1 3 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 2) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H1 3) (by omega)
      have k3 := toT (H0 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toF (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toF (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf12
    · refine goF (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toF (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 0 (by omega)) (by omega)
      have k1 := toT (H2 1 (by omega)) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf10 _
    · refine goT (by omega) ?_
      have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 1 (by omega)) (by omega)
      have k1 := toT (H2 0 (by omega)) (by omega)
      have k2 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2]
      exact tf11 _ _
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toF (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toF (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf0
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem step3 (n : ℕ) (hn : n % 4 = 3) (h0 : 8 ≤ n)
    (H0 : ∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 1 = n ∨ x = n))
    (H1 : ∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 2 = n ∨ x + 1 = n))
    (H2 : ∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n))
    :
    (∀ x : ℕ, S (n + 1) 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x = (n + 1))) ∧
    (∀ x : ℕ, S (n + 1) 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ (n + 1)) ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1))) ∧
    (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1) ∨ x + 1 = (n + 1) ∨ x = (n + 1) ∨ (n + 1) + 1 ≤ x) →
        S (n + 1) 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = (n + 1) ∨ x + 2 = (n + 1))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 0 0 1 1 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 0) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf0
    · refine goF (by omega) ?_
      have e := S_step n 0 1 0 2 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 1) (by omega)
      have k1 := toT (H0 0) (by omega)
      have k2 := toT (H0 2) (by omega)
      have k3 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 0 2 1 3 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 2) (by omega)
      have k1 := toF (H0 1) (by omega)
      have k2 := toT (H0 3) (by omega)
      have k3 := toT (H1 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf3
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf4
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := toF (H0 (x + 1)) (by omega)
      have k3 := toF (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf16
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toF (H0 (x - 1)) (by omega)
      have k2 := toT (H0 (x + 1)) (by omega)
      have k3 := toT (H1 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf2
    · refine goF (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H0 x) (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf8
    · refine goT (by omega) ?_
      have e := S_step n 0 x (x - 1) (x + 1) 1 1 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 0 (by omega)
      have k1 := toT (H0 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 0 (by omega)
      have k3 := ext_all n x 1 (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf5
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 0 (by omega)
  · intro x
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goF (by omega) ?_
      have e := S_step n 1 0 1 1 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 0) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H0 0) (by omega)
      have k3 := toT (H2 0 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf1
    · refine goT (by omega) ?_
      have e := S_step n 1 1 0 2 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 1) (by omega)
      have k1 := toF (H1 0) (by omega)
      have k2 := toT (H1 2) (by omega)
      have k3 := toF (H0 1) (by omega)
      have k4 := toT (H2 1 (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 2 1 3 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 2) (by omega)
      have k1 := toT (H1 1) (by omega)
      have k2 := toT (H1 3) (by omega)
      have k3 := toT (H0 2) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf7 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toF (H1 (x + 1)) (by omega)
      have k3 := toT (H0 x) (by omega)
      rw [e, k0, k1, k2, k3]
      exact tf17 _
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toF (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf14
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toF (H1 (x - 1)) (by omega)
      have k2 := toT (H1 (x + 1)) (by omega)
      have k3 := toF (H0 x) (by omega)
      have k4 := toT (H2 x (by omega)) (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf6
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H1 x) (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf12
    · refine goT (by omega) ?_
      have e := S_step n 1 x (x - 1) (x + 1) 0 2 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 1 (by omega)
      have k1 := toT (H1 (x - 1)) (by omega)
      have k2 := ext_all n (x + 1) 1 (by omega)
      have k3 := toT (H0 x) (by omega)
      have k4 := ext_all n x 2 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 1 (by omega)
  · intro x hT
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ (3 ≤ x ∧ x + 5 ≤ n) ∨ x + 4 = n ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ x = n + 1 ∨ n + 2 ≤ x) with
      rfl | rfl | rfl | h | h | h | h | h | h | h | h
    · refine goT (by omega) ?_
      have e := S_step n 2 0 1 1 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 0 (by omega)) (by omega)
      have k1 := toT (H2 1 (by omega)) (by omega)
      have k2 := toF (H1 0) (by omega)
      rw [e, k0, k1, k2]
      exact tf10 _
    · refine goT (by omega) ?_
      have e := S_step n 2 1 0 2 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 1 (by omega)) (by omega)
      have k1 := toT (H2 0 (by omega)) (by omega)
      have k2 := toT (H1 1) (by omega)
      rw [e, k0, k1, k2]
      exact tf11 _ _
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · exfalso
      omega
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := toT (H2 x (by omega)) (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf12
    · refine goT (by omega) ?_
      have e := S_step n 2 x (x - 1) (x + 1) 1 3 (by omega) (by omega) (by omega)
        (by omega)
      have k0 := ext_all n x 2 (by omega)
      have k1 := toT (H2 (x - 1) (by omega)) (by omega)
      have k2 := ext_all n (x + 1) 2 (by omega)
      have k3 := toT (H1 x) (by omega)
      have k4 := ext_all n x 3 (by omega)
      rw [e, k0, k1, k2, k3, k4]
      exact tf9
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)
    · refine goF (by omega) ?_
      exact ext_all (n + 1) x 2 (by omega)

theorem fb0 : ∀ x : ℕ, x < 10 → 
    tabS [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 x 0 =
      decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ 8) ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x = 8) := by
  decide +kernel

theorem fb1 : ∀ x : ℕ, x < 10 → 
    tabS [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 x 1 =
      decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ 8) ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x + 1 = 8) := by
  decide +kernel

theorem fb2 : ∀ x : ℕ, x < 10 → (x = 0 ∨ x = 1 ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x + 1 = 8 ∨ x = 8 ∨ 8 + 1 ≤ x) →
    
    tabS [381, 254, 119, 59, 31, 15, 7, 2, 1] 8 x 2 =
      decide (x = 0 ∨ x = 1 ∨ x + 3 = 8 ∨ x + 2 = 8) := by
  decide +kernel

theorem base :
    (∀ x : ℕ, S 8 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ 8) ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x = 8)) ∧
    (∀ x : ℕ, S 8 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ 8) ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x + 1 = 8)) ∧
    (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = 8 ∨ x + 2 = 8 ∨ x + 1 = 8 ∨ x = 8 ∨ 8 + 1 ≤ x) →
        S 8 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = 8 ∨ x + 2 = 8)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [tabN8 x 0]
    by_cases hx : x < 10
    · exact fb0 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 0 ≤ 8) by omega)]
      rfl
  · intro x
    rw [tabN8 x 1]
    by_cases hx : x < 10
    · exact fb1 x hx
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 1 ≤ 8) by omega)]
      rfl
  · intro x hT
    rw [tabN8 x 2]
    by_cases hx : x < 10
    · exact fb2 x hx hT
    · refine goF (by omega) ?_
      unfold tabS
      rw [decide_eq_false (show ¬ (x + 2 ≤ 8) by omega)]
      rfl

theorem inv_all : ∀ n : ℕ, 8 ≤ n →
    (n % 4 = 0 →
      ((∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n)))) ∧
    (n % 4 = 1 →
      ((∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n)))) ∧
    (n % 4 = 2 →
      ((∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 2 = n)))) ∧
    (n % 4 = 3 →
      ((∀ x : ℕ, S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 1 = n ∨ x = n)) ∧
      (∀ x : ℕ, S n 1 x = decide (x = 1 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 2 = n ∨ x + 1 = n)) ∧
      (∀ x : ℕ, (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n ∨ x + 1 = n ∨ x = n ∨ n + 1 ≤ x) →
        S n 2 x = decide (x = 0 ∨ x = 1 ∨ x + 3 = n ∨ x + 2 = n)))) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _
      exact base
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
    · intro h
      exact absurd h (by decide)
  | succ n hn ih =>
    obtain ⟨i0, i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      obtain ⟨H0, H1, H2⟩ := i3 (by omega)
      exact step3 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i0 (by omega)
      exact step0 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i1 (by omega)
      exact step1 n (by omega) hn H0 H1 H2
    · intro h
      obtain ⟨H0, H1, H2⟩ := i2 (by omega)
      exact step2 n (by omega) hn H0 H1 H2

theorem ax0 (n : ℕ) (hn : n % 4 = 0) (h0 : 8 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).1) hn).1 x

theorem ax1 (n : ℕ) (hn : n % 4 = 1) (h0 : 8 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.1) hn).1 x

theorem ax2 (n : ℕ) (hn : n % 4 = 2) (h0 : 8 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 3 = n ∨ x + 2 = n ∨ x = n) :=
  (((inv_all n h0).2.2.1) hn).1 x

theorem ax3 (n : ℕ) (hn : n % 4 = 3) (h0 : 8 ≤ n) (x : ℕ) :
    S n 0 x = decide (x = 0 ∨ (2 ≤ x ∧ x + 4 ≤ n) ∨ x + 1 = n ∨ x = n) :=
  (((inv_all n h0).2.2.2) hn).1 x

def G : ℕ → ℤ
  | 0 => 0
  | M + 1 => G M + 10 ^ M

theorem G_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (10 : ℤ) ^ k = G N := by
  intro N
  induction N with
  | zero =>
    rw [Finset.sum_range_zero]
    rfl
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rfl

theorem GC : ∀ M : ℕ, 9 * G M + 1 = 10 ^ M := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show G (M + 1) = G M + 10 ^ M from rfl, pow_succ]
    linarith

theorem a_sum (n : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ k : ℕ, k < n + 1 → S n 0 (n - k) = decide (R k)) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n + 1), (if R k then (10 : ℤ) ^ k else 0) := by
  have hr := Finset.sum_range_reflect (fun k => if R k then (10 : ℤ) ^ k else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  have e := h (n - j) (by omega)
  rw [show n - (n - j) = j by omega] at e
  rw [show state n (j : ℤ) 0 = S n 0 j from rfl, e, toNat_decide_mul]

theorem holes2 (N : ℕ) (h1 : ℕ) (h2 : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hpos : ∀ k : ℕ, k < N → k ≠ h1 → k ≠ h2 → R k) (nh1 : ¬ R h1) (nh2 : ¬ R h2)
    (d12 : h1 ≠ h2) (bh1 : h1 < N) (bh2 : h2 < N) :
    ∑ k ∈ Finset.range N, (if R k then (10 : ℤ) ^ k else 0) = G N - 10 ^ h1 - 10 ^ h2 := by
  have key : ∀ k ∈ Finset.range N, (if R k then (10 : ℤ) ^ k else 0) =
      (10 : ℤ) ^ k - (if k = h1 then (10 : ℤ) ^ k else 0) - (if k = h2 then (10 : ℤ) ^ k else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases c1 : k = h1
    · have hr : ¬ R k := by
        rw [c1]
        exact nh1
      have c2 : ¬ k = h2 := by omega
      rw [if_neg hr, if_pos c1, if_neg c2]
      ring
    · by_cases c2 : k = h2
      · have hr : ¬ R k := by
          rw [c2]
          exact nh2
        rw [if_neg hr, if_neg c1, if_pos c2]
        ring
      · have hr : R k := hpos k hk' c1 c2
        rw [if_pos hr, if_neg c1, if_neg c2]
        ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib, G_sum,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh1),
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh2)]

theorem holes3 (N : ℕ) (h1 : ℕ) (h2 : ℕ) (h3 : ℕ) (R : ℕ → Prop) [DecidablePred R]
    (hpos : ∀ k : ℕ, k < N → k ≠ h1 → k ≠ h2 → k ≠ h3 → R k) (nh1 : ¬ R h1) (nh2 : ¬ R h2) (nh3 : ¬ R h3)
    (d12 : h1 ≠ h2)
    (d13 : h1 ≠ h3)
    (d23 : h2 ≠ h3) (bh1 : h1 < N) (bh2 : h2 < N) (bh3 : h3 < N) :
    ∑ k ∈ Finset.range N, (if R k then (10 : ℤ) ^ k else 0) = G N - 10 ^ h1 - 10 ^ h2 - 10 ^ h3 := by
  have key : ∀ k ∈ Finset.range N, (if R k then (10 : ℤ) ^ k else 0) =
      (10 : ℤ) ^ k - (if k = h1 then (10 : ℤ) ^ k else 0) - (if k = h2 then (10 : ℤ) ^ k else 0) - (if k = h3 then (10 : ℤ) ^ k else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    by_cases c1 : k = h1
    · have hr : ¬ R k := by
        rw [c1]
        exact nh1
      have c2 : ¬ k = h2 := by omega
      have c3 : ¬ k = h3 := by omega
      rw [if_neg hr, if_pos c1, if_neg c2, if_neg c3]
      ring
    · by_cases c2 : k = h2
      · have hr : ¬ R k := by
          rw [c2]
          exact nh2
        have c3 : ¬ k = h3 := by omega
        rw [if_neg hr, if_neg c1, if_pos c2, if_neg c3]
        ring
      · by_cases c3 : k = h3
        · have hr : ¬ R k := by
            rw [c3]
            exact nh3
          rw [if_neg hr, if_neg c1, if_neg c2, if_pos c3]
          ring
        · have hr : R k := hpos k hk' c1 c2 c3
          rw [if_pos hr, if_neg c1, if_neg c2, if_neg c3]
          ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, G_sum,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh1),
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh2),
    Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr bh3)]

theorem aval0 (v : ℕ) (hn : (v + 3) % 4 = 0) (h0 : 8 ≤ v + 3) :
    (a (v + 3) : ℤ) = G (v + 4) - 10 ^ 1 - 10 ^ (v + 2) := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax0 (v + 3) hn h0 (v + 3 - k))]
  exact holes2 (v + 3 + 1) 1 (v + 2)
    (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1 c2; omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aval1 (v : ℕ) (hn : (v + 3) % 4 = 1) (h0 : 8 ≤ v + 3) :
    (a (v + 3) : ℤ) = G (v + 4) - 10 ^ 2 - 10 ^ (v + 2) := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax1 (v + 3) hn h0 (v + 3 - k))]
  exact holes2 (v + 3 + 1) 2 (v + 2)
    (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1 c2; omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aval2 (v : ℕ) (hn : (v + 3) % 4 = 2) (h0 : 8 ≤ v + 3) :
    (a (v + 3) : ℤ) = G (v + 4) - 10 ^ 1 - 10 ^ (v + 2) := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax2 (v + 3) hn h0 (v + 3 - k))]
  exact holes2 (v + 3 + 1) 1 (v + 2)
    (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 3 = (v + 3) ∨ (v + 3 - k) + 2 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1 c2; omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem aval3 (v : ℕ) (hn : (v + 3) % 4 = 3) (h0 : 8 ≤ v + 3) :
    (a (v + 3) : ℤ) = G (v + 4) - 10 ^ 2 - 10 ^ 3 - 10 ^ (v + 2) := by
  rw [a_sum (v + 3) (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (fun k _ => ax3 (v + 3) hn h0 (v + 3 - k))]
  exact holes3 (v + 3 + 1) 2 3 (v + 2)
    (fun k => (v + 3 - k) = 0 ∨ (2 ≤ (v + 3 - k) ∧ (v + 3 - k) + 4 ≤ (v + 3)) ∨ (v + 3 - k) + 1 = (v + 3) ∨ (v + 3 - k) = (v + 3))
    (by intro k hk c1 c2 c3; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem av0 : (a 0 : ℤ) = 1 := by
  have h : a 0 = 1 := by
    unfold a
    rw [tabF0]
    decide +kernel
  exact_mod_cast h

theorem av1 : (a 1 : ℤ) = 11 := by
  have h : a 1 = 11 := by
    unfold a
    rw [tabF1]
    decide +kernel
  exact_mod_cast h

theorem av2 : (a 2 : ℤ) = 101 := by
  have h : a 2 = 101 := by
    unfold a
    rw [tabF2]
    decide +kernel
  exact_mod_cast h

theorem av3 : (a 3 : ℤ) = 1011 := by
  have h : a 3 = 1011 := by
    unfold a
    rw [tabF3]
    decide +kernel
  exact_mod_cast h

theorem av4 : (a 4 : ℤ) = 10101 := by
  have h : a 4 = 10101 := by
    unfold a
    rw [tabF4]
    decide +kernel
  exact_mod_cast h

theorem av5 : (a 5 : ℤ) = 101011 := by
  have h : a 5 = 101011 := by
    unfold a
    rw [tabF5]
    decide +kernel
  exact_mod_cast h

theorem av6 : (a 6 : ℤ) = 1011101 := by
  have h : a 6 = 1011101 := by
    unfold a
    rw [tabF6]
    decide +kernel
  exact_mod_cast h

theorem av7 : (a 7 : ℤ) = 10110011 := by
  have h : a 7 = 10110011 := by
    unfold a
    rw [tabF7]
    decide +kernel
  exact_mod_cast h

theorem av8 : (a 8 : ℤ) = 101111101 := by
  have h : a 8 = 101111101 := by
    unfold a
    rw [tabF8]
    decide +kernel
  exact_mod_cast h

theorem av9 : (a 9 : ℤ) = 1011111011 := by
  have h : a 9 = 1011111011 := by
    unfold a
    rw [tabF9]
    decide +kernel
  exact_mod_cast h

theorem av10 : (a 10 : ℤ) = 10111111101 := by
  have h : a 10 = 10111111101 := by
    unfold a
    rw [tabF10]
    decide +kernel
  exact_mod_cast h

theorem av11 : (a 11 : ℤ) = 101111110011 := by
  have h : a 11 = 101111110011 := by
    unfold a
    rw [tabF11]
    decide +kernel
  exact_mod_cast h

theorem av12 : (a 12 : ℤ) = 1011111111101 := by
  have h : a 12 = 1011111111101 := by
    unfold a
    rw [tabF12]
    decide +kernel
  exact_mod_cast h

theorem recN (n : ℕ) (hn : 8 < n) : (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5) := by
  rcases (by omega : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ 13 ≤ n) with
    h | h | h | h | h
  · subst h
    have e : (a 9 : ℤ) = 10 * a 8 + a 5 - 10 * a 4 := by
      linarith [av4, av5, av8, av9]
    exact e
  · subst h
    have e : (a 10 : ℤ) = 10 * a 9 + a 6 - 10 * a 5 := by
      linarith [av5, av6, av9, av10]
    exact e
  · subst h
    have e : (a 11 : ℤ) = 10 * a 10 + a 7 - 10 * a 6 := by
      linarith [av6, av7, av10, av11]
    exact e
  · subst h
    have e : (a 12 : ℤ) = 10 * a 11 + a 8 - 10 * a 7 := by
      linarith [av7, av8, av11, av12]
    exact e
  · obtain ⟨u, rfl⟩ : ∃ u, n = u + 13 := ⟨n - 13, by omega⟩
    rcases (by omega : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3) with
      hu | hu | hu | hu
    · have A0 : (a (u + 13) : ℤ) = G (u + 14) - 10 ^ 2 - 10 ^ (u + 12) :=
        aval1 (u + 10) (by omega) (by omega)
      have A1 : (a (u + 12) : ℤ) = G (u + 13) - 10 ^ 1 - 10 ^ (u + 11) :=
        aval0 (u + 9) (by omega) (by omega)
      have A4 : (a (u + 9) : ℤ) = G (u + 10) - 10 ^ 2 - 10 ^ (u + 8) :=
        aval1 (u + 6) (by omega) (by omega)
      have A5 : (a (u + 8) : ℤ) = G (u + 9) - 10 ^ 1 - 10 ^ (u + 7) :=
        aval0 (u + 5) (by omega) (by omega)
      rw [show u + 13 - 1 = u + 12 by omega, show u + 13 - 4 = u + 9 by omega, show u + 13 - 5 = u + 8 by omega,
        A0, A1, A4, A5]
      apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      linear_combination GC (u + 14) - 10 * GC (u + 13) - 1 * GC (u + 10) + 10 * GC (u + 9)
    · have A0 : (a (u + 13) : ℤ) = G (u + 14) - 10 ^ 1 - 10 ^ (u + 12) :=
        aval2 (u + 10) (by omega) (by omega)
      have A1 : (a (u + 12) : ℤ) = G (u + 13) - 10 ^ 2 - 10 ^ (u + 11) :=
        aval1 (u + 9) (by omega) (by omega)
      have A4 : (a (u + 9) : ℤ) = G (u + 10) - 10 ^ 1 - 10 ^ (u + 8) :=
        aval2 (u + 6) (by omega) (by omega)
      have A5 : (a (u + 8) : ℤ) = G (u + 9) - 10 ^ 2 - 10 ^ (u + 7) :=
        aval1 (u + 5) (by omega) (by omega)
      rw [show u + 13 - 1 = u + 12 by omega, show u + 13 - 4 = u + 9 by omega, show u + 13 - 5 = u + 8 by omega,
        A0, A1, A4, A5]
      apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      linear_combination GC (u + 14) - 10 * GC (u + 13) - 1 * GC (u + 10) + 10 * GC (u + 9)
    · have A0 : (a (u + 13) : ℤ) = G (u + 14) - 10 ^ 2 - 10 ^ 3 - 10 ^ (u + 12) :=
        aval3 (u + 10) (by omega) (by omega)
      have A1 : (a (u + 12) : ℤ) = G (u + 13) - 10 ^ 1 - 10 ^ (u + 11) :=
        aval2 (u + 9) (by omega) (by omega)
      have A4 : (a (u + 9) : ℤ) = G (u + 10) - 10 ^ 2 - 10 ^ 3 - 10 ^ (u + 8) :=
        aval3 (u + 6) (by omega) (by omega)
      have A5 : (a (u + 8) : ℤ) = G (u + 9) - 10 ^ 1 - 10 ^ (u + 7) :=
        aval2 (u + 5) (by omega) (by omega)
      rw [show u + 13 - 1 = u + 12 by omega, show u + 13 - 4 = u + 9 by omega, show u + 13 - 5 = u + 8 by omega,
        A0, A1, A4, A5]
      apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      linear_combination GC (u + 14) - 10 * GC (u + 13) - 1 * GC (u + 10) + 10 * GC (u + 9)
    · have A0 : (a (u + 13) : ℤ) = G (u + 14) - 10 ^ 1 - 10 ^ (u + 12) :=
        aval0 (u + 10) (by omega) (by omega)
      have A1 : (a (u + 12) : ℤ) = G (u + 13) - 10 ^ 2 - 10 ^ 3 - 10 ^ (u + 11) :=
        aval3 (u + 9) (by omega) (by omega)
      have A4 : (a (u + 9) : ℤ) = G (u + 10) - 10 ^ 1 - 10 ^ (u + 8) :=
        aval0 (u + 6) (by omega) (by omega)
      have A5 : (a (u + 8) : ℤ) = G (u + 9) - 10 ^ 2 - 10 ^ 3 - 10 ^ (u + 7) :=
        aval3 (u + 5) (by omega) (by omega)
      rw [show u + 13 - 1 = u + 12 by omega, show u + 13 - 4 = u + 9 by omega, show u + 13 - 5 = u + 8 by omega,
        A0, A1, A4, A5]
      apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
      linear_combination GC (u + 14) - 10 * GC (u + 13) - 1 * GC (u + 10) + 10 * GC (u + 9)

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 10 * (if 1 ≤ n then (a (n - 1) : ℤ) else 0) - (if 4 ≤ n then (a (n - 4) : ℤ) else 0) + 10 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0)
      = (if n = 0 then 1 else 0) + (if n = 1 then 1 else 0) - 9 * (if n = 2 then 1 else 0) + (if n = 3 then 1 else 0) - 10 * (if n = 4 then 1 else 0) + 1000 * (if n = 6 then 1 else 0) - 1000 * (if n = 7 then 1 else 0) + 11000 * (if n = 8 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      1 + X - 9 * X ^ 2 + X ^ 3 - 10 * X ^ 4 + 1000 * X ^ 6 - 1000 * X ^ 7 + 11000 * X ^ 8 := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2))
      = PowerSeries.mk (fun n => (a n : ℤ)) - (10 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 1) - PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4 + (10 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 5) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + X - 9 * X ^ 2 + X ^ 3 - 10 * X ^ 4 + 1000 * X ^ 6 - 1000 * X ^ 7 + 11000 * X ^ 8 : ℤ⟦X⟧)
      = 1 + X - (9 : ℕ) • X ^ 2 + X ^ 3 - (10 : ℕ) • X ^ 4 + (1000 : ℕ) • X ^ 6 - (1000 : ℕ) • X ^ 7 + (11000 : ℕ) • X ^ 8 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  have hn := h n
  unfold CF at hn
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [hn]

theorem cf0 : CF 0 := by
  unfold CF
  norm_num [av0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [av0, av1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [av1, av2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [av2, av3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [av0, av3, av4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [av0, av1, av4, av5]

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [av1, av2, av5, av6]

theorem cf7 : CF 7 := by
  unfold CF
  norm_num [av2, av3, av6, av7]

theorem cf8 : CF 8 := by
  unfold CF
  norm_num [av3, av4, av7, av8]

theorem cf_ge (n : ℕ) (hn : 9 ≤ n) : CF n := by
  unfold CF
  have h := recN n (by omega)
  rw [if_pos (show 1 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 6 by omega), if_neg (show ¬ n = 7 by omega), if_neg (show ¬ n = 8 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 9 ≤ n)
    with h | h | h | h | h | h | h | h | h | h
  · subst h
    exact cf0
  · subst h
    exact cf1
  · subst h
    exact cf2
  · subst h
    exact cf3
  · subst h
    exact cf4
  · subst h
    exact cf5
  · subst h
    exact cf6
  · subst h
    exact cf7
  · subst h
    exact cf8
  · exact cf_ge n h

theorem main' : 
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + X ^ 2)) =
      1 + X - 9 * X ^ 2 + X ^ 3 - 10 * X ^ 4 + 1000 * X ^ 6 - 1000 * X ^ 7 + 11000 * X ^ 8 ∧
    (∀ n : ℕ, 8 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 4) - 10 * a (n - 5))
    := by
  exact ⟨gf_lemma cf_all, fun n hn => recN n hn⟩

end OMA.OEISA283713C2

theorem OMA.solution : type_of% @OMA.S_oeis_a283713_c2.main := by
  exact OMA.OEISA283713C2.main'
