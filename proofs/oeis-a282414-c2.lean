import OMAStatements.S_oeis_a282414_c2
import Mathlib

namespace OMA.OEISA282414C2

open OMA.S_oeis_a282414_c2

open OMA.S_oeis_a282414_c2

open PowerSeries

def tb (c l r d u : Bool) : Bool :=
  Nat.testBit 467 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem state_succ (n : ℕ) (x y : ℤ) : state (n + 1) x y =
    tb (state n x y) (state n (x - 1) y) (state n (x + 1) y) (state n x (y - 1))
      (state n x (y + 1)) := rfl

theorem tb_swap : ∀ c l r d u : Bool, tb c l r u d = tb c l r d u := by decide

theorem tE_in : ∀ b : Bool, tb true true true b b = false := by decide

theorem tE_tip : ∀ l r : Bool, (l = true ∧ r = false) ∨ (l = false ∧ r = true) →
    tb true l r false false = false := by decide

theorem tE_new : ∀ l r : Bool, (l = true ∧ r = false) ∨ (l = false ∧ r = true) →
    tb false l r false false = false := by decide

theorem tO_in : ∀ b : Bool, tb false false false b b = true := by decide

theorem tO_tip : ∀ l r : Bool, (l = false ∧ r = true) ∨ (l = true ∧ r = false) →
    tb false l r true true = true := by decide

theorem tO_new : ∀ l r : Bool, (l = false ∧ r = true) ∨ (l = true ∧ r = false) →
    tb true l r true true = true := by decide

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
      show -y - 1 = -(y + 1) by ring, show -y + 1 = -(y - 1) by ring, ih x (y + 1),
      ih x (y - 1)]
    exact tb_swap _ _ _ _ _

theorem sym_ud (n : ℕ) (x : ℤ) : state n x (0 - 1) = state n x (0 + 1) := by
  have h := sym_y n x 1
  rw [show (0 : ℤ) - 1 = -1 by norm_num, show (0 : ℤ) + 1 = 1 by norm_num]
  exact h

theorem B1 (x y : ℤ) :
    tb (decide (x = 0 ∧ y = 0)) (decide (x - 1 = 0 ∧ y = 0)) (decide (x + 1 = 0 ∧ y = 0))
      (decide (x = 0 ∧ y - 1 = 0)) (decide (x = 0 ∧ y + 1 = 0)) =
      decide (¬ (x.natAbs + y.natAbs = 1)) := by
  by_cases h0 : x = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : x - 1 = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : x + 1 = 0 ∧ y = 0 <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : x = 0 ∧ y - 1 = 0 <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : x = 0 ∧ y + 1 = 0 <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  by_cases h5 : ¬ (x.natAbs + y.natAbs = 1) <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;>
  first | rfl | (exfalso; omega)

theorem B2 (x y : ℤ) :
    tb (decide (¬ (x.natAbs + y.natAbs = 1))) (decide (¬ ((x - 1).natAbs + y.natAbs = 1))) (decide (¬ ((x + 1).natAbs + y.natAbs = 1)))
      (decide (¬ (x.natAbs + (y - 1).natAbs = 1))) (decide (¬ (x.natAbs + (y + 1).natAbs = 1))) =
      decide (x.natAbs + y.natAbs ≤ 1 ∨ (x.natAbs + y.natAbs = 2 ∧ (x = 0 ∨ y = 0))) := by
  by_cases h0 : ¬ (x.natAbs + y.natAbs = 1) <;>
    (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
  by_cases h1 : ¬ ((x - 1).natAbs + y.natAbs = 1) <;>
    (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
  by_cases h2 : ¬ ((x + 1).natAbs + y.natAbs = 1) <;>
    (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
  by_cases h3 : ¬ (x.natAbs + (y - 1).natAbs = 1) <;>
    (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
  by_cases h4 : ¬ (x.natAbs + (y + 1).natAbs = 1) <;>
    (first | rw [decide_eq_true h4] | rw [decide_eq_false h4]) <;>
  by_cases h5 : x.natAbs + y.natAbs ≤ 1 ∨ (x.natAbs + y.natAbs = 2 ∧ (x = 0 ∨ y = 0)) <;>
    (first | rw [decide_eq_true h5] | rw [decide_eq_false h5]) <;>
  first | rfl | (exfalso; omega)

theorem s1 (x y : ℤ) : state 1 x y = decide (¬ (x.natAbs + y.natAbs = 1)) := by
  have e : state 1 x y = tb (state 0 x y) (state 0 (x - 1) y) (state 0 (x + 1) y)
      (state 0 x (y - 1)) (state 0 x (y + 1)) := state_succ 0 x y
  rw [e]
  exact B1 x y

theorem s2 (x y : ℤ) : state 2 x y = decide (x.natAbs + y.natAbs ≤ 1 ∨ (x.natAbs + y.natAbs = 2 ∧ (x = 0 ∨ y = 0))) := by
  have e : state 2 x y = tb (state 1 x y) (state 1 (x - 1) y) (state 1 (x + 1) y)
      (state 1 x (y - 1)) (state 1 x (y + 1)) := state_succ 1 x y
  rw [e, s1 x y, s1 (x - 1) y, s1 (x + 1) y, s1 x (y - 1), s1 x (y + 1)]
  exact B2 x y

theorem stepEO (n : ℕ) (hn : 1 ≤ n)
    (h1 : ∀ x : ℤ, x.natAbs ≤ n → state n x 0 = true)
    (h2 : ∀ x y : ℤ, n + 1 ≤ x.natAbs + y.natAbs → state n x y = false) :
    (∀ x : ℤ, x.natAbs ≤ n + 1 → state (n + 1) x 0 = false) ∧
    (∀ x y : ℤ, n + 1 + 1 ≤ x.natAbs + y.natAbs → state (n + 1) x y = true) := by
  constructor
  · intro x hx
    rw [state_succ]
    by_cases hA : x.natAbs + 1 ≤ n
    · rw [h1 x (by omega), h1 (x - 1) (by omega), h1 (x + 1) (by omega), sym_ud]
      exact tE_in _
    · by_cases hB : x.natAbs = n
      · rw [h1 x (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tE_tip
        rcases le_total 0 x with hx0 | hx0
        · left
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · right
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
      · rw [h2 x 0 (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tE_new
        rcases le_total 0 x with hx0 | hx0
        · left
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · right
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
  · intro x y hd
    rw [state_succ, h2 x y (by omega), h2 (x - 1) y (by omega), h2 (x + 1) y (by omega),
      h2 x (y - 1) (by omega), h2 x (y + 1) (by omega)]
    rfl

theorem stepOE (n : ℕ) (hn : 1 ≤ n)
    (h1 : ∀ x : ℤ, x.natAbs ≤ n → state n x 0 = false)
    (h2 : ∀ x y : ℤ, n + 1 ≤ x.natAbs + y.natAbs → state n x y = true) :
    (∀ x : ℤ, x.natAbs ≤ n + 1 → state (n + 1) x 0 = true) ∧
    (∀ x y : ℤ, n + 1 + 1 ≤ x.natAbs + y.natAbs → state (n + 1) x y = false) := by
  constructor
  · intro x hx
    rw [state_succ]
    by_cases hA : x.natAbs + 1 ≤ n
    · rw [h1 x (by omega), h1 (x - 1) (by omega), h1 (x + 1) (by omega), sym_ud]
      exact tO_in _
    · by_cases hB : x.natAbs = n
      · rw [h1 x (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tO_tip
        rcases le_total 0 x with hx0 | hx0
        · left
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · right
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
      · rw [h2 x 0 (by omega), h2 x (0 - 1) (by omega), h2 x (0 + 1) (by omega)]
        apply tO_new
        rcases le_total 0 x with hx0 | hx0
        · left
          exact ⟨h1 (x - 1) (by omega), h2 (x + 1) 0 (by omega)⟩
        · right
          exact ⟨h2 (x - 1) 0 (by omega), h1 (x + 1) (by omega)⟩
  · intro x y hd
    rw [state_succ, h2 x y (by omega), h2 (x - 1) y (by omega), h2 (x + 1) y (by omega),
      h2 x (y - 1) (by omega), h2 x (y + 1) (by omega)]
    rfl

theorem base2 : (∀ x : ℤ, x.natAbs ≤ 2 * 1 → state (2 * 1) x 0 = true) ∧
    (∀ x y : ℤ, 2 * 1 + 1 ≤ x.natAbs + y.natAbs → state (2 * 1) x y = false) := by
  constructor
  · intro x hx
    show state 2 x 0 = true
    rw [s2]
    exact decide_eq_true (by omega)
  · intro x y h
    show state 2 x y = false
    rw [s2]
    exact decide_eq_false (by omega)

theorem invE : ∀ t : ℕ, 1 ≤ t →
    ((∀ x : ℤ, x.natAbs ≤ 2 * t → state (2 * t) x 0 = true) ∧
    (∀ x y : ℤ, 2 * t + 1 ≤ x.natAbs + y.natAbs → state (2 * t) x y = false)) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact base2
  | succ t ht ih =>
    have hO := stepEO (2 * t) (by omega) ih.1 ih.2
    exact stepOE (2 * t + 1) (by omega) hO.1 hO.2

theorem axE (t : ℕ) (ht : 1 ≤ t) (x : ℤ) : state (2 * t) x 0 = decide (x.natAbs ≤ 2 * t) := by
  by_cases h : x.natAbs ≤ 2 * t
  · rw [(invE t ht).1 x h, decide_eq_true h]
  · rw [(invE t ht).2 x 0 (by omega), decide_eq_false h]

theorem axO (t : ℕ) (ht : 1 ≤ t) (x : ℤ) :
    state (2 * t + 1) x 0 = decide (2 * t + 1 + 1 ≤ x.natAbs) := by
  have hO := stepEO (2 * t) (by omega) (invE t ht).1 (invE t ht).2
  by_cases h : 2 * t + 1 + 1 ≤ x.natAbs
  · rw [hO.2 x 0 (by omega), decide_eq_true h]
  · rw [hO.1 x (by omega), decide_eq_false h]

theorem ax0 (x : ℤ) : state 0 x 0 = decide (x.natAbs = 0) := by
  show decide (x = 0 ∧ (0 : ℤ) = 0) = decide (x.natAbs = 0)
  exact decide_eq_decide.mpr (by omega)

theorem ax1 (x : ℤ) : state 1 x 0 = decide (¬ (x.natAbs = 1)) := by
  rw [s1]
  exact decide_eq_decide.mpr (by omega)

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ x : ℤ, state n x 0 = decide (p x.natAbs))
    (hR : ∀ j i : ℕ, j + i = n → (p j ↔ R i)) :
    (a n : ℤ) = ∑ i ∈ Finset.range (n + 1), (if R i then (2 : ℤ) ^ i else 0) := by
  have hr := Finset.sum_range_reflect (fun i => if R i then (2 : ℤ) ^ i else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  rw [h, show (j : ℤ).natAbs = j by omega, toNat_decide_mul]
  exact if_congr (hR j (n - j) (by omega)) rfl rfl

def G : ℕ → ℤ
  | 0 => 0
  | M + 1 => G M + 2 ^ M

theorem lowS (t : ℕ) : ∀ N : ℕ, N ≤ t + 1 →
    ∑ k ∈ Finset.range N, (if k ≤ t then (2 : ℤ) ^ k else 0) = G N := by
  intro N
  induction N with
  | zero => intro _; rfl
  | succ N ih =>
    intro h
    rw [Finset.sum_range_succ, ih (by omega), if_pos (by omega)]
    rfl

theorem low (t : ℕ) : ∀ M : ℕ,
    ∑ k ∈ Finset.range (t + 1 + M), (if k ≤ t then (2 : ℤ) ^ k else 0) = G (t + 1) := by
  intro M
  induction M with
  | zero => exact lowS t (t + 1) (le_refl _)
  | succ M ih =>
    rw [show t + 1 + (M + 1) = (t + 1 + M) + 1 from rfl, Finset.sum_range_succ, ih,
      if_neg (by omega), add_zero]

theorem high (T : ℕ) : ∀ M : ℕ,
    ∑ k ∈ Finset.range (T + M), (if T ≤ k then (2 : ℤ) ^ k else 0) = 2 ^ T * G M := by
  intro M
  induction M with
  | zero =>
    rw [show T + 0 = T from rfl, Finset.sum_eq_zero (fun k hk => if_neg (by
      have := Finset.mem_range.mp hk
      omega))]
    exact (mul_zero _).symm
  | succ M ih =>
    rw [show T + (M + 1) = (T + M) + 1 from rfl, Finset.sum_range_succ, ih,
      if_pos (by omega), show G (M + 1) = G M + 2 ^ M from rfl, pow_add]
    ring

theorem GC : ∀ M : ℕ, G M + 1 = 2 ^ M := by
  intro M
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [show G (M + 1) = G M + 2 ^ M from rfl, pow_succ]
    linarith

theorem aE (t : ℕ) (ht : 1 ≤ t) : (a (2 * t) : ℤ) = G (2 * t + 1) := by
  rw [a_of (2 * t) (fun j => j ≤ 2 * t) (fun i => i ≤ 2 * t) (axE t ht) (by intro j i h; omega)]
  exact low (2 * t) 0

theorem aO (t : ℕ) (ht : 1 ≤ t) : (a (2 * t + 1) : ℤ) = 0 := by
  rw [a_of (2 * t + 1) (fun j => 2 * t + 1 + 1 ≤ j) (fun i => i + 1 ≤ 0) (axO t ht)
    (by intro j i h; omega)]
  exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))

theorem a0 : (a 0 : ℤ) = 1 := by
  rw [a_of 0 (fun j => j = 0) (fun i => i = 0) ax0 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a1 : (a 1 : ℤ) = 2 := by
  rw [a_of 1 (fun j => ¬ (j = 1)) (fun i => i = 1) ax1 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem b_of (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : ∀ x : ℤ, state n x 0 = decide (p x.natAbs))
    (hR : ∀ j i : ℕ, j + i = n → (p i ↔ R i)) :
    (a282413 n : ℤ) = ∑ i ∈ Finset.range (n + 1), (if R i then (2 : ℤ) ^ i else 0) := by
  have hr := Finset.sum_range_reflect (fun i => if R i then (2 : ℤ) ^ i else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a282413
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  rw [h, show ((j : ℤ) - (n : ℤ)).natAbs = n - j by omega, toNat_decide_mul]
  exact if_congr (hR j (n - j) (by omega)) rfl rfl

theorem aEb (t : ℕ) (ht : 1 ≤ t) : (a282413 (2 * t) : ℤ) = G (2 * t + 1) := by
  rw [b_of (2 * t) (fun j => j ≤ 2 * t) (fun i => i ≤ 2 * t) (axE t ht) (by intro j i h; omega)]
  exact low (2 * t) 0

theorem aOb (t : ℕ) (ht : 1 ≤ t) : (a282413 (2 * t + 1) : ℤ) = 0 := by
  rw [b_of (2 * t + 1) (fun j => 2 * t + 1 + 1 ≤ j) (fun i => i + 1 ≤ 0) (axO t ht)
    (by intro j i h; omega)]
  exact Finset.sum_eq_zero (fun i _ => if_neg (by omega))

theorem a0b : (a282413 0 : ℤ) = 1 := by
  rw [b_of 0 (fun j => j = 0) (fun i => i = 0) ax0 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a1b : (a282413 1 : ℤ) = 1 := by
  rw [b_of 1 (fun j => ¬ (j = 1)) (fun i => i = 0) ax1 (by intro j i h; omega)]
  norm_num [Finset.sum_range_succ]

theorem a2 : (a 2 : ℤ) = 7 := by
  rw [show (2 : ℕ) = 2 * 1 by norm_num, aE 1 (by norm_num)]
  norm_num [G]

theorem a3 : (a 3 : ℤ) = 0 := by
  rw [show (3 : ℕ) = 2 * 1 + 1 by norm_num, aO 1 (by norm_num)]

theorem a4 : (a 4 : ℤ) = 31 := by
  rw [show (4 : ℕ) = 2 * 2 by norm_num, aE 2 (by norm_num)]
  norm_num [G]

theorem a5 : (a 5 : ℤ) = 0 := by
  rw [show (5 : ℕ) = 2 * 2 + 1 by norm_num, aO 2 (by norm_num)]

theorem rec6 (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  rcases Nat.even_or_odd' n with ⟨i, hi | hi⟩
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * (s + 2) := ⟨i - 2, by omega⟩
    have h1 := GC (2 * s + 1)
    have h3 := GC (2 * s + 3)
    have h5 := GC (2 * s + 5)
    rw [show 2 * (s + 2) - 2 = 2 * (s + 1) by omega, show 2 * (s + 2) - 4 = 2 * s by omega,
      aE (s + 2) (by omega), aE (s + 1) (by omega), aE s (by omega),
      show 2 * (s + 2) + 1 = 2 * s + 5 by omega, show 2 * (s + 1) + 1 = 2 * s + 3 by omega]
    linear_combination h5 - 5 * h3 + 4 * h1
  · obtain ⟨s, rfl⟩ : ∃ s, n = 2 * (s + 2) + 1 := ⟨i - 2, by omega⟩
    rw [show 2 * (s + 2) + 1 - 2 = 2 * (s + 1) + 1 by omega,
      show 2 * (s + 2) + 1 - 4 = 2 * s + 1 by omega, aO (s + 2) (by omega),
      aO (s + 1) (by omega), aO s (by omega)]
    norm_num

def CF (n : ℕ) : Prop :=
    (a n : ℤ) - 5 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
        + 4 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      = (if n = 0 then 1 else 0) + 2 * (if n = 1 then 1 else 0) + 2 * (if n = 2 then 1 else 0) - 10 * (if n = 3 then 1 else 0) + 8 * (if n = 5 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 8 * X ^ 5 := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X))
      = PowerSeries.mk (fun n => (a n : ℤ)) - (5 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + (4 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 8 * X ^ 5 : ℤ⟦X⟧)
      = 1 + (2 : ℕ) • X + (2 : ℕ) • X ^ 2 - (10 : ℕ) • X ^ 3 + (8 : ℕ) • X ^ 5 := by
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
  norm_num [a0]

theorem cf1 : CF 1 := by
  unfold CF
  norm_num [a1]

theorem cf2 : CF 2 := by
  unfold CF
  norm_num [a0, a2]

theorem cf3 : CF 3 := by
  unfold CF
  norm_num [a1, a3]

theorem cf4 : CF 4 := by
  unfold CF
  norm_num [a0, a2, a4]

theorem cf5 : CF 5 := by
  unfold CF
  norm_num [a1, a3, a5]

theorem cf_ge (n : ℕ) (hn : 6 ≤ n) : CF n := by
  unfold CF
  have h := rec6 n (by omega)
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega), if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega), if_neg (show ¬ n = 5 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n)
    with h | h | h | h | h | h | h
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
  · exact cf_ge n h

theorem evenC (n : ℕ) (hn : 1 < n) (he : n % 2 = 0) : (a n : ℤ) = 2 ^ (n + 1) - 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
  have h := GC (2 * t + 1)
  rw [aE t (by omega)]
  linarith

theorem oddC (n : ℕ) (hn : 1 < n) (ho : n % 2 = 1) : a n = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
  have h := aO t (by omega)
  exact_mod_cast h

theorem main' : 
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℤ) = 2 ^ (n + 1) - 1) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 0) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) *
      ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 2 * X + 2 * X ^ 2 - 10 * X ^ 3 + 8 * X ^ 5 ∧
    (∀ n : ℕ, 2 ≤ n → a n = a282413 n)
    := by
  refine ⟨evenC, oddC, fun n hn => rec6 n hn, gf_lemma cf_all, ?_⟩
  intro n hn
  have h : (a n : ℤ) = (a282413 n : ℤ) := by
    rcases Nat.even_or_odd' n with ⟨t, ht | ht⟩
    · subst ht
      rw [aE t (by omega), aEb t (by omega)]
    · subst ht
      rw [aO t (by omega), aOb t (by omega)]
  exact_mod_cast h

end OMA.OEISA282414C2

theorem OMA.solution : type_of% @OMA.S_oeis_a282414_c2.main := by
  exact OMA.OEISA282414C2.main'
