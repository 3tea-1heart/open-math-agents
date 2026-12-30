import OMAStatements.S_oeis_a281146_c2
import Mathlib

namespace OMA.OEISA281146C2

open OMA.S_oeis_a281146_c2

open OMA.S_oeis_a281146_c2

open PowerSeries

def tt (c l r d u : Bool) : Bool :=
  Nat.testBit 515 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem tt_eq : ∀ c l r d u : Bool, tt c l r d u =
    ((!l && (!r && (!d && !u))) || (c && (l && (r && (d && u))))) := by
  intro c l r d u
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

theorem tt_dec (A B C D E : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] :
    tt (decide A) (decide B) (decide C) (decide D) (decide E) = decide
      ((¬ B ∧ (¬ C ∧ (¬ D ∧ ¬ E))) ∨ (A ∧ (B ∧ (C ∧ (D ∧ E))))) := by
  simp only [tt_eq, Bool.decide_or, Bool.decide_and, decide_not]

theorem tt_ax1 : ∀ c a b : Bool, tt c b a b b = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_ax2 : ∀ c a b : Bool, tt c b b a b = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_ax3 : ∀ c a b : Bool, tt c b b b a = tt c a b b b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off1 : ∀ c a b : Bool, tt c a b b a = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off2 : ∀ c a b : Bool, tt c b a a b = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

theorem tt_off3 : ∀ c a b : Bool, tt c b a b a = tt c a b a b := by
  intro c a b
  cases c <;> cases a <;> cases b <;> rfl

def stp (s : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
  tt (s x y) (s (x - 1) y) (s (x + 1) y) (s x (y - 1)) (s x (y + 1))

theorem radial_b (f g : ℕ → Bool) (h0 : tt (f 0) (f 1) (f 1) (f 1) (f 1) = g 0)
    (hax : ∀ d : ℕ, tt (f (d + 1)) (f d) (f (d + 2)) (f (d + 2)) (f (d + 2)) = g (d + 1))
    (hoff : ∀ d : ℕ,
      tt (f (d + 2)) (f (d + 1)) (f (d + 3)) (f (d + 1)) (f (d + 3)) = g (d + 2)) :
    stp (fun x y => f (x.natAbs + y.natAbs)) = fun x y => g (x.natAbs + y.natAbs) := by
  funext x y
  show tt (f (x.natAbs + y.natAbs)) (f ((x - 1).natAbs + y.natAbs))
    (f ((x + 1).natAbs + y.natAbs)) (f (x.natAbs + (y - 1).natAbs))
    (f (x.natAbs + (y + 1).natAbs)) = g (x.natAbs + y.natAbs)
  rcases lt_trichotomy x 0 with hx | hx | hx <;> rcases lt_trichotomy y 0 with hy | hy | hy
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 3 by omega,
      show (x + 1).natAbs + y.natAbs = d + 1 by omega,
      show x.natAbs + (y - 1).natAbs = d + 3 by omega,
      show x.natAbs + (y + 1).natAbs = d + 1 by omega,
      tt_off3]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega,
      tt_ax1]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 3 by omega,
      show (x + 1).natAbs + y.natAbs = d + 1 by omega,
      show x.natAbs + (y - 1).natAbs = d + 1 by omega,
      show x.natAbs + (y + 1).natAbs = d + 3 by omega,
      tt_off2]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d by omega,
      tt_ax3]
    exact hax d
  · rw [show x.natAbs + y.natAbs = 0 by omega, show (x - 1).natAbs + y.natAbs = 1 by omega,
      show (x + 1).natAbs + y.natAbs = 1 by omega, show x.natAbs + (y - 1).natAbs = 1 by omega,
      show x.natAbs + (y + 1).natAbs = 1 by omega]
    exact h0
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 2 by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega,
      tt_ax2]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 1 by omega,
      show (x + 1).natAbs + y.natAbs = d + 3 by omega,
      show x.natAbs + (y - 1).natAbs = d + 3 by omega,
      show x.natAbs + (y + 1).natAbs = d + 1 by omega,
      tt_off1]
    exact hoff d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 1 :=
      ⟨x.natAbs + y.natAbs - 1, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d by omega,
      show (x + 1).natAbs + y.natAbs = d + 2 by omega,
      show x.natAbs + (y - 1).natAbs = d + 2 by omega,
      show x.natAbs + (y + 1).natAbs = d + 2 by omega]
    exact hax d
  · obtain ⟨d, hd⟩ : ∃ d, x.natAbs + y.natAbs = d + 2 :=
      ⟨x.natAbs + y.natAbs - 2, by omega⟩
    rw [hd,
      show (x - 1).natAbs + y.natAbs = d + 1 by omega,
      show (x + 1).natAbs + y.natAbs = d + 3 by omega,
      show x.natAbs + (y - 1).natAbs = d + 1 by omega,
      show x.natAbs + (y + 1).natAbs = d + 3 by omega]
    exact hoff d

theorem radial (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h0 :
      ((¬ p 1 ∧ (¬ p 1 ∧ (¬ p 1 ∧ ¬ p 1))) ∨ (p 0 ∧ (p 1 ∧ (p 1 ∧ (p 1 ∧ p 1))))) ↔ q 0)
    (hax : ∀ d : ℕ,
      ((¬ p d ∧ (¬ p (d + 2) ∧ (¬ p (d + 2) ∧ ¬ p (d + 2)))) ∨ (p (d + 1) ∧ (p d ∧ (p (d + 2) ∧
        (p (d + 2) ∧ p (d + 2)))))) ↔ q (d + 1))
    (hoff : ∀ d : ℕ,
      ((¬ p (d + 1) ∧ (¬ p (d + 3) ∧ (¬ p (d + 1) ∧ ¬ p (d + 3)))) ∨ (p (d + 2) ∧ (p (d + 1) ∧ (p
        (d + 3) ∧ (p (d + 1) ∧ p (d + 3)))))) ↔ q (d + 2)) :
    stp (fun x y => decide (p (x.natAbs + y.natAbs))) =
      fun x y => decide (q (x.natAbs + y.natAbs)) :=
  radial_b (fun d => decide (p d)) (fun d => decide (q d))
    (by rw [tt_dec]; exact decide_eq_decide.mpr h0)
    (fun d => by rw [tt_dec]; exact decide_eq_decide.mpr (hax d))
    (fun d => by rw [tt_dec]; exact decide_eq_decide.mpr (hoff d))

theorem state_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  rfl

theorem s0 : state 0 = fun x y => decide (x.natAbs + y.natAbs = 0) := by
  funext x y
  show decide (x = 0 ∧ y = 0) = decide (x.natAbs + y.natAbs = 0)
  exact decide_eq_decide.mpr (by omega)

theorem T01 : stp (fun x y => decide (x.natAbs + y.natAbs = 0)) =
    fun x y => decide (¬ (x.natAbs + y.natAbs = 1)) :=
  radial (fun d => d = 0) (fun d => ¬ (d = 1)) (by omega) (by intro d; omega)
    (by intro d; omega)

theorem T12 : stp (fun x y => decide (¬ (x.natAbs + y.natAbs = 1))) =
    fun x y => decide (2 < x.natAbs + y.natAbs ∨
      ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ 2)) :=
  radial (fun d => ¬ (d = 1)) (fun d => 2 < d ∨ (d % 2 = 0 ∧ d + 2 ≤ 2)) (by omega)
    (by intro d; omega) (by intro d; omega)

theorem Tgen (n : ℕ) (hn : 2 ≤ n) :
    stp (fun x y => decide (n < x.natAbs + y.natAbs ∨
      ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ n))) =
    fun x y => decide (n + 1 < x.natAbs + y.natAbs ∨
      ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ n + 1)) :=
  radial (fun d => n < d ∨ (d % 2 = 0 ∧ d + 2 ≤ n))
    (fun d => n + 1 < d ∨ (d % 2 = 0 ∧ d + 2 ≤ n + 1)) (by omega) (by intro d; omega)
    (by intro d; omega)

theorem s1 : state 1 = fun x y => decide (¬ (x.natAbs + y.natAbs = 1)) := by
  have h : state 1 = stp (state 0) := state_succ 0
  rw [h, s0, T01]

theorem s2 : state 2 = fun x y => decide (2 < x.natAbs + y.natAbs ∨
    ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ 2)) := by
  have h : state 2 = stp (state 1) := state_succ 1
  rw [h, s1, T12]

theorem st_gen : ∀ n : ℕ, 2 ≤ n → state n = fun x y => decide (n < x.natAbs + y.natAbs ∨
    ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact s2
  | succ n hn ih =>
    rw [state_succ, ih]
    exact Tgen n hn

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of_state (n : ℕ) (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] (R : ℕ → Prop)
    [DecidablePred R] (h : state n = fun x y => decide (P x y))
    (hR : ∀ j : ℕ, j ≤ n → (P (j : ℤ) 0 ↔ R j)) :
    a n = ∑ j ∈ Finset.range (n + 1), (if R j then (10 : ℤ) ^ (n - j) else 0) := by
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  show ((decide (P (j : ℤ) 0)).toNat : ℤ) * 10 ^ (n - j) = _
  rw [toNat_decide_mul]
  exact if_congr (hR j (by have := Finset.mem_range.mp hj; omega)) rfl rfl

def S (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), (if j % 2 = 0 ∧ j + 2 ≤ n then (10 : ℤ) ^ (n - j) else 0)

theorem a_eq_S (n : ℕ) (hn : 2 ≤ n) : a n = S n :=
  a_of_state n (fun x y => n < x.natAbs + y.natAbs ∨
      ((x.natAbs + y.natAbs) % 2 = 0 ∧ x.natAbs + y.natAbs + 2 ≤ n))
    (fun j => j % 2 = 0 ∧ j + 2 ≤ n) (st_gen n hn) (by intro j hj; omega)

theorem shift2 (f : ℕ → ℤ) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 2), f j =
      ∑ j ∈ Finset.range m, f (j + 1 + 1) + f (0 + 1) + f 0 := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ']

theorem S_step (n : ℕ) : S (n + 2) = S n + 10 ^ (n + 2) := by
  unfold S
  rw [show n + 2 + 1 = (n + 1) + 2 from rfl, shift2]
  have h2 : ∀ j ∈ Finset.range (n + 1),
      (if (j + 1 + 1) % 2 = 0 ∧ j + 1 + 1 + 2 ≤ n + 2 then (10 : ℤ) ^ (n + 2 - (j + 1 + 1))
        else 0) = (if j % 2 = 0 ∧ j + 2 ≤ n then (10 : ℤ) ^ (n - j) else 0) := by
    intro j _
    rw [show n + 2 - (j + 1 + 1) = n - j by omega]
    exact if_congr (by omega) rfl rfl
  rw [Finset.sum_congr rfl h2]
  simp

theorem a_step (n : ℕ) (hn : 2 ≤ n) : a (n + 2) = a n + 10 ^ (n + 2) := by
  rw [a_eq_S (n + 2) (by omega), a_eq_S n hn, S_step]

theorem a0 : a 0 = 1 := by
  rw [a_of_state 0 (fun x y => x.natAbs + y.natAbs = 0) (fun j => j = 0) s0
    (by intro j hj; omega)]
  simp

theorem a1 : a 1 = 10 := by
  rw [a_of_state 1 (fun x y => ¬ (x.natAbs + y.natAbs = 1)) (fun j => ¬ (j = 1)) s1
    (by intro j hj; omega)]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 100 := by
  rw [a_eq_S 2 (by omega)]
  norm_num [S, Finset.sum_range_succ]

theorem a3 : a 3 = 1000 := by
  rw [a_eq_S 3 (by omega)]
  norm_num [S, Finset.sum_range_succ]

theorem a4 : a 4 = 10100 := by
  rw [a_eq_S 4 (by omega)]
  norm_num [S, Finset.sum_range_succ]

theorem rec5 (n : ℕ) (hn : 4 < n) : a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  have h1 := a_step (m + 3) (by omega)
  have h2 := a_step (m + 2) (by omega)
  rw [show m + 5 - 1 = m + 2 + 2 by omega, show m + 5 - 2 = m + 3 by omega,
    show m + 5 - 3 = m + 2 by omega, show m + 5 = m + 3 + 2 by omega, h1, h2]
  ring

theorem cf : ∀ k : ℕ, 99 * a (2 * k + 2) = 100 * (10 ^ (2 * k + 2) - 1) ∧
    99 * a (2 * k + 3) = 100 * (10 ^ (2 * k + 3) - 10) := by
  intro k
  induction k with
  | zero =>
    constructor
    · show 99 * a 2 = _
      rw [a2]
      norm_num
    · show 99 * a 3 = _
      rw [a3]
      norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 := a_step (2 * k + 2) (by omega)
    have e2 := a_step (2 * k + 3) (by omega)
    constructor
    · rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, e1]
      linear_combination h1
    · rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 2 by ring, e2]
      linear_combination h2

theorem gf_lemma
    (h : ∀ n : ℕ, a n - 10 * (if 1 ≤ n then a (n - 1) else 0) - (if 2 ≤ n then a (n - 2) else 0)
        + 10 * (if 3 ≤ n then a (n - 3) else 0)
      = (if n = 0 then 1 else 0) - (if n = 2 then 1 else 0) + 100 * (if n = 4 then 1 else 0)) :
    PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ) := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X))
      = PowerSeries.mk a - (10 : ℕ) • (PowerSeries.mk a * X ^ 1) - PowerSeries.mk a * X ^ 2
        + (10 : ℕ) • (PowerSeries.mk a * X ^ 3) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ) = 1 - X ^ 2 + (100 : ℕ) • X ^ 4 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X_pow, nsmul_eq_mul, Nat.cast_ofNat]
  linarith [h n]

theorem main' : 
    (∀ n : ℕ, 1 < n → n % 2 = 0 → (a n : ℚ) = 100 * (10 ^ n - 1) / 99) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → (a n : ℚ) = 100 * (10 ^ n - 10) / 99) ∧
    (∀ n : ℕ, 4 < n → a n = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      (1 - X ^ 2 + 100 * X ^ 4 : PowerSeries ℤ))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn he
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
    have h := (cf k).1
    have hq : (99 : ℚ) * (a (2 * k + 2) : ℚ) = 100 * (10 ^ (2 * k + 2) - 1) := by
      exact_mod_cast h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn ho
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
    have h := (cf k).2
    have hq : (99 : ℚ) * (a (2 * k + 3) : ℚ) = 100 * (10 ^ (2 * k + 3) - 10) := by
      exact_mod_cast h
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn
    exact rec5 n hn
  · apply gf_lemma
    intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n) with h | h | h | h | h | h
    · subst h
      norm_num [a0]
    · subst h
      norm_num [a0, a1]
    · subst h
      norm_num [a0, a1, a2]
    · subst h
      norm_num [a0, a1, a2, a3]
    · subst h
      norm_num [a1, a2, a3, a4]
    · have h5 := rec5 n (by omega)
      split_ifs <;> omega

end OMA.OEISA281146C2

theorem OMA.solution : type_of% @OMA.S_oeis_a281146_c2.main := by
  exact OMA.OEISA281146C2.main'
