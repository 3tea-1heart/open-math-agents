import OMAStatements.S_oeis_a287190_c2
import Mathlib

namespace OMA.OEISA287190C2

open OMA.S_oeis_a287190_c2

open OMA.S_oeis_a287190_c2

open PowerSeries

def tt (c l r d u : Bool) : Bool :=
  Nat.testBit 253 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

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

theorem radial_t (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h0 : tt (decide (p 0)) (decide (p 1)) (decide (p 1)) (decide (p 1)) (decide (p 1)) =
      decide (q 0))
    (hax : ∀ d : ℕ, tt (decide (p (d + 1))) (decide (p d)) (decide (p (d + 2)))
      (decide (p (d + 2))) (decide (p (d + 2))) = decide (q (d + 1)))
    (hoff : ∀ d : ℕ, tt (decide (p (d + 2))) (decide (p (d + 1))) (decide (p (d + 3)))
      (decide (p (d + 1))) (decide (p (d + 3))) = decide (q (d + 2))) :
    stp (fun x y => decide (p (x.natAbs + y.natAbs))) =
      fun x y => decide (q (x.natAbs + y.natAbs)) :=
  radial_b (fun d => decide (p d)) (fun d => decide (q d)) h0 hax hoff

theorem state_succ (n : ℕ) : state 253 (n + 1) = stp (state 253 n) := by
  funext x y
  rfl

theorem s0 : state 253 0 = fun x y => decide (x.natAbs + y.natAbs = 0) := by
  funext x y
  show decide (x = 0 ∧ y = 0) = decide (x.natAbs + y.natAbs = 0)
  exact decide_eq_decide.mpr (by omega)

theorem T01 :
    stp (fun x y => decide (x.natAbs + y.natAbs = 0)) =
      fun x y => decide (1 ≤ x.natAbs + y.natAbs) :=
  radial_t (fun d => d = 0) (fun d => 1 ≤ d)
    (by
      by_cases h0 : 0 = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 1 ≤ 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 1 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 2 = 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 1 ≤ d + 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d + 1 = 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 2 = 0 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 3 = 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 1 ≤ d + 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem T12 :
    stp (fun x y => decide (1 ≤ x.natAbs + y.natAbs)) =
      fun x y => decide (x.natAbs + y.natAbs = 1) :=
  radial_t (fun d => 1 ≤ d) (fun d => d = 1)
    (by
      by_cases h0 : 1 ≤ 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 ≤ 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 0 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 1 ≤ d <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 ≤ d + 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 1 ≤ d + 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : d + 1 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 1 ≤ d + 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 ≤ d + 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 1 ≤ d + 3 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : d + 2 = 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem T23 :
    stp (fun x y => decide (x.natAbs + y.natAbs = 1)) =
      fun x y => decide (2 ≤ x.natAbs + y.natAbs) :=
  radial_t (fun d => d = 1) (fun d => 2 ≤ d)
    (by
      by_cases h0 : 0 = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 1 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 2 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d + 1 = 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 2 = 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 3 = 1 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem Toe :
    stp (fun x y => decide (2 ≤ x.natAbs + y.natAbs)) =
      fun x y => decide (x.natAbs + y.natAbs ≤ 2) :=
  radial_t (fun d => 2 ≤ d) (fun d => d ≤ 2)
    (by
      by_cases h0 : 2 ≤ 0 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 0 ≤ 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 2 ≤ d <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : d + 1 ≤ 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ d + 3 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : d + 2 ≤ 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem Teo :
    stp (fun x y => decide (x.natAbs + y.natAbs ≤ 2)) =
      fun x y => decide (2 ≤ x.natAbs + y.natAbs) :=
  radial_t (fun d => d ≤ 2) (fun d => 2 ≤ d)
    (by
      by_cases h0 : 0 ≤ 2 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : 1 ≤ 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : 2 ≤ 0 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d ≤ 2 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 1 ≤ 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 2 ≤ 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 1 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))
    (by
      intro d
      by_cases h0 : d + 1 ≤ 2 <;>
        (first | rw [decide_eq_true h0] | rw [decide_eq_false h0]) <;>
      by_cases h1 : d + 2 ≤ 2 <;>
        (first | rw [decide_eq_true h1] | rw [decide_eq_false h1]) <;>
      by_cases h2 : d + 3 ≤ 2 <;>
        (first | rw [decide_eq_true h2] | rw [decide_eq_false h2]) <;>
      by_cases h3 : 2 ≤ d + 2 <;>
        (first | rw [decide_eq_true h3] | rw [decide_eq_false h3]) <;>
      first | rfl | (exfalso; omega))

theorem s1 : state 253 1 = fun x y => decide (1 ≤ x.natAbs + y.natAbs) := by
  have h : state 253 1 = stp (state 253 0) := state_succ 0
  rw [h, s0, T01]

theorem s2 : state 253 2 = fun x y => decide (x.natAbs + y.natAbs = 1) := by
  have h : state 253 2 = stp (state 253 1) := state_succ 1
  rw [h, s1, T12]

theorem s3 : state 253 3 = fun x y => decide (2 ≤ x.natAbs + y.natAbs) := by
  have h : state 253 3 = stp (state 253 2) := state_succ 2
  rw [h, s2, T23]

theorem s4 : state 253 4 = fun x y => decide (x.natAbs + y.natAbs ≤ 2) := by
  have h : state 253 4 = stp (state 253 3) := state_succ 3
  rw [h, s3, Toe]

theorem st_gen : ∀ k : ℕ, (state 253 (2 * k + 3) = fun x y => decide (2 ≤ x.natAbs + y.natAbs)) ∧
    (state 253 (2 * k + 4) = fun x y => decide (x.natAbs + y.natAbs ≤ 2)) := by
  intro k
  induction k with
  | zero => exact ⟨s3, s4⟩
  | succ k ih =>
    have h1 : state 253 (2 * (k + 1) + 3) = stp (state 253 (2 * k + 4)) := by
      rw [show 2 * (k + 1) + 3 = 2 * k + 4 + 1 by omega]
      exact state_succ (2 * k + 4)
    have h1' : state 253 (2 * (k + 1) + 3) = fun x y => decide (2 ≤ x.natAbs + y.natAbs) := by
      rw [h1, ih.2, Teo]
    have h2 : state 253 (2 * (k + 1) + 4) = stp (state 253 (2 * (k + 1) + 3)) := by
      rw [show 2 * (k + 1) + 4 = 2 * (k + 1) + 3 + 1 by omega]
      exact state_succ (2 * (k + 1) + 3)
    exact ⟨h1', by rw [h2, h1', Toe]⟩

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of_state (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : state 253 n = fun x y => decide (p (x.natAbs + y.natAbs)))
    (hR : ∀ i : ℕ, i ≤ n → (p (2 * (n - i)) ↔ R i)) :
    a n = ∑ i ∈ Finset.range (n + 1), (if R i then (10 : ℤ) ^ (n - i) else 0) := by
  unfold a digits
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by
    have := Finset.mem_range.mp hi
    omega
  show ((decide (p (((i : ℤ) - n).natAbs + ((i : ℤ) - n).natAbs))).toNat : ℤ) * 10 ^ (n - i)
    = _
  rw [show ((i : ℤ) - n).natAbs + ((i : ℤ) - n).natAbs = 2 * (n - i) by omega,
    toNat_decide_mul]
  exact if_congr (hR i hi') rfl rfl

theorem a_cast (n : ℕ) (p : ℕ → Prop) [DecidablePred p] (R : ℕ → Prop) [DecidablePred R]
    (h : state 253 n = fun x y => decide (p (x.natAbs + y.natAbs)))
    (hR : ∀ i : ℕ, i ≤ n → (p (2 * (n - i)) ↔ R i)) :
    ∃ s : ℕ, s = (∑ i ∈ Finset.range (n + 1), (if R i then 10 ^ (n - i) else 0)) ∧
      a n = (s : ℤ) :=
  ⟨_, rfl, by rw [a_of_state n p R h hR]; simp⟩

def TT (n j : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (if j ≤ i then 10 ^ (n - i) else 0)

theorem TT_eq : ∀ n j : ℕ, j ≤ n + 1 → 9 * TT n j + 1 = 10 ^ (n + 1 - j) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    unfold TT
    rw [Finset.sum_range_one]
    rcases (by omega : j = 0 ∨ j = 1) with h | h <;> subst h <;> simp
  | succ n ih =>
    intro j hj
    by_cases hj' : j = n + 2
    · subst hj'
      have h0 : TT (n + 1) (n + 2) = 0 := by
        unfold TT
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        exact if_neg (by omega)
      have e : 10 ^ (n + 1 + 1 - (n + 2)) = 1 := by
        rw [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
      omega
    · have hstep : TT (n + 1) j = 10 * TT n j + 1 := by
        unfold TT
        rw [Finset.sum_range_succ, if_pos (show j ≤ n + 1 by omega), Nat.sub_self, pow_zero,
          Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases h : j ≤ i
        · rw [if_pos h, if_pos h, show n + 1 - i = (n - i) + 1 by omega, pow_succ]
          ring
        · simp [h]
      have h1 := ih j (by omega)
      have e : 10 ^ (n + 1 + 1 - j) = 10 ^ (n + 1 - j) * 10 := by
        rw [show n + 1 + 1 - j = (n + 1 - j) + 1 by omega, pow_succ]
      omega

theorem sum_lt (n j : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (if i < j then 10 ^ (n - i) else 0)) + TT n j = TT n 0 := by
  unfold TT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem a_odd (m : ℕ) : 9 * a (2 * m + 3) + 10 = 10 ^ (2 * m + 4) := by
  obtain ⟨s, hs, ha⟩ := a_cast (2 * m + 3) (fun d => 2 ≤ d) (fun i => i < 2 * m + 3)
    (st_gen m).1 (by intro i hi; omega)
  have h1 := sum_lt (2 * m + 3) (2 * m + 3)
  have h2 := TT_eq (2 * m + 3) (2 * m + 3) (by omega)
  have h3 := TT_eq (2 * m + 3) 0 (by omega)
  rw [show 2 * m + 3 + 1 - (2 * m + 3) = 1 by omega, pow_one] at h2
  rw [show 2 * m + 3 + 1 - 0 = 2 * m + 4 by omega] at h3
  rw [← hs] at h1
  have hn : 9 * s + 10 = 10 ^ (2 * m + 4) := by omega
  rw [ha]
  exact_mod_cast hn

theorem a_even (m : ℕ) : a (2 * m + 4) = 11 := by
  obtain ⟨s, hs, ha⟩ := a_cast (2 * m + 4) (fun d => d ≤ 2) (fun i => 2 * m + 3 ≤ i)
    (st_gen m).2 (by intro i hi; omega)
  have hs' : s = TT (2 * m + 4) (2 * m + 3) := hs
  have h2 := TT_eq (2 * m + 4) (2 * m + 3) (by omega)
  rw [show 2 * m + 4 + 1 - (2 * m + 3) = 2 by omega] at h2
  norm_num at h2
  have hn : s = 11 := by omega
  rw [ha, hn]
  norm_num

theorem a0 : a 0 = 1 := by
  rw [a_of_state 0 (fun d => d = 0) (fun i => i = 0) s0 (by intro i hi; omega)]
  simp

theorem a1 : a 1 = 10 := by
  rw [a_of_state 1 (fun d => 1 ≤ d) (fun i => i = 0) s1 (by intro i hi; omega)]
  norm_num [Finset.sum_range_succ]

theorem a2 : a 2 = 0 := by
  rw [a_of_state 2 (fun d => d = 1) (fun i => 3 ≤ i) s2 (by intro i hi; omega)]
  norm_num [Finset.sum_range_succ]

theorem a3 : a 3 = 1110 := by
  have h := a_odd 0
  norm_num at h
  linarith

theorem a4 : a 4 = 11 := a_even 0

theorem a5 : a 5 = 111110 := by
  have h := a_odd 1
  norm_num at h
  linarith

theorem a6 : a 6 = 11 := a_even 1

theorem rec7 (n : ℕ) (hn : 6 < n) : a n = 101 * a (n - 2) - 100 * a (n - 4) := by
  rcases Nat.even_or_odd' n with ⟨j, hj | hj⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 8 := ⟨j - 4, by omega⟩
    rw [show 2 * k + 8 - 2 = 2 * (k + 1) + 4 by omega, show 2 * k + 8 - 4 = 2 * k + 4 by omega,
      show 2 * k + 8 = 2 * (k + 2) + 4 by omega, a_even (k + 2), a_even (k + 1), a_even k]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 7 := ⟨j - 3, by omega⟩
    rw [show 2 * k + 7 - 2 = 2 * (k + 1) + 3 by omega, show 2 * k + 7 - 4 = 2 * k + 3 by omega,
      show 2 * k + 7 = 2 * (k + 2) + 3 by omega]
    have h1 := a_odd (k + 2)
    have h2 := a_odd (k + 1)
    have h3 := a_odd k
    apply mul_left_cancel₀ (show (9 : ℤ) ≠ 0 by norm_num)
    linear_combination h1 - 101 * h2 + 100 * h3

def CF (n : ℕ) : Prop :=
    a n - 101 * (if 2 ≤ n then a (n - 2) else 0) + 100 * (if 4 ≤ n then a (n - 4) else 0)
      = (if n = 0 then 1 else 0) + 10 * (if n = 1 then 1 else 0)
        - 101 * (if n = 2 then 1 else 0) + 100 * (if n = 3 then 1 else 0)
        + 111 * (if n = 4 then 1 else 0) - 1100 * (if n = 6 then 1 else 0)

theorem gf_lemma (h : ∀ n : ℕ, CF n) :
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 111 * X ^ 4 - 1100 * X ^ 6) := by
  have e1 : PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X))
      = PowerSeries.mk a
        - (101 : ℕ) • (PowerSeries.mk a * X ^ 2)
        + (100 : ℕ) • (PowerSeries.mk a * X ^ 4) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 111 * X ^ 4 - 1100 * X ^ 6 : ℤ⟦X⟧)
      = 1 + (10 : ℕ) • X - (101 : ℕ) • X ^ 2 + (100 : ℕ) • X ^ 3 + (111 : ℕ) • X ^ 4
        - (1100 : ℕ) • X ^ 6 := by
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

theorem cf6 : CF 6 := by
  unfold CF
  norm_num [a2, a4, a6]

theorem cf_ge (n : ℕ) (hn : 7 ≤ n) : CF n := by
  unfold CF
  have h7 := rec7 n (by omega)
  rw [if_pos (show 2 ≤ n by omega), if_pos (show 4 ≤ n by omega),
    if_neg (show ¬ n = 0 by omega), if_neg (show ¬ n = 1 by omega),
    if_neg (show ¬ n = 2 by omega), if_neg (show ¬ n = 3 by omega),
    if_neg (show ¬ n = 4 by omega), if_neg (show ¬ n = 6 by omega)]
  linarith

theorem cf_all (n : ℕ) : CF n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ 7 ≤ n)
    with h | h | h | h | h | h | h | h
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
  · exact cf_ge n h

theorem main' : 
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 10 * X) * (1 + 10 * X)) =
      1 + 10 * X - 101 * X ^ 2 + 100 * X ^ 3 + 111 * X ^ 4 - 1100 * X ^ 6) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 0 → a n = 11) ∧
    (∀ n : ℕ, 2 < n → n % 2 = 1 → (a n : ℚ) = 10 * (10 ^ n - 1) / 9) ∧
    (∀ n : ℕ, 6 < n → a n = 101 * a (n - 2) - 100 * a (n - 4))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gf_lemma cf_all
  · intro n hn he
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 4 := ⟨(n - 4) / 2, by omega⟩
    exact a_even m
  · intro n hn ho
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 3 := ⟨(n - 3) / 2, by omega⟩
    have hq : (9 : ℚ) * (a (2 * m + 3) : ℚ) + 10 = 10 ^ (2 * m + 4) := by
      exact_mod_cast a_odd m
    have e : (10 : ℚ) ^ (2 * m + 4) = 10 * 10 ^ (2 * m + 3) := by
      rw [show 2 * m + 4 = (2 * m + 3) + 1 by omega, pow_succ]
      ring
    rw [eq_div_iff (by norm_num)]
    linarith
  · intro n hn
    exact rec7 n hn

end OMA.OEISA287190C2

theorem OMA.solution : type_of% @OMA.S_oeis_a287190_c2.main := by
  exact OMA.OEISA287190C2.main'
