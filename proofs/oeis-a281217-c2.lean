import OMAStatements.S_oeis_a281217_c2
import Mathlib

namespace OMA.OEISA281217C2

open OMA.S_oeis_a281217_c2

open OMA.S_oeis_a281217_c2

open PowerSeries

def tt (c l r d u : Bool) : Bool :=
  Nat.testBit 342 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem tt_eq : ∀ c l r d u : Bool, tt c l r d u =
    ((c && (!l && (!r && (!d && !u)))) || ((!c && ((l && (!r && (!d && !u))) || ((!l && (r && (!d
      && !u))) || ((!l && (!r && (d && !u))) || (!l && (!r && (!d && u))))))) || ((!c && ((l &&
      (r && (!d && !u))) || ((l && (!r && (d && !u))) || ((l && (!r && (!d && u))) || ((!l && (r
      && (d && !u))) || ((!l && (r && (!d && u))) || (!l && (!r && (d && u))))))))) || ((!c &&
      ((l && (r && (d && !u))) || ((l && (r && (!d && u))) || ((l && (!r && (d && u))) || (!l &&
      (r && (d && u))))))) || (!c && (l && (r && (d && u)))))))) := by
  intro c l r d u
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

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

theorem tt_x : ∀ c l r d u : Bool, tt c l r d u = (c != (l || (r || (d || u)))) := by
  intro c l r d u
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

theorem tt_d (A B C D E : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] :
    tt (decide A) (decide B) (decide C) (decide D) (decide E) =
      decide ((A ∧ ¬ (B ∨ C ∨ D ∨ E)) ∨ (¬ A ∧ (B ∨ C ∨ D ∨ E))) := by
  rw [tt_x]
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> by_cases hD : D <;>
    by_cases hE : E <;> simp [hA, hB, hC, hD, hE]

theorem radial_x (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (h0 : ((p 0 ∧ ¬ p 1) ∨ (¬ p 0 ∧ p 1)) ↔ q 0)
    (hax : ∀ d : ℕ, ((p (d + 1) ∧ ¬ (p d ∨ p (d + 2))) ∨ (¬ p (d + 1) ∧ (p d ∨ p (d + 2)))) ↔
      q (d + 1))
    (hoff : ∀ d : ℕ, ((p (d + 2) ∧ ¬ (p (d + 1) ∨ p (d + 3))) ∨
      (¬ p (d + 2) ∧ (p (d + 1) ∨ p (d + 3)))) ↔ q (d + 2)) :
    stp (fun x y => decide (p (x.natAbs + y.natAbs))) =
      fun x y => decide (q (x.natAbs + y.natAbs)) :=
  radial_b (fun d => decide (p d)) (fun d => decide (q d))
    (by
      rw [tt_d]
      exact decide_eq_decide.mpr (by rw [← h0]; tauto))
    (fun d => by
      rw [tt_d]
      exact decide_eq_decide.mpr (by rw [← hax d]; tauto))
    (fun d => by
      rw [tt_d]
      exact decide_eq_decide.mpr (by rw [← hoff d]; tauto))

theorem state_succ (n : ℕ) : state (n + 1) = stp (state n) := by
  funext x y
  rfl

theorem TE (n : ℕ) (hn : n % 2 = 0) :
    stp (fun x y => decide ((x.natAbs + y.natAbs) ≤ n ∧ (x.natAbs + y.natAbs) % 4 = n % 4)) =
      fun x y => decide ((x.natAbs + y.natAbs) ≤ (n + 1) ∧ ¬ (((x.natAbs + y.natAbs) + 3) % 4 = (n + 1) % 4)) :=
  radial_x (fun d => d ≤ n ∧ d % 4 = n % 4) (fun d => d ≤ (n + 1) ∧ ¬ ((d + 3) % 4 = (n + 1) % 4))
    (by omega) (by intro d; omega) (by intro d; omega)

theorem TO (n : ℕ) (hn : n % 2 = 1) :
    stp (fun x y => decide ((x.natAbs + y.natAbs) ≤ n ∧ ¬ (((x.natAbs + y.natAbs) + 3) % 4 = n % 4))) =
      fun x y => decide ((x.natAbs + y.natAbs) ≤ (n + 1) ∧ (x.natAbs + y.natAbs) % 4 = (n + 1) % 4) :=
  radial_x (fun d => d ≤ n ∧ ¬ ((d + 3) % 4 = n % 4)) (fun d => d ≤ (n + 1) ∧ d % 4 = (n + 1) % 4)
    (by omega) (by intro d; omega) (by intro d; omega)

theorem st_all : ∀ n : ℕ,
    (n % 2 = 0 → state n = fun x y => decide ((x.natAbs + y.natAbs) ≤ n ∧ (x.natAbs + y.natAbs) % 4 = n % 4)) ∧
    (n % 2 = 1 → state n = fun x y => decide ((x.natAbs + y.natAbs) ≤ n ∧ ¬ (((x.natAbs + y.natAbs) + 3) % 4 = n % 4))) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ => ?_, fun h => absurd h (by omega)⟩
    funext x y
    show decide (x = 0 ∧ y = 0) = decide ((x.natAbs + y.natAbs) ≤ 0 ∧ (x.natAbs + y.natAbs) % 4 = 0 % 4)
    exact decide_eq_decide.mpr (by omega)
  | succ n ih =>
    constructor
    · intro h
      rw [state_succ, ih.2 (by omega)]
      exact TO n (by omega)
    · intro h
      rw [state_succ, ih.1 (by omega)]
      exact TE n (by omega)

theorem toNat_decide_mul (p : Prop) [Decidable p] (c : ℤ) :
    ((decide p).toNat : ℤ) * c = if p then c else 0 := by
  by_cases h : p <;> simp [h]

theorem a_of (n : ℕ) (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] (R : ℕ → Prop)
    [DecidablePred R] (h : state n = fun x y => decide (P x y))
    (hR : ∀ j i : ℕ, j + i = n → (P (j : ℤ) 0 ↔ R i)) :
    a n = ∑ i ∈ Finset.range (n + 1), (if R i then (2 : ℤ) ^ i else 0) := by
  have hr := Finset.sum_range_reflect (fun i => if R i then (2 : ℤ) ^ i else 0) (n + 1)
  simp only [Nat.add_sub_cancel] at hr
  rw [← hr]
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  show ((decide (P (j : ℤ) 0)).toNat : ℤ) * 2 ^ (n - j) = _
  rw [toNat_decide_mul]
  exact if_congr (hR j (n - j) (by omega)) rfl rfl

def E (N : ℕ) : ℤ := ∑ i ∈ Finset.range N, (if i % 4 = 0 then (2 : ℤ) ^ i else 0)

def O (N : ℕ) : ℤ := ∑ i ∈ Finset.range N, (if ¬ (i % 4 = 3) then (2 : ℤ) ^ i else 0)

theorem aE (n : ℕ) (hn : n % 2 = 0) : a n = E (n + 1) :=
  a_of n (fun x y => (x.natAbs + y.natAbs) ≤ n ∧ (x.natAbs + y.natAbs) % 4 = n % 4) (fun i => i % 4 = 0) ((st_all n).1 hn)
    (by intro j i hji; omega)

theorem aO (n : ℕ) (hn : n % 2 = 1) : a n = O (n + 1) :=
  a_of n (fun x y => (x.natAbs + y.natAbs) ≤ n ∧ ¬ (((x.natAbs + y.natAbs) + 3) % 4 = n % 4)) (fun i => ¬ (i % 4 = 3)) ((st_all n).2 hn)
    (by intro j i hji; omega)

theorem sum_shift4 (F : ℕ → ℤ) (N : ℕ) :
    ∑ d ∈ Finset.range (N + 4), F d = F 0 + F 1 + F 2 + F 3 + ∑ d ∈ Finset.range N, F (d + 4) := by
  induction N with
  | zero => simp [Finset.sum_range_succ]
  | succ N ih =>
    rw [show N + 1 + 4 = (N + 4) + 1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem E_shift (N : ℕ) : E (N + 4) = 16 * E N + 1 := by
  unfold E
  have f0 : (if 0 % 4 = 0 then (2 : ℤ) ^ 0 else 0) = 1 := by norm_num
  have f1 : (if 1 % 4 = 0 then (2 : ℤ) ^ 1 else 0) = 0 := by norm_num
  have f2 : (if 2 % 4 = 0 then (2 : ℤ) ^ 2 else 0) = 0 := by norm_num
  have f3 : (if 3 % 4 = 0 then (2 : ℤ) ^ 3 else 0) = 0 := by norm_num
  have fs : ∀ i ∈ Finset.range N, (if (i + 4) % 4 = 0 then (2 : ℤ) ^ (i + 4) else 0) =
      16 * (if i % 4 = 0 then (2 : ℤ) ^ i else 0) := by
    intro i _
    by_cases h : i % 4 = 0
    · rw [if_pos (show (i + 4) % 4 = 0 by omega), if_pos h, pow_add]
      ring
    · rw [if_neg (show ¬ (i + 4) % 4 = 0 by omega), if_neg h]
      ring
  rw [sum_shift4, f0, f1, f2, f3, Finset.sum_congr rfl fs, ← Finset.mul_sum]
  ring

theorem O_shift (N : ℕ) : O (N + 4) = 16 * O N + 7 := by
  unfold O
  have f0 : (if ¬ (0 % 4 = 3) then (2 : ℤ) ^ 0 else 0) = 1 := by norm_num
  have f1 : (if ¬ (1 % 4 = 3) then (2 : ℤ) ^ 1 else 0) = 2 := by norm_num
  have f2 : (if ¬ (2 % 4 = 3) then (2 : ℤ) ^ 2 else 0) = 4 := by norm_num
  have f3 : (if ¬ (3 % 4 = 3) then (2 : ℤ) ^ 3 else 0) = 0 := by norm_num
  have fs : ∀ i ∈ Finset.range N, (if ¬ ((i + 4) % 4 = 3) then (2 : ℤ) ^ (i + 4) else 0) =
      16 * (if ¬ (i % 4 = 3) then (2 : ℤ) ^ i else 0) := by
    intro i _
    by_cases h : i % 4 = 3
    · rw [if_neg (show ¬ ¬ ((i + 4) % 4 = 3) by omega), if_neg (not_not.mpr h)]
      ring
    · rw [if_pos (show ¬ ((i + 4) % 4 = 3) by omega), if_pos h, pow_add]
      ring
  rw [sum_shift4, f0, f1, f2, f3, Finset.sum_congr rfl fs, ← Finset.mul_sum]
  ring

def G : ℕ → ℤ
  | 0 => 0
  | k + 1 => 16 * G k + 1

theorem G_succ (k : ℕ) : G (k + 1) = 16 * G k + 1 := rfl

theorem G15 : ∀ k : ℕ, 15 * G k + 1 = 16 ^ k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [G_succ, pow_succ]
    linarith

theorem E1 : ∀ k : ℕ, E (4 * k + 1) = G (k + 1) := by
  intro k
  induction k with
  | zero => norm_num [E, G, Finset.sum_range_succ]
  | succ k ih =>
    rw [show 4 * (k + 1) + 1 = (4 * k + 1) + 4 by omega, E_shift, ih, G_succ (k + 1)]

theorem E3 : ∀ k : ℕ, E (4 * k + 3) = G (k + 1) := by
  intro k
  induction k with
  | zero => norm_num [E, G, Finset.sum_range_succ]
  | succ k ih =>
    rw [show 4 * (k + 1) + 3 = (4 * k + 3) + 4 by omega, E_shift, ih, G_succ (k + 1)]

theorem O2 : ∀ k : ℕ, O (4 * k + 2) = 52 * G k + 3 := by
  intro k
  induction k with
  | zero => norm_num [O, G, Finset.sum_range_succ]
  | succ k ih =>
    rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, O_shift, ih, G_succ k]
    ring

theorem O4 : ∀ k : ℕ, O (4 * k + 4) = 7 * G (k + 1) := by
  intro k
  induction k with
  | zero => norm_num [O, G, Finset.sum_range_succ]
  | succ k ih =>
    rw [show 4 * (k + 1) + 4 = (4 * k + 4) + 4 by omega, O_shift, ih, G_succ (k + 1)]
    ring

theorem fl1 (k : ℕ) : ⌊(16 : ℚ) ^ k / 15⌋ = G k := by
  have h : (16 : ℚ) ^ k = 15 * (G k : ℚ) + 1 := by exact_mod_cast (G15 k).symm
  rw [Int.floor_eq_iff, h]
  constructor <;> linarith

theorem fl52 (k : ℕ) : ⌊52 * (16 : ℚ) ^ k / 15⌋ = 52 * G k + 3 := by
  have h : (16 : ℚ) ^ k = 15 * (G k : ℚ) + 1 := by exact_mod_cast (G15 k).symm
  rw [Int.floor_eq_iff, h]
  push_cast
  constructor <;> linarith

theorem kfloor (q r : ℕ) (hr : r < 4) : (⌊((4 * q + r : ℕ) : ℚ) / 4⌋).toNat = q := by
  have h : ⌊((4 * q + r : ℕ) : ℚ) / 4⌋ = (q : ℤ) := by
    have hr' : (r : ℚ) < 4 := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ r := Nat.cast_nonneg r
    rw [Int.floor_eq_iff]
    push_cast
    constructor <;> linarith
  rw [h]
  exact Int.toNat_natCast q

theorem main' : 
    (∀ n : ℕ,
      let k := (⌊(n : ℚ) / 4⌋).toNat
      a n = ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (((n + 1) % 2 : ℕ) : ℤ) +
        ⌊52 * (16 : ℚ) ^ k / 15⌋ * (0 : ℤ) ^ ((n + 3) % 4) +
        7 * ⌊(16 : ℚ) ^ (k + 1) / 15⌋ * (0 : ℤ) ^ ((n + 1) % 4))
    := by
  intro n
  obtain ⟨q, h | h | h | h⟩ : ∃ q, n = 4 * q + 0 ∨ n = 4 * q + 1 ∨ n = 4 * q + 2 ∨ n = 4 * q + 3 :=
    ⟨n / 4, by omega⟩
  · subst h
    intro k
    have hk : k = q := kfloor q 0 (by norm_num)
    rw [hk, fl1, fl52, aE (4 * q + 0) (by omega), show 4 * q + 0 + 1 = 4 * q + 1 by omega, E1,
      show (4 * q + 0 + 1) % 2 = 1 by omega, show (4 * q + 0 + 3) % 4 = 3 by omega,
      show (4 * q + 0 + 1) % 4 = 1 by omega]
    push_cast
    ring
  · subst h
    intro k
    have hk : k = q := kfloor q 1 (by norm_num)
    rw [hk, fl1, fl52, aO (4 * q + 1) (by omega), show 4 * q + 1 + 1 = 4 * q + 2 by omega, O2,
      show (4 * q + 1 + 1) % 2 = 0 by omega, show (4 * q + 1 + 3) % 4 = 0 by omega,
      show (4 * q + 1 + 1) % 4 = 2 by omega]
    push_cast
    ring
  · subst h
    intro k
    have hk : k = q := kfloor q 2 (by norm_num)
    rw [hk, fl1, fl52, aE (4 * q + 2) (by omega), show 4 * q + 2 + 1 = 4 * q + 3 by omega, E3,
      show (4 * q + 2 + 1) % 2 = 1 by omega, show (4 * q + 2 + 3) % 4 = 1 by omega,
      show (4 * q + 2 + 1) % 4 = 3 by omega]
    push_cast
    ring
  · subst h
    intro k
    have hk : k = q := kfloor q 3 (by norm_num)
    rw [hk, fl1, fl52, aO (4 * q + 3) (by omega), show 4 * q + 3 + 1 = 4 * q + 4 by omega, O4,
      show (4 * q + 3 + 1) % 2 = 0 by omega, show (4 * q + 3 + 3) % 4 = 2 by omega,
      show (4 * q + 3 + 1) % 4 = 0 by omega]
    push_cast
    ring

end OMA.OEISA281217C2

theorem OMA.solution : type_of% @OMA.S_oeis_a281217_c2.main := by
  exact OMA.OEISA281217C2.main'
