import OMAStatements.S_oeis_a287199_c2
import Mathlib

namespace OMA.OEISA287199C2

open OMA.S_oeis_a287199_c2

open OMA.S_oeis_a287199_c2

open PowerSeries

def tt (c l r d u : Bool) : Bool :=
  Nat.testBit 259 (c.toNat + 2 * (l.toNat + r.toNat + d.toNat + u.toNat))

theorem tt_eq : ∀ c l r d u : Bool,
    tt c l r d u = ((!l && (!r && (!d && !u))) || (!c && (l && (r && (d && u))))) := by
  intro c l r d u
  cases c <;> cases l <;> cases r <;> cases d <;> cases u <;> rfl

theorem tt_dec (A B C D E : Prop) [Decidable A] [Decidable B] [Decidable C] [Decidable D]
    [Decidable E] :
    tt (decide A) (decide B) (decide C) (decide D) (decide E)
      = decide ((¬ B ∧ ¬ C ∧ ¬ D ∧ ¬ E) ∨ (¬ A ∧ B ∧ C ∧ D ∧ E)) := by
  simp only [tt_eq, Bool.decide_or, Bool.decide_and, decide_not]

theorem trans_rule (P Q : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] [∀ x y, Decidable (Q x y)]
    (h : ∀ x y : ℤ,
      ((¬ P (x - 1) y ∧ ¬ P (x + 1) y ∧ ¬ P x (y - 1) ∧ ¬ P x (y + 1)) ∨
        (¬ P x y ∧ P (x - 1) y ∧ P (x + 1) y ∧ P x (y - 1) ∧ P x (y + 1))) ↔ Q x y) :
    step (fun x y => decide (P x y)) = fun x y => decide (Q x y) := by
  funext x y
  show tt (decide (P x y)) (decide (P (x - 1) y)) (decide (P (x + 1) y))
    (decide (P x (y - 1))) (decide (P x (y + 1))) = decide (Q x y)
  rw [tt_dec]
  exact decide_eq_decide.mpr (h x y)

theorem T01 : step (fun x y => decide (x = 0 ∧ y = 0))
    = fun x y => decide (¬ x.natAbs + y.natAbs = 1) :=
  trans_rule (fun x y => x = 0 ∧ y = 0) (fun x y => ¬ x.natAbs + y.natAbs = 1)
    (by intro x y; omega)

theorem T12 : step (fun x y => decide (¬ x.natAbs + y.natAbs = 1))
    = fun x y => decide (x.natAbs + y.natAbs ≤ 1) :=
  trans_rule (fun x y => ¬ x.natAbs + y.natAbs = 1) (fun x y => x.natAbs + y.natAbs ≤ 1)
    (by intro x y; omega)

theorem Teo : step (fun x y => decide (x.natAbs + y.natAbs ≤ 1))
    = fun x y => decide (3 ≤ x.natAbs + y.natAbs) :=
  trans_rule (fun x y => x.natAbs + y.natAbs ≤ 1) (fun x y => 3 ≤ x.natAbs + y.natAbs)
    (by intro x y; omega)

theorem Toe : step (fun x y => decide (3 ≤ x.natAbs + y.natAbs))
    = fun x y => decide (x.natAbs + y.natAbs ≤ 1) :=
  trans_rule (fun x y => 3 ≤ x.natAbs + y.natAbs) (fun x y => x.natAbs + y.natAbs ≤ 1)
    (by intro x y; omega)

theorem state_succ (n : ℕ) : state (n + 1) = step (state n) := rfl

theorem s0 : state 0 = fun x y => decide (x = 0 ∧ y = 0) := rfl

theorem s1 : state 1 = fun x y => decide (¬ x.natAbs + y.natAbs = 1) := by
  show step (state 0) = _
  rw [s0, T01]

theorem s2 : state 2 = fun x y => decide (x.natAbs + y.natAbs ≤ 1) := by
  show step (state 1) = _
  rw [s1, T12]

theorem st_gen (k : ℕ) :
    state (2 * k + 2) = (fun x y => decide (x.natAbs + y.natAbs ≤ 1)) ∧
    state (2 * k + 3) = (fun x y => decide (3 ≤ x.natAbs + y.natAbs)) := by
  induction k with
  | zero =>
    refine ⟨s2, ?_⟩
    show step (state 2) = _
    rw [s2, Teo]
  | succ k ih =>
    have h1 : state (2 * (k + 1) + 2) = (fun x y => decide (x.natAbs + y.natAbs ≤ 1)) := by
      rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by omega, state_succ, ih.2, Toe]
    refine ⟨h1, ?_⟩
    rw [show 2 * (k + 1) + 3 = (2 * (k + 1) + 2) + 1 by omega, state_succ, h1, Teo]

theorem toNat_decide_mul (P : Prop) [Decidable P] (c : ℕ) :
    (decide P).toNat * c = if P then c else 0 := by
  by_cases h : P <;> simp [h]

theorem a_of_state (n : ℕ) (P : ℤ → ℤ → Prop) [∀ x y, Decidable (P x y)] (R : ℕ → Prop)
    [DecidablePred R] (h : state n = fun x y => decide (P x y))
    (hR : ∀ i : ℕ, P (i : ℤ) (i : ℤ) ↔ R i) :
    a n = ∑ i ∈ Finset.range (n + 1), (if R i then 2 ^ (n - i) else 0) := by
  unfold a
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  show (decide (P (i : ℤ) (i : ℤ))).toNat * 2 ^ (n - i) = _
  rw [toNat_decide_mul]
  exact if_congr (hR i) rfl rfl

def TT (n j : ℕ) : ℕ := ∑ i ∈ Finset.range (n + 1), (if j ≤ i then 2 ^ (n - i) else 0)

theorem TT_eq : ∀ n j : ℕ, j ≤ n + 1 → TT n j + 1 = 2 ^ (n + 1 - j) := by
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
      have e : 2 ^ (n + 1 + 1 - (n + 2)) = 1 := by
        rw [show n + 1 + 1 - (n + 2) = 0 by omega, pow_zero]
      omega
    · have hstep : TT (n + 1) j = 2 * TT n j + 1 := by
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
      have e : 2 ^ (n + 1 + 1 - j) = 2 ^ (n + 1 - j) * 2 := by
        rw [show n + 1 + 1 - j = (n + 1 - j) + 1 by omega, pow_succ]
      omega

theorem sum_lt (n j : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (if i < j then 2 ^ (n - i) else 0)) + TT n j = TT n 0 := by
  unfold TT
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega

theorem a_even (k : ℕ) : a (2 * k + 2) = 2 ^ (2 * k + 2) := by
  have h : a (2 * k + 2)
      = ∑ i ∈ Finset.range (2 * k + 2 + 1), (if i < 1 then 2 ^ (2 * k + 2 - i) else 0) :=
    a_of_state (2 * k + 2) (fun x y => x.natAbs + y.natAbs ≤ 1) (fun i => i < 1) (st_gen k).1
      (by intro i; omega)
  have h1 := sum_lt (2 * k + 2) 1
  have h2 := TT_eq (2 * k + 2) 1 (by omega)
  have h0 := TT_eq (2 * k + 2) 0 (by omega)
  rw [show 2 * k + 2 + 1 - 1 = 2 * k + 2 by omega] at h2
  rw [show 2 * k + 2 + 1 - 0 = (2 * k + 2) + 1 by omega, pow_succ] at h0
  omega

theorem a_odd (k : ℕ) : a (2 * k + 3) + 1 = 2 ^ (2 * k + 2) := by
  have h : a (2 * k + 3) = TT (2 * k + 3) 2 :=
    a_of_state (2 * k + 3) (fun x y => 3 ≤ x.natAbs + y.natAbs) (fun i => 2 ≤ i) (st_gen k).2
      (by intro i; omega)
  have h2 := TT_eq (2 * k + 3) 2 (by omega)
  rw [show 2 * k + 3 + 1 - 2 = 2 * k + 2 by omega] at h2
  omega

theorem a0 : a 0 = 1 := by
  have h := a_of_state 0 (fun x y => x = 0 ∧ y = 0) (fun i => i = 0) s0
    (by intro i; omega)
  rw [h]
  rfl

theorem a1 : a 1 = 3 := by
  have h : a 1 = TT 1 0 :=
    a_of_state 1 (fun x y => ¬ x.natAbs + y.natAbs = 1) (fun i => 0 ≤ i) s1
      (by intro i; omega)
  have h2 : TT 1 0 + 1 = 4 := TT_eq 1 0 (by omega)
  omega

theorem a2 : a 2 = 4 := a_even 0

theorem a3 : a 3 = 3 := by
  have h : a 3 + 1 = 4 := a_odd 0
  omega

theorem a4 : a 4 = 16 := a_even 1

theorem a5 : a 5 = 15 := by
  have h : a 5 + 1 = 16 := a_odd 1
  omega

theorem rec_shift (k : ℕ) (hk : 2 ≤ k) : (a (k + 4) : ℤ) = 5 * a (k + 2) - 4 * a k := by
  rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e0 : k = 2 * j + 2 := by omega
    subst e0
    have h0 := a_even j
    have h2 := a_even (j + 1)
    have h4 := a_even (j + 2)
    rw [show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring, pow_add] at h2
    rw [show 2 * (j + 2) + 2 = 2 * j + 2 + 4 by ring, pow_add] at h4
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e0 : k = 2 * j + 3 := by omega
    subst e0
    have h0 := a_odd j
    have h2 := a_odd (j + 1)
    have h4 := a_odd (j + 2)
    rw [show 2 * (j + 1) + 3 = 2 * j + 3 + 2 by ring,
      show 2 * (j + 1) + 2 = 2 * j + 2 + 2 by ring, pow_add] at h2
    rw [show 2 * (j + 2) + 3 = 2 * j + 3 + 4 by ring,
      show 2 * (j + 2) + 2 = 2 * j + 2 + 4 by ring, pow_add] at h4
    omega

theorem rec6 (n : ℕ) (hn : 5 < n) : (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  rw [show k + 4 - 2 = k + 2 by omega, show k + 4 - 4 = k by omega]
  exact rec_shift k (by omega)

theorem gf_lemma
    (h : ∀ n : ℕ, (a n : ℤ) - 5 * (if 2 ≤ n then (a (n - 2) : ℤ) else 0)
        + 4 * (if 4 ≤ n then (a (n - 4) : ℤ) else 0)
      = (if n = 0 then 1 else 0) + 3 * (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0)
        - 12 * (if n = 3 then 1 else 0) + 12 * (if n = 5 then 1 else 0)) :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 3 * X - X ^ 2 - 12 * X ^ 3 + 12 * X ^ 5 := by
  have e1 : PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X))
      = PowerSeries.mk (fun n => (a n : ℤ))
        - (5 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 2)
        + (4 : ℕ) • (PowerSeries.mk (fun n => (a n : ℤ)) * X ^ 4) := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have e2 : (1 + 3 * X - X ^ 2 - 12 * X ^ 3 + 12 * X ^ 5 : ℤ⟦X⟧)
      = 1 + (3 : ℕ) • X - X ^ 2 - (12 : ℕ) • X ^ 3 + (12 : ℕ) • X ^ 5 := by
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_nsmul]
  simp only [coeff_mul_X_pow', coeff_mk, coeff_one, coeff_X, coeff_X_pow, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith [h n]

theorem main' : 
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X)) =
      1 + 3 * X - X ^ 2 - 12 * X ^ 3 + 12 * X ^ 5 ∧
    (∀ n : ℕ, 1 < n → n % 2 = 0 → a n = 2 ^ n) ∧
    (∀ n : ℕ, 1 < n → n % 2 = 1 → a n = 2 ^ (n - 1) - 1) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 5 * a (n - 2) - 4 * a (n - 4))
    := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply gf_lemma
    intro n
    rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ 6 ≤ n) with
      h | h | h | h | h | h | h
    · subst h
      norm_num [a0]
    · subst h
      norm_num [a1]
    · subst h
      norm_num [a0, a2]
    · subst h
      norm_num [a1, a3]
    · subst h
      norm_num [a0, a2, a4]
    · subst h
      norm_num [a1, a3, a5]
    · have h6 := rec6 n (by omega)
      split_ifs <;> omega
  · intro n hn hpar
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := ⟨(n - 2) / 2, by omega⟩
    exact a_even k
  · intro n hn hpar
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := ⟨(n - 3) / 2, by omega⟩
    have h := a_odd k
    rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
    omega
  · exact fun n hn => rec6 n hn

end OMA.OEISA287199C2

theorem OMA.solution : type_of% @OMA.S_oeis_a287199_c2.main := by
  exact OMA.OEISA287199C2.main'
