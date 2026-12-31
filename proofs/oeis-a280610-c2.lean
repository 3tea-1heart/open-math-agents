import OMAStatements.S_oeis_a280610_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a280610_c2

open OMA.S_oeis_a280610_c2

private def rule294 (c nb : ℕ) : Bool := Nat.testBit 294 (c + 2 * nb)

private lemma r294_eval (c : Bool) (a b d e : Bool) :
    Nat.testBit 294 (c.toNat + 2 * (a.toNat + b.toNat + d.toNat + e.toNat)) =
      let nb := a.toNat + b.toNat + d.toNat + e.toNat
      if c then (nb = 0 ∨ nb = 2) else (nb = 1 ∨ nb = 4) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

private def r294State : ℕ → ℤ → ℤ → Bool
  | 0 => fun x y => decide (x = 0 ∧ y = 0)
  | n + 1 => fun x y =>
      Nat.testBit 294 ((r294State n x y).toNat +
        2 * ((r294State n (x - 1) y).toNat + (r294State n (x + 1) y).toNat +
             (r294State n x (y - 1)).toNat + (r294State n x (y + 1)).toNat))

private lemma r294_sym_x (n : ℕ) (x y : ℤ) : r294State n (-x) y = r294State n x y := by
  induction n generalizing x y with
  | zero => simp [r294State]
  | succ n ih =>
    simp only [r294State]
    have h1 := ih (x + 1) y
    have h2 := ih (x - 1) y
    have h3 := ih x y
    have h4 := ih x (y - 1)
    have h5 := ih x (y + 1)
    rw [show -x - 1 = -(x + 1) by omega, show -x + 1 = -(x - 1) by omega, h1, h2, h3, h4, h5]
    congr 2; omega

private lemma r294_sym_y (n : ℕ) (x y : ℤ) : r294State n x (-y) = r294State n x y := by
  induction n generalizing x y with
  | zero => simp [r294State]
  | succ n ih =>
    simp only [r294State]
    have h1 := ih (x - 1) y
    have h2 := ih (x + 1) y
    have h3 := ih x y
    have h4 := ih x (y + 1)
    have h5 := ih x (y - 1)
    rw [show -y - 1 = -(y + 1) by omega, show -y + 1 = -(y - 1) by omega, h1, h2, h3, h4, h5]
    congr 2; omega

private lemma r294_swap (n : ℕ) (x y : ℤ) : r294State n y x = r294State n x y := by
  induction n generalizing x y with
  | zero => simp [r294State, and_comm]
  | succ n ih =>
    simp only [r294State, ih (x - 1) y, ih (x + 1) y, ih x y, ih x (y - 1), ih x (y + 1)]
    congr 2; omega

private lemma r294_diamond (n : ℕ) (x y : ℤ) (h : n < x.natAbs + y.natAbs) :
    r294State n x y = false := by
  induction n generalizing x y with
  | zero =>
    simp only [r294State, decide_eq_false_iff_not]; omega
  | succ n ih =>
    simp only [r294State,
      ih x y (by omega), ih (x - 1) y (by omega), ih (x + 1) y (by omega),
      ih x (y - 1) (by omega), ih x (y + 1) (by omega)]
    decide

private lemma r294_step (n : ℕ) (x y : ℤ) :
    r294State (n + 1) x y =
      Nat.testBit 294 ((r294State n x y).toNat +
        2 * ((r294State n (x - 1) y).toNat + (r294State n (x + 1) y).toNat +
             (r294State n x (y - 1)).toNat + (r294State n x (y + 1)).toNat)) := rfl

private lemma r294_even_parity (k : ℕ) (x y : ℤ) (hodd : (x + y) % 2 ≠ 0) :
    r294State (2 * k) x y = false := by
  induction k generalizing x y with
  | zero =>
    simp only [Nat.mul_zero, r294State, decide_eq_false_iff_not]; omega
  | succ k ih =>
    have hev_eq : ∀ u v : ℤ, (u + v) % 2 = 0 → r294State (2 * k + 1) u v = r294State (2 * k) u v := by
      intro u v huv
      rw [r294_step (2 * k) u v]
      rw [ih (u - 1) v (by omega), ih (u + 1) v (by omega),
          ih u (v - 1) (by omega), ih u (v + 1) (by omega)]
      cases r294State (2 * k) u v <;> decide
    have hstep : r294State (2 * (k + 1)) x y =
        Nat.testBit 294 ((r294State (2 * k + 1) x y).toNat +
          2 * ((r294State (2 * k) (x - 1) y).toNat + (r294State (2 * k) (x + 1) y).toNat +
               (r294State (2 * k) x (y - 1)).toNat + (r294State (2 * k) x (y + 1)).toNat)) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, r294_step (2 * k + 1) x y]
      rw [hev_eq (x - 1) y (by omega), hev_eq (x + 1) y (by omega),
          hev_eq x (y - 1) (by omega), hev_eq x (y + 1) (by omega)]
    rw [hstep, r294_step (2 * k) x y, ih x y hodd]
    cases r294State (2 * k) (x - 1) y <;> cases r294State (2 * k) (x + 1) y <;>
      cases r294State (2 * k) x (y - 1) <;> cases r294State (2 * k) x (y + 1) <;> decide

private lemma r294_odd_keep_even (k : ℕ) (x y : ℤ) (h : (x + y) % 2 = 0) :
    r294State (2 * k + 1) x y = r294State (2 * k) x y := by
  rw [r294_step (2 * k) x y]
  rw [r294_even_parity k (x - 1) y (by omega), r294_even_parity k (x + 1) y (by omega),
      r294_even_parity k x (y - 1) (by omega), r294_even_parity k x (y + 1) (by omega)]
  cases r294State (2 * k) x y <;> decide

private lemma r294_core_step (m : ℕ)
    (h00 : r294State m 0 0 = true) (h10 : r294State m 1 0 = false)
    (h20 : r294State m 2 0 = false) (h11 : r294State m 1 1 = true)
    (h30 : r294State m 3 0 = false) :
    r294State (m + 1) 0 0 = true ∧ r294State (m + 1) 1 0 = false ∧
    r294State (m + 1) 2 0 = false ∧ r294State (m + 1) 1 1 = true := by
  have h01 : r294State m 0 1 = false := by rw [r294_swap]; exact h10
  have h1m1 : r294State m 1 (-1) = true := by rw [r294_sym_y]; exact h11
  have hm10 : r294State m (-1) 0 = false := by rw [r294_sym_x]; exact h10
  have h0m1 : r294State m 0 (-1) = false := by rw [r294_sym_y]; exact h01
  have h2m1 : r294State m 2 (-1) = r294State m 2 1 := r294_sym_y m 2 1
  have h12 : r294State m 1 2 = r294State m 2 1 := r294_swap m 2 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [r294_step m 0 0]
    simp only [show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
    rw [h00, hm10, h10, h0m1, h01]; decide
  · rw [r294_step m 1 0]
    simp only [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega,
      show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
    rw [h10, h00, h20, h1m1, h11]; decide
  · rw [r294_step m 2 0]
    simp only [show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega,
      show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
    rw [h20, h10, h30, h2m1]
    cases r294State m 2 1 <;> decide
  · rw [r294_step m 1 1]
    simp only [show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega]
    rw [h11, h01, h10, h12]
    cases r294State m 2 1 <;> decide

private lemma r294_axis_even_inv (k : ℕ) (hk : 2 ≤ k) :
    (∀ x : ℤ, 1 ≤ x → x ≤ 2 * k - 1 → r294State (2 * k) x 0 = false) ∧
    r294State (2 * k) (2 * k) 0 = true ∧
    r294State (2 * k) (2 * k - 1) 1 = false ∧
    r294State (2 * k) (2 * k - 2) 2 = decide (k % 2 = 1) ∧
    r294State (2 * k) (2 * k - 3) 1 = decide (k % 2 = 0) ∧
    (r294State (2 * k) 0 0 = true ∧ r294State (2 * k) 1 0 = false ∧
     r294State (2 * k) 2 0 = false ∧ r294State (2 * k) 1 1 = true) := by
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 2
    · have : m = 1 := by omega
      subst this
      refine ⟨fun x hx1 hx2 => ?_, by decide, by decide, by decide, by decide,
              ⟨by decide, by decide, by decide, by decide⟩⟩
      interval_cases x <;> decide
    · obtain ⟨hmid, htip, hd1, hd2, hin, hcore⟩ := ih (by omega)
      have hm2 : 2 ≤ m := by omega
      have ho_even : ∀ x : ℤ, 1 ≤ x → x ≤ 2 * m - 1 → x % 2 = 0 →
          r294State (2 * m + 1) x 0 = false := fun x hx1 hx2 he => by
        rw [r294_odd_keep_even m x 0 (by omega), hmid x hx1 hx2]
      have ho_mid_odd : ∀ x : ℤ, 1 ≤ x → x ≤ 2 * m - 3 → x % 2 = 1 →
          r294State (2 * m + 1) x 0 = false := fun x hx1 hx2 ho => by
        rw [r294_step (2 * m) x 0]
        simp only [show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
        rw [hmid x hx1 (by omega), hmid (x + 1) (by omega) (by omega), r294_sym_y (2 * m) x 1]
        by_cases h1 : x = 1
        · subst h1; simp only [show (1 : ℤ) - 1 = 0 by omega]; rw [hcore.1, hcore.2.2.2]; decide
        · rw [hmid (x - 1) (by omega) (by omega)]
          cases r294State (2 * m) x 1 <;> decide
      have ho_2m1 : r294State (2 * m + 1) (2 * m - 1) 0 = true := by
        rw [r294_step (2 * m) (2 * m - 1) 0]
        simp only [show (2 * (m : ℤ) - 1) - 1 = 2 * m - 2 by omega,
          show (2 * (m : ℤ) - 1) + 1 = 2 * m by omega,
          show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
        rw [hmid (2 * m - 1) (by omega) (by omega), hmid (2 * m - 2) (by omega) (by omega),
            htip, r294_sym_y (2 * m) (2 * m - 1) 1, hd1]; decide
      have ho_2m : r294State (2 * m + 1) (2 * m) 0 = true := by
        rw [r294_odd_keep_even m (2 * m) 0 (by omega), htip]
      have ho_2m1p : r294State (2 * m + 1) (2 * m + 1) 0 = true := by
        rw [r294_step (2 * m) (2 * m + 1) 0]
        simp only [show (2 * (m : ℤ) + 1) - 1 = 2 * m by omega,
          show (2 * (m : ℤ) + 1) + 1 = 2 * m + 2 by omega,
          show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
        rw [r294_diamond (2 * m) (2 * m + 1) 0 (by omega), htip,
            r294_diamond (2 * m) (2 * m + 2) 0 (by omega),
            r294_diamond (2 * m) (2 * m + 1) (-1) (by omega),
            r294_diamond (2 * m) (2 * m + 1) 1 (by omega)]; decide
      have ho_2m_1 : r294State (2 * m + 1) (2 * m) 1 = true := by
        rw [r294_step (2 * m) (2 * m) 1]
        simp only [show (2 * (m : ℤ)) - 1 = 2 * m - 1 by omega,
          show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega]
        rw [r294_diamond (2 * m) (2 * m) 1 (by omega),
            hd1, r294_diamond (2 * m) (2 * m + 1) 1 (by omega),
            htip, r294_diamond (2 * m) (2 * m) 2 (by omega)]; decide
      have ho_2m1_1 : r294State (2 * m + 1) (2 * m - 1) 1 = false := by
        rw [r294_odd_keep_even m (2 * m - 1) 1 (by omega), hd1]
      have ho_2m2_1 : r294State (2 * m + 1) (2 * m - 2) 1 = true := by
        rw [r294_step (2 * m) (2 * m - 2) 1]
        simp only [show (2 * (m : ℤ) - 2) - 1 = 2 * m - 3 by omega,
          show (2 * (m : ℤ) - 2) + 1 = 2 * m - 1 by omega,
          show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega]
        rw [r294_even_parity m (2 * m - 2) 1 (by omega),
            hin, hd1, hmid (2 * m - 2) (by omega) (by omega), hd2]
        rcases Nat.mod_two_eq_zero_or_one m with hp | hp <;> (simp [hp]; try decide)
      have ho_2m1_2 : r294State (2 * m + 1) (2 * m - 1) 2 = decide (m % 2 = 1) := by
        rw [r294_step (2 * m) (2 * m - 1) 2]
        simp only [show (2 * (m : ℤ) - 1) - 1 = 2 * m - 2 by omega,
          show (2 * (m : ℤ) - 1) + 1 = 2 * m by omega,
          show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega]
        rw [r294_diamond (2 * m) (2 * m - 1) 2 (by omega), hd2,
            r294_diamond (2 * m) (2 * m) 2 (by omega), hd1,
            r294_diamond (2 * m) (2 * m - 1) 3 (by omega)]
        rcases Nat.mod_two_eq_zero_or_one m with hp | hp <;> (simp [hp]; try decide)
      have ho_2m2_2 : r294State (2 * m + 1) (2 * m - 2) 2 = decide (m % 2 = 1) := by
        rw [r294_odd_keep_even m (2 * m - 2) 2 (by omega), hd2]
      have ho_2m1_0 : ∀ x : ℤ, 1 ≤ x → x ≤ 2 * m - 2 → r294State (2 * m + 1) x 0 = false := by
        intro x hx1 hx2
        by_cases he : x % 2 = 0
        · exact ho_even x hx1 (by omega) he
        · exact ho_mid_odd x hx1 (by omega) (by omega)
      have hcore_o : r294State (2 * m + 1) 0 0 = true ∧ r294State (2 * m + 1) 1 0 = false ∧
          r294State (2 * m + 1) 2 0 = false ∧ r294State (2 * m + 1) 1 1 = true :=
        r294_core_step (2 * m) hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2 (hmid 3 (by omega) (by omega))
      have heq_n : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      have hcore_e : r294State (2 * (m + 1)) 0 0 = true ∧ r294State (2 * (m + 1)) 1 0 = false ∧
          r294State (2 * (m + 1)) 2 0 = false ∧ r294State (2 * (m + 1)) 1 1 = true := by
        by_cases hm2e : m = 2
        · subst hm2e; refine ⟨by decide, by decide, by decide, by decide⟩
        · rw [heq_n]
          exact r294_core_step (2 * m + 1) hcore_o.1 hcore_o.2.1 hcore_o.2.2.1 hcore_o.2.2.2
            (ho_2m1_0 3 (by omega) (by omega))
      refine ⟨?_, ?_, ?_, ?_, ?_, hcore_e⟩
      · intro x hx1 hx2
        by_cases hp : x % 2 = 1
        · exact r294_even_parity (m + 1) x 0 (by omega)
        · rw [heq_n, r294_step (2 * m + 1) x 0]
          simp only [show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
          rw [r294_sym_y (2 * m + 1) x 1]
          by_cases hx2m : x = 2 * m
          · subst hx2m
            rw [ho_2m, ho_2m1, ho_2m1p, ho_2m_1]; decide
          · by_cases hx2m2 : x = 2 * m - 2
            · subst hx2m2
              simp only [show (2 * (m : ℤ) - 2) - 1 = 2 * m - 3 by omega,
                show (2 * (m : ℤ) - 2) + 1 = 2 * m - 1 by omega]
              rw [ho_2m1_0 (2 * m - 2) (by omega) (by omega),
                  ho_2m1_0 (2 * m - 3) (by omega) (by omega), ho_2m1, ho_2m2_1]; decide
            · have hxl : x ≤ 2 * m - 4 := by omega
              rw [ho_2m1_0 x hx1 (by omega), ho_2m1_0 (x + 1) (by omega) (by omega)]
              by_cases hx0 : x = 2
              · subst hx0
                simp only [show (2 : ℤ) - 1 = 1 by omega]
                rw [hcore_o.2.1]
                cases r294State (2 * m + 1) 2 1 <;> decide
              · rw [ho_2m1_0 (x - 1) (by omega) (by omega)]
                cases r294State (2 * m + 1) x 1 <;> decide
      · rw [heq_n, show (2 * (↑(m + 1) : ℤ)) = 2 * ↑m + 2 by push_cast; ring,
            r294_step (2 * m + 1) (2 * ↑m + 2) 0]
        rw [show (2 * (↑m : ℤ) + 2) - 1 = 2 * ↑m + 1 by omega,
            show (2 * (↑m : ℤ) + 2) + 1 = 2 * ↑m + 3 by omega,
            show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
        rw [r294_diamond (2 * m + 1) (2 * m + 2) 0 (by omega), ho_2m1p,
            r294_diamond (2 * m + 1) (2 * m + 3) 0 (by omega),
            r294_diamond (2 * m + 1) (2 * m + 2) (-1) (by omega),
            r294_diamond (2 * m + 1) (2 * m + 2) 1 (by omega)]; decide
      · rw [heq_n, show (2 * (↑(m + 1) : ℤ) - 1) = 2 * ↑m + 1 by push_cast; ring,
            r294_step (2 * m + 1) (2 * ↑m + 1) 1]
        rw [show (2 * (↑m : ℤ) + 1) - 1 = 2 * ↑m by omega,
            show (2 * (↑m : ℤ) + 1) + 1 = 2 * ↑m + 2 by omega,
            show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega]
        rw [r294_diamond (2 * m + 1) (2 * m + 1) 1 (by omega), ho_2m_1,
            r294_diamond (2 * m + 1) (2 * m + 2) 1 (by omega), ho_2m1p,
            r294_diamond (2 * m + 1) (2 * m + 1) 2 (by omega)]; decide
      · rw [heq_n, show (2 * (↑(m + 1) : ℤ) - 2) = 2 * ↑m by push_cast; ring,
            r294_step (2 * m + 1) (2 * ↑m) 2]
        rw [show (2 * (↑m : ℤ)) + 1 = 2 * ↑m + 1 by omega,
            show (2 : ℤ) - 1 = 1 by omega, show (2 : ℤ) + 1 = 3 by omega]
        rw [r294_diamond (2 * m + 1) (2 * m) 2 (by omega), ho_2m1_2,
            r294_diamond (2 * m + 1) (2 * m + 1) 2 (by omega), ho_2m_1,
            r294_diamond (2 * m + 1) (2 * m) 3 (by omega)]
        rcases Nat.mod_two_eq_zero_or_one m with hp | hp <;>
          (simp [hp, show (m + 1) % 2 = 1 ↔ m % 2 = 0 by omega, show (m + 1) % 2 = 0 ↔ m % 2 = 1 by omega]; try decide)
      · rw [heq_n, show (2 * (↑(m + 1) : ℤ) - 3) = 2 * ↑m - 1 by push_cast; ring,
            r294_step (2 * m + 1) (2 * ↑m - 1) 1]
        rw [show (2 * (↑m : ℤ) - 1) - 1 = 2 * ↑m - 2 by omega,
            show (2 * (↑m : ℤ) - 1) + 1 = 2 * ↑m by omega,
            show (1 : ℤ) - 1 = 0 by omega, show (1 : ℤ) + 1 = 2 by omega]
        rw [ho_2m1_1, ho_2m2_1, ho_2m_1, ho_2m1, ho_2m1_2]
        rcases Nat.mod_two_eq_zero_or_one m with hp | hp <;>
          (simp [hp, show (m + 1) % 2 = 0 ↔ m % 2 = 1 by omega]; try decide)

private lemma r294_axis_all (n : ℕ) (hn : 4 ≤ n) (x : ℤ) (hx0 : 0 ≤ x) (hxn : x ≤ n) :
    r294State n x 0 =
      if n % 2 = 0 then decide (x = 0 ∨ x = n)
      else decide (x = 0 ∨ x = n - 2 ∨ x = n - 1 ∨ x = n) := by
  by_cases hpar : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    obtain ⟨hmid, htip, _, _, _, hcore⟩ := r294_axis_even_inv k (by omega)
    simp only [hpar, ↓reduceIte]
    by_cases h0 : x = 0
    · subst h0; simp [hcore.1]
    · by_cases htop : x = 2 * k
      · subst htop; simp [htip]
      · simp [h0, htop, hmid x (by omega) (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    obtain ⟨hmid, htip, hd1, _, _, hcore⟩ := r294_axis_even_inv k (by omega)
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    have hcore_o : r294State (2 * k + 1) 0 0 = true :=
      (r294_core_step (2 * k) hcore.1 hcore.2.1 hcore.2.2.1 hcore.2.2.2 (hmid 3 (by omega) (by omega))).1
    by_cases h0 : x = 0
    · subst h0; simp [hcore_o]
    · by_cases h1 : x = 2 * k - 1
      · subst h1
        have : r294State (2 * k + 1) (2 * k - 1) 0 = true := by
          rw [r294_step (2 * k) (2 * k - 1) 0]
          simp only [show (2 * (k : ℤ) - 1) - 1 = 2 * k - 2 by omega,
            show (2 * (k : ℤ) - 1) + 1 = 2 * k by omega,
            show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
          rw [hmid (2 * k - 1) (by omega) (by omega), hmid (2 * k - 2) (by omega) (by omega),
              htip, r294_sym_y (2 * k) (2 * k - 1) 1, hd1]; decide
        rw [this, decide_eq_true (by omega)]
      · by_cases h2 : x = 2 * k
        · subst h2
          rw [r294_odd_keep_even k (2 * k) 0 (by omega), htip]
          exact (decide_eq_true (by omega)).symm
        · by_cases h3 : x = 2 * k + 1
          · subst h3
            have : r294State (2 * k + 1) (2 * k + 1) 0 = true := by
              rw [r294_step (2 * k) (2 * k + 1) 0]
              simp only [show (2 * (k : ℤ) + 1) - 1 = 2 * k by omega,
                show (2 * (k : ℤ) + 1) + 1 = 2 * k + 2 by omega,
                show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
              rw [r294_diamond (2 * k) (2 * k + 1) 0 (by omega), htip,
                  r294_diamond (2 * k) (2 * k + 2) 0 (by omega),
                  r294_diamond (2 * k) (2 * k + 1) (-1) (by omega),
                  r294_diamond (2 * k) (2 * k + 1) 1 (by omega)]; decide
            simp [this]
          · have hlt : x ≤ 2 * k - 2 := by omega
            have hval : r294State (2 * k + 1) x 0 = false := by
              by_cases he : x % 2 = 0
              · rw [r294_odd_keep_even k x 0 (by omega), hmid x (by omega) (by omega)]
              · rw [r294_step (2 * k) x 0]
                simp only [show (0 : ℤ) - 1 = -1 by omega, show (0 : ℤ) + 1 = 1 by omega]
                rw [hmid x (by omega) (by omega), hmid (x + 1) (by omega) (by omega),
                    r294_sym_y (2 * k) x 1]
                by_cases hx1 : x = 1
                · subst hx1
                  simp only [show (1 : ℤ) - 1 = 0 by omega]
                  rw [hcore.1, hcore.2.2.2]; decide
                · rw [hmid (x - 1) (by omega) (by omega)]
                  cases r294State (2 * k) x 1 <;> decide
            simp [hval]; omega


private lemma state_eq_r294 (n : ℕ) (x y : ℤ) : state n x y = r294State n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    change Nat.testBit 294 _ = Nat.testBit 294 _
    simp only [ih]

private lemma a_closed (n : ℕ) (hn : 3 < n) :
    (a n : ℤ) = 4 - 3 * (-1 : ℤ) ^ n + 2 ^ n := by
  have hn4 : 4 ≤ n := by omega
  have hsum : a n = if n % 2 = 0 then 2 ^ n + 1 else 2 ^ n + 7 := by
    unfold a
    simp_rw [state_eq_r294]
    have hrewrite : ∀ i ∈ Finset.range (n + 1),
        (r294State n (i : ℤ) 0).toNat * 2 ^ (n - i) =
        (if n % 2 = 0 then (if i = 0 ∨ i = n then 2 ^ (n - i) else 0)
         else (if i = 0 ∨ i = n - 2 ∨ i = n - 1 ∨ i = n then 2 ^ (n - i) else 0)) := by
      intro i hi
      have hilt : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [r294_axis_all n hn4 (i : ℤ) (by omega) (by omega)]
      by_cases hpar : n % 2 = 0
      · simp only [hpar, ↓reduceIte]
        by_cases hc : i = 0 ∨ i = n
        · rw [decide_eq_true (by omega), if_pos hc]; simp
        · rw [decide_eq_false (by omega), if_neg hc]; simp
      · simp only [hpar, ↓reduceIte]
        by_cases hc : i = 0 ∨ i = n - 2 ∨ i = n - 1 ∨ i = n
        · rw [decide_eq_true (by omega), if_pos hc]; simp
        · rw [decide_eq_false (by omega), if_neg hc]; simp
    rw [Finset.sum_congr rfl hrewrite]
    by_cases hpar : n % 2 = 0
    · simp only [hpar, ↓reduceIte]
      have hsub : (∑ i ∈ Finset.range (n + 1), if i = 0 ∨ i = n then 2 ^ (n - i) else 0) =
          ∑ i ∈ ({0, n} : Finset ℕ), 2 ^ (n - i) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hsub, Finset.sum_pair (by omega : 0 ≠ n)]; simp
    · simp only [hpar, ↓reduceIte]
      have hsub : (∑ i ∈ Finset.range (n + 1), if i = 0 ∨ i = n - 2 ∨ i = n - 1 ∨ i = n then 2 ^ (n - i) else 0) =
          ∑ i ∈ ({0, n - 2, n - 1, n} : Finset ℕ), 2 ^ (n - i) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hsub]
      simp only [Finset.sum_insert (by simp; omega : (0 : ℕ) ∉ ({n - 2, n - 1, n} : Finset ℕ)),
        Finset.sum_insert (by simp; omega : n - 2 ∉ ({n - 1, n} : Finset ℕ)),
        Finset.sum_insert (by simp; omega : n - 1 ∉ ({n} : Finset ℕ)),
        Finset.sum_singleton]
      rw [show n - (n - 2) = 2 by omega, show n - (n - 1) = 1 by omega, Nat.sub_zero, Nat.sub_self]
      norm_num
  rw [hsum]
  by_cases hpar : n % 2 = 0
  · have hev : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow ⟨n / 2, by omega⟩
    simp only [hpar, ↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hev]
    ring
  · have hod : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow ⟨n / 2, by omega⟩
    simp only [hpar, ↓reduceIte, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, hod]
    ring

private lemma a_rec (n : ℕ) (hn : 6 < n) :
    (a n : ℤ) = 2 * a (n - 1) + a (n - 2) - 2 * a (n - 3) := by
  have h0 := a_closed n (by omega)
  have h1 := a_closed (n - 1) (by omega)
  have h2 := a_closed (n - 2) (by omega)
  have h3 := a_closed (n - 3) (by omega)
  set m := n - 3
  rw [h0, h1, h2, h3, show n - 1 = m + 2 by omega, show n - 2 = m + 1 by omega, show n = m + 3 by omega]
  ring

end OMA.P_oeis_a280610_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a280610_c2.main :=
  ⟨OMA.P_oeis_a280610_c2.a_closed, OMA.P_oeis_a280610_c2.a_rec⟩
