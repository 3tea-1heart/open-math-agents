import OMAStatements.S_oeis_a053697_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a053697_c2

open OMA.S_oeis_a053697_c2 PowerSeries

private def rep84 : ℕ → List ℕ
  | 0 => []
  | k + 1 => 4 :: 8 :: rep84 k

private def rep73 : ℕ → List ℕ
  | 0 => []
  | k + 1 => 3 :: 7 :: rep73 k

private lemma rep84_lt11 (k : ℕ) : ∀ d ∈ rep84 k, d < 11 := by
  induction k with
  | zero => simp [rep84]
  | succ k ih =>
    intro d hd; simp only [rep84, List.mem_cons] at hd
    rcases hd with rfl | rfl | hd <;> [omega; omega; exact ih d hd]

private lemma rep84_inv (k : ℕ) :
    ((rep84 k).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) = rep73 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rep84, rep73, List.filter_cons, List.map_cons, ne_eq, show (4 : ℕ) ≠ 0 by decide, show (8 : ℕ) ≠ 0 by decide, not_false_eq_true, decide_true, ↓reduceIte, show 4 ^ 9 % 11 = 3 by decide, show 8 ^ 9 % 11 = 7 by decide]
    exact congrArg (3 :: 7 :: ·) ih

private lemma rep84_len (k : ℕ) : (rep84 k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep84, ih]; omega

private lemma rep73_len (k : ℕ) : (rep73 k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rep73, ih]; omega

private lemma ofDigits_append_digits (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ]
    ring

private lemma ofDigits_cast (b : ℕ) (l : List ℕ) :
    ((Nat.ofDigits b l : ℕ) : ℤ) = Nat.ofDigits (b : ℤ) l := by
  induction l with
  | nil => rfl
  | cons d t ih => simp [Nat.ofDigits, ih]

private lemma ofDigits_append_z (b : ℤ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    simp only [List.cons_append, Nat.ofDigits, ih, List.length_cons, pow_succ]
    ring

private lemma ofDigits_rep84_11_z (k : ℕ) :
    120 * (Nat.ofDigits 11 (rep84 k) : ℤ) = 92 * ((11 : ℤ) ^ (2 * k) - 1) := by
  induction k with
  | zero => simp [rep84, Nat.ofDigits]
  | succ k ih =>
    simp only [rep84, Nat.ofDigits, Nat.cast_ofNat,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    linarith

private lemma ofDigits_rep84_10_z (k : ℕ) :
    99 * (Nat.ofDigits 10 (rep84 k) : ℤ) = 84 * ((10 : ℤ) ^ (2 * k) - 1) := by
  induction k with
  | zero => simp [rep84, Nat.ofDigits]
  | succ k ih =>
    simp only [rep84, Nat.ofDigits, Nat.cast_ofNat,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    linarith

private lemma ofDigits_rep73_11_z (k : ℕ) :
    120 * (Nat.ofDigits 11 (rep73 k) : ℤ) = 80 * ((11 : ℤ) ^ (2 * k) - 1) := by
  induction k with
  | zero => simp [rep73, Nat.ofDigits]
  | succ k ih =>
    simp only [rep73, Nat.ofDigits, Nat.cast_ofNat,
      show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
    linarith

private lemma inv_of_lt11 (l : List ℕ) (h1 : ∀ d ∈ l, d < 11)
    (h2 : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    inv (Nat.ofDigits 11 l) =
      Nat.ofDigits 11 ((l.filter fun d => d ≠ 0).map fun d => d ^ 9 % 11) := by
  rw [inv, Nat.digits_ofDigits 11 (by decide) l h1 h2]

private lemma a_of_lt11 (l : List ℕ) (h1 : ∀ d ∈ l, d < 11)
    (h2 : ∀ h : l ≠ [], l.getLast h ≠ 0) :
    Nat.ofDigits 10 (Nat.digits 11 (Nat.ofDigits 11 l)) = Nat.ofDigits 10 l := by
  rw [Nat.digits_ofDigits 11 (by decide) l h1 h2]

private def vDigits (k r : ℕ) : List ℕ :=
  match r with
  | 0 => 7 :: rep84 (k - 1) ++ [3, 1]
  | 1 => rep84 k ++ [2]
  | 2 => 7 :: rep84 (k - 1) ++ [4, 9]
  | 3 => rep84 k ++ [3, 1]
  | 4 => 7 :: rep84 k ++ [2]
  | _ => rep84 k ++ [4, 9]

private lemma vDigits_lt11 (k r : ℕ) : ∀ d ∈ vDigits k r, d < 11 := by
  intro d hd
  match r with
  | 0 | 2 =>
    simp only [vDigits, List.cons_append, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | rfl | rfl | hd
    · omega
    · exact rep84_lt11 _ d hd
    · omega
    · omega
    · cases hd
  | 1 =>
    simp only [vDigits, List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | rfl
    · exact rep84_lt11 _ d hd
    · omega
  | 4 =>
    simp only [vDigits, List.cons_append, List.mem_cons, List.mem_append] at hd
    rcases hd with rfl | hd | rfl | hd
    · omega
    · exact rep84_lt11 _ d hd
    · omega
    · cases hd
  | 3 | 5 | _ + 6 =>
    simp only [vDigits, List.mem_append, List.mem_cons] at hd
    rcases hd with hd | rfl | rfl | hd
    · exact rep84_lt11 _ d hd
    · omega
    · omega
    · cases hd

private lemma vDigits_last_ne (k r : ℕ) : ∀ h : vDigits k r ≠ [], (vDigits k r).getLast h ≠ 0 := by
  intro h
  match r with
  | 0 => simp [vDigits]
  | 1 => simp [vDigits]
  | 2 => simp [vDigits]
  | 3 => simp [vDigits]
  | 4 => simp [vDigits]
  | 5 => simp [vDigits]
  | _ + 6 => simp [vDigits]

private lemma fm_cons_48 (l : List ℕ) :
    ((4 :: 8 :: l).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) =
      3 :: 7 :: (l.filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) := by
  simp [List.map_cons]

private lemma fm_cons_7 (l : List ℕ) :
    ((7 :: l).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) =
      8 :: (l.filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) := by
  simp [List.map_cons]

private lemma fm_31 :
    (([3, 1] : List ℕ).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) = [4, 1] := by decide

private lemma fm_49 :
    (([4, 9] : List ℕ).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) = [3, 5] := by decide

private lemma fm_2 :
    (([2] : List ℕ).filter fun d => d ≠ 0).map (fun d => d ^ 9 % 11) = [6] := by decide

private lemma v_closed (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : r < 6) :
    v (6 * k + r + 1) = Nat.ofDigits 11 (vDigits k r) := by
  induction k generalizing r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      interval_cases r <;> decide
    · have hm1 : 1 ≤ m := by omega
      have hrec : ∀ n : ℕ, 1 ≤ n → v (n + 1) = v n + inv (v n) := fun n hn => by
        cases n with | zero => omega | succ t => rfl
      have hadd : ∀ l₁ l₂ : List ℕ,
          (∀ d ∈ l₁, d < 11) → (∀ h : l₁ ≠ [], l₁.getLast h ≠ 0) →
          ∀ n : ℕ, 1 ≤ n → v n = Nat.ofDigits 11 l₁ →
          Nat.ofDigits (11 : ℤ) l₁ + Nat.ofDigits (11 : ℤ) ((l₁.filter fun d => d ≠ 0).map fun d => d ^ 9 % 11) =
            Nat.ofDigits (11 : ℤ) l₂ →
          v (n + 1) = Nat.ofDigits 11 l₂ := fun l₁ l₂ h1 h2 n hn hv heq => by
        rw [hrec n hn, hv, inv_of_lt11 l₁ h1 h2]
        have hc := ofDigits_cast 11 l₁; have hc2 := ofDigits_cast 11 ((l₁.filter fun d => d ≠ 0).map fun d => d ^ 9 % 11); have hc3 := ofDigits_cast 11 l₂
        simp only [Nat.cast_ofNat] at hc hc2 hc3
        rw [← hc, ← hc2, ← hc3] at heq
        exact_mod_cast heq
      have h0 : v (6 * (m + 1) + 0 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 0) := by
        rw [show 6 * (m + 1) + 0 + 1 = (6 * m + 5 + 1) + 1 by omega]
        refine hadd (vDigits m 5) (vDigits (m + 1) 0) (vDigits_lt11 m 5) (vDigits_last_ne m 5)
          (6 * m + 5 + 1) (by omega) (ih hm1 5 (by decide)) ?_
        have ha := ofDigits_rep84_11_z m
        have hb := ofDigits_rep73_11_z m
        simp only [vDigits, Nat.add_sub_cancel, List.cons_append, List.filter_append, List.map_append,
          rep84_inv, fm_49, ofDigits_append_z, Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      have h1 : v (6 * (m + 1) + 1 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 1) := by
        rw [show 6 * (m + 1) + 1 + 1 = (6 * (m + 1) + 0 + 1) + 1 by omega]
        refine hadd (vDigits (m + 1) 0) (vDigits (m + 1) 1) (vDigits_lt11 (m + 1) 0) (vDigits_last_ne (m + 1) 0)
          (6 * (m + 1) + 0 + 1) (by omega) h0 ?_
        have ha := ofDigits_rep84_11_z m
        have hb := ofDigits_rep73_11_z m
        simp only [vDigits, Nat.add_sub_cancel, rep84, List.cons_append, fm_cons_7,
          List.filter_append, List.map_append, rep84_inv, fm_31, ofDigits_append_z,
          Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      have h2 : v (6 * (m + 1) + 2 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 2) := by
        rw [show 6 * (m + 1) + 2 + 1 = (6 * (m + 1) + 1 + 1) + 1 by omega]
        refine hadd (vDigits (m + 1) 1) (vDigits (m + 1) 2) (vDigits_lt11 (m + 1) 1) (vDigits_last_ne (m + 1) 1)
          (6 * (m + 1) + 1 + 1) (by omega) h1 ?_
        have ha := ofDigits_rep84_11_z m
        have hb := ofDigits_rep73_11_z m
        simp only [vDigits, Nat.add_sub_cancel, rep84, List.cons_append, fm_cons_48,
          List.filter_append, List.map_append, rep84_inv, fm_2, ofDigits_append_z,
          Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      have h3v : v (6 * (m + 1) + 3 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 3) := by
        rw [show 6 * (m + 1) + 3 + 1 = (6 * (m + 1) + 2 + 1) + 1 by omega]
        refine hadd (vDigits (m + 1) 2) (vDigits (m + 1) 3) (vDigits_lt11 (m + 1) 2) (vDigits_last_ne (m + 1) 2)
          (6 * (m + 1) + 2 + 1) (by omega) h2 ?_
        have ha := ofDigits_rep84_11_z m
        have hb := ofDigits_rep73_11_z m
        simp only [vDigits, Nat.add_sub_cancel, rep84, List.cons_append, fm_cons_7,
          List.filter_append, List.map_append, rep84_inv, fm_49, ofDigits_append_z,
          Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      have h4 : v (6 * (m + 1) + 4 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 4) := by
        rw [show 6 * (m + 1) + 4 + 1 = (6 * (m + 1) + 3 + 1) + 1 by omega]
        refine hadd (vDigits (m + 1) 3) (vDigits (m + 1) 4) (vDigits_lt11 (m + 1) 3) (vDigits_last_ne (m + 1) 3)
          (6 * (m + 1) + 3 + 1) (by omega) h3v ?_
        have ha := ofDigits_rep84_11_z (m + 1)
        have hb := ofDigits_rep73_11_z (m + 1)
        simp only [vDigits, List.cons_append, List.filter_append, List.map_append,
          rep84_inv, fm_31, ofDigits_append_z, Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      have h5 : v (6 * (m + 1) + 5 + 1) = Nat.ofDigits 11 (vDigits (m + 1) 5) := by
        rw [show 6 * (m + 1) + 5 + 1 = (6 * (m + 1) + 4 + 1) + 1 by omega]
        refine hadd (vDigits (m + 1) 4) (vDigits (m + 1) 5) (vDigits_lt11 (m + 1) 4) (vDigits_last_ne (m + 1) 4)
          (6 * (m + 1) + 4 + 1) (by omega) h4 ?_
        have ha := ofDigits_rep84_11_z (m + 1)
        have hb := ofDigits_rep73_11_z (m + 1)
        simp only [vDigits, List.cons_append, fm_cons_7, List.filter_append, List.map_append,
          rep84_inv, fm_2, ofDigits_append_z, Nat.ofDigits, rep84_len, rep73_len]
        norm_num; linarith
      interval_cases r
      · exact h0
      · exact h1
      · exact h2
      · exact h3v
      · exact h4
      · exact h5

private lemma a_diff3 (n : ℕ) (hn : 7 ≤ n) :
    (a (n + 3) : ℤ) - 10 * (a n : ℤ) = if n % 2 = 1 then 14 else 7 := by
  set k := (n - 1) / 6
  set r := (n - 1) % 6
  have hk : 1 ≤ k := by omega
  have hr : r < 6 := by omega
  have hn_eq : n = 6 * k + r + 1 := by omega
  have h1 : a n = Nat.ofDigits 10 (vDigits k r) := by
    rw [a, hn_eq, v_closed k hk r hr, a_of_lt11 _ (vDigits_lt11 k r) (vDigits_last_ne k r)]
  rw [h1]
  interval_cases r
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits k 3) := by
      rw [a, show n + 3 = 6 * k + 3 + 1 by omega, v_closed k hk 3 (by decide),
        a_of_lt11 _ (vDigits_lt11 k 3) (vDigits_last_ne k 3)]
    rw [h2, if_pos (by omega : n % 2 = 1)]
    have ha := ofDigits_rep84_10_z (k - 1)
    rw [show k = (k - 1) + 1 by omega]
    have e1 : Nat.ofDigits 10 (vDigits ((k - 1) + 1) 0) = 7 + 10 * (Nat.ofDigits 10 (rep84 (k - 1)) + 10 ^ (2 * (k - 1)) * 13) := by
      simp only [vDigits, Nat.add_sub_cancel, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits ((k - 1) + 1) 3) = 4 + 10 * (8 + 10 * (Nat.ofDigits 10 (rep84 (k - 1)) + 10 ^ (2 * (k - 1)) * 13)) := by
      simp only [vDigits, rep84, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; linarith
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits k 4) := by
      rw [a, show n + 3 = 6 * k + 4 + 1 by omega, v_closed k hk 4 (by decide),
        a_of_lt11 _ (vDigits_lt11 k 4) (vDigits_last_ne k 4)]
    rw [h2, if_neg (by omega : ¬(n % 2 = 1))]
    have e1 : Nat.ofDigits 10 (vDigits k 1) = Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 2 := by
      simp only [vDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits k 4) = 7 + 10 * (Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 2) := by
      simp only [vDigits, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; ring
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits k 5) := by
      rw [a, show n + 3 = 6 * k + 5 + 1 by omega, v_closed k hk 5 (by decide),
        a_of_lt11 _ (vDigits_lt11 k 5) (vDigits_last_ne k 5)]
    rw [h2, if_pos (by omega : n % 2 = 1)]
    have ha := ofDigits_rep84_10_z (k - 1)
    rw [show k = (k - 1) + 1 by omega]
    have e1 : Nat.ofDigits 10 (vDigits ((k - 1) + 1) 2) = 7 + 10 * (Nat.ofDigits 10 (rep84 (k - 1)) + 10 ^ (2 * (k - 1)) * 94) := by
      simp only [vDigits, Nat.add_sub_cancel, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits ((k - 1) + 1) 5) = 4 + 10 * (8 + 10 * (Nat.ofDigits 10 (rep84 (k - 1)) + 10 ^ (2 * (k - 1)) * 94)) := by
      simp only [vDigits, rep84, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; linarith
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits (k + 1) 0) := by
      rw [a, show n + 3 = 6 * (k + 1) + 0 + 1 by omega, v_closed (k + 1) (by omega) 0 (by decide),
        a_of_lt11 _ (vDigits_lt11 (k + 1) 0) (vDigits_last_ne (k + 1) 0)]
    rw [h2, if_neg (by omega : ¬(n % 2 = 1))]
    have e1 : Nat.ofDigits 10 (vDigits k 3) = Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 13 := by
      simp only [vDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits (k + 1) 0) = 7 + 10 * (Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 13) := by
      simp only [vDigits, Nat.add_sub_cancel, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; ring
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits (k + 1) 1) := by
      rw [a, show n + 3 = 6 * (k + 1) + 1 + 1 by omega, v_closed (k + 1) (by omega) 1 (by decide),
        a_of_lt11 _ (vDigits_lt11 (k + 1) 1) (vDigits_last_ne (k + 1) 1)]
    rw [h2, if_pos (by omega : n % 2 = 1)]
    have ha := ofDigits_rep84_10_z k
    have e1 : Nat.ofDigits 10 (vDigits k 4) = 7 + 10 * (Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 2) := by
      simp only [vDigits, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits (k + 1) 1) = 4 + 10 * (8 + 10 * (Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 2)) := by
      simp only [vDigits, rep84, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; linarith
  · have h2 : a (n + 3) = Nat.ofDigits 10 (vDigits (k + 1) 2) := by
      rw [a, show n + 3 = 6 * (k + 1) + 2 + 1 by omega, v_closed (k + 1) (by omega) 2 (by decide),
        a_of_lt11 _ (vDigits_lt11 (k + 1) 2) (vDigits_last_ne (k + 1) 2)]
    rw [h2, if_neg (by omega : ¬(n % 2 = 1))]
    have e1 : Nat.ofDigits 10 (vDigits k 5) = Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 94 := by
      simp only [vDigits, ofDigits_append_digits, rep84_len]; rfl
    have e2 : Nat.ofDigits 10 (vDigits (k + 1) 2) = 7 + 10 * (Nat.ofDigits 10 (rep84 k) + 10 ^ (2 * k) * 94) := by
      simp only [vDigits, Nat.add_sub_cancel, List.cons_append, Nat.ofDigits, ofDigits_append_digits, rep84_len]; rfl
    rw [e1, e2]; push_cast; ring

private lemma a_rec (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = a (n - 2) + 10 * a (n - 3) - 10 * a (n - 5) := by
  by_cases h10 : n = 10
  · subst h10; decide
  by_cases h11 : n = 11
  · subst h11; decide
  have h1 := a_diff3 (n - 3) (by omega)
  have h2 := a_diff3 (n - 5) (by omega)
  rw [show n - 3 + 3 = n by omega] at h1
  rw [show n - 5 + 3 = n - 2 by omega] at h2
  have hpar : (n - 3) % 2 = (n - 5) % 2 := by omega
  rw [hpar] at h1
  linarith [h1, h2]

private lemma gf_eq :
    mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X ^ 3)) =
      (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6 + 10 * X ^ 8) : PowerSeries ℤ) := by
  have hden : ((1 - X : PowerSeries ℤ) * (1 + X) * (1 - 10 * X ^ 3)) =
      1 - X ^ 2 - C 10 * X ^ 3 + C 10 * X ^ 5 := by simp only [map_ofNat]; ring
  have hrhs : (X * (1 + 2 * X + 7 * X ^ 2 + 2 * X ^ 3 - X ^ 4 + 10 * X ^ 5 - 10 * X ^ 6 + 10 * X ^ 8) : PowerSeries ℤ) =
      X ^ 1 + C 2 * X ^ 2 + C 7 * X ^ 3 + C 2 * X ^ 4 - X ^ 5 + C 10 * X ^ 6 - C 10 * X ^ 7 + C 10 * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hden, hrhs]
  ext n
  have hlhs : PowerSeries.coeff n (mk (fun k => (a k : ℤ)) * (1 - X ^ 2 - C 10 * X ^ 3 + C 10 * X ^ 5)) =
      (a n : ℤ) - (if 2 ≤ n then (a (n - 2) : ℤ) else 0) -
        10 * (if 3 ≤ n then (a (n - 3) : ℤ) else 0) +
        10 * (if 5 ≤ n then (a (n - 5) : ℤ) else 0) := by
    rw [mul_add, mul_sub, mul_sub, mul_one, map_add, map_sub, map_sub,
      show mk (fun k => (a k : ℤ)) * (C 10 * X ^ 3) = C 10 * (mk (fun k => (a k : ℤ)) * X ^ 3) by ring,
      show mk (fun k => (a k : ℤ)) * (C 10 * X ^ 5) = C 10 * (mk (fun k => (a k : ℤ)) * X ^ 5) by ring,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow',
      PowerSeries.coeff_mul_X_pow']
    simp only [PowerSeries.coeff_mk]
  rw [hlhs]
  by_cases hn : n ≤ 9
  · have hbase : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 8 ∧ a 4 = 14 ∧
        a 5 = 27 ∧ a 6 = 94 ∧ a 7 = 137 ∧ a 8 = 284 ∧ a 9 = 947 := by
      refine ⟨by decide, by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, by decide⟩
    interval_cases n <;> (simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_X]; norm_num; try (simp only [hbase]; try norm_num))
  · have hrec := a_rec n (by omega)
    simp only [show 2 ≤ n by omega, show 3 ≤ n by omega, show 5 ≤ n by omega, ↓reduceIte,
      map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 4 by omega,
      show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega, show n ≠ 9 by omega,
      mul_zero, add_zero, sub_zero]
    linarith [hrec]

end OMA.P_oeis_a053697_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a053697_c2.main :=
  ⟨OMA.P_oeis_a053697_c2.a_rec, OMA.P_oeis_a053697_c2.gf_eq⟩
