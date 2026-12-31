import OMAStatements.S_oeis_a190036_c2
import Mathlib.Tactic

namespace OMA.P_oeis_a190036_c2

open OMA.S_oeis_a190036_c2

private def ext3Val (m a b c : ℕ) : ℤ :=
  match a, b, c with
  | 1, 0, 0 => match m with | 0 | 1 | 2 | 3 => 0 | _ => ((m : ℤ) * ((m : ℤ) - 1)) / 2 - 4
  | 1, 1, 0 | 1, 1, 1 => match m with | 0 | 1 | 2 => 0 | 3 => 2 | _ => ((m : ℤ) * ((m : ℤ) + 1)) / 2 - 4
  | 2, 0, 0 => match m with | 0 | 1 => 0 | 2 => 1 | 3 => 2 | _ => (m : ℤ) - 1
  | 2, 1, 0 | 2, 1, 1 => match m with | 0 | 1 => 0 | 2 => 2 | 3 => 4 | _ => (m : ℤ) + 1
  | 2, 2, 0 | 2, 2, 2 => match m with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | _ => (m : ℤ)
  | 2, 2, 1 => match m with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | _ => (m : ℤ) + 1
  | 3, 1, 0 | 3, 1, 1 => match m with | 0 => 0 | 1 => 1 | _ => 2
  | 3, 2, 1 | 3, 2, 2 | 3, 3, 1 => match m with | 0 => 0 | _ => 1
  | 4, 0, 0 | 4, 1, 0 | 4, 1, 1 | 4, 2, 0 | 4, 2, 1 | 4, 2, 2
  | 4, 3, 0 | 4, 3, 1 | 4, 3, 2 | 4, 3, 3
  | 4, 4, 0 | 4, 4, 1 | 4, 4, 2 | 4, 4, 3 | 4, 4, 4 => 1
  | _, _, _ => 0

private lemma q_pred_step (m : ℤ) : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd,
      Int.mul_ediv_cancel' (by rw [mul_comm]; exact (Int.even_mul_succ_self m).two_dvd)]
  ring

private lemma q_succ_step (m : ℤ) : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 1 + 1) / 2 := by
  apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, Int.mul_ediv_cancel' (Int.even_mul_succ_self m).two_dvd,
      Int.mul_ediv_cancel' (Int.even_mul_succ_self (m + 1)).two_dvd]
  ring

private lemma ext3_step (m a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ a) (hc : c ≤ b) (hm : 4 ≤ m) :
    (∑ x ∈ Finset.range 5, if a ≤ x ∧ fits x [a, b, c] = true then ext3Val m x a b else 0) =
      ext3Val (m + 1) a b c := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have h1 : ext3Val (k + 4) 1 1 0 = ext3Val (k + 5) 1 0 0 := by
    dsimp only [ext3Val]
    push_cast; ring_nf
  have h2 : ext3Val (k + 4) 1 1 1 + ext3Val (k + 4) 2 1 1 = ext3Val (k + 5) 1 1 0 := by
    dsimp only [ext3Val]
    have := q_succ_step ((k + 4 : ℕ) : ℤ)
    push_cast at this ⊢; have he : (k : ℤ) + 4 + 1 = k + 5 := by ring
    rw [he] at this ⊢; linarith
  rw [show k + 4 + 1 = k + 5 by omega]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> (try omega)
  all_goals simp [fits]
  all_goals try (exact h1)
  all_goals try (exact h2)
  all_goals (simp [ext3Val]; try omega)

private lemma ext3_eq (m a b c : ℕ) (t : List ℕ) (ha : a ≤ 4) (hb : b ≤ a) (hc : c ≤ b) :
    extend m (a :: b :: c :: t) = ext3Val m a b c := by
  induction m generalizing a b c t with
  | zero =>
    interval_cases a <;> interval_cases b <;> interval_cases c <;> (try omega) <;> simp [extend, ext3Val]
  | succ m ih =>
    rw [extend]
    have hsum : (∑ x ∈ Finset.range 5,
        if (a :: b :: c :: t).headD 0 ≤ x ∧ fits x (a :: b :: c :: t) = true
        then extend m (x :: a :: b :: c :: t) else (0 : ℤ)) =
      ∑ x ∈ Finset.range 5,
        if a ≤ x ∧ fits x [a, b, c] = true then ext3Val m x a b else (0 : ℤ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx4 : x ≤ 4 := by have := Finset.mem_range.mp hx; omega
      by_cases h1 : a ≤ x ∧ fits x [a, b, c] = true
      · have h1' : (a :: b :: c :: t).headD 0 ≤ x ∧ fits x (a :: b :: c :: t) = true := h1
        rw [if_pos h1', if_pos h1]; exact ih x a b (c :: t) hx4 h1.1 hb
      · have h1' : ¬((a :: b :: c :: t).headD 0 ≤ x ∧ fits x (a :: b :: c :: t) = true) := h1
        rw [if_neg h1', if_neg h1]
    rw [hsum]
    by_cases hm4 : 4 ≤ m
    · exact ext3_step m a b c ha hb hc hm4
    · have hm0123 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hm0123 with rfl | rfl | rfl | rfl <;>
        (interval_cases a <;> interval_cases b <;> interval_cases c <;> (try omega); all_goals decide)

private lemma seq_closed (n : ℕ) (hn : 4 ≤ n) :
    OMA.S_oeis_a190036_c2.sequence n = (n : ℤ) ^ 2 + 3 * n - 1 := by
  by_cases hn4 : n = 4
  · subst hn4; decide
  unfold OMA.S_oeis_a190036_c2.sequence
  rw [if_neg (by omega : n ≠ 0), show n + 2 = (n - 1) + 3 by omega]
  have h1 : ∀ m : ℕ, extend (m + 3) [] =
      ∑ a ∈ Finset.range 5, ∑ b ∈ Finset.range 5, (if a ≤ b then
        ∑ c ∈ Finset.range 5, (if b ≤ c ∧ fits c [b, a] = true then ext3Val m c b a else (0 : ℤ))
      else (0 : ℤ)) := by
    intro m
    rw [show m + 3 = (m + 2) + 1 by omega, extend]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha4 : a ≤ 4 := by have := Finset.mem_range.mp ha; omega
    simp only [List.headD_nil, Nat.zero_le, fits, and_self, ↓reduceIte]
    rw [show m + 2 = (m + 1) + 1 by omega, extend]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb4 : b ≤ 4 := by have := Finset.mem_range.mp hb; omega
    by_cases hab : a ≤ b
    · have hab' : [a].headD 0 ≤ b ∧ fits b [a] = true := ⟨hab, rfl⟩
      rw [if_pos hab', if_pos hab, extend]
      refine Finset.sum_congr rfl fun c hc => ?_
      have hc4 : c ≤ 4 := by have := Finset.mem_range.mp hc; omega
      by_cases hbc : b ≤ c ∧ fits c [b, a] = true
      · have hbc' : [b, a].headD 0 ≤ c ∧ fits c [b, a] = true := hbc
        rw [if_pos hbc']
        change extend m [c, b, a] = if b ≤ c ∧ fits c [b, a] = true then ext3Val m c b a else 0
        rw [if_pos hbc]; exact ext3_eq m c b a [] hc4 hbc.1 hab
      · have hbc' : ¬([b, a].headD 0 ≤ c ∧ fits c [b, a] = true) := hbc
        rw [if_neg hbc']
        change (0 : ℤ) = if b ≤ c ∧ fits c [b, a] = true then ext3Val m c b a else 0
        rw [if_neg hbc]
    · have hab' : ¬([a].headD 0 ≤ b ∧ fits b [a] = true) := fun hh => hab hh.1
      rw [if_neg hab', if_neg hab]
  rw [h1 (n - 1)]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n - 1 = k + 4 := ⟨n - 5, by omega⟩
  have hn_eq : (n : ℤ) = (k : ℤ) + 5 := by omega
  rw [hk, hn_eq]
  have hsum5 : ∀ (f : ℕ → ℤ), (∑ x ∈ Finset.range 5, f x) = f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [hsum5, fits, ext3Val]
  norm_num
  have hd : (20 + (k : ℤ) * 9 + (k : ℤ) ^ 2) / 2 * 2 = 20 + (k : ℤ) * 9 + (k : ℤ) ^ 2 := by
    have hfac : 20 + (k : ℤ) * 9 + (k : ℤ) ^ 2 = ((k : ℤ) + 4) * ((k : ℤ) + 5) := by ring
    rw [hfac]
    exact Int.ediv_mul_cancel (by
      have := Int.even_mul_succ_self ((k : ℤ) + 4)
      rw [show (k : ℤ) + 4 + 1 = (k : ℤ) + 5 by ring] at this
      exact this.two_dvd)
  have hev : ((k : ℤ) + 4) * ((k : ℤ) + 4 + 1) / 2 * 2 = ((k : ℤ) + 4) * ((k : ℤ) + 4 + 1) :=
    Int.ediv_mul_cancel (Int.even_mul_succ_self ((k : ℤ) + 4)).two_dvd
  linarith

private lemma seq_rec (k : ℕ) :
    OMA.S_oeis_a190036_c2.sequence (k + 7) =
      3 * OMA.S_oeis_a190036_c2.sequence (k + 6) -
      3 * OMA.S_oeis_a190036_c2.sequence (k + 5) +
      OMA.S_oeis_a190036_c2.sequence (k + 4) := by
  rw [seq_closed (k + 7) (by omega), seq_closed (k + 6) (by omega),
      seq_closed (k + 5) (by omega), seq_closed (k + 4) (by omega)]
  push_cast; ring

private lemma seq_gf (n : ℕ) :
    lag 0 n - 3 * lag 1 n + 3 * lag 2 n - lag 3 n = numerator n := by
  by_cases hn : n ≤ 6
  · interval_cases n <;> decide
  · simp only [lag, show 0 ≤ n by omega, show 1 ≤ n by omega, show 2 ≤ n by omega,
      show 3 ≤ n by omega, ↓reduceIte, Nat.sub_zero, numerator,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 6 by omega]
    have h := seq_rec (n - 7)
    rw [show n - 7 + 7 = n by omega, show n - 7 + 6 = n - 1 by omega,
        show n - 7 + 5 = n - 2 by omega, show n - 7 + 4 = n - 3 by omega] at h
    linarith

end OMA.P_oeis_a190036_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a190036_c2.main :=
  ⟨OMA.P_oeis_a190036_c2.seq_gf, OMA.P_oeis_a190036_c2.seq_rec⟩
