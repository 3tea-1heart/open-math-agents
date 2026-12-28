import OMAStatements.S_oeis_a082630
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring

/-!
The pair (C,S) gives the coefficients of (2+√3)^k. Each step
accounts for two outputs. Work with the two Lucas values together,
so the recurrence supplies both quotient formulas directly.
-/

namespace OMA.P_oeis_a082630

open OMA.S_oeis_a082630

private def pair : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | k + 1 => let (c, s) := pair k; (2 * c + 3 * s, c + 2 * s)

private abbrev C (k : ℕ) := (pair k).1
private abbrev S (k : ℕ) := (pair k).2
private lemma CS (k : ℕ) : C (k + 1) = 2 * C k + 3 * S k ∧ S (k + 1) = C k + 2 * S k := ⟨rfl, rfl⟩

private lemma norm_bounds (k : ℕ) : (C k) ^ 2 = 3 * (S k) ^ 2 + 1 ∧ S k < C k ∧ 5 * S k < 3 * C k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [(CS k).1, (CS k).2]
    exact ⟨by nlinarith only [ih.1], by omega, by omega⟩

private lemma stream_vals (k : ℕ) :
    stream (2 * k) = (C k + 3 * S k, C k + S k) ∧ stream (2 * k + 1) = (2 * C k + 4 * S k, C k + S k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have := (norm_bounds k).2.2
    rw [show 2 * (k+1) = 2*k+1+1 by omega, stream.eq_2 (2*k+1+1), stream.eq_2 (2*k+1), ih.2,
        (CS k).1, (CS k).2]
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq] <;> omega

private lemma numerators (k : ℕ) :
    lower (2 * k) = 3 * S k ∧ lower (2 * k + 1) = C k + 3 * S k ∧
    lower (2 * k + 2) = 3 * C k + 6 * S k ∧ lower (2 * k + 3) = 5 * C k + 9 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h4 : lower (2 * k + 4) = 4 * lower (2 * k + 2) - lower (2 * k) := rfl
    have h5 : lower (2 * k + 5) = 4 * lower (2 * k + 3) - lower (2 * k + 1) := rfl
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma denominators (k : ℕ) :
    denominator (2 * k + 1) = C k ∧ denominator (2 * k + 2) = C k + S k ∧ denominator (2 * k + 3) = 2 * C k + 3 * S k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc : 0 < C k := by have := (norm_bounds k).2.1; omega
    have h4 : denominator (2 * k + 4) = 3 * C k + 5 * S k := by
      change (1 + denominator (2 * k + 2) * denominator (2 * k + 3)) / denominator (2 * k + 1) = _
      rw [ih.2.1, ih.2.2, ih.1]
      exact Nat.div_eq_of_eq_mul_left hc (by nlinarith only [(norm_bounds k).1])
    have h5 : denominator (2 * k + 5) = 7 * C k + 12 * S k := by
      change (1 + denominator (2 * k + 3) * denominator (2 * k + 4)) / denominator (2 * k + 2) = _
      rw [ih.2.2, h4, ih.2.1]
      exact Nat.div_eq_of_eq_mul_left (by omega) (by nlinarith only [(norm_bounds k).1])
    rw [(CS k).1, (CS k).2]; simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] at *; omega

private lemma lucas (k : ℕ) :
    lucasU (2*k+1) = (C k+3*S k)*(C k+S k) ∧
    lucasU (2*k+2) = (2*C k+4*S k)*(2*C k+3*S k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h : lucasU (2*k+3) = (C (k+1)+3*S (k+1))*(C (k+1)+S (k+1)) := by
      rw [lucasU, ih.2, ih.1, (CS k).1, (CS k).2]
      exact Nat.sub_eq_of_eq_add (by ring)
    rw [Nat.mul_succ]
    refine ⟨h, ?_⟩
    rw [lucasU, h, ih.2, (CS k).1, (CS k).2]
    exact Nat.sub_eq_of_eq_add (by ring)

private lemma pell_orbits (x y : ℕ) (hp : pell x y) :
    ∃ k : ℕ, (x = C k ∧ y = 3 * S k) ∨ (x = C k + S k ∧ y = C k + 3 * S k) := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    obtain ⟨pos, eq⟩ := hp
    have lo : 3*x^2 ≤ y^2+3 := by omega
    have hi : y^2 < 3*x^2 := by omega
    by_cases small : x = 1
    · subst x
      have hy : y ≤ 1 := by by_contra! h; nlinarith
      interval_cases y
      · exact ⟨0, Or.inl (by decide)⟩
      · exact ⟨0, Or.inr (by decide)⟩
    · have hx2 : 2 ≤ x := by omega
      have xy : x < y := by by_contra! h; nlinarith
      have yx : y < 2 * x := by by_contra! h; nlinarith
      have half : 3 * x ≤ 2 * y := by by_contra! h; nlinarith
      let u := 2 * x - y; let v := 2 * y - 3 * x
      have hbal : 3 * u ^ 2 + y ^ 2 = v ^ 2 + 3 * x ^ 2 := by
        dsimp only [u, v]; zify [yx.le, half]; ring
      obtain ⟨k, prior | prior⟩ := ih u (by omega) v ⟨by omega, by omega⟩
      · exact ⟨k + 1, Or.inl (by rw [(CS k).1, (CS k).2]; omega)⟩
      · exact ⟨k + 1, Or.inr (by rw [(CS k).1, (CS k).2]; omega)⟩

end OMA.P_oeis_a082630

open OMA.P_oeis_a082630 OMA.S_oeis_a082630

theorem OMA.solution : type_of% @OMA.S_oeis_a082630.main := by
  suffices h : ∀ n, 1 ≤ n → pell (denominator n) (lower (n-1)) ∧
      a n = lower (n-1)+denominator n ∧ a n = lucasU n / denominator (n+1) by
    refine ⟨fun n hn => ⟨(h n hn).1,(h n hn).2.1⟩, fun x y hp => ?_, fun n hn => (h n hn).2.2⟩
    obtain ⟨k, h | h⟩ := pell_orbits x y hp
    · exact ⟨2*k+1, by omega, (denominators k).1.trans h.1.symm, (numerators k).1.trans h.2.symm⟩
    · exact ⟨2*k+2, by omega, (denominators k).2.1.trans h.1.symm, (numerators k).2.1.trans h.2.symm⟩
  intro n hn
  obtain ⟨k,rfl|rfl⟩ : ∃ k, n = 2*k+1 ∨ n = 2*k+2 := ⟨(n-1)/2, by omega⟩
  · have := (norm_bounds k).2.1
    rw [a, Nat.add_sub_cancel, (stream_vals k).1, (numerators k).1, (denominators k).1,
        (lucas k).1, (denominators k).2.1, Nat.mul_div_cancel _ (by omega)]
    have : 3*(C k)^2 = (3*S k)^2+3 := by nlinarith only [(norm_bounds k).1]
    unfold pell; dsimp; omega
  · have := (norm_bounds k).2.1
    rw [a, show 2*k+2-1 = 2*k+1 by omega, (stream_vals k).2, (numerators k).2.1,
        (denominators k).2.1, (lucas k).2, (denominators k).2.2, Nat.mul_div_cancel _ (by omega)]
    have : 3*(C k+S k)^2 = (C k+3*S k)^2+2 := by nlinarith only [(norm_bounds k).1]
    unfold pell; dsimp; omega
