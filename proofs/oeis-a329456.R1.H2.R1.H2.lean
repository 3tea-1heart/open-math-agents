import OMAReductions.R_oeis_a329456_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Every tail is valid, so the first term of a least sequence is a
minimum. If it were at least four, we could lower its parity class by
two and raise the other by two. This preserves all prime pair sums. -/

open OMA.S_oeis_a329456

private def shift (p x : ℕ) := if x % 2 = p then x - 2 else x + 2

private theorem pair (p x y : ℕ) (hp : p < 2) (hx : 4 ≤ x) (hy : 4 ≤ y) :
    (shift p x + shift p y).Prime ↔ (x + y).Prime := by
  by_cases h : x % 2 = y % 2
  · have a : ¬ (x+y).Prime := fun hq => by
      have := hq.eq_two_or_odd
      omega
    have b : ¬ (shift p x + shift p y).Prime := fun hq => by
      have he := hq.eq_two_or_odd
      unfold shift at he
      split_ifs at he <;> omega
    simp [a,b]
  · have : shift p x + shift p y = x+y := by
      unfold shift
      split_ifs <;> omega
    rw [this]

private theorem least_start {a : ℕ → ℕ} (ha : Valid a)
    (hm : ∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) : a 0 ≤ 3 := by
  have start (b : ℕ → ℕ) (hb : Valid b) : a 0 ≤ b 0 := by
    rcases hm b hb with e | ⟨i, hi, he⟩
    · exact (congrFun e 0).le
    cases i with
    | zero => exact hi.le
    | succ i => exact (he 0 (Nat.succ_pos _)).le
  by_contra! h
  have lower (i : ℕ) : 4 ≤ a i := by
    have ht : Valid (fun j => a (i+j)) := by
      refine ⟨fun j k hjk => Nat.add_left_cancel (ha.1 hjk), fun n => ?_⟩
      simpa only [primeSumCount, Nat.add_assoc] using ha.2 (i+n)
    exact Nat.le_trans h (start _ ht)
  let p := a 0 % 2
  have valid : Valid (fun i => shift p (a i)) := by
    constructor
    · intro i j hij
      apply ha.1
      have := lower i
      have := lower j
      change shift p (a i) = shift p (a j) at hij
      unfold shift at hij
      split_ifs at hij <;> omega
    · intro n
      have hs (i j : ℕ) := pair p (a i) (a j) (Nat.mod_lt _ (by decide)) (lower i) (lower j)
      simpa only [primeSumCount, hs] using ha.2 n
  have hh := start _ valid
  simp only [shift, p, if_true] at hh
  omega

theorem OMA.solution : OMA.R_oeis_a329456_R1_H2_R1.H2 := by
  intro a h ha hm
  have := least_start ha hm
  omega
