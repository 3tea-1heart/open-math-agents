import OMAReductions.R_oeis_a329456_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Every tail is valid, so the first term of a least sequence is a
minimum. If it were at least two, we could lower its parity class by
one and raise the other by one. This preserves all prime pair sums. -/

open OMA.S_oeis_a329456

private def shift (p x : ℕ) := if x % 2 = p then x - 1 else x + 1

private theorem pair (p x y : ℕ) (hp : p < 2) (hx : 2 ≤ x) (hy : 2 ≤ y) (hne : x ≠ y) :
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
    (hm : ∀ b : ℕ → ℕ, Valid b → a = b ∨ LexLess a b) : a 0 ≤ 1 := by
  have start (b : ℕ → ℕ) (hb : Valid b) : a 0 ≤ b 0 := by
    rcases hm b hb with e | ⟨i, hi, he⟩
    · exact (congrFun e 0).le
    cases i with
    | zero => exact hi.le
    | succ i => exact (he 0 (Nat.succ_pos _)).le
  by_contra! h
  have lower (i : ℕ) : 2 ≤ a i := by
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
      rw [← ha.2 n]
      unfold primeSumCount
      congr 1
      ext ij
      simp only [Finset.mem_filter]
      by_cases hlt : ij.1 < ij.2
      · have he := pair p _ _ (Nat.mod_lt _ (by decide)) (lower (n+ij.1.val))
          (lower (n+ij.2.val)) (ha.1.ne (by omega))
        simp only [he]
      · simp [hlt]
  have hh := start _ valid
  simp only [shift, p, if_true] at hh
  omega

theorem OMA.solution : OMA.R_oeis_a329456_R1_H1_R1.H2 := by
  intro a h ha hm
  have := least_start ha hm
  omega
