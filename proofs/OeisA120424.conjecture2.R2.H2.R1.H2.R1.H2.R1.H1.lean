import OMAReductions.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1_H2_R1

-- Step OeisA120424.conjecture2.R2.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA120424.conjecture2.R2.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156270
open OeisA120424

private def gap (x : ℕ) : Bool :=
  decide (2 ^ x.log2 < x ∧ x < 2 ^ (x.log2 + 1))

private theorem gap_ne {x : ℕ} (h : gap x = true) (k : ℕ) : x ≠ 2 ^ k := by
  rw [gap, decide_eq_true_eq] at h
  rcases le_or_gt k x.log2 with hk | hk
  · exact ne_of_gt (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) h.1)
  · exact ne_of_lt (lt_of_lt_of_le h.2 (Nat.pow_le_pow_right (by decide) hk))

-- At index i the arguments x,y are f(a(i)) and f(a(i+1)).
private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t+1, i, x, y =>
    (decide (i ≤ 300) || gap x) && scan t (i+1) y (f (y+x))

private theorem sound (t i j : ℕ) (hi : i ≤ j) (hj : j < i+t) (lo : 300 < j)
    (ok : scan t i (f (a i)) (f (a (i+1))) = true) : gap (f (a j)) = true := by
  induction t generalizing i with
  | zero => omega
  | succ t ih =>
    rw [scan, Bool.and_eq_true] at ok
    by_cases h : i = j
    · subst i
      simpa [Nat.not_le.mpr lo] using ok.1
    · exact ih (i+1) (by omega) (by omega) ok.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem cert : scan 601 0 1 3 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA120424_conjecture2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro i k lo hi _ eq
  have h := sound 601 0 i (Nat.zero_le _) (by omega) lo cert
  exact (gap_ne h (k+1) eq).elim
