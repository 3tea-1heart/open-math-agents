import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Only the entries m+2 and m+8 are needed: both are proper multiples of 3.
Thus an all-Good progression forces two power residues to be 1. We check
the progression m = 103 + 360k by iterated squaring, without any of the
auxiliary order assumptions in the reduction.
-/
namespace TwoPositions

open OMA.S_oeis_a230668

private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k+1, n =>
    let r := residue m k (n/2)
    r*r*(2^(n%2)) % m

private theorem residue_eq (m k n : ℕ) (hn : n < 2^k) :
    residue m k n = 2^n % m := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, residue]
  | succ k ih =>
    rw [pow_succ] at hn
    have hr : residue m k (n/2) ≡ 2^(n/2) [MOD m] := by
      unfold Nat.ModEq
      rw [ih _ (by omega), Nat.mod_mod]
    have hs := ((hr.mul hr).mul_right (2^(n%2)))
    rw [← pow_add, ← pow_add, show n/2+n/2+n%2=n by omega] at hs
    exact hs

private lemma forced {n : ℕ} (hn : 3 < n) (hd : n % 3 = 0) (hu : n < 2^21)
    (h : Good n) : residue n 21 (n-1) = 1 := by
  rcases h with hp | ⟨_, hp⟩
  · have := (Nat.prime_def_lt.mp hp).2 3 hn (Nat.dvd_of_mod_eq_zero hd)
    omega
  · rwa [residue_eq n 21 (n-1) (by omega)]

private def both (m : ℕ) :=
  decide (residue (m+2) 21 (m+2-1) = 1) && decide (residue (m+8) 21 (m+8-1) = 1)

private def scan : ℕ → Bool
  | 0 => true
  | k+1 => !both (103+360*k) && scan k

private lemma at_index (k i : ℕ) (hs : scan k = true) (hi : i < k) :
    both (103+360*i) = false := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, Bool.not_eq_true'] at hs
    rcases eq_or_ne i k with rfl | hn
    · exact hs.1
    · exact ih hs.2 (by omega)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked : scan 4096 = true := by decide +kernel

private theorem obstruction (m : ℕ) (hu : m < 1474560) (h : m % 180 = 103)
    (h8 : m % 8 = 7) : ¬ (Good (m+2) ∧ Good (m+8)) := by
  rintro ⟨ha, hb⟩
  have he : 103 + 360*(m/360) = m := by omega
  have hw := at_index 4096 (m/360) checked (by omega)
  rw [he] at hw
  have ht : both m = true := by
    rw [both, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨forced (n := m+2) (by omega) (by omega) (by norm_num; omega) ha,
      forced (n := m+8) (by omega) (by omega) (by norm_num; omega) hb⟩
  rw [ht] at hw
  contradiction

end TwoPositions

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m _ hi h h8 _ hall
  exact TwoPositions.obstruction m (by omega) h h8 ⟨hall 1 (by decide), hall 4 (by decide)⟩
