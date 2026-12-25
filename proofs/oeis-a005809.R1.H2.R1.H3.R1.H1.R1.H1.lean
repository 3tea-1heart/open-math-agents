import OMAReductions.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Check all even arguments in the stated interval and beyond it, without the
carry constraints. To avoid large factorials the scan carries one entry of
Pascal's triangle. Move down 2 times in column n, then diagonally once;
the exact divisions follow from the corresponding binomial identities.
-/
namespace ChooseThreeEven

private def val (n : ℕ) := Nat.choose (3*n) n

private def down (n m c : ℕ) := c * (m+1) / (m+1-n)

private lemma down_spec (n m : ℕ) (h : n ≤ m) :
    down n m (m.choose n) = (m+1).choose n := by
  exact Nat.div_eq_of_eq_mul_left (by omega : 0 < m+1-n) (Nat.choose_mul_succ_eq m n)

private def step (n c : ℕ) : ℕ :=
  let c := down n (3*n) c
  let c := down n (3*n+1) c
  (3*n+1+1+1) * c / (n+1)

private theorem step_val (n : ℕ) : step n (val n) = val (n+1) := by
  simp only [step, val]
  rw [down_spec _ _ (by omega), down_spec _ _ (by omega),
    show 3*(n+1) = (3*n+1+1+1) by omega]
  exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos n) (Nat.add_one_mul_choose_eq _ _)

-- The second step advances directly to the next index of the same parity.
private def valid (n c : ℕ) := decide (c % (n^3) ≠ 3 % (n^3))

private def scan : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k+1, n, c => valid n c && scan k (n+2) (step (n+1) (step n c))

private lemma extract {k n : ℕ} (hs : scan k n (val n) = true) :
    ∀ i < k, valid (n+2*i) (val (n+2*i)) = true := by
  induction k generalizing n with
  | zero => intros; omega
  | succ k ih =>
    rw [scan, Bool.and_eq_true, step_val, step_val] at hs
    rintro (_|i) hi
    · exact hs.1
    · rw [show n+2*(i+1) = n+2+2*i by omega]
      exact ih hs.2 i (by omega)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
private theorem checked : scan 4096 2 (val 2) = true := by decide +kernel

private theorem bounded {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 8192)
    (he : n % 2 = 0) : valid n (val n) = true := by
  have ht := extract checked ((n-2)/2) (by omega)
  rwa [show 2+2*((n-2)/2) = n by omega] at ht

end ChooseThreeEven

theorem OMA.solution : OMA.R_oeis_a005809_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro n lo hi he _ _ _ _ _ _
  have h := ChooseThreeEven.bounded (by omega : 2 ≤ n) (by omega) he
  rw [ChooseThreeEven.valid, decide_eq_true_eq] at h
  exact h
