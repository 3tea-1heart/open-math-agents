import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-
Cloitre's recurrence, OEIS A186254, parameter 2. Check the jump itself:
the destination of every non-unit step from a positive term satisfies
the square bound, with no assumption about any subsequent descent.
Thread the current value through the check instead of evaluating u from
scratch at every index.
-/
namespace CloitreJumps

open OMA.S_oeis_a186254

private def run : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, i, v =>
    let d := v.gcd (2*(i+2)-1)
    let w := ((v : ℤ) - d).natAbs
    (v == 0 || d == 1 || decide (2*(i+2) < w^2)) && run k (i+1) w

private theorem sound (k i : ℕ) (h : run k i (u 2 (i+1)) = true) :
    ∀ j, i+2 ≤ j → j < i+2+k → u 2 (j-1) ≠ 0 →
      (u 2 (j-1)).gcd (2*j-1) ≠ 1 → 2*j < (u 2 j)^2 := by
  induction k generalizing i with
  | zero => intros; omega
  | succ k ih =>
    rw [run, Bool.and_eq_true] at h
    intro j lo hi hv hd
    rcases eq_or_ne j (i+2) with rfl | hn
    · change u 2 (i+1) ≠ 0 at hv
      change (u 2 (i+1)).gcd (2*(i+2)-1) ≠ 1 at hd
      rw [u]
      simpa only [beq_iff_eq, Bool.or_eq_true, hv, hd, false_or, decide_eq_true_eq] using h.1
    · exact ih (i+1) h.2 j (by omega) (by omega) hv hd

set_option maxRecDepth 32000 in
set_option maxHeartbeats 2000000 in
private theorem checked : run 4095 0 1 = true := by decide +kernel

theorem jump (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ 4096) (hv : u 2 (j-1) ≠ 0)
    (hd : (u 2 (j-1)).gcd (2*j-1) ≠ 1) : 2*j < (u 2 j)^2 :=
  sound 4095 0 checked j lo (by omega) hv hd

end CloitreJumps

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H2_R1.H1 := by
  intro j _ hj lo _ _ _ hv hd
  exact CloitreJumps.jump j lo (by omega) hv hd
