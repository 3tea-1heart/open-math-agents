import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H2
open OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1
open Finset Real Chebyshev

private lemma pi_bound (t : ℕ) (ht : 100 ≤ t) : 3 * t.primeCounting ≤ t := by
  have h := Nat.primeCounting_add_le (a := 30) (k := 90) (by decide) (by decide) (t - 90)
  rw [Nat.add_sub_of_le (by omega : 90 ≤ t),
    show Nat.primeCounting 90 = 24 by decide +kernel,
    show Nat.totient 30 = 8 by decide +kernel] at h
  omega

theorem powers : H2 := by
  intro n hn
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ht : 100 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hp := pi_bound n.sqrt ht
  rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib]
  have aux : (∑ p ∈ n.primesLE, ((Nat.log p n : ℝ) * log p - log p)) ≤
      ∑ p ∈ n.primesLE, if p ≤ n.sqrt then log (n : ℝ) else 0 := by
    refine sum_le_sum fun p h => ?_
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
    have hl : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast hpr.one_le)
    split_ifs with hs
    · apply (sub_le_self _ hl).trans
      apply Real.le_log_of_pow_le (mod_cast hpr.pos)
      exact_mod_cast Nat.pow_log_le_self p (by omega : n ≠ 0)
    · have hh : Nat.log p n < 2 :=
        Nat.log_lt_of_lt_pow (by omega) (Nat.sqrt_lt'.mp (by omega))
      have hh' : (Nat.log p n : ℝ) ≤ 1 := by exact_mod_cast (by omega : Nat.log p n ≤ 1)
      nlinarith
  have he : (n.primesLE.filter fun p => p ≤ n.sqrt) = n.sqrt.primesLE := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE]
    have := Nat.sqrt_le_self n
    grind
  rw [← sum_filter, he, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting] at aux
  have hp' : 3 * (n.sqrt.primeCounting : ℝ) ≤ n.sqrt := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_right hp' hlog]

end OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1.H2 := OMA.P_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1_H2.powers
