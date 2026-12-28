import OMAReductions.R_oeis_a030063_R3_H1_R1_H4_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
Substitute the proposed polynomial into the recurrence. The remaining
inhomogeneous term has a factor 4(ad)². The two coefficients of u and a
in the other factor vanish modulo 12.
-/

private theorem multiple (t u a : ℤ) : 12 ∣ t * (t^2-1) * (2*u+a*t) := by
  have coeff : ∀ x : ZMod 12,
      x * (x^2-1) * 2 = 0 ∧ x * (x^2-1) * x = 0 := by decide +kernel
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp
  push_cast
  obtain ⟨h, k⟩ := coeff (t : ZMod 12)
  linear_combination (u : ZMod 12) * h + (a : ZMod 12) * k

theorem OMA.solution : OMA.R_oeis_a030063_R3_H1_R1_H4_R1.H1 := by
  intro a d u f h0 h1 recF i
  induction i using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simp [h1, mul_add]
  | more n hn hn1 =>
    obtain ⟨p, hp⟩ := hn
    obtain ⟨q, hq⟩ := hn1
    obtain ⟨r, hr⟩ := multiple (↑n+1) u a
    refine ⟨(4*a*d+2)*q - p + r, ?_⟩
    rw [recF]
    push_cast at hp hq ⊢
    linear_combination (4*a*d+2)*hq - hp + 4*(a*d)^2*hr
