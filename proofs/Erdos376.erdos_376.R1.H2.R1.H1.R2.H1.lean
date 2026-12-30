import OMAReductions.R_Erdos376_erdos_376_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @jmillertasirio
/-! Use the extra digit when R = r + 1 and a zero digit otherwise.
The two possible endpoints are encoded by adding either zero or b. -/

open OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos376_erdos_376_R1_H2_R1_H1_R2.H1 := by
  intro b d n z r R H hb hd digits prefixEq rlo rhi near
  have bp : 0 < b := by omega
  obtain ⟨bound, direct, reflected⟩ := low172 b d n r hb hd digits
  have split : ∃ a < b, n = z / b^R * b^R + a * b^r + n % b^r := by
    rw [← prefixEq]
    rcases (show R = r ∨ R = r + 1 by omega) with h | h
    · subst R
      refine ⟨0, bp, ?_⟩
      rw [zero_mul, add_zero, mul_comm, Nat.div_add_mod]
    · subst R
      refine ⟨n / b^r % b, Nat.mod_lt _ bp, ?_⟩
      calc
        n = b^(r+1) * (n / b^(r+1)) + n % b^(r+1) := (Nat.div_add_mod _ _).symm
        _ = _ := by rw [pow_succ, Nat.mod_mul]; ring
  obtain ⟨a, ha, hs⟩ := split
  rcases near with small | large
  · refine ⟨a, by omega, n % b^r, small, direct, ?_⟩
    rw [if_pos ha, Nat.mod_eq_of_lt ha]
    exact hs
  · refine ⟨a + b, by omega, (b^r-1)/2 - n % b^r, by omega, reflected, ?_⟩
    rw [if_neg (by omega : ¬a + b < b), Nat.add_mod_right, Nat.mod_eq_of_lt ha,
      Nat.sub_sub_self bound]
    exact hs
