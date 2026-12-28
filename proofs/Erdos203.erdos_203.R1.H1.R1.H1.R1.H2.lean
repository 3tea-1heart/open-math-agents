import OMAReductions.R_Erdos203_erdos_203_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos203.erdos_203.R1.H1.R1.H1.R1.H2
-- Credit: @SultanovIlnur
-- In ZMod p, g ^ u = g ^ (u % orderOf g); with orderOf g = d this depends only on u mod d,
-- and d ∣ N gives g ^ N = g ^ 0 = 1.

theorem OMA.solution : OMA.R_Erdos203_erdos_203_R1_H1_R1_H1_R1.H2 := by
  intro p g d N _ _ hd hdN
  have key : ∀ u v : ℕ, u ≡ v [MOD d] → g ^ u ≡ g ^ v [MOD p] := by
    intro u v huv
    have h : (g : ZMod p) ^ u = (g : ZMod p) ^ v := by
      rw [← pow_mod_orderOf, hd, show u % d = v % d from huv, ← hd, pow_mod_orderOf]
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact h
  refine ⟨?_, key⟩
  have h0 := key N 0 (Nat.modEq_zero_iff_dvd.mpr hdN)
  simpa using h0
