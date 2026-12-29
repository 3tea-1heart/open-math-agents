import OMAReductions.R_oeis_a067126_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The size bounds alone put the product below the proposed lower endpoint. -/

private theorem product_bound {p q : ℕ} (hp : p ≤ 600) (hq : 32 * q < p ^ 2) :
    p * q < 6750000 := by
  have hs : p ^ 2 ≤ 600 ^ 2 := Nat.pow_le_pow_left hp 2
  have hq' : q ≤ 11249 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hp hq') (by decide)

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro p q a b _ hp _ _ _ _ hq ha _ _ hlt
  have h := hlt.trans (product_bound hp hq)
  omega
