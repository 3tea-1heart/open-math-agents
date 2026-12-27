import OMAReductions.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The whole interval lies between two consecutive powers of four. -/

private theorem five_digits {r : ℕ} (hl : 300 < r) (hu : r ≤ 600) :
    (Nat.digits 4 r).length = 5 := by
  have lo : 4 < (Nat.digits 4 r).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 4) r).mpr (by omega)
  have hi : (Nat.digits 4 r).length ≤ 5 :=
    (Nat.digits_length_le_iff (by decide : 1 < 4) r).mpr (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a263613_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro r n m hl hu hn _ hlong
  have h := five_digits hl hu
  omega
