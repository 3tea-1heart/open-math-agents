import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-! The supplied list of residues lies entirely above the bound on n. -/

private theorem outside_range {xs : List ℕ} {n m : ℕ}
    (hn : n ≤ 301) (h : n % m ∈ xs) (large : ∀ a ∈ xs, 301 < a) : False :=
  (Nat.not_lt_of_le (le_trans (Nat.mod_le n m) hn)) (large _ h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro n _ hn _ h
  exact False.elim (outside_range hn h (by decide +kernel))
