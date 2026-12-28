import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! First try subtracting 1. For the five inputs with 9 ∣ n - 1,
subtract 4 instead, except at 1054 where 1050 still has a square factor. -/

private def exponent (n : ℕ) : ℕ :=
  if n = 1054 then 3 else if n % 9 = 1 then 2 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 900000 in
private theorem sqf : ∀ i : Fin 38,
    let n := 1050 + 4 * i.val
    2 ^ exponent n ≤ n ∧ Squarefree (n - 2 ^ exponent n) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R2_H3_R1_H2_R1.H1 := by
  intro n hl hu hr
  have h := sqf ⟨(n - 1050) / 4, by omega⟩
  dsimp only at h
  rw [show 1050 + 4 * ((n - 1050) / 4) = n by omega] at h
  exact ⟨n - 2 ^ exponent n, exponent n, h.2, (Nat.sub_add_cancel h.1).symm⟩
