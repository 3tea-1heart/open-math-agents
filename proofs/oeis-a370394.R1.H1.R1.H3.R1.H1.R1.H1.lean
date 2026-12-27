import OMAReductions.R_oeis_a370394_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A common iteration count suffices on this progression. -/

open OMA.S_oeis_a370394

private theorem descent : ∀ i : Fin 11,
    let q := 27 * i.val + 7
    f^[42] (4374*q + 4275) < 4374*q + 4275 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a370394_R1_H1_R1_H3_R1_H1_R1.H1 := by
  intro q hq hr
  have h := descent ⟨q / 27, by omega⟩
  dsimp only at h
  rw [show 27 * (q / 27) + 7 = q by omega] at h
  exact ⟨42, h⟩
