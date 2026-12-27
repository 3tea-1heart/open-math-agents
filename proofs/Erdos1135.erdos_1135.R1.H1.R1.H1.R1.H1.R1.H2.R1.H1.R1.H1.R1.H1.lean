import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @jmillertasirio
/-! A single iterate gives descent across the whole interval. -/

open CollatzConjecture

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2500000 in
private theorem common_descent : ∀ i : Fin 300,
    collatzStep^[109] (i.val + 2) < i.val + 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hl hu _ _
  have h := common_descent ⟨n - 2, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at h
  exact ⟨109, h⟩
