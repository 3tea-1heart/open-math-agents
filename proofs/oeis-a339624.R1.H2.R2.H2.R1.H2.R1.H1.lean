import OMAReductions.R_oeis_a339624_R1_H2_R2_H2_R1_H2_R1

-- Step oeis-a339624.R1.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a339624.R1.H2.R2.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156186
open OMA.S_oeis_a339624

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem powers : ∀ i : Fin 300,
    let x := i.val + 301
    ¬ Pal (x^6) ∧ ¬ Pal (x^8) ∧ ¬ Pal (x^9) := by
  unfold Pal
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a339624_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro x e lo hi _ he _
  have h := powers ⟨x - 301, by omega⟩
  dsimp only at h
  rw [Nat.sub_add_cancel (by omega : 301 ≤ x)] at h
  rcases he with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2
