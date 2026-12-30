import OMAReductions.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1

/-!
At a nonzero entry the preceding drop in this band is always one.
This rules out the proposed start of a new segment, independently of
the location or existence of its final zero.
-/
open OMA.S_oeis_a186254 (u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in
private theorem drops : ∀ j : Fin 601, 300 < j.val → u 2 (j.val-1) ≠ 0 →
    Nat.gcd (u 2 (j.val-1)) (2*j.val-1) = 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a186254_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro j n lo hi _ _ _ _ nz down
  exact False.elim (down (drops ⟨j,by omega⟩ lo nz))
