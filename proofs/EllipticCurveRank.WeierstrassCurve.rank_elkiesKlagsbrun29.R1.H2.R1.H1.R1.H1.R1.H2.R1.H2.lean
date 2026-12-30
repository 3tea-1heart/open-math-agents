import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
The monotone implication from generation below the Belabas bound 217403 to
generation below the Bach bound 1253940.
-/

open Polynomial
open scoped nonZeroDivisors

theorem OMA.solution :
    OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
  dsimp only
  intro hsmall
  apply eq_top_iff.mpr
  rw [← hsmall]
  apply AddSubgroup.closure_mono
  rintro x ⟨⟨Q, hQprime, hQnorm⟩, rfl⟩
  exact ⟨⟨Q, hQprime, by omega⟩, rfl⟩

