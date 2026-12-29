import OMAReductions.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1
/-!
Adapted under Apache License 2.0 from:
OpenAI, openai/math (https://github.com/openai/math,
commit 0364b3e0, license Apache-2.0),
paths lean/OAI/AlgebraicGeometry/Seshadri/*.lean.
-/

theorem OMA.solution : OMA.R_wp_nagata_biran_conjecture_R2_H4_R1_H2_R1_H2_R1.H1 :=
  fun k s hs _ L => OAI.MaximalSeshadri.Projective.finite_plane_H1 k s hs L
