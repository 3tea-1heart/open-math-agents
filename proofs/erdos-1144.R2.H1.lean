import OMAReductions.R_erdos_1144_R2
/-!
-- Source: https://github.com/PalomarArchive/saasom--Erdos1144--564cda7eec9d (commit 697b6ac, Apache-2.0)
-- Credit: saasom; @laurilehtinen (Lean 4.33.1 port)
-/
theorem OMA.solution : OMA.R_erdos_1144_R2.H1 := by
  exact @intervalIntegral_conj
