import OMAReductions.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents@42074e5 中 arxiv-1807.02955.R1.H2 的 Mathlib 移植。
原陈述 @faddat，原 R1 @bigdegenenergy。此处改为直接比较行列式的七层归约。
-/

namespace OAI.PiExponent.AdmissibleMatrixInterpolation
open DeterminantContradiction AdmissibleBlowupGeometry
variable {ν : ℝ} (d : FixedData ν)
theorem actualMatrix_surjective_of_packetMap (n : ℕ)
    (hpacket : Function.Surjective (packetMap d n)) :
    Function.Surjective (actualMatrix d ((n : ℝ) * (scale d).radius)).mulVecLin := by
  have h := actualMatrix_surjective_of_formalPackets d
    ((n : ℚ) * (scale d).radius) (fun P : WeightedPolynomials d n => P.val)
    (fun P => by simpa only [Rat.cast_mul, Rat.cast_natCast] using P.property) hpacket
  have hc : (((n : ℚ) * (scale d).radius : ℚ) : ℝ) =
      (n : ℝ) * (scale d).radius := by push_cast; rfl
  exact hc ▸ h
end OAI.PiExponent.AdmissibleMatrixInterpolation

open Filter OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open scoped Topology
open OAI.PiExponent.AdmissibleMatrixInterpolation OAI.PiExponent.AdmissibleBlowupGeometry

theorem OMA.solution : OMA.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro ν _ d n hp
  exact actualMatrix_surjective_of_packetMap d n hp
