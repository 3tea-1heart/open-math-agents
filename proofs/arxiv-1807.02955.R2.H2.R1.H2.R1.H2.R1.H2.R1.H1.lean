import OMAReductions.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents@42074e5 中 arxiv-1807.02955.R1.H2 的 Mathlib 移植。
原陈述 @faddat，原 R1 @bigdegenenergy。此处改为直接比较行列式的七层归约。
-/

namespace OAI.PiExponent.DeterminantContradiction
open Filter
open scoped Topology
theorem actualMean_bounds {nu : ℝ} (d : FixedData nu) (H : ℝ) (hH : 0 < H) :
    0 ≤ actualMean d H ∧ actualMean d H ≤ (d.base.theta : ℝ) := by
  exact ⟨MatrixArithmetic.meanRowWeight_nonneg _ _ _ _ hH.le,
    MatrixArithmetic.meanRowWeight_le_theta (finiteDenominators d)
      (finiteDenominators_two_le d) (Nat.zero_lt_of_lt d.K_pos)
      d.v0_pos d.base.theta_pos hH⟩
theorem tendsto_collisionRate {nu : ℝ} (d : FixedData nu) :
    Tendsto (collisionRate d) atTop (𝓝 (collisionLimit d)) := by
  have hv : 0 < d.v0 := by exact_mod_cast d.v0_pos
  have ht : 0 < d.base.theta := by exact_mod_cast d.base.theta_pos
  have hA : 0 < d.base.A := by exact_mod_cast d.base.A_pos
  have hh := MatrixCounting.tendsto_collisionRatio d.K d.v0 d.base.theta d.base.A
    (finiteDenominators d) hv ht hA (finiteDenominators_two_le d)
    collisionConstant d.base.eta
  have he : collisionConstant * d.base.eta ^ 2 * (d.K : ℝ) *
      (d.base.theta : ℝ) ^ d.m /
      (((d.m : ℝ) + 1) * (d.v0 : ℝ) * (d.base.A : ℝ) ^ d.m) =
        collisionLimit d := by
    unfold collisionLimit
    ring
  rw [he] at hh
  exact hh
end OAI.PiExponent.DeterminantContradiction

open Filter OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro nu hnu d error herror
  have hsum : Tendsto (fun H : ℝ => d.arithmeticError + d.analyticError + error H)
      atTop (𝓝 (d.arithmeticError + d.analyticError + 0)) :=
    tendsto_const_nhds.add herror
  have hsmall : ∀ᶠ H : ℝ in atTop,
      d.arithmeticError + d.analyticError + error H <
        nu * ((d.base.A : ℝ) * (1 - d.base.eta) - d.base.theta) -
          (1 - d.base.theta) :=
    hsum.eventually (Iio_mem_nhds (by simpa using d.error_sum_lt_gap))
  have hdiff : Tendsto (fun H : ℝ =>
      collisionRate d H - (1 + d.arithmeticError + d.analyticError + error H))
      atTop (𝓝 (collisionLimit d - (1 + d.arithmeticError + d.analyticError + 0))) :=
    (tendsto_collisionRate d).sub (tendsto_const_nhds.add herror)
  have hlarge : ∀ᶠ H : ℝ in atTop,
      0 < collisionRate d H - (1 + d.arithmeticError + d.analyticError + error H) := by
    apply hdiff.eventually (Ioi_mem_nhds ?_)
    have hh := d.collision_exceeds_error_sum
    change 1 + d.arithmeticError + d.analyticError < collisionLimit d at hh
    linarith
  filter_upwards [hsmall, hlarge, eventually_gt_atTop (0 : ℝ)] with H hs hl hH
  refine ⟨hH, ?_⟩
  have hb := actualMean_bounds d H hH
  apply lt_of_not_ge
  intro hu
  exact determinant_bounds_inconsistent nu d.base.theta
    ((d.base.A : ℝ) * (1 - d.base.eta)) (actualMean d H)
    d.arithmeticError d.analyticError (error H) (collisionRate d H)
    (-(1 - actualMean d H) - d.arithmeticError)
    (by linarith) hb.1 hb.2 hs (by linarith) le_rfl hu
