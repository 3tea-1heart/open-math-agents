import OMAReductions.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
基于 OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents@42074e5 中 arxiv-1807.02955.R1.H2 的 Mathlib 移植。
原陈述 @faddat，原 R1 @bigdegenenergy。此处改为直接比较行列式的七层归约。
-/

namespace OAI.PiExponent.InterpolationMatrix
theorem exists_full_row_minor_of_surjective
    {R C K : Type*} [Fintype R] [Fintype C] [DecidableEq R] [Field K]
    (A : Matrix R C K) (hA : Function.Surjective A.mulVecLin) :
    ∃ selection : R → C, Function.Injective selection ∧
      (A.submatrix id selection).det ≠ 0 := by
  classical
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hA
  have hexp : (A * B).det =
      ∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i := by
    calc
      (A * B).det = ∑ p : R → C, ∑ σ : Equiv.Perm R,
          ((Equiv.Perm.sign σ : ℤ) : K) * ∏ i, A (σ i) (p i) * B (p i) i := by
        simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
          Finset.mul_sum, Fintype.piFinset_univ]
        rw [Finset.sum_comm]
      _ = ∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i := by
        apply Finset.sum_congr rfl
        intro p hp
        simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq,
          Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
  have hsum : (∑ p : R → C, (A.submatrix id p).det * ∏ i, B (p i) i) ≠ 0 := by
    rw [← hexp, hB, Matrix.det_one]
    exact one_ne_zero
  obtain ⟨p, _, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  have hdet : (A.submatrix id p).det ≠ 0 := by
    intro h
    apply hp
    rw [h, zero_mul]
  refine ⟨p, ?_, hdet⟩
  intro i j hij
  by_contra hne
  exact hdet (Matrix.det_zero_of_column_eq hne (fun k => congrArg (A k) hij))
end OAI.PiExponent.InterpolationMatrix

open Filter OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_1807_02955_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro ν _ d H hsurj
  obtain ⟨s, _, hs⟩ :=
    InterpolationMatrix.exists_full_row_minor_of_surjective (actualMatrix d H) hsurj
  exact ⟨s, hs⟩
