import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1
import Mathlib

open Arxiv.«2607.05739» Finset

private lemma gauss_prod_norm_pos (s : Finset ℕ) :
    0 < (∏ k ∈ s, (⟨1, (k : ℤ)⟩ : GaussianInt)).norm := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Zsqrtd.norm]
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Zsqrtd.norm_mul]
    have hfac : 0 < (⟨1, (k : ℤ)⟩ : GaussianInt).norm := by
      dsimp [Zsqrtd.norm]
      nlinarith
    exact mul_pos hfac ih

theorem OMA.solution :
    OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1.H1 := by
  intro j _
  dsimp only
  intro hC hA m _ _ hEq
  set n := (((Ico (4^j) (4 * 4^j)).filter (fun n : ℕ => 8*(n:ℤ)*|A n| ≤ |B n|)).max' hC)
  have hB : B n = 0 := by
    change A n = 0 at hA
    change B n = A n * m at hEq
    rw [hA, zero_mul] at hEq
    exact hEq
  have hz : gaussProd n = 0 := by
    ext
    · exact hA
    · exact hB
  have hpos : 0 < (gaussProd n).norm := gauss_prod_norm_pos (Icc 1 n)
  rw [hz] at hpos
  simp [Zsqrtd.norm] at hpos
