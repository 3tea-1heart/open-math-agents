import OMAReductions.R_arxiv_1912_07129_R1_H1_R1

open Set OMA.S_arxiv_1912_07129
open scoped Manifold ContDiff

theorem OMA.solution : OMA.R_arxiv_1912_07129_R1_H1_R1.H1 := by
  intro n m F ε hodd hFc _
  let P : C(unitInterval × V n, V m) :=
    { toFun := fun p => ((1 : ℝ) - (p.1 : ℝ)) • F p.2
      continuous_toFun :=
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (hFc.comp continuous_snd) }
  refine ⟨P, fun x => ?_, fun s x => ?_, ?_, fun s => ⟨?_, fun x hx => False.elim hx⟩⟩
  · change ((1 : ℝ) - ((0 : unitInterval) : ℝ)) • F x = F x
    simp
  · change ((1 : ℝ) - (s : ℝ)) • F (-x) = -(((1 : ℝ) - (s : ℝ)) • F x)
    rw [hodd x, smul_neg]
  · have hzero : (fun x : V n => P (1, x)) = fun _ => (0 : V m) := by
      ext x i
      change (((1 : ℝ) - ((1 : unitInterval) : ℝ)) • F x) i = 0
      simp
    rw [hzero]
    exact differentiable_const 0
  · refine ⟨∅, isOpen_empty, Subset.rfl, ?_⟩
    intro x hx
    exact False.elim hx
