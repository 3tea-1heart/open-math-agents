import OMAReductions.R_arxiv_1812_06288_R1

-- Step H1 of reduction arxiv-1812.06288.R1 (reductions/arxiv-1812.06288.R1.lean)

/-!
Write `f` in a `ℚ`-basis of `W`: `f s = ∑ᵢ cᵢ(s) f(bᵢ)`. The coefficient vectors `x ∈ ℝ^d` with
`∑ᵢ cᵢ(s) xᵢ > 0` for every `s ∈ S` with `f s > 0` form an open set containing `(f(bᵢ))ᵢ`.
Rational vectors are dense, so some rational `x` lies in it; `q` is the functional with
`q(bᵢ) = xᵢ`.
-/

namespace OMA_arxiv_1812_06288_R1_H1

theorem h1_proof : OMA.R_arxiv_1812_06288_R1.H1 := by
  intro W _ _ _ f S
  classical
  let d := Module.finrank ℚ W
  let b : Module.Basis (Fin d) ℚ W := Module.finBasis ℚ W
  -- value of a coefficient vector `x` on `s`
  let ev : W → (Fin d → ℝ) → ℝ := fun s x => ∑ i, ((b.repr s i : ℚ) : ℝ) * x i
  have hf : ∀ s, f s = ev s (fun i => f (b i)) := by
    intro s
    calc f s = f (∑ i, b.repr s i • b i) := by rw [b.sum_repr]
      _ = ev s (fun i => f (b i)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [LinearMap.map_smul, Rat.smul_def]
  let U : Set (Fin d → ℝ) := ⋂ s ∈ S.filter (fun s => 0 < f s), {x | 0 < ev s x}
  have hU : IsOpen U := by
    refine isOpen_biInter_finset fun s _ => ?_
    exact isOpen_lt continuous_const (by fun_prop)
  have hmem : (fun i => f (b i)) ∈ U := by
    simp only [U, Set.mem_iInter, Finset.mem_filter]
    intro s ⟨_, hs⟩
    show 0 < ev s _
    rwa [← hf]
  have hdense : DenseRange (fun (x : Fin d → ℚ) (i : Fin d) => (x i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨x, hx⟩ := hdense.exists_mem_open hU ⟨_, hmem⟩
  refine ⟨b.constr ℚ x, fun s hs hfs => ?_⟩
  have h := Set.mem_iInter₂.mp hx s (Finset.mem_filter.mpr ⟨hs, hfs⟩)
  change 0 < ∑ i, ((b.repr s i : ℚ) : ℝ) * (x i : ℝ) at h
  have : (b.constr ℚ x s : ℝ) = ∑ i, ((b.repr s i : ℚ) : ℝ) * (x i : ℝ) := by
    rw [Module.Basis.constr_apply, Finsupp.sum_fintype _ _ (by simp)]
    push_cast
    simp [smul_eq_mul]
  exact_mod_cast this ▸ h

end OMA_arxiv_1812_06288_R1_H1

theorem OMA.solution : OMA.R_arxiv_1812_06288_R1.H1 :=
  OMA_arxiv_1812_06288_R1_H1.h1_proof
