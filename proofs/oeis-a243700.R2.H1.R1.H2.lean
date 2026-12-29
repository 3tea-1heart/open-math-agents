import OMAReductions.R_oeis_a243700_R2_H1_R1

-- Step oeis-a243700.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a243700.R2.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (a : ℕ → ℕ), 1 < a 1 → IsA243700 a →       Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)         atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

theorem OMA.solution : OMA.R_oeis_a243700_R2_H1_R1.H2 :=
  λ _ h p ↦ (h.ne' p.1.2.1).elim
