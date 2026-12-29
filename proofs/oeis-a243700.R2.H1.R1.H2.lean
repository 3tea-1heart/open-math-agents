import OMAReductions.R_oeis_a243700_R2_H1_R1

-- Step oeis-a243700.R2.H1.R1.H2: hypothesis H2 of reduction oeis-a243700.R2.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (a : ℕ → ℕ), 1 < a 1 → IsA243700 a →       Tendsto (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, a k : ℕ) : ℝ)/(n : ℝ)^2)         atTop (𝓝 (Real.sqrt 3 / 6 + 1 / 2))

theorem OMA.solution : OMA.R_oeis_a243700_R2_H1_R1.H2 := by
  unfold OMA.R_oeis_a243700_R2_H1_R1.H2
  intro a h1 ha
  unfold OMA.S_oeis_a243700.IsA243700 OMA.S_oeis_a243700.IsValidA243700 at ha
  have h := ha.1.2.1
  omega
