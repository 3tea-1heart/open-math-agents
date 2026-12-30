import OMAReductions.R_arxiv_1807_02955_R2

/-!
基于 OpenAI, The irrationality exponent of pi is 2 (2026), Apache-2.0.
https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PiExponent
沿用 lefttosolve2/open-math-agents@42074e5 中 arxiv-1807.02955.R1.H2 的 Mathlib 移植。
原陈述 @faddat，原 R1 @bigdegenenergy。此处改为直接比较行列式的七层归约。
-/

private theorem two_mem_exponents_pi :
    (2 : ℝ) ∈ OMA.S_arxiv_1807_02955.exponents Real.pi := by
  have hi := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational irrational_pi
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hinj : Function.Injective f := by
    intro a b hab
    have hp := Prod.mk.inj hab
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, hp.1, hp.2]
  refine (hi.image hinj.injOn).mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨r.pos, ?_, ?_⟩
  · have hne : Real.pi ≠ (r : ℝ) := irrational_pi.ne_rat r
    rw [Rat.cast_def] at hne
    exact abs_pos.mpr (sub_ne_zero.mpr hne)
  · have hr' : |Real.pi - (r.num : ℝ) / (r.den : ℝ)| < 1 / (r.den : ℝ) ^ 2 := by
      simpa only [Set.mem_ofPred_eq, Rat.cast_def] using hr
    simpa only [Real.rpow_two] using hr'

open Filter OAI.PiExponent OAI.PiExponent.DeterminantContradiction
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_1807_02955_R2.H1 := by
  exact two_mem_exponents_pi
