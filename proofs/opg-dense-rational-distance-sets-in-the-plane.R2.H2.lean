import OMAReductions.R_opg_dense_rational_distance_sets_in_the_plane_R2

-- Credit: @qwe75983 with OpenAI Codex

theorem OMA.solution : OMA.R_opg_dense_rational_distance_sets_in_the_plane_R2.H2 := by
  intro S hit x
  rw [Metric.mem_closure_iff]
  intro ε hε
  have window (t : ℝ) : ∃ a b : ℚ, a < b ∧
      ∀ y : ℝ, (a : ℝ) < y → y < (b : ℝ) → dist t y < ε / 2 := by
    obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show t - ε / 2 < t by linarith)
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show t < t + ε / 2 by linarith)
    refine ⟨a, b, by exact_mod_cast ha'.trans hb, ?_⟩
    intro y hy hy'
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨a, b, hab, h₀⟩ := window (x 0)
  obtain ⟨c, d, hcd, h₁⟩ := window (x 1)
  obtain ⟨y, hy, hya, hyb, hyc, hyd⟩ := hit a b c d hab hcd
  refine ⟨y, hy, ?_⟩
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
  have hs (u v : ℝ) (h : dist u v < ε / 2) : dist u v ^ 2 < (ε / 2) ^ 2 :=
    pow_lt_pow_left₀ h dist_nonneg (by decide)
  linarith [hs _ _ (h₀ _ hya hyb), hs _ _ (h₁ _ hyc hyd), sq_nonneg ε]
