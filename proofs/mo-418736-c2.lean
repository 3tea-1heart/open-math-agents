import OMAStatements.S_mo_418736_c2

theorem OMA.solution : type_of% @OMA.S_mo_418736_c2.main := by
  intro A _ _ N₁ N₂ h h1 h2
  by_contra hc
  push Not at hc
  apply h
  have key : ∀ a : A, ∃ β : ℂ, a = β • (1 : A) := by
    intro a
    have p1 : 0 ≤ N₁ a := apply_nonneg _ _
    have p2 : 0 ≤ N₂ a := apply_nonneg _ _
    set e : ℝ := 1 / (N₁ a + N₂ a + 1)
    have he : 0 < e := by positivity
    have hn : ‖(e : ℂ)‖ = e := by simp [abs_of_pos he]
    obtain ⟨α, hα⟩ := hc (1 + (e : ℂ) • a)
      (by rw [add_sub_cancel_left, map_smul_eq_mul, hn, one_div_mul_eq_div,
            div_lt_one (by positivity)]; linarith)
      (by rw [add_sub_cancel_left, map_smul_eq_mul, hn, one_div_mul_eq_div,
            div_lt_one (by positivity)]; linarith)
    refine ⟨(e : ℂ)⁻¹ * (α - 1), ?_⟩
    have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
    rw [mul_smul, sub_smul, ← hα, one_smul, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ he', one_smul]
  ext a
  obtain ⟨β, rfl⟩ := key a
  rw [map_smul_eq_mul, map_smul_eq_mul, h1, h2]
