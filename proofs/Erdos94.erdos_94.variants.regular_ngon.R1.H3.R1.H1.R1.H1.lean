import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1

/-!
The polygon in this branch is too large. Its first n + 1 vertices
lie on the upper semicircle and have distinct first coordinates.
The assumed positive similarity ratio preserves their distinctness.
-/

-- Credit: @qwe75983 with OpenAI Codex

open Finset EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos94_erdos_94_variants_regular_ngon_R1_H3_R1_H1_R1.H1 := by
  intro n hn P hcard _ _ h
  obtain ⟨q, f, c, hq, hc, hdist, hsub, _⟩ := h
  have hinj : Function.Injective f := by
    intro x y hxy
    have hzero := hdist x y
    rw [hxy, dist_self] at hzero
    exact dist_eq_zero.mp ((mul_eq_zero.mp hzero.symm).resolve_left hc.ne')
  let θ (i : ℕ) : ℝ := 2 * Real.pi * i / q
  let v (i : ℕ) : ℝ² := !₂[Real.cos (θ i), Real.sin (θ i)]
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have arc {i : ℕ} (hi : i ∈ range (n + 1)) : θ i ∈ Set.Icc (0 : ℝ) Real.pi := by
    rw [mem_range] at hi
    have hle : (2 : ℝ) * i ≤ q := by exact_mod_cast (show 2 * i ≤ q by omega)
    refine ⟨by unfold θ; positivity, (div_le_iff₀ hq').mpr ?_⟩
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hle Real.pi_pos.le
  have hle : (range (n + 1)).card ≤ P.card := by
    apply card_le_card_of_injOn (fun i => f (v i))
    · intro i hi
      have hi' : i < n + 1 := mem_range.mp hi
      exact hsub (mem_image.mpr ⟨v i, mem_image.mpr ⟨i, mem_range.mpr (by omega), rfl⟩, rfl⟩)
    · intro i hi j hj hij
      have hcos : Real.cos (θ i) = Real.cos (θ j) :=
        congrArg (fun x : ℝ² => x 0) (hinj hij)
      have heq := Real.strictAntiOn_cos.injOn (arc hi) (arc hj) hcos
      have hmul := (div_left_inj' hq'.ne').mp heq
      exact_mod_cast (mul_left_cancel₀ (show (2 : ℝ) * Real.pi ≠ 0 by positivity) hmul)
  rw [card_range, hcard] at hle
  exact False.elim (Nat.not_succ_le_self n hle)
