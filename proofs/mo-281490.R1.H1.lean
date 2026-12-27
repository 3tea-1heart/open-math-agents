import OMAReductions.R_mo_281490_R1

-- Credit: @bigdegenenergy.
-- Credit: @cenyejinxi
-- Credit: @xterLeVrai (shortening)

open scoped ContDiff
open OMA.S_mo_281490

private theorem flat {n : ℕ} (a : Fin n → ℝ → ℝ) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hp : ∀ i u, 0 < a i u) (x : E n) (i j : Fin n) :
    ricci (fun y => Matrix.diagonal (fun l => a l (y l))) x i j = 0 := by
  have hd (k) := (ha k).differentiable (by simp)
  -- One rule covers both the metric entries and the connection coefficients.
  have part (P : Prop) [Decidable P] (b : ℝ → ℝ) (y : E n) (k l : Fin n)
      (hb : DifferentiableAt ℝ b (y l)) :
      partialDir k (fun z => if P then b (z l) else 0) y =
        if P ∧ k = l then deriv b (y l) else 0 := by
    by_cases h : P
    · let L : E n →L[ℝ] ℝ := EuclideanSpace.proj l
      simp only [if_pos h, h, true_and]
      change fderiv ℝ (b ∘ L) y _ = _
      rw [(hb.hasDerivAt.comp_hasFDerivAt y L.hasFDerivAt).fderiv]
      simp [L, eq_comm]
    · simp [h, partialDir]
  let b (k : Fin n) (u : ℝ) := 1 / 2 * ((a k u)⁻¹ * deriv (a k) u)
  have gamma (y : E n) (k i j : Fin n) :
      christoffel (fun z => Matrix.diagonal (fun l => a l (z l))) y k i j =
        if k = i ∧ k = j then b k (y k) else 0 := by
    have hinv : (Matrix.diagonal (fun l => a l (y l)))⁻¹ =
        Matrix.diagonal (fun l => (a l (y l))⁻¹) :=
      Matrix.inv_eq_left_inv (by simp [(hp _ _).ne'])
    have dp (k i j : Fin n) := part (i = j) (a i) y k i (hd i _)
    simp [christoffel, hinv, Matrix.diagonal_apply, dp, ite_mul]
    by_cases k = i <;> by_cases k = j <;> by_cases i = j <;> simp_all [b, ne_comm]
  simp only [ricci, gamma, eq_self, true_and, and_true, sub_add_eq_add_sub, sub_sub, sub_eq_zero]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · have hb : DifferentiableAt ℝ (b k) (x k) := (differentiableAt_const _).mul
      (((hd k _).inv (hp k _).ne').mul ((contDiff_infty.mp (ha k) 2).differentiable_deriv_two _))
    rw [part _ _ _ _ _ hb, part _ _ _ _ _ hb]
    simp [eq_comm]
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases k = l <;> by_cases k = j <;> simp_all

theorem OMA.solution : OMA.R_mo_281490_R1.H1 := by
  intro n T _ g hsep he t ht x
  ext i j
  simpa [sub_eq_zero] using norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => g r x i j)
    (fun s hs => by
      have ⟨a, ha, hp, hg⟩ := hsep s hs
      simpa [funext hg, flat a ha hp] using he s hs x i j) (fun _ _ => norm_zero.le) t ht
