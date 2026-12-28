import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2

/-!
# Proof of `Mandelbrot.density_of_hyperbolicity_general_exponent.R2.H2`

By induction on `k`, the second coordinate of the `k`-th step is a Lipschitz constant of `f^[k]`
on `closedBall z r`, where `f y = y ^ n + a` (mean value inequality). A strict return makes this
constant less than `1` at `k = m` and sends the closed disk into the open disk. The contraction
mapping theorem then gives a fixed point of `f^[m]` in the open disk, where the Lipschitz constant
also bounds the derivative.
-/

-- Step Mandelbrot.density_of_hyperbolicity_general_exponent.R2.H2
-- Credit: @ordinarybob

open Metric in
theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R2.H2 := by
  intro n a z r m hm hr hw
  let f : ℂ → ℂ := fun y ↦ y ^ n + a
  let step : ℂ × ℝ → ℂ × ℝ := fun s ↦ (s.1 ^ n + a, n * (‖s.1‖ + r * s.2) ^ (n - 1) * s.2)
  have key : ∀ k, (step^[k] (z, 1)).1 = f^[k] z ∧ 0 ≤ (step^[k] (z, 1)).2 ∧
      ∀ x ∈ closedBall z r, ∀ y ∈ closedBall z r,
        dist (f^[k] x) (f^[k] y) ≤ (step^[k] (z, 1)).2 * dist x y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      generalize step^[k] (z, 1) = s at ih ⊢
      obtain ⟨h1, h2, h3⟩ := ih
      have near : ∀ x ∈ closedBall z r, f^[k] x ∈ closedBall s.1 (r * s.2) := fun x hx ↦ by
        rw [h1, mul_comm]
        exact (h3 x hx z (mem_closedBall_self hr.le)).trans (mul_le_mul_of_nonneg_left hx h2)
      refine ⟨congrArg f h1, by dsimp [step]; positivity, fun x hx y hy ↦ ?_⟩
      have lip := (convex_closedBall _ _).norm_image_sub_le_of_norm_deriv_le (f := f)
        (C := n * (‖s.1‖ + r * s.2) ^ (n - 1)) (fun _ _ ↦ by fun_prop)
        (fun u hu ↦ ?_) (near y hy) (near x hx)
      · simp only [← dist_eq_norm] at lip
        exact lip.trans ((mul_le_mul_of_nonneg_left (h3 x hx y hy) (by positivity)).trans_eq
          (mul_assoc _ _ _).symm)
      · simp [f]
        gcongr
        exact norm_le_of_mem_closedBall hu
  obtain ⟨h1, h2, h3⟩ := key m
  replace hw : dist (f^[m] z) z + r * (step^[m] (z, 1)).2 < r := by
    rw [dist_eq_norm, ← h1]; exact hw
  have hL : (step^[m] (z, 1)).2 < 1 := by nlinarith [dist_nonneg (x := f^[m] z) (y := z)]
  have hmaps : Set.MapsTo f^[m] (closedBall z r) (ball z r) := fun x hx ↦ by
    have := (h3 x hx z (mem_closedBall_self hr.le)).trans (mul_le_mul_of_nonneg_left hx h2)
    rw [mem_ball]
    linarith [dist_triangle (f^[m] x) (f^[m] z) z]
  have lip := LipschitzOnWith.of_dist_le' h3
  have hself := hmaps.mono_right ball_subset_closedBall
  obtain ⟨x, hx, hfix, -⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hself
    ⟨Real.toNNReal_lt_one.2 hL, lip.mapsToRestrict hself⟩ (mem_closedBall_self hr.le)
    (edist_ne_top _ _)
  refine ⟨x, hm, hfix, by fun_prop, ?_⟩
  exact (norm_deriv_le_of_lipschitzOn (closedBall_mem_nhds_of_mem (hfix.eq ▸ hmaps hx)) lip).trans_lt
    (by exact_mod_cast Real.toNNReal_lt_one.2 hL)
