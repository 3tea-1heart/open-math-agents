import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H2

open MeasureTheory Metric Set Filter Topology Mandelbrot Function
noncomputable section

private def dyn (c : ℂ) (n : ℕ) := (fun z : ℂ => z ^ 2 + c)^[n]
private def orbit (n : ℕ) (c : ℂ) := dyn c n 0

private lemma pdiff (n : ℕ) : Differentiable ℂ (orbit n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    change Differentiable ℂ (fun c => (fun z : ℂ => z ^ 2 + c)^[n+1] 0)
    simp only [iterate_succ_apply']
    exact (ih.pow 2).add differentiable_id

private lemma bnd {c : ℂ} (hc : c ∈ frontier mandelbrotSet) (j : ℕ) :
    ‖orbit j c‖ ≤ 2 := by
  have hs : mandelbrotSet ⊆ {t : ℂ | ‖orbit j t‖ ≤ 2} := by
    rw [mandelbrotSet_eq]
    exact fun _ h => h j
  exact closure_minimal hs (isClosed_le (pdiff j).continuous.norm continuous_const)
    (frontier_subset_closure hc)


private lemma step {w c : ℂ} {n : ℕ} (hw : ‖orbit n w‖ ≤ 4) (hc : ‖orbit n c‖ ≤ 2) :
    dist (orbit (n+1) w) (orbit (n+1) c) ≤
      dist (orbit n w) (orbit n c) * 6 + dist w c := by
  have eq (d : ℂ) : orbit (n+1) d = orbit n d ^ 2 + d := by
    simp only [orbit,dyn,iterate_succ_apply']
  rw [eq, eq, dist_eq_norm, dist_eq_norm, dist_eq_norm,
      show orbit n w ^ 2 + w - (orbit n c ^ 2 + c) =
        (orbit n w - orbit n c) * (orbit n w + orbit n c) + (w-c) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)) le_rfl

private theorem solved :
    ∀ c ∈ frontier mandelbrotSet,
      (∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
        ∀ r : ℝ, 0 < r → (∀ z ∈ ball c r, ‖orbit n z‖ ≤ 4) →
          ∀ z ∈ ball c (b*r), dist (orbit n z) (orbit n c) < a) →
      ∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop,
        ∀ z ∈ ball c (b^n), ∀ j ≤ n, dist (orbit j z) (orbit j c) < a := by
  intro c hc flat b hb hb' a ha
  obtain ⟨q,hbq,hq⟩ := exists_between hb'
  have hq0 := hb.trans hbq
  let e := min a 1
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (flat q hq0 hq (e/8) (by positivity))
  have early : ∀ᶠ w in 𝓝 c, ∀ j ∈ Set.Iic N, dist (orbit j w) (orbit j c) < e := by
    rw [eventually_all_finite (Set.finite_Iic N)]
    intro j _
    exact ((pdiff j).continuous.tendsto c).eventually (ball_mem_nhds _ ep)
  obtain ⟨s,hs,hstart⟩ := Metric.mem_nhds_iff.mp early
  let A := min s (e/8)
  have Ap : 0 < A := by unfold A; positivity
  have size (n : ℕ) : A*q^n ≤ A :=
    mul_le_of_le_one_right Ap.le (pow_le_one₀ hq0.le hq.le)
  have control (n : ℕ) (hn : N ≤ n) :
      ∀ w ∈ ball c (A*q^n), ∀ j ≤ n, dist (orbit j w) (orbit j c) < e := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro w hw j hj
      exact hstart (ball_subset_ball ((size N).trans (min_le_left _ _)) hw) j hj
    | succ n hn ih =>
      have sub : A*q^(n+1) ≤ A*q^n := by
        rw [pow_succ,← mul_assoc]
        exact mul_le_of_le_one_right (by positivity) hq.le
      have bounded : ∀ w ∈ ball c (A*q^n), ‖orbit n w‖ ≤ 4 := by
        intro w hw
        have h := ih w hw n le_rfl
        rw [dist_eq_norm] at h
        have e1 : e ≤ 1 := min_le_right _ _
        linarith [norm_sub_norm_le (orbit n w) (orbit n c),bnd hc n]
      intro w hw j hj
      have hw' := ball_subset_ball sub hw
      rcases Nat.eq_or_lt_of_le hj with rfl|hj'
      · have h := hN n hn _ (by positivity : 0 < A*q^n) bounded w
          (by rw [show q * (A*q^n) = A*q^(n+1) by ring]; exact hw)
        have hdist := (mem_ball.mp hw').trans_le ((size n).trans (min_le_right _ _))
        linarith [step (bounded w hw') (bnd hc n)]
      · exact ih w hw' j (Nat.le_of_lt_succ hj')
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hb hq0).le
    ((div_lt_one hq0).mpr hbq)
  filter_upwards [eventually_ge_atTop N, lim.eventually (gt_mem_nhds Ap)] with n hn h
  change (b/q)^n < A at h
  rw [div_pow, div_lt_iff₀ (by positivity : 0 < q^n)] at h
  intro w hw j hj
  exact (control n hn w (ball_subset_ball h.le hw) j hj).trans_le (min_le_left _ _)

end
end OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1.H2 := by
  exact OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H2.solved
