import OMAReductions.R_mo_454107_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

private noncomputable def lagT {K : Type*} [RCLike K] (a w : K) (p : ℕ × ℕ) : K :=
  a ^ p.1 / p.1.factorial * ((p.2 + p.1).choose p.1 * w ^ (p.2 + p.1))

private lemma lagRow {K : Type*} [RCLike K] (a w : K) (hw : ‖w‖ < 1) (j : ℕ) :
    HasSum (fun m => lagT a w (j, m)) (1 / (1 - w) * ((a * w / (1 - w)) ^ j / j.factorial)) := by
  convert (hasSum_choose_mul_geometric_of_norm_lt_one j hw).mul_left
    (a ^ j / j.factorial * w ^ j) using 1
  · rfl
  · ext
    simp only [lagT, pow_add]
    ring
  · rw [← one_div_pow]
    ring

theorem OMA.solution : OMA.R_mo_454107_R1_H3_R1.H2 :=
  by
  intro z u hz hu
  have h1 : ‖z - 1‖ < ‖z + 1‖ := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [Complex.sq_norm, Complex.normSq_apply]
    linarith
  have h0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
  have hw : ‖(z - 1) / (z + 1)‖ < 1 := by
    rwa [norm_div, div_lt_one (norm_pos_iff.2 h0)]
  have h2 : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by
    rw [one_sub_div h0]; ring
  set w := (z - 1) / (z + 1) with hwd
  have hr : ‖‖w‖‖ < 1 := by simpa
  have hn (p) : ‖lagT (-u : ℂ) w p‖ = lagT |u| ‖w‖ p := by simp [lagT]
  have hs : Summable (lagT (-u : ℂ) w) := by
    refine .of_norm ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun j => ?_, ?_⟩) <;>
      simp only [hn, (lagRow _ _ hr _).tsum_eq]
    exacts [(lagRow _ _ hr _).summable, (Real.summable_pow_div_factorial _).mul_left _]
  have hd := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hs.hasSum).sigma
    fun _ => Finset.hasSum _ _
  rw [(hs.hasSum.prod_fiberwise (lagRow _ _ hw)).unique
    ((NormedSpace.expSeries_div_hasSum_exp (_ : ℂ)).mul_left _), ← Complex.exp_eq_exp_ℂ, h2] at hd
  have h3 := hd.mul_left (2 / (z + 1) * Complex.exp (-(u / 2)))
  rw [mul_mul_mul_comm, mul_one_div_cancel (div_ne_zero two_ne_zero h0), one_mul,
    ← Complex.exp_add, show -(u / 2 : ℂ) + -u * w / (2 / (z + 1)) = -(z * u / 2) by
      rw [hwd]; field_simp; ring] at h3
  refine h3.congr_fun fun k => ?_
  push_cast [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [lagT, Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hj), neg_pow (u : ℂ)]
  ring
