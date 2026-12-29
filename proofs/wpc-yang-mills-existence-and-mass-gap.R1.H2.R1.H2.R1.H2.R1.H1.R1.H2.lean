import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Uniform Decay and Vanishing of Countable Rows of Idempotents on a Closed Sector

Author: Xavier Butler (with AI research assistance)

We prove `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2`
using the Baire Category Theorem on the complete metric space `V`:

1. Since `H.carrier` is complete and `V : Submodule ℂ H.carrier` is closed, `↥V` is a
   complete metric space and therefore a Baire space.
2. For each `p : ℕ × ℕ` (row `k = p.1`, integer bound `m = p.2`), the set
   `F p := {x : V | ∀ n : ℕ, ((n : ℝ) + 1) * ‖P p.1 n x.1‖ ^ 2 ≤ (p.2 : ℝ)}`
   is closed as a countable intersection of closed sublevel sets of continuous functions,
   and `⋃ p, F p = Set.univ` by the pointwise hypothesis.
3. By Baire's theorem, some `F (k, m)` contains an open ball `Metric.ball x₀ r` (`r > 0`).
   For any `v ∈ V` with `‖v‖ < r`, both `x₀` and `x₀ + ⟨v, hv⟩` lie in `F (k, m)`, so
   `((n : ℝ) + 1) * ‖P k n v‖ ^ 2 ≤ 4 * m`. Scaling arbitrary nonzero `v ∈ V` into this ball
   yields `((n : ℝ) + 1) * ‖P k n v‖ ^ 2 ≤ (16 * m / r ^ 2) * ‖v‖ ^ 2` for all `v ∈ V` and `n : ℕ`.
4. Choosing `n : ℕ` with `16 * m / r ^ 2 < (n : ℝ) + 1` and applying this bound to the
   invariant vector `w := P k n v ∈ V` (which satisfies `P k n w = w` by idempotence)
   forces `‖w‖ = 0`, hence `P k n v = 0` for all `v ∈ V`.
-/

namespace OMA.P_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open scoped Topology

theorem idempotent_row_vanishes :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro H V P hV_closed hP_inv hP_idem hP_bound
  have : CompleteSpace ↥V := hV_closed.completeSpace_coe
  let F : ℕ × ℕ → Set ↥V := fun p =>
    {x : ↥V | ∀ n : ℕ, ((n : ℝ) + 1) * ‖P p.1 n x.1‖ ^ 2 ≤ (p.2 : ℝ)}
  have hF_closed : ∀ p : ℕ × ℕ, IsClosed (F p) := by
    intro p
    have heq : F p = ⋂ n : ℕ, {x : ↥V | ((n : ℝ) + 1) * ‖P p.1 n x.1‖ ^ 2 ≤ (p.2 : ℝ)} := by
      ext x; simp [F]
    rw [heq]
    refine isClosed_iInter fun n => ?_
    have hcont : Continuous (fun x : ↥V => ((n : ℝ) + 1) * ‖P p.1 n x.1‖ ^ 2) := by
      have h1 : Continuous (fun x : ↥V => P p.1 n x.1) := (P p.1 n).continuous.comp continuous_subtype_val
      exact continuous_const.mul ((h1.norm).pow 2)
    exact isClosed_le hcont continuous_const
  have hF_cover : (⋃ p : ℕ × ℕ, F p) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨k, M, hM⟩ := hP_bound x.1 x.2
    obtain ⟨m, hm⟩ := exists_nat_ge M
    exact ⟨(k, m), fun n => (hM n).trans hm⟩
  obtain ⟨⟨k, m⟩, hne⟩ := nonempty_interior_of_iUnion_of_closed hF_closed hF_cover
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hball : Metric.ball x₀ r ⊆ F (k, m) := hball_int.trans interior_subset
  -- First derive the bound on any vector `u ∈ V` with `‖u‖ < r`.
  have hsmall : ∀ (n : ℕ) (u : H.carrier) (hu : u ∈ V), ‖u‖ < r →
      ((n : ℝ) + 1) * ‖P k n u‖ ^ 2 ≤ 4 * (m : ℝ) := by
    intro n u hu hnorm_u
    have hx0_mem : x₀ ∈ F (k, m) := hball (Metric.mem_ball_self hr_pos)
    let x1 : ↥V := ⟨x₀.1 + u, V.add_mem x₀.2 hu⟩
    have hx1_ball : x1 ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
      simpa [x1] using hnorm_u
    have hx1_mem : x1 ∈ F (k, m) := hball hx1_ball
    have h0 := hx0_mem n
    have h1 := hx1_mem n
    have hdiff : P k n u = P k n x1.1 - P k n x₀.1 := by
      change P k n u = P k n (x₀.1 + u) - P k n x₀.1
      rw [map_add, add_sub_cancel_left]
    have htri : ‖P k n u‖ ≤ ‖P k n x1.1‖ + ‖P k n x₀.1‖ := by
      rw [hdiff]
      exact norm_sub_le _ _
    have hsq : ‖P k n u‖ ^ 2 ≤ 2 * ‖P k n x1.1‖ ^ 2 + 2 * ‖P k n x₀.1‖ ^ 2 := by
      have h1' : ‖P k n u‖ ^ 2 ≤ (‖P k n x1.1‖ + ‖P k n x₀.1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2' : (‖P k n x1.1‖ + ‖P k n x₀.1‖) ^ 2 ≤ 2 * ‖P k n x1.1‖ ^ 2 + 2 * ‖P k n x₀.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖P k n x1.1‖ - ‖P k n x₀.1‖)]
      linarith
    have hn_pos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1) * ‖P k n u‖ ^ 2
        ≤ ((n : ℝ) + 1) * (2 * ‖P k n x1.1‖ ^ 2 + 2 * ‖P k n x₀.1‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hn_pos
      _ = 2 * (((n : ℝ) + 1) * ‖P k n x1.1‖ ^ 2) + 2 * (((n : ℝ) + 1) * ‖P k n x₀.1‖ ^ 2) := by
          ring
      _ ≤ 2 * (m : ℝ) + 2 * (m : ℝ) := by linarith
      _ = 4 * (m : ℝ) := by ring
  -- Scale arbitrary `w ∈ V` into the ball of radius `r` to get a uniform quadratic bound.
  have hquad : ∀ (n : ℕ) (w : H.carrier), w ∈ V →
      ((n : ℝ) + 1) * ‖P k n w‖ ^ 2 ≤ (16 * (m : ℝ) / r ^ 2) * ‖w‖ ^ 2 := by
    intro n w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp
    · have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let c : ℝ := r / (2 * ‖w‖)
      have hc_pos : 0 < c := by positivity
      let u : H.carrier := (c : ℂ) • w
      have hu_mem : u ∈ V := V.smul_mem (c : ℂ) hw
      have hu_norm : ‖u‖ < r := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        have : c * ‖w‖ = r / 2 := by
          dsimp only [c]
          field_simp [hwnorm_pos.ne']
        linarith
      have hb := hsmall n u hu_mem hu_norm
      have hPu : ‖P k n u‖ = c * ‖P k n w‖ := by
        dsimp only [u]
        rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      rw [hPu, mul_pow] at hb
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc_pos
      have hdiv : ((n : ℝ) + 1) * ‖P k n w‖ ^ 2 ≤ (4 * (m : ℝ)) / c ^ 2 := by
        rw [le_div_iff₀ hc2_pos]
        linarith
      have hrew : (4 * (m : ℝ)) / c ^ 2 = (16 * (m : ℝ) / r ^ 2) * ‖w‖ ^ 2 := by
        dsimp only [c]
        field_simp [hr_pos.ne', hwnorm_pos.ne']
        ring
      rwa [hrew] at hdiv
  -- Choose `n` strictly above `16 * m / r ^ 2`; idempotence forces `P k n v = 0`.
  obtain ⟨n, hn⟩ := exists_nat_gt (16 * (m : ℝ) / r ^ 2)
  refine ⟨k, n, fun v hv => ?_⟩
  let w : H.carrier := P k n v
  have hw_mem : w ∈ V := hP_inv k n v hv
  have hPw : P k n w = w := hP_idem k n v
  have hle := hquad n w hw_mem
  rw [hPw] at hle
  have hwnorm0 : ‖w‖ = 0 := by
    by_contra hne0
    have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne0))
    have hlt : (16 * (m : ℝ) / r ^ 2) * ‖w‖ ^ 2 < ((n : ℝ) + 1) * ‖w‖ ^ 2 := by
      have hn' : 16 * (m : ℝ) / r ^ 2 < (n : ℝ) + 1 := by linarith
      exact mul_lt_mul_of_pos_right hn' hpos
    linarith
  exact norm_eq_zero.mp hwnorm0

end OMA.P_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.idempotent_row_vanishes
