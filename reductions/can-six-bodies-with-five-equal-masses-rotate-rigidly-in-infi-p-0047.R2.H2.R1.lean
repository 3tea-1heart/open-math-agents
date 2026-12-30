import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H2.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H2
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Polynomial

private theorem residual {μ t : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q)
    (hf : ∑ j : Fin 6, (mass μ j / ‖q j - q 0‖ ^ 3) • (q j - q 0) =
      -(t * (5 + μ)) • q 0) :
    ‖∑ j ∈ Finset.univ.erase (5 : Fin 6),
      (mass μ j / ‖q j - q 0‖ ^ 3 - t * mass μ j) • (q j - q 0)‖ ^ 2 =
    (μ / ‖q 0 - q 5‖ ^ 3 - t * μ) ^ 2 * ‖q 0 - q 5‖ ^ 2 := by
  have massSum : ∑ j, mass μ j = 5 + μ := by
    norm_num [Fin.sum_univ_succ, mass]
    ring
  let F := fun j => (mass μ j / ‖q j - q 0‖ ^ 3 - t * mass μ j) • (q j - q 0)
  have total : ∑ j, F j = 0 := by
    dsimp [F]
    simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul]
    rw [hf, ← Finset.smul_sum]
    simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [hq.2.1, ← Finset.sum_smul, massSum]
    module
  have h : ∑ j ∈ Finset.univ.erase (5 : Fin 6), F j = -F 5 :=
    eq_neg_of_add_eq_zero_left ((Finset.sum_erase_add _ F (Finset.mem_univ 5)).trans total)
  rw [h, norm_neg]
  dsimp [F]
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_sub_rev (q 5) (q 0)]
  simp [mass]

private theorem eliminate (μ t d : ℝ) (hd : 0 < d) :
    (μ ^ 2 + (t * μ) ^ 2 * (d ^ 2) ^ 3 -
      ((μ / d ^ 3 - t * μ) ^ 2 * d ^ 2) * (d ^ 2) ^ 2) ^ 2 -
      (2 * t * μ ^ 2) ^ 2 * (d ^ 2) ^ 3 = 0 := by
  field_simp
  ring

-- The scaled angular parameter is t = ω² / (5 + μ).
def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ S : Finset ℝ, ∀ q, IsCentralConfig μ q →
    ∃ t ∈ S, ∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(t * (5 + μ)) • q i

-- For a fixed parameter only one scalar built from the five unit bodies is needed.
def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ t : ℝ, ∃ U : Finset ℝ, ∀ q, IsCentralConfig μ q →
    (∀ i : Fin 6, ∑ j : Fin 6,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -(t * (5 + μ)) • q i) →
    ‖∑ j ∈ Finset.univ.erase (5 : Fin 6),
      (mass μ j / ‖q j - q 0‖ ^ 3 - t * mass μ j) • (q j - q 0)‖ ^ 2 ∈ U

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2.H2 := by
  classical
  intro speeds values μ hμ
  obtain ⟨S, hs⟩ := speeds μ hμ
  choose U hu using values μ hμ
  let P := fun t u : ℝ => (C (μ ^ 2) + C ((t * μ) ^ 2) * X ^ 3 - C u * X ^ 2) ^ 2 -
    C ((2 * t * μ ^ 2) ^ 2) * X ^ 3
  refine ⟨∏ t ∈ S, ∏ u ∈ U t, P t u, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro t _
    apply Finset.prod_ne_zero_iff.mpr
    intro u _ he
    have e := congrArg (Polynomial.eval (0 : ℝ)) he
    simp [P, hμ.ne'] at e
  intro q hq
  obtain ⟨t, ht, hf⟩ := hs q hq
  have mem := hu t q hq hf
  rw [residual hq (hf 0)] at mem
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero ht
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero mem
  simp only [P, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  exact eliminate μ t _ (norm_sub_pos_iff.mpr (hq.1.ne (by decide)))

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H2_R1
