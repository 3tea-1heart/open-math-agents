import OMAReductions.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2

-- Reduction can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H1.R1 of step can-six-bodies-with-five-equal-masses-rotate-rigidly-in-infi-p-0047.R2.H1
-- Credit: @jobiweiss

namespace OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H1_R1

open OMA.S_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047
open Polynomial

-- Project both force equations on the line joining the two bodies.
private theorem project {μ w : ℝ} {q : Fin 6 → Vec2}
    (hf : ∀ i : Fin 6, ∑ j ∈ Finset.univ.erase i,
      (mass μ j / ‖q j - q i‖ ^ 3) • (q j - q i) = -w • q i)
    (i k : Fin 6) :
    let a := fun i j => mass μ j / ‖q j - q i‖ ^ 3
    (∑ j, (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2)) +
      (2*w - ∑ j, (a i j + a k j)) * ‖q i - q k‖ ^ 2 = 0 := by
  intro a
  let y := q i - q k
  have force (l : Fin 6) : ∑ j, a l j • (q j - q l) = -w • q l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ l)]
    simpa [a] using hf l
  have dot := congrArg (fun z : Vec2 => inner ℝ z y)
    (show (∑ j, a i j • (q j - q i)) - (∑ j, a k j • (q j - q k)) = -w • y by
      rw [force, force, ← smul_sub])
  rw [← Finset.sum_sub_distrib, sum_inner, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at dot
  have pair (j : Fin 6) :
      (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2) =
      2 * inner ℝ (a i j • (q j - q i) - a k j • (q j - q k)) y +
      (a i j + a k j) * ‖y‖ ^ 2 := by
    have e : q j - q k = q j - q i + y := by unfold y; abel
    rw [e, inner_sub_left, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left,
      inner_add_left, real_inner_self_eq_norm_sq]
    ring
  simp_rw [pair]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, dot, ← Finset.sum_mul]
  unfold y
  ring

private theorem splitEnds (f : Fin 6 → ℝ) :
    ∑ j, f j = (∑ j ∈ (Finset.univ.erase 0).erase 1, f j) + f 1 + f 0 := by
  rw [Finset.sum_erase_add _ _ (by decide : (1 : Fin 6) ∈ Finset.univ.erase 0),
    Finset.sum_erase_add _ _ (Finset.mem_univ _)]

-- Use pair (2,5) as an independent way to recover twice the squared speed.
private theorem cubic {μ : ℝ} {q : Fin 6 → Vec2} (hq : IsCentralConfig μ q) :
    let a := fun i j => mass μ j / ‖q j - q i‖ ^ 3
    let D := fun i k j => (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2)
    let S := (Finset.univ.erase (0 : Fin 6)).erase 1
    let A := ∑ j ∈ S, D 0 1 j
    let B := (∑ j, (a 2 j + a 5 j)) - (∑ j, D 2 5 j) / ‖q 2 - q 5‖ ^ 2 -
      ∑ j ∈ S, (a 0 j + a 1 j)
    ‖q 0 - q 1‖ * (A + B * ‖q 0 - q 1‖ ^ 2) = 4 := by
  intro a D S A B
  obtain ⟨ω, _, hf⟩ := hq.2.2.2
  have h := project (w := ω ^ 2) hf 0 1
  have k := project (w := ω ^ 2) hf 2 5
  have hk : (∑ j, (a 2 j + a 5 j)) - (∑ j, D 2 5 j) / ‖q 2 - q 5‖ ^ 2 = 2 * ω ^ 2 := by
    have ne := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq.1.ne (by decide : (2 : Fin 6) ≠ 5))))
    rw [sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, eq_div_iff ne]
    unfold D a
    linarith only [k]
  change (∑ j, D 0 1 j) + (2 * ω ^ 2 - ∑ j, (a 0 j + a 1 j)) * ‖q 0 - q 1‖ ^ 2 = 0 at h
  rw [splitEnds, splitEnds (fun j => a 0 j + a 1 j)] at h
  have e : ‖q 0 - q 1‖ * (A + B * ‖q 0 - q 1‖ ^ 2) = 4 := by
    unfold B A S
    rw [hk]
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hq.1.ne (by decide : (0 : Fin 6) ≠ 1)))
    have m0 : mass μ 0 = 1 := by simp [mass]
    have m1 : mass μ 1 = 1 := by simp [mass]
    have aux (d X Y z : ℝ) (hd : d ≠ 0)
        (hh : X + (1/d^3 - 0)*(0-d^2) + (0-1/d^3)*(d^2-0) +
          (z - (Y + (1/d^3 + 0) + (0 + 1/d^3))) * d^2 = 0) :
        d * (X + (z - Y) * d^2) = 4 := by
      apply mul_right_cancel₀ (pow_ne_zero 2 hd)
      field_simp at hh
      linarith only [hh]
    apply aux _ _ _ _ hn
    simpa only [D, a, m0, m1, norm_sub_rev (q 1) (q 0), sub_self, norm_zero,
      zero_pow (by decide : 3 ≠ 0), div_zero, zero_pow (by decide : 2 ≠ 0)] using h
  exact e


-- Any three positive distances solving the unsquared equation include a repeat.
private theorem atMostTwo {A B x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (fx : x * (A + B * x ^ 2) = 4) (fy : y * (A + B * y ^ 2) = 4)
    (fz : z * (A + B * z ^ 2) = 4) : x = y ∨ x = z ∨ y = z := by
  by_cases h : x = y
  · exact Or.inl h
  by_cases g : x = z
  · exact Or.inr (Or.inl g)
  have diff (u : ℝ) (hu : x ≠ u) (fu : u * (A + B * u ^ 2) = 4) :
      A + B * (x ^ 2 + x*u + u ^ 2) = 0 := by
    apply (mul_eq_zero.mp (show (x-u)*(A+B*(x^2+x*u+u^2)) = 0 by
      linarith only [fx,fu])).resolve_left (sub_ne_zero.mpr hu)
  have nb : B ≠ 0 := by
    intro e
    have d := diff y h fy
    rw [e, zero_mul, add_zero] at d
    norm_num [e,d] at fx
  have p : B * ((y-z)*(x+y+z)) = 0 := by
    linarith only [diff y h fy, diff z g fz]
  exact Or.inr (Or.inr (sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp p).resolve_left nb)).resolve_right (ne_of_gt (add_pos (add_pos hx hy) hz)))))

def H1 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ T : Finset ℝ, ∀ q, IsCentralConfig μ q →
    let a := fun i j => mass μ j / ‖q j - q i‖ ^ 3
    let D := fun i k j => (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2)
    let S := (Finset.univ.erase (0 : Fin 6)).erase 1
    (∑ j ∈ S, D 0 1 j) ∈ T

def H2 : Prop :=
  ∀ μ : ℝ, 0 < μ → ∃ T : Finset ℝ, ∀ q, IsCentralConfig μ q →
    let a := fun i j => mass μ j / ‖q j - q i‖ ^ 3
    let D := fun i k j => (a i j - a k j) * (‖q j - q k‖ ^ 2 - ‖q j - q i‖ ^ 2)
    let S := (Finset.univ.erase (0 : Fin 6)).erase 1
    let B := (∑ j, (a 2 j + a 5 j)) - (∑ j, D 2 5 j) / ‖q 2 - q 5‖ ^ 2 -
      ∑ j ∈ S, (a 0 j + a 1 j)
    B ∈ T

theorem main : H1 → H2 → OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2.H1 := by
  classical
  intro first second μ hμ
  obtain ⟨U, hu⟩ := first μ hμ
  obtain ⟨V, hv⟩ := second μ hμ
  let P := fun u v : ℝ => X * (C u + C v * X) ^ 2 - C 16
  refine ⟨∏ u ∈ U, ∏ v ∈ V, P u v, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro u _
    apply Finset.prod_ne_zero_iff.mpr
    intro v _ he
    have e := congrArg (Polynomial.eval (0 : ℝ)) he
    norm_num [P] at e
  intro q hq
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (hu q hq)
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (hv q hq)
  simp only [P, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  rw [← mul_pow, cubic hq]
  norm_num

end OMA.R_can_six_bodies_with_five_equal_masses_rotate_rigidly_in_infi_p_0047_R2_H1_R1
