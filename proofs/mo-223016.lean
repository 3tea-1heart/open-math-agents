import OMAStatements.S_mo_223016
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_223016

noncomputable def ff (p : V) : ℝ := Real.exp ((p.2.1 * Real.cos p.1 + p.2.2 * Real.sin p.1) ^ 2)

theorem dd_aux (c : ℝ) :
    deriv (fun s : ℝ => Real.exp (c * s ^ 2)) = fun s => Real.exp (c * s ^ 2) * (c * (2 * s)) := by
  funext s
  have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * (2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_mul c
  exact (h1.exp).deriv

theorem d2_aux (c : ℝ) :
    deriv (deriv (fun s : ℝ => Real.exp (c * s ^ 2))) 0 = 2 * c := by
  rw [dd_aux]
  have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (c * (2 * 0)) 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).const_mul c
  have h2 : HasDerivAt (fun s : ℝ => c * (2 * s)) (c * 2) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_mul c
  have := (h1.exp).mul h2
  refine this.deriv.trans ?_; simp; ring

theorem d1_aux (c : ℝ) :
    deriv (fun s : ℝ => Real.exp (c * s ^ 2)) 0 = 0 := by
  rw [dd_aux]; simp

theorem fun_aux (t p q : ℝ) :
    (fun s : ℝ => ff (t, s * p, s * q)) =
      fun s => Real.exp ((p * Real.cos t + q * Real.sin t) ^ 2 * s ^ 2) := by
  funext s; unfold ff; congr 1; ring

theorem K_aux (t : ℝ) (a b : V) :
    K ff t a b = -(2 * (((a.1*b.2.1-b.1*a.2.1)) * Real.cos t +
      ((a.1*b.2.2-b.1*a.2.2)) * Real.sin t) ^ 2) := by
  unfold K; rw [fun_aux, d2_aux]

theorem w_aux (t : ℝ) (a b : V) (h : frame a b) :
    (((a.1*b.2.1-b.1*a.2.1)) * Real.cos t + ((a.1*b.2.2-b.1*a.2.2)) * Real.sin t) ^ 2 ≤ 1 := by
  obtain ⟨ha, hb, hab⟩ := h
  have lag : (a.1*b.2.1-b.1*a.2.1)^2 + (a.1*b.2.2-b.1*a.2.2)^2 + (a.2.1*b.2.2-a.2.2*b.2.1)^2
      = dot a a * dot b b - (dot a b)^2 := by unfold dot; ring
  rw [ha, hb, hab] at lag
  have cs := Real.sin_sq_add_cos_sq t
  nlinarith [sq_nonneg ((a.1*b.2.1-b.1*a.2.1) * Real.sin t - (a.1*b.2.2-b.1*a.2.2) * Real.cos t),
    sq_nonneg (a.2.1*b.2.2-a.2.2*b.2.1)]

end OMA.S_mo_223016

open OMA.S_mo_223016 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_223016.main) := by
  intro hm
  have hf : ContDiff ℝ ⊤ ff := by
    unfold ff; fun_prop
  obtain ⟨v, hv⟩ := hm ff hf (fun p => Real.exp_pos _) (fun t => by simp [ff])
    (fun t x y => by rw [fun_aux, d1_aux]) ⟨fun t => (0, Real.cos t, Real.sin t), by fun_prop,
      fun t => by
        refine ⟨⟨by simp [dot, axis], by simp [dot]; nlinarith [Real.cos_sq_add_sin_sq t], by simp [dot, axis]⟩, ?_⟩
        intro a b hab
        rw [K_aux, K_aux]
        have := w_aux t a b hab
        simp only [axis, one_mul, zero_mul, sub_zero]
        nlinarith [Real.cos_sq_add_sin_sq t]⟩
  obtain ⟨⟨-, hvv, -⟩, h0⟩ := hv 0
  obtain ⟨-, h1⟩ := hv (Real.pi / 2)
  have e0 := h0 axis (0, 1, 0) ⟨by simp [dot, axis], by simp [dot], by simp [dot, axis]⟩
  have e1 := h1 axis (0, 0, 1) ⟨by simp [dot, axis], by simp [dot], by simp [dot, axis]⟩
  rw [K_aux, K_aux] at e0 e1
  simp [axis] at e0 e1
  unfold dot at hvv
  nlinarith [abs_mul_abs_self v.2.1, abs_mul_abs_self v.2.2, mul_self_nonneg v.1,
    mul_le_mul e0 e0 zero_le_one (abs_nonneg _), mul_le_mul e1 e1 zero_le_one (abs_nonneg _)]
