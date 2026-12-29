import OMAStatements.S_mo_285637

-- Crux: For every a : ℝ with 0 < a, every q : Euler with q ∈ eulerDomain a, and every w : Euler,
-- write p = polar a q, d = fderiv ℝ (polar a) q w,
-- R = √(a^4 + dotProduct p.2 p.2), and c = d.2 + (dotProduct d.1 p.2) • p.1.
-- Then R / 4 * dotProduct d.1 d.1 + (1 / (4 * R)) * dotProduct c c
-- equals eulerEnergy a q w.

noncomputable section

open OMA.S_mo_285637 Real Matrix
open scoped ContDiff

private def frame (θ φ A B C : ℝ) : Vec3 :=
  ![A*(sin θ*cos φ) + B*(cos θ*cos φ) - C*sin φ,
    A*(sin θ*sin φ) + B*(cos θ*sin φ) + C*cos φ,
    A*cos θ - B*sin θ]

private theorem frame_dot (θ φ A B C D E F : ℝ) :
    frame θ φ A B C ⬝ᵥ frame θ φ D E F = A*D + B*E + C*F := by
  simp [frame, dotProduct, Fin.sum_univ_three]
  linear_combination ((A*sin θ+B*cos θ)*(D*sin θ+E*cos θ)+C*F) * sin_sq_add_cos_sq φ +
    (A*D+B*E) * sin_sq_add_cos_sq θ

private theorem fiber_dot (θ φ ψ s : ℝ) :
    frame θ φ 0 (s*cos ψ) (s*sin ψ) ⬝ᵥ frame θ φ 0 (s*cos ψ) (s*sin ψ) = s^2 := by
  rw [frame_dot]
  linear_combination s^2 * sin_sq_add_cos_sq ψ

private theorem polar_frame (a : ℝ) : polar a = fun q =>
    (frame q.2.1 q.2.2.1 1 0 0,
      frame q.2.1 q.2.2.1 0 (sqrt (q.1^4-a^4) * cos q.2.2.2) (sqrt (q.1^4-a^4) * sin q.2.2.2)) := by
  funext ⟨r, θ, φ, ψ⟩
  ext i <;> fin_cases i <;> simp [polar, frame] <;> ring

private theorem hasDerivAt_frame {θ φ A B C : ℝ → ℝ} {t f A' B' C' x : ℝ}
    (ht : HasDerivAt θ t x) (hf : HasDerivAt φ f x) (hA : HasDerivAt A A' x)
    (hB : HasDerivAt B B' x) (hC : HasDerivAt C C' x) :
    HasDerivAt (fun u => frame (θ u) (φ u) (A u) (B u) (C u))
      (frame (θ x) (φ x) (A' - B x*t - C x*(sin (θ x)*f)) (B' + A x*t - C x*(cos (θ x)*f))
        (C' + (A x*sin (θ x) + B x*cos (θ x))*f)) x := by
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i
  · refine (((hA.mul (ht.sin.mul hf.cos)).add (hB.mul (ht.cos.mul hf.cos))).sub
      (hC.mul hf.sin)).congr_deriv ?_
    simp [frame]
    linear_combination C x * f * cos (φ x) * sin_sq_add_cos_sq (θ x)
  · refine (((hA.mul (ht.sin.mul hf.sin)).add (hB.mul (ht.cos.mul hf.sin))).add
      (hC.mul hf.cos)).congr_deriv ?_
    simp [frame]
    linear_combination C x * f * sin (φ x) * sin_sq_add_cos_sq (θ x)
  · refine ((hA.mul ht.cos).sub (hB.mul ht.sin)).congr_deriv ?_
    simp [frame]
    ring

private theorem polar_velocity (a r θ φ ψ dr dθ dφ dψ : ℝ) (h : 0 < r^4-a^4) :
    let s := sqrt (r^4-a^4)
    let k := dψ + cos θ * dφ
    let ds := 2*r^3*dr/s
    fderiv ℝ (polar a) (r,θ,φ,ψ) (dr,dθ,dφ,dψ) =
      (frame θ φ 0 dθ (sin θ * dφ),
       frame θ φ (-(dθ * cos ψ + sin θ * dφ * sin ψ) * s) (ds*cos ψ-s*k*sin ψ)
         (ds*sin ψ+s*k*cos ψ)) := by
  have hl (x d : ℝ) : HasDerivAt (fun t : ℝ => x + t*d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add x
  have hs := (((hl r dr).pow 4).sub_const (a^4)).sqrt (by simpa using h.ne')
  have hd : DifferentiableAt ℝ (polar a) (r,θ,φ,ψ) := by
    have : DifferentiableAt ℝ (fun q : Euler => sqrt (q.1^4-a^4)) (r,θ,φ,ψ) := by
      fun_prop (disch := exact h.ne')
    rw [polar_frame]
    refine .prodMk (differentiableAt_pi.2 fun i => ?_) (differentiableAt_pi.2 fun i => ?_) <;>
      fin_cases i <;> simp [frame] <;> fun_prop
  dsimp only
  rw [← hd.lineDeriv_eq_fderiv, polar_frame]
  refine HasDerivAt.deriv (((hasDerivAt_frame (hl θ dθ) (hl φ dφ) (hasDerivAt_const _ 1)
    (hasDerivAt_const _ 0) (hasDerivAt_const _ 0)).prodMk (hasDerivAt_frame (hl θ dθ) (hl φ dφ)
    (hasDerivAt_const _ 0) (hs.mul (hl ψ dψ).cos) (hs.mul (hl ψ dψ).sin))).congr_deriv ?_)
  simp
  congr 1 <;> ring

private def radiusSq (a : ℝ) (v : Vec3) : ℝ :=
  sqrt (a^4 + v ⬝ᵥ v)

private def metric (a : ℝ) (p : Ambient) : BilinearForm :=
  let B : Vec3 →ₗ[ℝ] Vec3 →ₗ[ℝ] ℝ := dotProductBilin ℝ ℝ
  let X := LinearMap.fst ℝ Vec3 Vec3
  let V := LinearMap.snd ℝ Vec3 Vec3 + (B.flip p.2 ∘ₗ X).smulRight p.1
  ((radiusSq a p.2 / 4) • B.compl₁₂ X X +
    (1 / (4 * radiusSq a p.2)) • B.compl₁₂ V V).toContinuousBilinearMap

private theorem dot_nonneg (v : Vec3) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem frame_coordinates (θ φ : ℝ) (v : Vec3) :
    frame θ φ (frame θ φ 1 0 0 ⬝ᵥ v) (frame θ φ 0 1 0 ⬝ᵥ v) (frame θ φ 0 0 1 ⬝ᵥ v) = v := by
  ext i
  fin_cases i <;> simp [frame, dotProduct, Fin.sum_univ_three]
  · linear_combination (v 0 * cos φ^2 + v 1 * cos φ * sin φ) * sin_sq_add_cos_sq θ +
      v 0 * sin_sq_add_cos_sq φ
  · linear_combination (v 0 * cos φ * sin φ + v 1 * sin φ^2) * sin_sq_add_cos_sq θ +
      v 1 * sin_sq_add_cos_sq φ
  · linear_combination v 2 * sin_sq_add_cos_sq θ

private theorem plane_polar (x y : ℝ) :
    ∃ φ ∈ Set.Icc 0 (2*π), sqrt (x^2+y^2) * cos φ = x ∧ sqrt (x^2+y^2) * sin φ = y := by
  let z : ℂ := ⟨-x,-y⟩
  have hz : sqrt (x^2+y^2) = ‖z‖ := by simp [z, Complex.norm_eq_sqrt_sq_add_sq]
  refine ⟨z.arg + π, ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith [Complex.arg_le_pi z]⟩, ?_⟩
  simp [hz, z, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]

private theorem sphere_coordinates (x : Vec3) (hx : x ⬝ᵥ x = 1) :
    ∃ θ φ : ℝ, θ ∈ Set.Icc 0 π ∧ φ ∈ Set.Icc 0 (2*π) ∧ frame θ φ 1 0 0 = x := by
  simp [dotProduct, Fin.sum_univ_three] at hx
  obtain ⟨φ, hφ, hc, hs⟩ := plane_polar (x 0) (x 1)
  have hθ : sin (arccos (x 2)) = sqrt (x 0^2 + x 1^2) := by
    rw [sin_arccos]
    congr 1
    linear_combination -hx
  have h2 : cos (arccos (x 2)) = x 2 := cos_arccos
    (by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
    (by nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)])
  refine ⟨arccos (x 2), φ, ⟨arccos_nonneg _, arccos_le_pi _⟩, hφ, ?_⟩
  ext i
  fin_cases i <;> simp [frame, hθ, hc, hs, h2]

private theorem polar_image (a : ℝ) (ha : 0 < a) :
    polar a '' eulerDomain a = {p ∈ tangentBundle | p.2 ≠ 0} := by
  ext ⟨x, v⟩
  constructor
  · rintro ⟨⟨r, θ, φ, ψ⟩, hq, hp⟩
    have hr : a < r := hq.1
    simp only [polar_frame, Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨⟨by simp [frame_dot], by simp [frame_dot]⟩, fun hv => ?_⟩
    dsimp at hv
    apply (pow_pos (sqrt_pos_of_pos (sub_pos.2 (pow_lt_pow_left₀ hr ha.le four_ne_zero))) 2).ne
    rw [← fiber_dot θ φ ψ, hv, dotProduct_zero]
  · rintro ⟨⟨hx, hxv⟩, hv⟩
    obtain ⟨θ, φ, hθ, hφ, rfl⟩ := sphere_coordinates x hx
    obtain ⟨B, C, rfl⟩ : ∃ B C, frame θ φ 0 B C = v :=
      ⟨_, _, hxv ▸ frame_coordinates θ φ v⟩
    have hpos : 0 < B^2+C^2 := by
      refine lt_of_le_of_ne (by positivity) fun h => hv (dotProduct_self_eq_zero.1 ?_)
      rw [frame_dot]
      linear_combination -h
    obtain ⟨ψ, hψ, hc, hs⟩ := plane_polar B C
    have hr : sqrt (sqrt (a^4 + (B^2+C^2)))^4 = a^4 + (B^2+C^2) := by
      rw [pow_mul _ 2 2, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity)]
    refine ⟨(sqrt (sqrt (a^4 + (B^2+C^2))), θ, φ, ψ),
      ⟨lt_of_pow_lt_pow_left₀ 4 (sqrt_nonneg _) (by linarith), hθ, hφ,
        hψ.1, hψ.2.trans (by linarith [pi_pos])⟩, ?_⟩
    simp [polar_frame, hr, hc, hs]

theorem OMA.solution : type_of% @OMA.S_mo_285637.main := by
  intro a ha
  have hR (v : Vec3) : 0 < radiusSq a v :=
    sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (pow_pos ha _) (dot_nonneg v))
  refine ⟨polar_image a ha, metric a, ?_, fun p _ u _ v _ => ?_, fun p _ w _ hw => ?_,
    fun q hq w => ?_⟩
  · refine contDiff_clm_apply_iff.2 fun u => contDiff_clm_apply_iff.2 fun v => ?_
    have : ContDiff ℝ ∞ fun p : Ambient => radiusSq a p.2 :=
      ContDiff.sqrt (by unfold dotProduct; fun_prop) fun p =>
        (add_pos_of_pos_of_nonneg (pow_pos ha _) (dot_nonneg p.2)).ne'
    simp [metric]
    unfold dotProduct
    fun_prop (disch := intro p; have := hR p.2; positivity)
  · simp [metric, dotProduct_comm]
    left
    ring
  · have := hR p.2
    have hpos {v : Vec3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
      (dot_nonneg v).lt_of_ne' (mt dotProduct_self_eq_zero.1 hv)
    by_cases hx : w.1 = 0
    · have := hpos fun hv : w.2 = 0 => hw (Prod.ext hx hv)
      simp [metric, hx]
      positivity
    · have := hpos hx
      exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) this)
        (mul_nonneg (by positivity) (dot_nonneg _))
  · obtain ⟨r, θ, φ, ψ⟩ := q
    obtain ⟨dr, dθ, dφ, dψ⟩ := w
    have hr : a < r := hq.1
    have h : 0 < r^4-a^4 := sub_pos.2 (pow_lt_pow_left₀ hr ha.le four_ne_zero)
    have := (ha.trans hr).ne'
    have := (sqrt_pos_of_pos h).ne'
    have hf : radiusSq a (frame θ φ 0 (sqrt (r^4-a^4)*cos ψ) (sqrt (r^4-a^4)*sin ψ)) = r^2 := by
      rw [radiusSq, fiber_dot, sq_sqrt h.le, add_sub_cancel, show r^4 = (r^2)^2 by ring,
        sqrt_sq (sq_nonneg r)]
    have hg : 1 - (a/r)^4 = sqrt (r^4-a^4)^2/r^4 := by
      rw [sq_sqrt h.le]
      field_simp
    dsimp only
    rw [polar_velocity a r θ φ ψ dr dθ dφ dψ h, polar_frame]
    simp only [eulerEnergy, hg]
    simp [metric, hf, frame_dot]
    field_simp
    ring_nf
    simp only [sin_sq]
    ring

end
