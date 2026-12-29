import OMAStatements.S_mo_342638

/-!
# Large-scale projected minimum-eigenvalue computations

Source: David Rosen, https://mathoverflow.net/questions/342638 (CC BY-SA 4.0).
Mathematical reference: Meiling Wang and Yong Xia, arXiv:2609.18538 (2026),
Theorem 3 and Section 3 on the quadratic penalty path.
Formalization: @thomasharvey94.

The smallest eigenvalue of H restricted by orthogonal compression to ker A
is approximated from below by the smallest eigenvalue of H + t A* A. The
matrix-vector product is x ↦ H x + t A* (A x). The statement covers redundant
constraints and records a finite-penalty error bound. The null space must
contain a nonzero vector for its unit-sphere minimum to exist.
-/

section
open OMA.S_mo_342638 Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem sphereMin_attained [Nontrivial E] {f : E → ℝ} (hf : Continuous f) :
    ∃ x : E, ‖x‖=1 ∧ f x=sphereMin f ∧ ∀ y : E, ‖y‖=1 → sphereMin f≤f y := by
  obtain ⟨u,hu,he,hm⟩ := (isCompact_sphere (0:E) 1).exists_sInf_image_eq_and_le
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hf.continuousOn
  exact ⟨u,by simpa using hu,he.symm,fun y hy => he.trans_le (hm _ (by simpa using hy))⟩

theorem energy_le (T : E →L[ℝ] E) (x : E) : sphereMin (energy T)*‖x‖^2≤energy T x := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [energy]
  have := nontrivial_of_ne x 0 h
  obtain ⟨_,_,_,hm⟩ := sphereMin_attained (f := energy T) (by unfold energy;fun_prop)
  have e : energy T (‖x‖⁻¹ • x)=energy T x/‖x‖^2 := by
    simp [energy,real_inner_smul_left,real_inner_smul_right];ring
  exact (le_div_iff₀ (by positivity)).mp ((hm _ (norm_smul_inv_norm (𝕜 := ℝ) h)).trans_eq e)

theorem sphere_spectral [Nontrivial E] (T : E →L[ℝ] E) (hT : IsSelfAdjoint T) :
    IsLeastEigenvalue T (sphereMin (energy T)) := by
  obtain ⟨x,hx,he,hm⟩ := sphereMin_attained (f := energy T) (by unfold energy;fun_prop)
  have hs := hT.eq_smul_self_of_isLocalExtrOn_real (x₀ := x)
    (Or.inl (IsMinOn.localize fun y hy => he.trans_le (hm y (by simpa [hx] using hy))))
  have hr : T.rayleighQuotient x=sphereMin (energy T) := by
    change energy T x/‖x‖^2=_
    simpa [hx] using he
  refine ⟨⟨x,hx,hr ▸ hs⟩,fun a z hz h => ?_⟩
  have := energy_le T z
  rw [energy,h,real_inner_smul_left,real_inner_self_eq_norm_sq] at this
  exact le_of_mul_le_mul_right this (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_342638.main := by
  intro E _ _ F _ _ _ _ H A hH K hK
  have := Submodule.nontrivial_iff_ne_bot.mpr hK
  have := K.injective_subtype.nontrivial
  have hc : energy (compression H K)=fun x : K => energy H x :=
    funext fun x => K.inner_orthogonalProjectionOnto_eq_of_mem_right x _
  have cs : IsLeastEigenvalue (compression H K) (constrained H K) := by
    rw [constrained,←hc]
    refine sphere_spectral _ ?_
    rw [compression,←K.adjoint_subtypeL]
    exact hH.adjoint_conj _
  have hp t : IsLeastEigenvalue (penaltyOperator H A t) (penalized H A t) := by
    have e : energy (penaltyOperator H A t)=fun x => energy H x+t*‖A x‖^2 := funext fun x => by
      simp [penaltyOperator,energy,inner_add_left,real_inner_smul_left,ContinuousLinearMap.adjoint_inner_left]
    rw [penalized,←e]
    exact sphere_spectral _ (hH.add ((IsSelfAdjoint.all t).smul
      (ContinuousLinearMap.isPositive_adjoint_comp_self A).isSelfAdjoint))
  have att := fun t => sphereMin_attained (f := fun x => energy H x+t*‖A x‖^2) (by unfold energy;fun_prop)
  have mono : Monotone (penalized H A) := fun s t h => by
    obtain ⟨v,hv,he,_⟩ := att t
    obtain ⟨_,_,_,hm⟩ := att s
    exact (hm v hv).trans (le_of_le_of_eq (by gcongr) he)
  have hcon : ∃ σ : ℝ, 0<σ ∧ ∀ u ∈ Kᗮ, σ*‖u‖≤‖A u‖ := by
    obtain ⟨c,hc,h⟩ := (A.toLinearMap.domRestrict Kᗮ).exists_antilipschitzWith (LinearMap.ker_eq_bot'.mpr
      fun x hx => Subtype.ext (Submodule.disjoint_def.mp K.orthogonal_disjoint x hx x.2))
    have hc := NNReal.coe_pos.mpr hc
    exact ⟨_,inv_pos.mpr hc,fun u hu =>
      (inv_mul_le_iff₀ hc).mpr (ZeroHomClass.bound_of_antilipschitz _ h ⟨u,hu⟩)⟩
  refine ⟨cs,hp,mono,and_rotate.mpr ⟨hcon,
    Iff.mpr (and_iff_left_of_imp fun pb => ?_) fun σ t hs hσ hD => ?_⟩⟩
  · have ⟨σ,hs,hσ⟩ := hcon
    have ha : Tendsto (fun t => t*σ^2-2*‖H‖) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const (sq_pos_of_pos hs))
    have h := ha.eventually_gt_atTop 0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (ha.const_div_atTop (‖H‖^2)).const_sub (constrained H K)) tendsto_const_nhds
      (h.mono fun t ht => sub_le_iff_le_add.mpr (pb σ t hs hσ ht).2) (h.mono fun t ht => (pb σ t hs hσ ht).1)
  · have ab := fun x y => abs_le.mp ((abs_real_inner_le_norm (H x) y).trans
      (mul_le_mul_of_nonneg_right (H.le_opNorm x) (norm_nonneg y)))
    obtain ⟨v,hv,he,hm⟩ := att t
    obtain ⟨⟨z,hz⟩,hzn,hze,_⟩ := sphereMin_attained (f := fun k : K => energy H k) (by unfold energy;fun_prop)
    have hC : constrained H K≤‖H‖ :=
      hze.symm.trans_le (by simpa [energy,show ‖z‖=1 from hzn] using (ab z z).2)
    refine ⟨(hm z hzn).trans_eq (by simp [show A z=0 from hz];exact hze),?_⟩
    rw [penalized,←he]
    obtain ⟨k,hk,u,hu,rfl⟩ := K.exists_add_mem_mem_orthogonal v
    have hμ := energy_le (compression H K) ⟨k,hk⟩
    rw [hc] at hμ
    change constrained H K*‖k‖^2≤energy H k at hμ
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_real (hu k hk)
    rw [hv,one_mul] at hpy
    have hk1 : ‖k‖≤1 := by nlinarith [norm_nonneg k,sq_nonneg ‖u‖]
    have hb : constrained H K≤energy H (k+u)+2*‖H‖*‖u‖+2*‖H‖*‖u‖^2 := by
      simp only [energy,map_add,inner_add_left,inner_add_right] at hμ ⊢
      nlinarith [mul_le_mul_of_nonneg_right hC (sq_nonneg ‖u‖),
        mul_le_mul_of_nonneg_right hk1 (mul_nonneg (norm_nonneg H) (norm_nonneg u)),
        congrArg (constrained H K * ·) hpy,(ab k u).1,(ab u k).1,(ab u u).1]
    have ht : 0<t := pos_of_mul_pos_left (by linarith [norm_nonneg H]) (sq_nonneg σ)
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hs.le (norm_nonneg u)) (hσ u hu) 2) ht.le
    have : 2*‖H‖*‖u‖-(t*σ^2-2*‖H‖)*‖u‖^2≤‖H‖^2/(t*σ^2-2*‖H‖) :=
      (le_div_iff₀ hD).mpr (by nlinarith [sq_nonneg ((t*σ^2-2*‖H‖)*‖u‖-‖H‖)])
    simp only [map_add,show A k=0 from hk,zero_add]
    linarith
end
