import OMAStatements.S_mo_293223

namespace OMA.P_mo_293223

open OMA.S_mo_293223 Complex Filter

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℝ V]
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V) (H : HermitianForm V)

lemma add_right (u v w : V) : H.toFun u (v + w) = H.toFun u v + H.toFun u w := by
  simp [← H.conj_symm _ u, H.add_left]

lemma smul_right (c : ℂ) (v w : V) : H.toFun v (c • w) = starRingEnd ℂ c * H.toFun v w := by
  simp [← H.conj_symm _ v, H.smul_left]

/-- The form as a sesquilinear map. -/
def B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ _ _ H.toFun H.add_left H.smul_left (add_right H) (smul_right H)

/-- The form as a real bilinear map. -/
noncomputable def A : V →ₗ[ℝ] V →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (B H · ·) (by simp) (by simp [← coe_smul]) (by simp) (by simp [← coe_smul])

lemma q_add (v w : V) : (H.toFun (v + w) (v + w)).re = (H.toFun v v).re + 2 * (H.toFun v w).re + (H.toFun w w).re := by
  simp [H.add_left, add_right, ← H.conj_symm v w]
  ring

lemma q_smul (c : ℂ) (w : V) : (H.toFun (c • w) (c • w)).re = normSq c * (H.toFun w w).re := by
  simp [H.smul_left, smul_right, ← mul_assoc, mul_conj]

/-- An isotropic vector of a semidefinite form is in the kernel. -/
lemma mem_ker_of_isotropic (hp : ∀ v, 0 ≤ (H.toFun v v).re) {v : V} (hv : (H.toFun v v).re = 0) :
    v ∈ LinearMap.ker (B H) := by
  refine LinearMap.ext fun w => by_contra fun h : H.toFun v w ≠ 0 => ?_
  have := hp ((-(H.toFun w w + 1) / H.toFun v w) • v + w)
  rw [q_add, q_smul, hv, mul_zero, H.smul_left, div_mul_cancel₀ _ h] at this
  simp at this
  linarith [hp w]

lemma mk_ker (l : V) (h : ∀ j, (H.toFun l (b j)).im = 0) : l ∈ LinearMap.ker (B H) := by
  have h1 : ∀ w, (H.toFun l w).im = 0 := LinearMap.congr_fun (b.ext h : imLm ∘ₗ A H l = 0)
  refine LinearMap.ext fun w => ?_
  change H.toFun l w = 0
  exact Complex.ext (by simpa [smul_right] using h1 (I • w)) (h1 w)

/-- The kernel of a form which is integral on the lattice is spanned by lattice vectors. -/
lemma ker_span (hint : ∀ i j, ∃ n : ℤ, (H.toFun (b i) (b j)).im = n) (v : V) (hv : v ∈ LinearMap.ker (B H)) :
    v ∈ Submodule.span ℝ {l : V | l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ LinearMap.ker (B H)} := by
  choose n hn using hint
  let M := Submodule.span ℤ (Set.range (b.repr v))
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Set.finite_range _)
  have e := Module.finBasis ℤ M
  let x : ι → M := fun i => ⟨b.repr v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have key : ∀ (r : ι → ℝ) j, (A H (∑ i, r i • b i) (b j)).im = ∑ i, n i j * r i := fun r j => by
    simp [A, B, hn, mul_comm]
  have hrel : ∀ j, ∑ i, n i j • x i = 0 := fun j => Subtype.ext <| by
    have := key (b.repr v) j
    rw [b.sum_repr, show A H v (b j) = 0 from LinearMap.congr_fun hv (b j)] at this
    simpa [x] using this.symm
  have hz : ∀ k, ∑ i, (e.repr (x i) k : ℝ) • b i ∈
      {l : V | l ∈ Submodule.span ℤ (Set.range b) ∧ l ∈ LinearMap.ker (B H)} := by
    refine fun k => ⟨sum_mem fun i _ => ?_, mk_ker b H _ fun j => (key (fun i => e.repr (x i) k) j).trans ?_⟩
    · rw [Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · have := congrArg (e.coord k) (hrel j)
      simp at this
      exact_mod_cast this
  have : v = ∑ k, (e k : ℝ) • ∑ i, (e.repr (x i) k : ℝ) • b i := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    conv_lhs => rw [show b.repr v i = x i from rfl, ← e.sum_repr (x i), Submodule.coe_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]; simp
  rw [this]
  exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hz k))

/-- The norm of a theta function is bounded by a Gaussian. -/
lemma theta_bound {chi f : V → ℂ} (hf : IsTheta (Submodule.span ℤ (Set.range b)) H chi f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖f v‖ ≤ C * Real.exp (Real.pi / 2 * (H.toFun v v).re) := by
  let g : V → ℝ := fun v => ‖f v‖ * Real.exp (-(Real.pi / 2 * (H.toFun v v).re))
  have hg : Continuous g := hf.holomorphic.continuous.norm.mul
    ((continuous_re.comp ((A H).toContinuousBilinearMap.continuous.clm_apply continuous_id)).const_mul _).neg.rexp
  have hper : ∀ l ∈ Submodule.span ℤ (Set.range b), ∀ v, g (v + l) = g v := fun l hl v => by
    simp only [g, hf.quasi_periodic l hl v, norm_mul, hf.unitary l hl, one_mul, Complex.norm_exp, q_add]
    rw [mul_right_comm, ← Real.exp_add, mul_comm]
    congr 2
    simp
    ring
  obtain ⟨C, hC⟩ := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨|C|, abs_nonneg C, fun v => ?_⟩
  have h := hper _ (ZSpan.floor b v).2 (ZSpan.fract b v)
  rw [ZSpan.fract_apply, sub_add_cancel, ← ZSpan.fract_apply] at h
  rw [← mul_inv_le_iff₀ (Real.exp_pos _), ← Real.exp_neg]
  change g v ≤ |C|
  rw [h]
  exact (le_abs_self _).trans ((hC _ (subset_closure (ZSpan.fract_mem_fundamentalDomain b v))).trans (le_abs_self C))

/-- The form of a nonzero theta function is positive semidefinite. -/
lemma semidefinite {chi f : V → ℂ} (hf : IsTheta (Submodule.span ℤ (Set.range b)) H chi f) (hne : ∃ v, f v ≠ 0)
    (w : V) : 0 ≤ (H.toFun w w).re := by
  by_contra! hw
  obtain ⟨v, hv⟩ := hne
  obtain ⟨C, hC0, hC⟩ := theta_bound b H hf
  have hF : Differentiable ℂ fun z : ℂ => f (v + z • w) := hf.holomorphic.comp (by fun_prop)
  have ht := tendsto_norm_cocompact_atTop (E := ℂ)
  have hq : Tendsto (fun z : ℂ => (H.toFun (v + z • w) (v + z • w)).re) (cocompact ℂ) atBot := by
    refine tendsto_atBot_mono (fun z => ?_) (tendsto_atBot_add_const_left _ (H.toFun v v).re
      (ht.atTop_mul_atBot₀ (tendsto_atBot_add_const_left _ (2 * ‖H.toFun v w‖) (ht.atTop_mul_const_of_neg hw))))
    rw [q_add, q_smul, smul_right, normSq_eq_norm_sq]
    have := re_le_norm (starRingEnd ℂ z * H.toFun v w)
    rw [norm_mul, norm_conj] at this
    linarith
  have h0 : Tendsto (fun z : ℂ => f (v + z • w)) (cocompact ℂ) (nhds 0) := by
    refine squeeze_zero_norm (fun z => hC _) ?_
    rw [← mul_zero C]
    exact (Real.tendsto_exp_atBot.comp (hq.const_mul_atBot (by positivity))).const_mul C
  exact hv (by simpa using hF.apply_eq_of_tendsto_cocompact 0 h0)

end OMA.P_mo_293223

open OMA.S_mo_293223 OMA.P_mo_293223 in
theorem OMA.solution : type_of% @OMA.S_mo_293223.main := by
  intro V _ _ _ ι _ b hsimple H hint chi f hf hne hz v hv
  have := Module.Finite.of_basis b
  have := Fintype.ofFinite ι
  refine ⟨?_, Complex.conj_eq_iff_im.1 (H.conj_symm v v)⟩
  have hp := semidefinite b H hf hne
  refine lt_of_le_of_ne (hp v) fun h0 => ?_
  have hker := mem_ker_of_isotropic H hp h0.symm
  rcases hsimple (LinearMap.ker (B H)) fun w hw => ker_span b H
    (fun i j => hint _ (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨j, rfl⟩)) w hw with hW | hW
  · exact hv (by simpa [hW] using hker)
  · obtain ⟨C, -, hC⟩ := theta_bound b H hf
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy⟩ := hz
    refine hx ((hf.holomorphic.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩) x y).trans hy)
    rintro _ ⟨z, rfl⟩
    have : H.toFun z z = 0 := LinearMap.congr_fun₂ (LinearMap.ker_eq_top.1 hW) z z
    simpa [this] using hC z
