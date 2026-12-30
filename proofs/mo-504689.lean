import OMAStatements.S_mo_504689

namespace OMA.S_mo_504689

open Complex Topology

/-! `C(Circle, ℂ)`: having a continuous square root is locally constant on irrational elements;
it holds for the constant `(1 + I) ^ 2` and fails for `√2 * z`. -/

private lemma circle_disconnected : ¬ IsConnected (irrationalElements C(Circle, ℂ)) := by
  intro hc
  have := isConnected_iff_connectedSpace.1 hc
  have mem (f : C(Circle, ℂ)) : f ∈ irrationalElements _ ↔ ∀ (q : ℚ) z, f z ≠ q := by
    simp [irrationalElements, ContinuousMap.spectrum_eq_range]
  have ne (f : irrationalElements C(Circle, ℂ)) (z) : f.1 z ≠ 0 := by
    simpa using (mem _).1 f.2 0 z
  have key (f h : C(Circle, ℂ)) (hw : ∀ z, 0 < (h z / f z).re) (hs : IsSquare f) : IsSquare h := by
    have hf (z) : f z ≠ 0 := fun e ↦ by simpa [e] using hw z
    let r : C(Circle, ℂ) := ⟨fun z ↦ (h z / f z) ^ (2⁻¹ : ℂ), ((map_continuous h).div
      (map_continuous f) hf).cpow continuous_const fun z ↦ mem_slitPlane_iff.2 (.inl (hw z))⟩
    have : f * (r * r) = h := by
      ext z
      have e := cpow_nat_inv_pow (h z / f z) two_ne_zero
      rw [Nat.cast_ofNat, sq] at e
      simp [r, e, mul_div_cancel₀ _ (hf z)]
    exact this ▸ hs.mul ⟨r, rfl⟩
  have lc : IsLocallyConstant fun f : irrationalElements C(Circle, ℂ) ↦ IsSquare f.1 := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun f ↦ ?_
    let g : C(Circle, ℂ) := ⟨fun z ↦ (f.1 z)⁻¹, (map_continuous f.1).inv₀ (ne f)⟩
    have fg : f.1 * g = 1 := ContinuousMap.ext fun z ↦ mul_inv_cancel₀ (ne f z)
    have : ∀ᶠ h in 𝓝 f, ‖h.1 * g - 1‖ < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp [fg])
    filter_upwards [this] with h hh
    have re (z) : 0 < (h.1 z / f.1 z).re := by
      have : |(h.1 z / f.1 z).re - 1| < 1 :=
        (abs_re_le_norm _).trans_lt (((h.1 * g - 1).norm_coe_le_norm z).trans_lt hh)
      linarith [(abs_lt.1 this).1]
    refine propext ⟨key _ _ fun z ↦ ?_, key _ _ re⟩
    rw [← inv_div, inv_re]
    exact div_pos (re z) (normSq_pos.2 fun e ↦ by simpa [e] using re z)
  let s₀ : C(Circle, ℂ) := .const _ (1 + I)
  have h₀ : s₀ * s₀ ∈ irrationalElements _ :=
    (mem _).2 fun q z h ↦ by simpa [s₀] using congrArg im h
  have h₁ : ⟨fun z : Circle ↦ √2 * (z : ℂ), by fun_prop⟩ ∈ irrationalElements C(Circle, ℂ) :=
    (mem _).2 fun q z h ↦ irrational_sqrt_two ⟨|q|, by
      simpa [abs_of_nonneg, Circle.norm_coe] using (congrArg norm h).symm⟩
  obtain ⟨s, hs⟩ := (lc.apply_eq_of_preconnectedSpace ⟨_, h₀⟩ ⟨_, h₁⟩).mp ⟨s₀, rfl⟩
  have hs' (z : Circle) : s z ^ 2 = √2 * z := (sq _).trans (DFunLike.congr_fun hs z).symm
  have h0 : s 1 ≠ 0 :=
    left_ne_zero_of_mul (b := s 1) ((DFunLike.congr_fun hs 1).symm.trans_ne (ne ⟨_, h₁⟩ 1))
  have := isPreconnected_univ.eq_of_sq_eq (f := fun t ↦ s (Circle.exp t))
    (g := fun t : ℝ ↦ s 1 * exp (t / 2 * I)) (by fun_prop) (by fun_prop)
    (fun t _ ↦ by
      simp [mul_pow, hs', ← exp_nat_mul]
      ring_nf)
    (fun _ ↦ mul_ne_zero h0 (exp_ne_zero _)) (Set.mem_univ 0) (by simp) (Set.mem_univ (2 * Real.pi))
  norm_num at this
  exact h0 (CharZero.eq_neg_self_iff.1 this)

/-! `M₂(ℂ)`: on the complex line from `I` to `A`, only countably many points are not irrational. -/

private lemma mat2_connected : IsConnected (irrationalElements (Matrix (Fin 2) (Fin 2) ℂ)) := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := algebraMap ℂ _ I
  have hq (q : ℚ) : (q : ℂ) - I ≠ 0 := fun h ↦ by simpa using congrArg im h
  have hJ : J ∈ irrationalElements _ := fun q h ↦
    hq q <| sub_eq_zero.2 <| by simpa [J, spectrum.scalar_eq] using h
  refine IsPathConnected.isConnected ⟨J, hJ, fun A hA ↦ ?_⟩
  have : {l : ℂ | l • (A - J) + J ∈ irrationalElements _}ᶜ.Countable := by
    refine (Set.countable_iUnion fun q : ℚ ↦ (Matrix.finite_spectrum (A - J)).countable.image
      fun μ ↦ ((q : ℂ) - I) / μ).mono fun l hl ↦ ?_
    obtain ⟨q, h⟩ := not_forall.1 hl
    rw [not_not, add_comm, ← spectrum.singleton_add_eq, spectrum.smul_eq_smul _ _
      (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)] at h
    obtain ⟨_, rfl, _, ⟨μ, hμ, rfl⟩, e⟩ := h
    replace e : (q : ℂ) - I = l * μ := sub_eq_of_eq_add' e.symm
    exact Set.mem_iUnion.2 ⟨q, μ, hμ, div_eq_of_eq_mul (right_ne_zero_of_mul (e ▸ hq q)) e⟩
  simpa using (((this.isPathConnected_compl_of_one_lt_rank (by simp)).joinedIn 0 (by simpa) 1
    (by simpa)).map (f := fun l : ℂ ↦ l • (A - J) + J) (by fun_prop)).mono
    (Set.image_subset_iff.2 (compl_compl _).le)

end OMA.S_mo_504689

theorem OMA.solution : type_of% @OMA.S_mo_504689.main :=
  ⟨⟨C(Circle, ℂ), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      OMA.S_mo_504689.circle_disconnected⟩,
   OMA.S_mo_504689.mat2_connected⟩
