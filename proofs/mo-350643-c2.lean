import OMAStatements.S_mo_350643_c2

namespace OMA.P_mo_350643_c2

open Filter Topology

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The bicommutant of `a`. -/
abbrev bic (a : B) : Subalgebra ℂ B :=
  Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ ({a} : Set B) : Set B)

omit [CompleteSpace B] in
lemma mem_bic (a : B) : a ∈ bic a := by
  rw [Subalgebra.mem_centralizer_iff]
  intro g hg
  exact ((Subalgebra.mem_centralizer_iff ℂ).1 hg a rfl).symm

omit [CompleteSpace B] in
lemma bic_comm (a : B) (x y : bic a) : x * y = y * x := by
  apply Subtype.ext
  have hx := (Subalgebra.mem_centralizer_iff ℂ).1 x.2
  have hy := (Subalgebra.mem_centralizer_iff ℂ).1 y.2
  refine hy _ ?_
  change (x : B) ∈ Subalgebra.centralizer ℂ ({a} : Set B)
  rw [Subalgebra.mem_centralizer_iff]
  rintro g rfl
  refine hx _ ?_
  change g ∈ Subalgebra.centralizer ℂ ({g} : Set B)
  rw [Subalgebra.mem_centralizer_iff]
  rintro h rfl
  rfl

/-- The spectral mapping inclusion for the exponential. -/
lemma spectrum_exp_subset [Nontrivial B] (a : B) (w : ℂ) (hw : w ∈ spectrum ℂ (NormedSpace.exp a)) :
    ∃ z ∈ spectrum ℂ a, w = Complex.exp z := by
  let _ : NormedCommRing (bic a) :=
    { (inferInstance : NormedRing (bic a)) with mul_comm := bic_comm a }
  have hcl : IsClosed ((bic a : Subalgebra ℂ B) : Set B) := Set.isClosed_centralizer _
  have : CompleteSpace (bic a) := hcl.completeSpace_coe
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  let _ : NormedAlgebra ℚ (bic a) := NormedAlgebra.restrictScalars ℚ ℂ (bic a)
  let a' : bic a := ⟨a, mem_bic a⟩
  have hexp : ((NormedSpace.exp a' : bic a) : B) = NormedSpace.exp a := by
    have := NormedSpace.map_exp (bic a).val.toRingHom continuous_subtype_val a'
    exact this
  have hw' : w ∈ spectrum ℂ (NormedSpace.exp a' : bic a) := by
    apply spectrum.subset_subalgebra
    rw [hexp]; exact hw
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.1 hw'
  have h2 : φ (NormedSpace.exp a') = NormedSpace.exp (φ a') :=
    NormedSpace.map_exp (WeakDual.CharacterSpace.toAlgHom φ).toRingHom (map_continuous φ) a'
  refine ⟨φ a', ?_, by rw [← hφ, h2, Complex.exp_eq_exp_ℂ]⟩
  have h3 : φ a' ∈ spectrum ℂ a' := WeakDual.CharacterSpace.mem_spectrum_iff_exists.2 ⟨φ, rfl⟩
  rw [spectrum.mem_iff] at h3 ⊢
  intro hu
  apply h3
  obtain ⟨u, hu⟩ := hu
  have hinv : ((u⁻¹ : Bˣ) : B) ∈ bic a := by
    rw [Subalgebra.mem_centralizer_iff]
    intro g hg
    have hg1 : Commute g a := ((Subalgebra.mem_centralizer_iff ℂ).1 hg a rfl).symm
    have : Commute g (u : B) := by
      rw [hu]
      exact (Algebra.commute_algebraMap_right (φ a') g).sub_right hg1
    exact this.units_inv_right
  refine ⟨⟨algebraMap ℂ (bic a) (φ a') - a', ⟨_, hinv⟩, ?_, ?_⟩, rfl⟩
  · apply Subtype.ext
    change (algebraMap ℂ B (φ a') - a) * ((u⁻¹ : Bˣ) : B) = 1
    rw [← hu]; simp
  · apply Subtype.ext
    change ((u⁻¹ : Bˣ) : B) * (algebraMap ℂ B (φ a') - a) = 1
    rw [← hu]; simp

/-- If the spectral radius is less than one, some positive power has norm less than one. -/
lemma exists_pow_norm_lt [Nontrivial B] (b : B) (h : ∀ z ∈ spectrum ℂ b, ‖z‖ < 1) :
    ∃ N : ℕ, 0 < N ∧ ‖b ^ N‖ < 1 := by
  have h1 : spectralRadius ℂ b < (1 : NNReal) :=
    spectrum.spectralRadius_lt_of_forall_lt b (fun z hz => by exact_mod_cast h z hz)
  have h2 := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius b
  obtain ⟨N, hN, hN0⟩ := ((h2.eventually_lt_const h1).and (eventually_gt_atTop 0)).exists
  refine ⟨N, hN0, ?_⟩
  by_contra hc
  push Not at hc
  have hc' : (1 : ENNReal) ≤ (‖b ^ N‖₊ : ENNReal) := by exact_mod_cast hc
  have := ENNReal.one_le_rpow hc' (z := 1 / (N : ℝ)) (by positivity)
  exact absurd hN (not_lt.2 (by simpa using this))

lemma decay [Nontrivial B] (a : B) (h : ∀ z ∈ spectrum ℂ a, z.re < 0) :
    Tendsto (fun t : ℝ => ‖NormedSpace.exp ((t : ℂ) • a)‖) atTop (𝓝 0) := by
  let _ : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℂ B
  obtain ⟨N, hN0, hN⟩ := exists_pow_norm_lt (NormedSpace.exp a) (fun w hw => by
    obtain ⟨z, hz, rfl⟩ := spectrum_exp_subset a w hw
    rw [Complex.norm_exp]
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (h z hz))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set q := ‖NormedSpace.exp a ^ N‖ with hq
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) N, ‖NormedSpace.exp ((s : ℂ) • a)‖ ≤ M := by
    have hc : Continuous (fun s : ℝ => NormedSpace.exp ((s : ℂ) • a)) :=
      NormedSpace.exp_continuous.comp (by fun_prop)
    exact isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  have hfl : Tendsto (fun t : ℝ => q ^ ⌊t / N⌋₊ * M) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => ⌊t / N⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const hN')
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hN).comp h1).mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfl
    (Eventually.of_forall fun t => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  set k := ⌊t / N⌋₊ with hk
  have hk1 : (k : ℝ) * N ≤ t := by
    rw [← le_div_iff₀ hN']; exact Nat.floor_le (by positivity)
  have hk2 : t < (k + 1 : ℝ) * N := by
    rw [← div_lt_iff₀ hN']; exact Nat.lt_floor_add_one _
  have hs := hM (t - k * N) ⟨by linarith, by linarith⟩
  have hdec : NormedSpace.exp ((t : ℂ) • a) =
      (NormedSpace.exp a ^ N) ^ k * NormedSpace.exp (((t - k * N : ℝ) : ℂ) • a) := by
    rw [← pow_mul, ← NormedSpace.exp_nsmul, ← NormedSpace.exp_add_of_commute]
    · congr 1
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
      congr 1
      push_cast; ring
    · exact ((Commute.refl a).smul_left _).smul_right _
  rw [hdec]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · rw [h0] at hs ⊢; simpa using hs
  · calc _ ≤ ‖(NormedSpace.exp a ^ N) ^ k‖ * _ := norm_mul_le _ _
      _ ≤ q ^ k * M := mul_le_mul (norm_pow_le' _ h0) hs (norm_nonneg _)
          (pow_nonneg (norm_nonneg _) _)

end OMA.P_mo_350643_c2

open OMA.P_mo_350643_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_350643_c2.main := by
  intro X _ _ _ A hA
  have hne : (spectrum ℂ A).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    simp [hc] at hA
  have : Nontrivial (X →L[ℂ] X) := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    obtain ⟨z, hz⟩ := hne
    exact hz (isUnit_of_subsingleton _)
  have hb : BddAbove (Complex.re '' spectrum ℂ A) :=
    ((spectrum.isCompact A).image Complex.continuous_re).bddAbove
  exact decay A fun z hz => lt_of_le_of_lt (le_csSup hb (Set.mem_image_of_mem _ hz)) hA
