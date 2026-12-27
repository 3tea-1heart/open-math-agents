import OMAStatements.S_mo_273844
import Mathlib

/-! Approximation bound: with `D = X - g`, almost everywhere `E[X|m] - X = E[D|m] - D`, so its L¹ norm is at most `2 ‖D‖₁`; then Markov.
Uniform model: one lemma `C` treats any monotone odd `Y` (used for the sign and for the identity). Monotone functions are measurable
and integrable, and `stopped q Y` is again monotone, so no separate integrability argument is needed. On a set `observation q ⁻¹' B`,
the difference `stopped q Y - Y` is odd, hence has integral zero, which identifies the conditional expectation. The error set is
`{δ < |x| ≤ q}` up to a null set, with `δ = 0` for the sign and `δ = ε` for the identity.
Filtration: the identity is the pointwise limit of `observation (q n)`, hence measurable for the supremum. -/

open MeasureTheory Set Filter OMA.S_mo_273844
theorem OMA.solution : type_of% @OMA.S_mo_273844.main := by
  have P : IsProbabilityMeasure uniform := ⟨by norm_num [uniform, ENNReal.inv_mul_cancel]⟩
  have M q : Measurable (observation q) := .ite (by measurability) (by fun_prop) (by fun_prop)
  refine ⟨fun μ _ m X ε l i e ↦ ?_, P, fun q h l ↦ ?_, fun q a h t ↦ ⟨?_, (iSup_le fun n ↦ (M _).comap_le).antisymm fun _ k ↦ (@measurable_of_tendsto_metrizable ℝ ℝ (⨆ n, information (q n)) _ _ _ _ (observation ∘ q) id (fun n ↦ (comap_measurable _).mono (le_iSup (information ∘ q) n) le_rfl) (tendsto_pi_nhds.2 fun x ↦ tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n ↦ by simp [observation, stopped]; grind) t)) :) k⟩⟩
  · have j := (integrable_condExp (f := X) (m := m)).sub i
    refine (measureReal_mono (s₂ := {x | ε ≤ ‖(μ[X | m] - X) x‖}) fun x (k : ε < _) ↦ k.le).trans ?_
    rw [le_div_iff₀' e, ← div_le_iff₀' two_pos]
    grw [mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) j.norm]
    refine le_csInf ⟨_, 0, stronglyMeasurable_zero, integrable_zero .., rfl⟩ ?_
    rintro _ ⟨g, s, h, rfl⟩
    have k := i.sub h
    have b := integrable_condExp (μ := μ) (f := X - g) (m := m)
    have c := integral_mono_ae j.norm (b.norm.add k.norm) ((condExp_sub i h m).mono fun x k ↦ by
      simp [k, condExp_of_stronglyMeasurable l s h]
      grind)
    rw [integral_add' b.norm k.norm] at c
    have := integral_norm_condExp_le (μ := μ) (m := m) (X - g)
    simp at *
    linarith
  · have C (Y : ℝ → ℝ) (d : Monotone Y) (o : Y.Odd) : uniform[Y | information q] =ᵐ[uniform] stopped q Y ∧ ∀ ε δ, 0 < ε → 0 ≤ δ → (∀ x, ε < |Y x| ↔ δ < |x|) → uniform.real {x | ε < ‖(uniform[Y | information q]) x - Y x‖} = max (q - δ) 0 := by
      have i (Z : ℝ → ℝ) (d : Monotone Z) : Integrable Z uniform := ((d.monotoneOn _).integrableOn_isCompact isCompact_Icc).smul_measure (by simp)
      have w : stopped q Y = Y ∘ observation q := by ext; simp [observation, stopped]; grind [o 0]
      have j := i (stopped q Y) fun x y h ↦ by grind [stopped, d h, @d x 0, @d 0 y, o 0]
      have N (F : ℝ → ℝ) (h : F.Odd) : ∫ x, F x ∂uniform = 0 := by
        have := intervalIntegral.integral_comp_neg (a := -1) (b := 1) F
        simp [h _] at this
        simp [uniform, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le]
        linarith
      have a := (ae_eq_condExp_of_forall_setIntegral_eq (M q).comap_le (i Y d) (fun _ _ _ ↦ j.integrableOn) (by
        rintro _ ⟨B, b, rfl⟩ _
        rw [← sub_eq_zero, ← integral_sub j.integrableOn (i Y d).integrableOn, ← integral_indicator (M q b)]
        refine N _ fun x ↦ ?_
        classical
        simp [indicator_apply, observation, stopped, o _]
        grind) (w ▸ d.measurable.comp (comap_measurable _)).aestronglyMeasurable).symm
      refine ⟨a, fun ε δ e f H ↦ ?_⟩
      rw [measureReal_congr (t := Ioc δ q ∪ Ico (-q) (-δ)) (a.mono fun x k ↦ by
        show (ε < _) = (_ ∨ _)
        simp [k, stopped, ← H]
        grind)]
      simp [uniform, measureReal_restrict_apply₀', inter_eq_left.2 (by grind : Ioc δ q ∪ Ico (-q) (-δ) ⊆ Icc (-1) 1)]
      rw [measureReal_union (Set.disjoint_left.2 ?_) measurableSet_Ico ?_ ?_] <;> simp <;> grind
    have ⟨a, u⟩ := C signPayoff (fun x y h ↦ by grind [signPayoff]) fun x ↦ by grind [signPayoff]
    have ⟨b, v⟩ := C id monotone_id fun x ↦ rfl
    exact ⟨a, b, fun ε e f ↦ by simpa [h] using u ε 0 e le_rfl (by grind [signPayoff]), fun ε e ↦ v ε ε e e.le (by simp)⟩
  · rintro m n l _ ⟨B, b, rfl⟩
    refine ⟨_, M (q m) b, ?_⟩
    ext
    simp [observation, stopped]
    grind [a l]
