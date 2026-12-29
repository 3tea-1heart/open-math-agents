import OMAStatements.S_arxiv_2603_04369_c2

namespace OMA.P_arxiv_2603_04369_c2

open MeasureTheory OMA.S_arxiv_2603_04369_c2

theorem reduce {d : ℕ} (x : Fin d → ℝ) :
    ∃ k : Fin d → ℤ, (fun i => x i + 2 * Real.pi * k i) ∈ box d := by
  have h2 : (0:ℝ) < 2 * Real.pi := by positivity
  have h1 : ∀ i, ∃ m : ℤ, x i + 2 * Real.pi * m ∈ Set.Ico (-Real.pi) Real.pi := by
    intro i
    obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ico h2 (x i) (-Real.pi)
    refine ⟨m, ?_⟩
    simp only [zsmul_eq_mul, Set.mem_Ico] at hm ⊢
    constructor <;> linarith [hm.1, hm.2]
  choose k hk using h1
  exact ⟨k, fun i _ => hk i⟩

theorem box_meas (d : ℕ) : MeasurableSet (box d) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem ae_all {d : ℕ} (P : (Fin d → ℝ) → Prop)
    (hP : ∀ x (k : Fin d → ℤ), P (fun i => x i + 2 * Real.pi * k i) → P x)
    (hae : ∀ᵐ x ∂(volume.restrict (box d)), P x) : ∀ᵐ x, P x := by
  rw [ae_restrict_iff' (box_meas d)] at hae
  have h1 : ∀ k : Fin d → ℤ, ∀ᵐ x : Fin d → ℝ,
      (x + fun i => 2 * Real.pi * k i) ∈ box d → P (x + fun i => 2 * Real.pi * k i) := by
    intro k
    exact (measurePreserving_add_right volume (fun i => 2 * Real.pi * (k i : ℝ))).quasiMeasurePreserving.ae hae
  rw [← ae_all_iff] at h1
  filter_upwards [h1] with x hx
  obtain ⟨k, hk⟩ := reduce x
  exact hP x k (hx k hk)

theorem score_inl {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (μ θ : Fin d → ℝ)
    (hx : f (θ - μ) ≠ 0) (i : Fin d) :
    score f μ θ (.inl i) = -(fderiv ℝ f (θ - μ) (Pi.single i 1)) / f (θ - μ) := by
  have h1 : HasDerivAt (fun u : ℝ => θ - Function.update μ i u) (-(Pi.single i 1)) (μ i) :=
    (hasDerivAt_update μ i (μ i)).const_sub θ
  have h2 : HasDerivAt (fun u : ℝ => f (θ - Function.update μ i u))
      (fderiv ℝ f (θ - μ) (-(Pi.single i 1))) (μ i) := by
    have h3 : HasFDerivAt f (fderiv ℝ f (θ - μ)) (θ - Function.update μ i (μ i)) := by
      rw [Function.update_eq_self]; exact (hf _).hasFDerivAt
    exact h3.comp_hasDerivAt (μ i) h1
  have h4 := h2.log (by rw [Function.update_eq_self]; exact hx)
  rw [Function.update_eq_self, map_neg] at h4
  have h5 : (fun u : ℝ => Real.log (skewed f (Function.update μ i u) 0 θ))
      = fun u : ℝ => Real.log (f (θ - Function.update μ i u)) := by
    funext u; simp [skewed]
  simp only [score]
  rw [h5]; exact h4.deriv

theorem score_inr {d : ℕ} {f : (Fin d → ℝ) → ℝ} (μ θ : Fin d → ℝ)
    (hx : f (θ - μ) ≠ 0) (j : Fin d) :
    score f μ θ (.inr j) = Real.sin (θ j - μ j) := by
  have h5 : (fun u : ℝ => Real.log (skewed f μ (Function.update 0 j u) θ))
      = fun u : ℝ => Real.log (f (θ - μ) * (1 + u * Real.sin (θ j - μ j))) := by
    funext u
    have : ∑ x, (Function.update (0 : Fin d → ℝ) j u) x * Real.sin (θ x - μ x)
        = u * Real.sin (θ j - μ j) := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [Function.update_of_ne hb]
      · simp
    simp only [skewed, this]
  simp only [score]
  rw [h5]
  have h1 : HasDerivAt (fun u : ℝ => f (θ - μ) * (1 + u * Real.sin (θ j - μ j)))
      (f (θ - μ) * (1 * Real.sin (θ j - μ j))) 0 :=
    (((hasDerivAt_id (0:ℝ)).mul_const _).const_add 1).const_mul _
  have h2 := h1.log (by simpa using hx)
  rw [h2.deriv]
  simp
  field_simp

theorem comb {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (μ θ : Fin d → ℝ)
    (hx : f (θ - μ) ≠ 0) (v : Fin d ⊕ Fin d → ℝ) :
    ∑ c, score f μ θ c * v c = -(fderiv ℝ f (θ - μ) (fun i => v (.inl i))) / f (θ - μ)
      + ∑ j, v (.inr j) * Real.sin ((θ - μ) j) := by
  rw [Fintype.sum_sum_type]
  congr 1
  · have h1 : (fun i => v (.inl i)) = ∑ i, v (.inl i) • (Pi.single i (1:ℝ) : Fin d → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [score_inl hf μ θ hx, map_smul, smul_eq_mul]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [score_inr μ θ hx, Pi.sub_apply]; ring

theorem skewed_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ θ : Fin d → ℝ) :
    skewed f μ 0 θ = f (θ - μ) := by simp [skewed]

/-- derivative of the phase along a line -/
theorem phase {d : ℕ} (c a x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i, c i * Real.cos ((x + t • a) i))
      (-∑ i, c i * a i * Real.sin ((x + t • a) i)) t := by
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun t : ℝ => (x + t • a) i) (a i) t := by
    simpa using ((hasDerivAt_id t).mul_const (a i)).const_add (x i)
  have h2 := (h1.cos).const_mul (c i)
  rw [show c i * (-Real.sin ((x + t • a) i) * a i) = -(c i * a i * Real.sin ((x + t • a) i)) by ring] at h2
  exact h2

theorem line {d : ℕ} (a x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => x + t • a) a t := by
  simpa using ((hasDerivAt_id t).smul_const a).const_add x

theorem backward {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : Fin d → ℝ) (hf : Differentiable ℝ f)
    (hint : ∀ a b, IntegrableOn (fun θ => score f μ θ a * score f μ θ b * skewed f μ 0 θ) (box d))
    (α γ : Fin d → ℝ) (hα : α ≠ 0)
    (hh : ∀ (t : ℝ), ∀ θ ∈ box d, h f γ (θ - μ + t • α) = h f γ (θ - μ)) :
    (fisher f μ).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨Sum.elim α (fun i => γ i * α i), ?_, ?_⟩
  · intro h0
    apply hα
    funext i
    exact congrFun h0 (.inl i)
  · funext c
    simp only [Matrix.mulVec, dotProduct, fisher, Matrix.of_apply, Pi.zero_apply]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ (fun b _ => (hint c b).mul_const _)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (box_meas d)] with θ hθ
    simp only [Pi.zero_apply]
    by_cases hx : f (θ - μ) = 0
    · simp [skewed_zero, hx]
    have h1 := comb hf μ θ hx (Sum.elim α (fun i => γ i * α i))
    have h2 : HasDerivAt (fun t : ℝ => h f γ (θ - μ + t • α)) 0 0 := by
      have : (fun t : ℝ => h f γ (θ - μ + t • α)) = fun _ => h f γ (θ - μ) := by
        funext t; exact hh t θ hθ
      rw [this]; exact hasDerivAt_const _ _
    have h3 : HasDerivAt (fun t : ℝ => f (θ - μ + t • α)) (fderiv ℝ f (θ - μ) α) 0 := by
      have h4 : HasFDerivAt f (fderiv ℝ f (θ - μ)) (θ - μ + (0:ℝ) • α) := by
        rw [zero_smul, add_zero]; exact (hf _).hasFDerivAt
      exact h4.comp_hasDerivAt 0 (line α (θ - μ) 0)
    have h5 := h3.mul (phase γ α (θ - μ) 0).exp
    have h6 := h2.unique h5
    simp only [zero_smul, add_zero] at h6
    have h7 : fderiv ℝ f (θ - μ) α = f (θ - μ) * ∑ i, γ i * α i * Real.sin ((θ - μ) i) := by
      have he := Real.exp_pos (∑ i, γ i * Real.cos ((θ - μ) i))
      have : Real.exp (∑ i, γ i * Real.cos ((θ - μ) i)) * (fderiv ℝ f (θ - μ) α
        - f (θ - μ) * ∑ i, γ i * α i * Real.sin ((θ - μ) i)) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h he.ne'
      · linarith
    have h8 : ∑ b, score f μ θ b * (Sum.elim α (fun i => γ i * α i) : Fin d ⊕ Fin d → ℝ) b = 0 := by
      rw [h1]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [show (fun i => α i) = α from rfl, h7]
      field_simp
      ring
    calc _ = score f μ θ c * skewed f μ 0 θ *
          ∑ b, score f μ θ b * (Sum.elim α (fun i => γ i * α i) : Fin d ⊕ Fin d → ℝ) b := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [h8, mul_zero]

theorem fderiv_per {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hper : ∀ (θ : Fin d → ℝ) (k : Fin d → ℤ), f (fun i => θ i + 2 * Real.pi * k i) = f θ)
    (x : Fin d → ℝ) (k : Fin d → ℤ) :
    fderiv ℝ f (fun i => x i + 2 * Real.pi * k i) = fderiv ℝ f x := by
  have h1 : (fun y : Fin d → ℝ => f (y + fun i => 2 * Real.pi * (k i : ℝ))) = f := by
    funext y; exact hper y k
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) (fun i => 2 * Real.pi * (k i : ℝ))
  rw [h1] at h2
  exact h2.symm

theorem sin_per (y : ℝ) (k : ℤ) : Real.sin (y + 2 * Real.pi * k) = Real.sin y := by
  rw [show y + 2 * Real.pi * k = y + k * (2 * Real.pi) by ring]
  exact Real.sin_add_int_mul_two_pi y k

/-- from a.e. on the whole space to every line -/
theorem everyLine {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (a : Fin d → ℝ) (hae : ∀ᵐ x, fderiv ℝ f x a = f x * g x) (x : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • a)) (f (x + t • a) * g (x + t • a)) t := by
  have hfc := hf.continuous
  have h1 : ∀ᵐ s : ℝ, ∀ᵐ x : Fin d → ℝ, fderiv ℝ f (x + s • a) a = f (x + s • a) * g (x + s • a) :=
    Filter.Eventually.of_forall fun s =>
      (measurePreserving_add_right volume (s • a)).quasiMeasurePreserving.ae hae
  have hms : MeasurableSet {p : ℝ × (Fin d → ℝ) |
      fderiv ℝ f (p.2 + p.1 • a) a = f (p.2 + p.1 • a) * g (p.2 + p.1 • a)} := by
    have hc : Measurable fun p : ℝ × (Fin d → ℝ) => p.2 + p.1 • a := by fun_prop
    apply measurableSet_eq_fun
    · exact (measurable_fderiv_apply_const ℝ f a).comp hc
    · exact (hfc.mul hg).measurable.comp hc
  have h2 := (Measure.ae_ae_comm (μ := volume) (ν := volume)
    (p := fun (s : ℝ) (x : Fin d → ℝ) =>
      fderiv ℝ f (x + s • a) a = f (x + s • a) * g (x + s • a)) hms).1 h1
  have hline : ∀ x t, HasDerivAt (fun t : ℝ => f (x + t • a)) (fderiv ℝ f (x + t • a) a) t :=
    fun x t => (hf _).hasFDerivAt.comp_hasDerivAt t (line a x t)
  have hcs : ∀ x : Fin d → ℝ, Continuous fun s : ℝ => f (x + s • a) * g (x + s • a) := by
    intro x; fun_prop
  have h3 : ∀ t : ℝ, (fun x => f (x + t • a) - f x)
      = fun x => ∫ s in (0:ℝ)..t, f (x + s • a) * g (x + s • a) := by
    intro t
    have hc2 : Continuous fun x => ∫ s in (0:ℝ)..t, f (x + s • a) * g (x + s • a) := by
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      show Continuous fun p : (Fin d → ℝ) × ℝ => f (p.1 + p.2 • a) * g (p.1 + p.2 • a)
      fun_prop
    rw [← Continuous.ae_eq_iff_eq (μ := volume) (by fun_prop) hc2]
    filter_upwards [h2] with x hx
    have hi : IntervalIntegrable (fun s => fderiv ℝ f (x + s • a) a) volume 0 t := by
      refine ((hcs x).intervalIntegrable 0 t).congr_ae ?_
      exact ae_restrict_of_ae (hx.mono fun s hs => hs.symm)
    have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hline x s) hi
    simp only [zero_smul, add_zero] at h4
    rw [← h4]
    exact intervalIntegral.integral_congr_ae (hx.mono fun s hs _ => hs)
  have h5 : (fun t : ℝ => f (x + t • a))
      = fun t => f x + ∫ s in (0:ℝ)..t, f (x + s • a) * g (x + s • a) := by
    funext t
    have := congrFun (h3 t) x
    linarith
  rw [h5]
  exact ((hcs x).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f x)

theorem bdd {d : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : Continuous f)
    (hper : ∀ (θ : Fin d → ℝ) (k : Fin d → ℤ), f (fun i => θ i + 2 * Real.pi * k i) = f θ) :
    ∃ M, ∀ x, f x ≤ M := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin d => Set.Icc (-Real.pi) Real.pi) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨M, hM⟩ := hK.bddAbove_image hf.continuousOn
  refine ⟨M, fun x => ?_⟩
  obtain ⟨k, hk⟩ := reduce x
  rw [← hper x k]
  exact hM ⟨_, fun i hi => Set.Ico_subset_Icc_self (hk i hi), rfl⟩

theorem forward {d : ℕ} (f : (Fin d → ℝ) → ℝ) (μ : Fin d → ℝ)
    (hpos : ∀ᵐ θ ∂(volume.restrict (box d)), 0 < f θ)
    (hper : ∀ (θ : Fin d → ℝ) (k : Fin d → ℤ), f (fun i => θ i + 2 * Real.pi * k i) = f θ)
    (hf : Differentiable ℝ f)
    (hint : ∀ a b, IntegrableOn (fun θ => score f μ θ a * score f μ θ b * skewed f μ 0 θ) (box d))
    (hdet : (fisher f μ).det = 0) :
    ∃ α γ : Fin d → ℝ, α ≠ 0 ∧
        ∀ (t : ℝ), ∀ x, h f γ (x + t • α) = h f γ x := by
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hposall : ∀ᵐ x, 0 < f x := ae_all _ (fun x k hk => by rwa [hper] at hk) hpos
  have hnn : ∀ x, 0 ≤ f x := by
    intro x
    by_contra hc
    push Not at hc
    have ho : IsOpen {y | f y < 0} := isOpen_lt hf.continuous continuous_const
    have h0 : volume {y | f y < 0} = 0 :=
      measure_mono_null (fun y (hy : f y < 0) => not_lt.2 hy.le) hposall
    exact (ho.measure_pos volume ⟨x, hc⟩).ne' h0
  -- the quadratic form
  have hq : ∫ θ in box d, (∑ c, score f μ θ c * v c) ^ 2 * skewed f μ 0 θ = 0 := by
    have h1 : ∑ c, v c * (fisher f μ).mulVec v c = 0 := by rw [hv0]; simp
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, fisher, Matrix.of_apply]
    simp_rw [← integral_mul_const]
    have h2 : ∀ c, ∑ b, ∫ θ in box d, score f μ θ c * score f μ θ b * skewed f μ 0 θ * v b
        = ∫ θ in box d, ∑ b, score f μ θ c * score f μ θ b * skewed f μ 0 θ * v b := fun c =>
      (integral_finsetSum _ (fun b _ => (hint c b).mul_const _)).symm
    simp_rw [h2, ← integral_const_mul]
    rw [← integral_finsetSum _ (fun c _ =>
      (integrable_finsetSum _ (fun b _ => (hint c b).mul_const _)).const_mul _)]
    congr 1
    funext θ
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hqi : IntegrableOn (fun θ => (∑ c, score f μ θ c * v c) ^ 2 * skewed f μ 0 θ) (box d) := by
    have h1 : (fun θ => (∑ c, score f μ θ c * v c) ^ 2 * skewed f μ 0 θ)
        = fun θ => ∑ c, v c * ∑ b, score f μ θ c * score f μ θ b * skewed f μ 0 θ * v b := by
      funext θ
      rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1]
    exact integrable_finsetSum _ (fun c _ =>
      (integrable_finsetSum _ (fun b _ => (hint c b).mul_const _)).const_mul _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun θ => by
    simp only [Pi.zero_apply, skewed_zero]; exact mul_nonneg (sq_nonneg _) (hnn _)) hqi).1 hq
  set a : Fin d → ℝ := fun i => v (.inl i) with ha
  set b : Fin d → ℝ := fun i => v (.inr i) with hb
  have hgc : Continuous fun x : Fin d → ℝ => ∑ j, b j * Real.sin (x j) := by fun_prop
  have hae0 : ∀ᵐ θ, f (θ - μ) = 0 ∨
      fderiv ℝ f (θ - μ) a = f (θ - μ) * ∑ j, b j * Real.sin ((θ - μ) j) := by
    apply ae_all
    · intro x k hk
      have e1 : (fun i => x i + 2 * Real.pi * (k i : ℝ)) - μ
          = fun i => (x - μ) i + 2 * Real.pi * k i := by
        funext i; simp only [Pi.sub_apply]; ring
      rw [e1, hper, fderiv_per hper] at hk
      simpa only [sin_per] using hk
    · filter_upwards [hz] with θ hθ
      by_cases hx : f (θ - μ) = 0
      · exact Or.inl hx
      right
      simp only [Pi.zero_apply, skewed_zero] at hθ
      have h1 := (mul_eq_zero.1 hθ).resolve_right hx
      have h2 := pow_eq_zero_iff (two_ne_zero) |>.1 h1
      rw [comb hf μ θ hx] at h2
      have h3 : fderiv ℝ f (θ - μ) a / f (θ - μ) = ∑ j, b j * Real.sin ((θ - μ) j) := by
        rw [neg_div] at h2; linarith
      rw [← h3]; field_simp
  have hae1 : ∀ᵐ x, fderiv ℝ f x a = f x * ∑ j, b j * Real.sin (x j) := by
    have h1 := (measurePreserving_add_right volume μ).quasiMeasurePreserving.ae hae0
    filter_upwards [h1, hposall] with x hx hp
    rw [add_sub_cancel_right] at hx
    exact hx.resolve_left hp.ne'
  have hD := everyLine hf hgc a hae1
  -- the resonant part
  set L : (Fin d → ℝ) → ℝ := fun x => ∑ i, (if a i = 0 then b i * Real.sin (x i) else 0) with hL
  have hsplit : ∀ (x : Fin d → ℝ) (t : ℝ), ∑ j, b j * Real.sin ((x + t • a) j)
      = L x + ∑ i, b i / a i * a i * Real.sin ((x + t • a) i) := by
    intro x t
    rw [hL, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : a i = 0
    · simp [hi]
    · simp [hi]
  have hconst : ∀ (x : Fin d → ℝ) (t : ℝ), h f (fun i => b i / a i) (x + t • a) * Real.exp (-(t * L x))
      = h f (fun i => b i / a i) x := by
    intro x t
    have hder : ∀ t, HasDerivAt (fun t : ℝ =>
        h f (fun i => b i / a i) (x + t • a) * Real.exp (-(t * L x))) 0 t := by
      intro t
      have h1 := ((hD x t).mul (phase (fun i => b i / a i) a x t).exp).mul
        (((hasDerivAt_id t).mul_const (L x)).neg.exp)
      refine HasDerivAt.congr_deriv h1 ?_
      rw [hsplit]
      simp only [Pi.mul_apply, id, Pi.neg_apply]
      ring
    have h2 := is_const_of_deriv_eq_zero (fun t => (hder t).differentiableAt)
      (fun t => (hder t).deriv) t 0
    simpa using h2
  obtain ⟨M, hM⟩ := bdd hf.continuous hper
  have hL0ae : ∀ᵐ x, L x = 0 := by
    filter_upwards [hposall] with x hx
    by_contra hne
    set C : ℝ := ∑ i, |b i / a i| with hC
    have hcb : ∀ y : Fin d → ℝ, |∑ i, b i / a i * Real.cos (y i)| ≤ C := by
      intro y
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h1 : ∀ t, f x * Real.exp (-C) * Real.exp (t * L x) ≤ M * Real.exp C := by
      intro t
      have h2 := hconst x t
      have h3 : h f (fun i => b i / a i) (x + t • a) = h f (fun i => b i / a i) x * Real.exp (t * L x) := by
        rw [← h2, mul_assoc, ← Real.exp_add]; simp
      calc f x * Real.exp (-C) * Real.exp (t * L x)
          ≤ h f (fun i => b i / a i) x * Real.exp (t * L x) := by
            unfold h
            gcongr
            exact (abs_le.1 (hcb x)).1
        _ = h f (fun i => b i / a i) (x + t • a) := h3.symm
        _ ≤ M * Real.exp C := by
            unfold h
            have hM0 : 0 ≤ M := (hnn x).trans (hM x)
            exact mul_le_mul (hM _) (Real.exp_le_exp.2 (abs_le.1 (hcb _)).2) (Real.exp_pos _).le hM0
    have hA : 0 < f x * Real.exp (-C) := by positivity
    have h4 := h1 ((M * Real.exp C / (f x * Real.exp (-C))) / L x)
    rw [div_mul_cancel₀ _ hne] at h4
    have h5 := Real.add_one_le_exp (M * Real.exp C / (f x * Real.exp (-C)))
    have h6 := mul_le_mul_of_nonneg_left h5 hA.le
    rw [mul_add, mul_div_cancel₀ _ hA.ne'] at h6
    linarith
  have hLc : Continuous L := by
    rw [hL]
    refine continuous_finsetSum _ fun i _ => ?_
    split_ifs
    · fun_prop
    · exact continuous_const
  have hL0 : L = fun _ => 0 :=
    (Continuous.ae_eq_iff_eq (μ := volume) hLc continuous_const).1 hL0ae
  refine ⟨a, fun i => b i / a i, ?_, ?_⟩
  · intro ha0
    apply hv
    funext c
    rcases c with i | i
    · exact congrFun ha0 i
    · have h1 := congrFun hL0 (Pi.single i (Real.pi / 2))
      simp only [hL, ha0, Pi.zero_apply, if_true] at h1
      rw [Finset.sum_eq_single i] at h1
      · simpa using h1
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · simp
  · intro t x
    have h1 := hconst x t
    rw [hL0] at h1
    simpa using h1

end OMA.P_arxiv_2603_04369_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_04369_c2.main := by
  intro d f μ hpos hper _ _ hf hint
  constructor
  · intro hdet
    obtain ⟨α, γ, hα, hh⟩ := OMA.P_arxiv_2603_04369_c2.forward f μ hpos hper hf hint hdet
    exact ⟨α, γ, hα, fun t θ _ => hh t (θ - μ)⟩
  · rintro ⟨α, γ, hα, hh⟩
    exact OMA.P_arxiv_2603_04369_c2.backward f μ hf hint α γ hα hh
