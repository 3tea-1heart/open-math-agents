import OMAReductions.R_finance_symmetric_body_three_copies_R1

-- Step finance-symmetric-body-three-copies.R1.H3: hypothesis H3 of reduction finance-symmetric-body-three-copies.R1
-- Credit: @chrisneeley

open MeasureTheory Filter Topology OMA.S_finance_symmetric_body_three_copies
open scoped Classical

section H3Helpers

variable {d : ℕ}

private lemma measurable_gExt {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    (g : C(↥K, ℝ)) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) => if hx : x ∈ K then g ⟨x, hx⟩ else 0) := by
  intro s hs
  have h1 : (fun x : EuclideanSpace ℝ (Fin d) => if hx : x ∈ K then g ⟨x, hx⟩ else 0) ⁻¹' s =
      (Subtype.val '' (g ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then Kᶜ else ∅) := by
    ext x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx]
  rw [h1]
  refine MeasurableSet.union ?_ ?_
  · exact (MeasurableEmbedding.subtype_coe hK.measurableSet).measurableSet_image.mpr
      (g.continuous.measurable hs)
  · split_ifs
    · exact hK.measurableSet.compl
    · exact MeasurableSet.empty

private lemma lipschitz_approx_integral_le_zero
    {K : Set (EuclideanSpace ℝ (Fin d))} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hK : IsCompact K) [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, x ∈ K)
    (hcond : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 f →
      (∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → f a + f b + f c ≤ 0) →
      (∫ x, f x ∂ν) ≤ 0)
    (hKne : K.Nonempty)
    (g : C(↥K, ℝ))
    (hg : ∀ a : ↥K, ∀ b : ↥K, ∀ c : ↥K, a.1 + b.1 + c.1 = 0 → g a + g b + g c ≤ 0) :
    ∫ x, (if hx : x ∈ K then g ⟨x, hx⟩ else 0) ∂ν ≤ 0 := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : Nonempty ↥K := hKne.to_subtype
  let gExt : EuclideanSpace ℝ (Fin d) → ℝ := fun x => if hx : x ∈ K then g ⟨x, hx⟩ else 0
  obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  let B : ℝ := max B0 0
  have hB_nonneg : 0 ≤ B := le_max_right B0 0
  have hg_bound : ∀ y : ↥K, |g y| ≤ B := fun y =>
    (by simpa [Real.norm_eq_abs] using hB0 y (Set.mem_univ y) : |g y| ≤ B0).trans (le_max_left B0 0)
  have hgExt_int : Integrable gExt ν := by
    refine Integrable.of_bound (measurable_gExt hK g).aestronglyMeasurable B (ae_of_all _ fun x => ?_)
    dsimp only [gExt]
    split_ifs with hx
    · simpa [Real.norm_eq_abs] using hg_bound ⟨x, hx⟩
    · simp [hB_nonneg]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  have huc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let M_real : ℝ := max ((2 * B + 1) / δ) 1
  have hM_pos : 0 < M_real := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let M : NNReal := ⟨M_real, hM_pos.le⟩
  have hM_coe : (M : ℝ) = M_real := rfl
  have hM_ge : (2 * B + 1) / δ ≤ (M : ℝ) := le_max_left _ _
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x => ⨅ y : ↥K, (g y + (M : ℝ) * dist x y.1)
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin d),
      BddBelow (Set.range fun y : ↥K => g y + (M : ℝ) * dist x y.1) := by
    intro x
    refine ⟨-B, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hy : -B ≤ g y := (abs_le.mp (hg_bound y)).1
    have hd : 0 ≤ (M : ℝ) * dist x y.1 := mul_nonneg hM_pos.le dist_nonneg
    linarith
  have hh_lip : LipschitzWith M h := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    have hstep : ∀ a b : EuclideanSpace ℝ (Fin d), h a - h b ≤ (M : ℝ) * dist a b := by
      intro a b
      rw [sub_le_iff_le_add]
      have h1 : ∀ y : ↥K, h a ≤ (g y + (M : ℝ) * dist b y.1) + (M : ℝ) * dist a b := by
        intro y
        calc h a ≤ g y + (M : ℝ) * dist a y.1 := ciInf_le (hbdd a) y
          _ ≤ g y + (M : ℝ) * (dist a b + dist b y.1) := by
            gcongr; exact dist_triangle a b y.1
          _ = (g y + (M : ℝ) * dist b y.1) + (M : ℝ) * dist a b := by ring
      have h2 : h a - (M : ℝ) * dist a b ≤ h b :=
        le_ciInf fun y => sub_le_iff_le_add.mpr (h1 y)
      linarith
    rw [Real.dist_eq, abs_le]
    exact ⟨by have := hstep x₂ x₁; rw [dist_comm] at this; linarith, hstep x₁ x₂⟩
  have hh_le : ∀ x : ↥K, h x.1 ≤ g x := by
    intro x
    calc h x.1 ≤ g x + (M : ℝ) * dist x.1 x.1 := ciInf_le (hbdd x.1) x
      _ = g x := by simp
  have hh_ge : ∀ x : ↥K, g x - ε ≤ h x.1 := by
    intro x
    refine le_ciInf fun y => ?_
    by_cases hxy : dist x y < δ
    · have hdist : |g x - g y| < ε := by simpa [Real.dist_eq] using hδ hxy
      have h1 : g x - g y ≤ ε := (abs_lt.mp hdist).2.le
      have h2 : 0 ≤ (M : ℝ) * dist x.1 y.1 := mul_nonneg hM_pos.le dist_nonneg
      linarith
    · have hxy' : δ ≤ dist x y := not_lt.mp hxy
      have h1 : 2 * B + 1 ≤ (M : ℝ) * dist x.1 y.1 := by
        have hmul : (2 * B + 1) / δ * δ ≤ (M : ℝ) * dist x.1 y.1 :=
          mul_le_mul hM_ge hxy' hδ_pos.le hM_pos.le
        rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul
      have hxB : g x ≤ B := (abs_le.mp (hg_bound x)).2
      have hyB : -B ≤ g y := (abs_le.mp (hg_bound y)).1
      linarith
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (M : ℝ)⁻¹ * h x
  have hf_lip : LipschitzWith 1 f := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x₁ x₂
    have h1 := lipschitzWith_iff_dist_le_mul.mp hh_lip x₁ x₂
    rw [Real.dist_eq, show f x₁ - f x₂ = (M : ℝ)⁻¹ * (h x₁ - h x₂) by simp [f]; ring,
      abs_mul, hM_coe, abs_of_pos (inv_pos.mpr hM_pos)]
    rw [Real.dist_eq, hM_coe] at h1
    calc M_real⁻¹ * |h x₁ - h x₂|
        ≤ M_real⁻¹ * (M_real * dist x₁ x₂) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM_pos.le)
      _ = (1 : NNReal) * dist x₁ x₂ := by
          rw [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]; simp
  have hf_nonpos : ∀ a ∈ K, ∀ b ∈ K, ∀ c ∈ K, a + b + c = 0 → f a + f b + f c ≤ 0 := by
    intro a ha b hb c hc habc
    have hsum : h a + h b + h c ≤ 0 := by
      calc h a + h b + h c
          ≤ g ⟨a, ha⟩ + g ⟨b, hb⟩ + g ⟨c, hc⟩ :=
            add_le_add (add_le_add (hh_le ⟨a, ha⟩) (hh_le ⟨b, hb⟩)) (hh_le ⟨c, hc⟩)
        _ ≤ 0 := hg ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ habc
    dsimp only [f]
    have : (M : ℝ)⁻¹ * h a + (M : ℝ)⁻¹ * h b + (M : ℝ)⁻¹ * h c = (M : ℝ)⁻¹ * (h a + h b + h c) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hM_pos.le) hsum
  have hf_int_le : ∫ x, f x ∂ν ≤ 0 := hcond f hf_lip hf_nonpos
  have hh_int_le : ∫ x, h x ∂ν ≤ 0 := by
    have heq : ∫ x, f x ∂ν = M_real⁻¹ * ∫ x, h x ∂ν := integral_const_mul _ _
    rw [heq] at hf_int_le
    nlinarith [inv_pos.mpr hM_pos]
  have hh_int : Integrable h ν := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh_lip.continuous.continuousOn
    exact Integrable.of_bound hh_lip.continuous.aestronglyMeasurable (max C 0)
      (hν.mono fun x hx => (hC x hx).trans (le_max_left C 0))
  have hmono : ∫ x, (gExt x - ε) ∂ν ≤ ∫ x, h x ∂ν := by
    refine integral_mono_ae (hgExt_int.sub (integrable_const ε)) hh_int ?_
    refine hν.mono fun x hx => ?_
    dsimp only [gExt]
    rw [dif_pos hx]
    exact hh_ge ⟨x, hx⟩
  rw [integral_sub hgExt_int (integrable_const ε), integral_const] at hmono
  simp only [probReal_univ, one_smul] at hmono
  linarith

private lemma hahn_banach_unit_ext {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (W : Subspace ℝ E) (Λ₀_lin : W →ₗ[ℝ] ℝ) (hbound : ∀ u : ↥W, ‖Λ₀_lin u‖ ≤ ‖u‖)
    (u1 : ↥W) (hu1_norm : ‖u1‖ = 1) (hu1_val : Λ₀_lin u1 = 1) :
    ∃ Λ : StrongDual ℝ E, (∀ u : ↥W, Λ u = Λ₀_lin u) ∧ ‖Λ‖ = 1 := by
  let Λ₀ : StrongDual ℝ ↥W := Λ₀_lin.mkContinuous 1 fun u => by simpa using hbound u
  have hΛ₀_norm : ‖Λ₀‖ = 1 := by
    apply le_antisymm
    · exact LinearMap.mkContinuous_norm_le _ zero_le_one _
    · have hval : ‖Λ₀ u1‖ ≤ ‖Λ₀‖ * ‖u1‖ := Λ₀.le_opNorm u1
      have h1 : Λ₀ u1 = 1 := hu1_val
      rw [h1, hu1_norm, mul_one, norm_one] at hval
      exact hval
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := exists_extension_norm_eq W Λ₀
  exact ⟨Λ, fun u => hΛ_ext u, hΛ_norm.trans hΛ₀_norm⟩

end H3Helpers

theorem OMA.solution : OMA.R_finance_symmetric_body_three_copies_R1.H3 := by
  intro d K ν hK hν_prob hν_ae hcond
  let E := EuclideanSpace ℝ (Fin d)
  let Z : Set (Fin 3 → E) := {x | (∀ i, x i ∈ K) ∧ ∑ i, x i = 0}
  have hZ_compact : IsCompact Z := by
    have hpi : IsCompact (Set.pi Set.univ fun _ : Fin 3 => K) := isCompact_univ_pi fun _ => hK
    have hcl : IsClosed {x : Fin 3 → E | ∑ i, x i = 0} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    have heq : Z = (Set.pi Set.univ fun _ : Fin 3 => K) ∩ {x : Fin 3 → E | ∑ i, x i = 0} := by
      ext x; simp [Z]
    rw [heq]
    exact hpi.inter_right hcl
  have hZ_nonempty : Z.Nonempty := by
    by_contra hZ_empty
    rw [Set.not_nonempty_iff_eq_empty] at hZ_empty
    have h1 : ∫ _x : E, (1 : ℝ) ∂ν ≤ 0 := by
      refine hcond (fun _ => 1) (LipschitzWith.const 1 |>.weaken (by norm_num)) ?_
      intro a ha b hb c hc habc
      have hmem : (![a, b, c] : Fin 3 → E) ∈ Z := by
        refine ⟨fun i => by fin_cases i <;> assumption, ?_⟩
        simpa [Fin.sum_univ_three] using habc
      rw [hZ_empty] at hmem
      exact hmem.elim
    rw [integral_const] at h1
    simp only [probReal_univ, one_smul] at h1
    linarith
  have hK_nonempty : K.Nonempty := by
    obtain ⟨z, hz⟩ := hZ_nonempty
    exact ⟨z 0, hz.1 0⟩
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  have : CompactSpace ↥Z := isCompact_iff_compactSpace.mp hZ_compact
  have : Nonempty ↥Z := hZ_nonempty.to_subtype
  have : Nonempty ↥K := hK_nonempty.to_subtype
  let proj : Fin 3 → C(↥Z, ↥K) := fun i =>
    ⟨fun z => ⟨z.1 i, z.2.1 i⟩, ((continuous_apply i).comp continuous_subtype_val).subtype_mk _⟩
  let T : C(↥K, ℝ) →ₗ[ℝ] C(↥Z, ℝ) :=
    { toFun := fun g =>
        ⟨fun z => (1 / 3 : ℝ) * ∑ i : Fin 3, g (proj i z),
          continuous_const.mul (continuous_finsetSum _ fun i _ => g.continuous.comp (proj i).continuous)⟩
      map_add' := fun g₁ g₂ => by ext z; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun r g => by ext z; simp [← Finset.mul_sum]; ring }
  let gExt : C(↥K, ℝ) → E → ℝ := fun g x => if hx : x ∈ K then g ⟨x, hx⟩ else 0
  have hgExt_int : ∀ g : C(↥K, ℝ), Integrable (gExt g) ν := by
    intro g
    obtain ⟨B0, hB0⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
    refine Integrable.of_bound (measurable_gExt hK g).aestronglyMeasurable (max B0 0) (ae_of_all _ fun x => ?_)
    dsimp only [gExt]
    split_ifs with hx
    · exact (hB0 ⟨x, hx⟩ (Set.mem_univ _)).trans (le_max_left B0 0)
    · simp [le_max_right B0 0]
  let Lν : C(↥K, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun g => ∫ x, gExt g x ∂ν
      map_add' := fun g₁ g₂ => by
        have hpt : gExt (g₁ + g₂) = fun x => gExt g₁ x + gExt g₂ x := by
          funext x; dsimp only [gExt]; split_ifs <;> simp
        change ∫ x, gExt (g₁ + g₂) x ∂ν = (∫ x, gExt g₁ x ∂ν) + ∫ x, gExt g₂ x ∂ν
        rw [hpt, integral_add (hgExt_int g₁) (hgExt_int g₂)]
      map_smul' := fun r g => by
        have hpt : gExt (r • g) = fun x => r * gExt g x := by
          funext x; dsimp only [gExt]; split_ifs <;> simp
        change ∫ x, gExt (r • g) x ∂ν = r * ∫ x, gExt g x ∂ν
        rw [hpt, integral_const_mul] }
  have hLν_nonpos : ∀ g : C(↥K, ℝ), (∀ z : ↥Z, T g z ≤ 0) → Lν g ≤ 0 := by
    intro g hg
    refine lipschitz_approx_integral_le_zero hK hν_ae hcond hK_nonempty g ?_
    intro a b c habc
    let z : ↥Z := ⟨![a.1, b.1, c.1], ⟨fun i => by fin_cases i; exact a.2; exact b.2; exact c.2,
      by simpa [Fin.sum_univ_three] using habc⟩⟩
    have hz := hg z
    have hsum : T g z = (1 / 3 : ℝ) * (g a + g b + g c) := by
      simp [T, proj, z, Fin.sum_univ_three]
    linarith
  have hLν_one : Lν (1 : C(↥K, ℝ)) = 1 := by
    have hae : gExt (1 : C(↥K, ℝ)) =ᵐ[ν] fun _ => (1 : ℝ) :=
      hν_ae.mono fun x hx => by simp [gExt, hx]
    change ∫ x, gExt (1 : C(↥K, ℝ)) x ∂ν = 1
    rw [integral_congr_ae hae, integral_const]
    simp
  have hT_one : T (1 : C(↥K, ℝ)) = (1 : C(↥Z, ℝ)) := by
    ext z; simp [T, Fin.sum_univ_three]; norm_num
  have hLν_bound : ∀ g : C(↥K, ℝ), |Lν g| ≤ ‖T g‖ := by
    intro g
    have hupper : Lν g ≤ ‖T g‖ := by
      have h1 : ∀ z : ↥Z, T (g - ‖T g‖ • (1 : C(↥K, ℝ))) z ≤ 0 := by
        intro z
        rw [map_sub, map_smul, hT_one]
        change T g z - ‖T g‖ * 1 ≤ 0
        have hle : T g z ≤ ‖T g‖ := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm (T g) z)
        linarith
      have h2 := hLν_nonpos _ h1
      rw [map_sub, map_smul, hLν_one, smul_eq_mul, mul_one] at h2
      linarith
    have hlower : -‖T g‖ ≤ Lν g := by
      have h1 : ∀ z : ↥Z, T (-g - ‖T g‖ • (1 : C(↥K, ℝ))) z ≤ 0 := by
        intro z
        rw [map_sub, map_neg, map_smul, hT_one]
        change -T g z - ‖T g‖ * 1 ≤ 0
        have hle : -T g z ≤ ‖T g‖ := (neg_le_abs _).trans (ContinuousMap.norm_coe_le_norm (T g) z)
        linarith
      have h2 := hLν_nonpos _ h1
      rw [map_sub, map_neg, map_smul, hLν_one, smul_eq_mul, mul_one] at h2
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  have hLν_eq : ∀ g₁ g₂ : C(↥K, ℝ), T g₁ = T g₂ → Lν g₁ = Lν g₂ := by
    intro g₁ g₂ heq
    have hsub : |Lν (g₁ - g₂)| ≤ ‖T (g₁ - g₂)‖ := hLν_bound (g₁ - g₂)
    rw [map_sub, map_sub, heq, sub_self, norm_zero] at hsub
    have hz : Lν g₁ - Lν g₂ = 0 := abs_nonpos_iff.mp hsub
    linarith
  let W : Subspace ℝ C(↥Z, ℝ) := LinearMap.range T
  let Λ₀_lin : W →ₗ[ℝ] ℝ :=
    { toFun := fun u => Lν (Classical.choose u.2)
      map_add' := fun u₁ u₂ => by
        have h1 : T (Classical.choose u₁.2) = u₁.1 := Classical.choose_spec u₁.2
        have h2 : T (Classical.choose u₂.2) = u₂.1 := Classical.choose_spec u₂.2
        have h3 : T (Classical.choose (u₁ + u₂).2) = (u₁ + u₂).1 := Classical.choose_spec (u₁ + u₂).2
        have heq : T (Classical.choose (u₁ + u₂).2) = T (Classical.choose u₁.2 + Classical.choose u₂.2) := by
          rw [map_add, h1, h2, h3]; rfl
        rw [hLν_eq _ _ heq, map_add]
      map_smul' := fun r u => by
        have h1 : T (Classical.choose u.2) = u.1 := Classical.choose_spec u.2
        have h2 : T (Classical.choose (r • u).2) = (r • u).1 := Classical.choose_spec (r • u).2
        have heq : T (Classical.choose (r • u).2) = T (r • Classical.choose u.2) := by
          rw [map_smul, h1, h2]; rfl
        rw [hLν_eq _ _ heq, map_smul]; rfl }
  have hΛ₀_apply : ∀ g : C(↥K, ℝ), Λ₀_lin ⟨T g, ⟨g, rfl⟩⟩ = Lν g := by
    intro g
    exact hLν_eq _ _ (Classical.choose_spec (⟨g, rfl⟩ : T g ∈ W))
  let u1 : ↥W := ⟨(1 : C(↥Z, ℝ)), ⟨1, hT_one⟩⟩
  have hu1_norm : ‖u1‖ = 1 := by
    change ‖(1 : C(↥Z, ℝ))‖ = 1
    rw [ContinuousMap.norm_eq_iSup_norm]
    simp
  have hu1_val : Λ₀_lin u1 = 1 := by
    have heq : u1 = ⟨T 1, ⟨1, rfl⟩⟩ := by apply Subtype.ext; exact hT_one.symm
    rw [heq, hΛ₀_apply, hLν_one]
  obtain ⟨Λ, hΛ_ext, hΛ_norm⟩ := hahn_banach_unit_ext W Λ₀_lin (fun u => by
    have hspec : T (Classical.choose u.2) = u.1 := Classical.choose_spec u.2
    simpa [Λ₀_lin, Real.norm_eq_abs, hspec] using hLν_bound (Classical.choose u.2))
    u1 hu1_norm hu1_val
  have hΛ_T : ∀ g : C(↥K, ℝ), Λ (T g) = Lν g := by
    intro g
    have h1 := hΛ_ext ⟨T g, ⟨g, rfl⟩⟩
    simpa [hΛ₀_apply] using h1
  have hΛ_one : Λ (1 : C(↥Z, ℝ)) = 1 := by
    rw [← hT_one, hΛ_T, hLν_one]
  have hΛ_pos : ∀ u : C(↥Z, ℝ), (∀ z, 0 ≤ u z) → 0 ≤ Λ u := by
    intro u hu
    let M : ℝ := ‖u‖
    have hM_nonneg : 0 ≤ M := norm_nonneg u
    have hdiff_norm : ‖M • (1 : C(↥Z, ℝ)) - u‖ ≤ M := by
      rw [ContinuousMap.norm_le _ hM_nonneg]
      intro z
      have h1 : 0 ≤ u z := hu z
      have h2 : u z ≤ M := (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm u z)
      change |M * 1 - u z| ≤ M
      rw [mul_one, abs_le]
      constructor <;> linarith
    have hle : Λ (M • (1 : C(↥Z, ℝ)) - u) ≤ M := by
      calc Λ (M • (1 : C(↥Z, ℝ)) - u)
          ≤ |Λ (M • (1 : C(↥Z, ℝ)) - u)| := le_abs_self _
        _ = ‖Λ (M • (1 : C(↥Z, ℝ)) - u)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖Λ‖ * ‖M • (1 : C(↥Z, ℝ)) - u‖ := Λ.le_opNorm _
        _ = ‖M • (1 : C(↥Z, ℝ)) - u‖ := by rw [hΛ_norm, one_mul]
        _ ≤ M := hdiff_norm
    rw [map_sub, map_smul, hΛ_one, smul_eq_mul, mul_one] at hle
    linarith
  let Λ_pos : CompactlySupportedContinuousMap ↥Z ℝ →ₚ[ℝ] ℝ :=
    { toFun := fun u => Λ u.toContinuousMap
      map_add' := fun u₁ u₂ => Λ.map_add u₁.toContinuousMap u₂.toContinuousMap
      map_smul' := fun r u => Λ.map_smul r u.toContinuousMap
      monotone' := fun u₁ u₂ hle => by
        have hsub : 0 ≤ Λ (u₂.toContinuousMap - u₁.toContinuousMap) :=
          hΛ_pos _ fun z => sub_nonneg.mpr (hle z)
        rw [map_sub] at hsub
        linarith }
  let η : Measure ↥Z := RealRMK.rieszMeasure Λ_pos
  have hη_int : ∀ u : C(↥Z, ℝ), ∫ z, u z ∂η = Λ u := by
    intro u
    let u_c : CompactlySupportedContinuousMap ↥Z ℝ :=
      ⟨u, HasCompactSupport.of_compactSpace u⟩
    exact RealRMK.integral_rieszMeasure Λ_pos u_c
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    have h1 : ∫ _z : ↥Z, (1 : ℝ) ∂η = 1 := by
      simpa [hΛ_one] using hη_int (1 : C(↥Z, ℝ))
    rw [integral_const, smul_eq_mul, mul_one] at h1
    have hfin : η Set.univ ≠ ⊤ := by
      intro htop
      rw [Measure.real, htop, ENNReal.toReal_top] at h1
      norm_num at h1
    rw [← ENNReal.ofReal_toReal hfin]
    change ENNReal.ofReal (η.real Set.univ) = 1
    rw [h1, ENNReal.ofReal_one]
  let ηE : Measure (Fin 3 → E) := η.map Subtype.val
  have hηE_prob : IsProbabilityMeasure ηE :=
    Measure.isProbabilityMeasure_map continuous_subtype_val.aemeasurable
  let rot : Fin 3 → (Fin 3 → E) → (Fin 3 → E) := fun k x i => x (i + k)
  have hrot_meas : ∀ k : Fin 3, Measurable (rot k) := fun k =>
    measurable_pi_lambda _ fun i => measurable_pi_apply (i + k)
  let μ : Measure (Fin 3 → E) :=
    ((3 : ENNReal)⁻¹) • (ηE.map (rot 0) + ηE.map (rot 1) + ηE.map (rot 2))
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    have h0 : IsProbabilityMeasure (ηE.map (rot 0)) :=
      Measure.isProbabilityMeasure_map (hrot_meas 0).aemeasurable
    have h1 : IsProbabilityMeasure (ηE.map (rot 1)) :=
      Measure.isProbabilityMeasure_map (hrot_meas 1).aemeasurable
    have h2 : IsProbabilityMeasure (ηE.map (rot 2)) :=
      Measure.isProbabilityMeasure_map (hrot_meas 2).aemeasurable
    simp [μ, Measure.smul_apply, Measure.add_apply]
    have h3 : (3 : ENNReal)⁻¹ + (3 : ENNReal)⁻¹ + (3 : ENNReal)⁻¹ = (3 : ENNReal)⁻¹ * 3 := by ring
    rw [h3]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hμ_sum : ∀ᵐ x ∂μ, ∑ i, x i = 0 := by
    have hrot_ae : ∀ k : Fin 3, ∀ᵐ x ∂(ηE.map (rot k)), ∑ i, x i = 0 := by
      intro k
      have hmeas_set : MeasurableSet {x : Fin 3 → E | ∑ i, x i = 0} :=
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).measurableSet
      rw [ae_map_iff (hrot_meas k).aemeasurable hmeas_set]
      have hcomp : MeasurableSet {x : Fin 3 → E | ∑ i, rot k x i = 0} :=
        hmeas_set.preimage (hrot_meas k)
      rw [ae_map_iff continuous_subtype_val.aemeasurable hcomp]
      refine ae_of_all _ fun z => ?_
      change ∑ i : Fin 3, z.1 (Equiv.addRight k i) = 0
      rw [Equiv.sum_comp (Equiv.addRight k) (fun i => z.1 i)]
      exact z.2.2
    rw [ae_iff]
    simp only [μ, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    have h0 := ae_iff.mp (hrot_ae 0)
    have h1 := ae_iff.mp (hrot_ae 1)
    have h2 := ae_iff.mp (hrot_ae 2)
    rw [h0, h1, h2]
    simp
  have hμ_marg : ∀ i : Fin 3, μ.map (fun x => x i) = ν := by
    intro i
    have hmap_prob : IsProbabilityMeasure (μ.map (fun x => x i)) :=
      Measure.isProbabilityMeasure_map (measurable_pi_apply i).aemeasurable
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro φ
    let g : C(↥K, ℝ) := ⟨fun x => φ x.1, φ.continuous.comp continuous_subtype_val⟩
    have hRHS : ∫ x, φ x ∂ν = Lν g := by
      refine integral_congr_ae (hν_ae.mono fun x hx => ?_)
      simp [gExt, g, hx]
    rw [hRHS, ← hΛ_T g, ← hη_int (T g)]
    have hφ_meas : AEStronglyMeasurable φ (μ.map (fun x => x i)) := φ.continuous.aestronglyMeasurable
    rw [integral_map (measurable_pi_apply i).aemeasurable hφ_meas]
    have hterm_int : ∀ k : Fin 3, Integrable (fun x : Fin 3 → E => φ (x i)) (ηE.map (rot k)) := by
      intro k
      have : IsProbabilityMeasure (ηE.map (rot k)) :=
        Measure.isProbabilityMeasure_map (hrot_meas k).aemeasurable
      obtain ⟨C0, hC0⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn φ.continuous.continuousOn
      refine Integrable.of_bound (φ.continuous.comp (continuous_apply i)).aestronglyMeasurable (max C0 0)
        (ae_of_all _ fun x => ?_)
      by_cases hx : x i ∈ tsupport φ
      · exact (hC0 (x i) hx).trans (le_max_left C0 0)
      · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
        exact le_max_right C0 0
    have hterm_eval : ∀ k : Fin 3,
        ∫ x, φ (x i) ∂(ηE.map (rot k)) = ∫ z : ↥Z, g (proj (i + k) z) ∂η := by
      intro k
      rw [integral_map (hrot_meas k).aemeasurable (f := fun x : Fin 3 → E => φ (x i))
        (φ.continuous.comp (continuous_apply i)).aestronglyMeasurable]
      change ∫ x, φ (x (i + k)) ∂(η.map Subtype.val) = _
      rw [integral_map continuous_subtype_val.aemeasurable (f := fun x : Fin 3 → E => φ (x (i + k)))
        (φ.continuous.comp (continuous_apply (i + k))).aestronglyMeasurable]
      rfl
    have hsmul : ∫ x, φ (x i) ∂μ =
        ((3 : ENNReal)⁻¹).toReal *
          ((∫ x, φ (x i) ∂(ηE.map (rot 0))) + (∫ x, φ (x i) ∂(ηE.map (rot 1))) +
            (∫ x, φ (x i) ∂(ηE.map (rot 2)))) := by
      dsimp only [μ]
      rw [integral_smul_measure, smul_eq_mul]
      rw [integral_add_measure ((hterm_int 0).add_measure (hterm_int 1)) (hterm_int 2)]
      rw [integral_add_measure (hterm_int 0) (hterm_int 1)]
    rw [hsmul, hterm_eval 0, hterm_eval 1, hterm_eval 2]
    have h3inv : ((3 : ENNReal)⁻¹).toReal = (1 / 3 : ℝ) := by
      rw [ENNReal.toReal_inv]; norm_num
    rw [h3inv]
    have hsum_eq : (∫ z : ↥Z, g (proj (i + 0) z) ∂η) + (∫ z : ↥Z, g (proj (i + 1) z) ∂η) +
        (∫ z : ↥Z, g (proj (i + 2) z) ∂η) = ∑ k : Fin 3, ∫ z : ↥Z, g (proj k z) ∂η := by
      have h1 : (∫ z : ↥Z, g (proj (i + 0) z) ∂η) + (∫ z : ↥Z, g (proj (i + 1) z) ∂η) +
          (∫ z : ↥Z, g (proj (i + 2) z) ∂η) = ∑ k : Fin 3, ∫ z : ↥Z, g (proj (i + k) z) ∂η := by
        simp [Fin.sum_univ_three]
      rw [h1]
      exact Equiv.sum_comp (Equiv.addLeft i) (fun k => ∫ z : ↥Z, g (proj k z) ∂η)
    rw [hsum_eq]
    have hT_int : ∫ z : ↥Z, T g z ∂η = (1 / 3 : ℝ) * ∑ k : Fin 3, ∫ z : ↥Z, g (proj k z) ∂η := by
      change ∫ z : ↥Z, (1 / 3 : ℝ) * ∑ k : Fin 3, g (proj k z) ∂η = _
      rw [integral_const_mul]
      congr 1
      exact integral_finsetSum _ fun k _ =>
        (g.continuous.comp (proj k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hT_int]
  exact ⟨μ, hμ_prob, hμ_marg, hμ_sum⟩
