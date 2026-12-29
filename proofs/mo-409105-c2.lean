import OMAStatements.S_mo_409105_c2

open OMA.S_mo_409105_c2

namespace OMA.P_mo_409105_c2

open Metric Set

/-- the closed balls separate the points outside `C` from `C` -/
lemma mem_range_of_sep {V : Type} [NormedAddCommGroup V] {C : Set V}
    (h : ∀ y, y ∉ C → ∃ (x : V) (r : ℝ), C ⊆ closedBall x r ∧ y ∉ closedBall x r) :
    C ∈ Set.range (O (V := V)) := by
  refine ⟨C, Set.Subset.antisymm ?_ ?_⟩
  · intro y hy
    by_contra hyC
    obtain ⟨x, r, h1, h2⟩ := h y hyC
    simp only [O, Set.mem_iInter] at hy
    exact h2 (hy x r h1)
  · intro y hy
    simp only [O, Set.mem_iInter]
    intro x r h1
    exact h1 hy

lemma univ_mem_range {V : Type} [NormedAddCommGroup V] :
    (Set.univ : Set V) ∈ Set.range (O (V := V)) :=
  mem_range_of_sep (fun y hy => absurd (Set.mem_univ y) hy)

/-- a value of `O` is the whole space or lies in a ball -/
lemma O_cases {V : Type} [NormedAddCommGroup V] (A : Set V) :
    O A = Set.univ ∨ Bornology.IsBounded (O A) := by
  by_cases h : ∃ (x : V) (r : ℝ), A ⊆ closedBall x r
  · right
    obtain ⟨x, r, hA⟩ := h
    refine (isBounded_closedBall (x := x) (r := r)).subset ?_
    intro y hy
    simp only [O, Set.mem_iInter] at hy
    exact hy x r hA
  · left
    refine Set.eq_univ_of_forall fun y => ?_
    simp only [O, Set.mem_iInter]
    intro x r hA
    exact absurd ⟨x, r, hA⟩ h

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

lemma deriv_norm_le {φ : StrongDual ℝ V} {p : V}
    (h : HasFDerivAt (fun y : V => ‖y‖) φ p) : ‖φ‖ ≤ 1 := by
  simpa using h.le_of_lipschitz (C := 1) lipschitzWith_one_norm

lemma deriv_self {φ : StrongDual ℝ V} {p : V}
    (h : HasFDerivAt (fun y : V => ‖y‖) φ p) : φ p = ‖p‖ := by
  have h1 : HasDerivAt (fun t : ℝ => t • p) p 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const p
  have h' : HasFDerivAt (fun y : V => ‖y‖) φ ((fun t : ℝ => t • p) 1) := by simpa using h
  have h2 : HasDerivAt (fun t : ℝ => ‖t • p‖) (φ p) 1 := h'.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => t * ‖p‖) (‖p‖) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖p‖
  have h4 : (fun t : ℝ => ‖t • p‖) =ᶠ[nhds 1] fun t : ℝ => t * ‖p‖ := by
    filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    rw [norm_smul, Real.norm_of_nonneg ht.le]
  exact h2.unique (h3.congr_of_eventuallyEq h4)

/-- Key lemma: big balls look like half-spaces. -/
lemma key {φ : StrongDual ℝ V} {p : V} (h : HasFDerivAt (fun y : V => ‖y‖) φ p)
    {A : Set V} (hA : Bornology.IsBounded A) {s : ℝ} (hs : ∀ a ∈ A, φ a ≤ s) {y : V}
    (hy : s < φ y) : ∃ (x : V) (r : ℝ), A ⊆ closedBall x r ∧ y ∉ closedBall x r := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ a ∈ A, ‖a‖ ≤ M := by
    obtain ⟨M, hM⟩ := hA.exists_norm_le
    exact ⟨max M 1, by positivity, fun a ha => (hM a ha).trans (le_max_left _ _)⟩
  set ε : ℝ := (φ y - s) / (2 * M) with hε
  have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
  have hεM : ε * M = (φ y - s) / 2 := by rw [hε]; field_simp
  have h1 := (hasFDerivAt_iff_isLittleO_nhds_zero.mp h).def hε0
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.mp h1
  set l : ℝ := 2 * M / δ with hl
  have hl0 : 0 < l := by positivity
  have hsmall : ∀ a ∈ A, ‖l⁻¹ • a‖ < δ := by
    intro a ha
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hl0.le, inv_mul_lt_iff₀ hl0]
    have : l * δ = 2 * M := by rw [hl]; field_simp
    have := hM a ha
    linarith
  refine ⟨-(l • p), l * ‖p‖ + s + ε * M, ?_, ?_⟩
  · intro a ha
    rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]
    have h3 := h2 (y := l⁻¹ • a) (by simpa using hsmall a ha)
    have e1 : a + l • p = l • (p + l⁻¹ • a) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hl0.ne', one_smul, add_comm]
    rw [e1, norm_smul, Real.norm_of_nonneg hl0.le]
    have h4 : ‖p + l⁻¹ • a‖ ≤ ‖p‖ + l⁻¹ * φ a + ε * (l⁻¹ * ‖a‖) := by
      have := (le_abs_self _).trans h3
      rw [map_smul, smul_eq_mul, norm_smul, norm_inv, Real.norm_of_nonneg hl0.le] at this
      linarith
    calc l * ‖p + l⁻¹ • a‖ ≤ l * (‖p‖ + l⁻¹ * φ a + ε * (l⁻¹ * ‖a‖)) := by gcongr
      _ = l * ‖p‖ + φ a + ε * ‖a‖ := by field_simp
      _ ≤ _ := by
        have := hs a ha
        have := hM a ha
        gcongr
  · rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add, not_le]
    have h5 : φ (y + l • p) ≤ ‖y + l • p‖ := by
      have := (le_abs_self _).trans (φ.le_opNorm (y + l • p))
      have h6 := deriv_norm_le h
      nlinarith [norm_nonneg (y + l • p)]
    rw [map_add, map_smul, smul_eq_mul, deriv_self h] at h5
    linarith

/-- Part 3 -/
lemma part3 (hatt : ∀ φ : StrongDual ℝ V, ∃ e : V, ‖e‖ ≤ 1 ∧ φ e = ‖φ‖)
    (hd : ∀ x : V, x ≠ 0 → DifferentiableAt ℝ (fun y : V => ‖y‖) x) (C : Set V) :
    C ∈ Set.range (O (V := V)) ↔
      C = Set.univ ∨ (IsClosed C ∧ Convex ℝ C ∧ Bornology.IsBounded C) := by
  constructor
  · rintro ⟨A, rfl⟩
    rcases O_cases A with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, h⟩
      · exact isClosed_iInter fun x => isClosed_iInter fun r => isClosed_iInter fun _ =>
          isClosed_closedBall
      · exact convex_iInter fun x => convex_iInter fun r => convex_iInter fun _ =>
          convex_closedBall x r
  · rintro (rfl | ⟨h1, h2, h3⟩)
    · exact univ_mem_range
    · refine mem_range_of_sep fun y hy => ?_
      obtain ⟨ψ, s, hs, hsy⟩ := geometric_hahn_banach_closed_point h2 h1 hy
      by_cases hψ : ψ = 0
      · subst hψ
        refine ⟨0, -1, fun a ha => ?_, by simp⟩
        have := hs a ha
        simp at this hsy
        linarith
      have hn : 0 < ‖ψ‖ := norm_pos_iff.mpr hψ
      obtain ⟨e, he, hee⟩ := hatt ψ
      have he1 : ‖e‖ = 1 := by
        refine le_antisymm he ?_
        have := (le_abs_self _).trans (ψ.le_opNorm e)
        rw [hee] at this
        nlinarith
      have he0 : e ≠ 0 := by rintro rfl; simp at he1
      obtain ⟨φ, hφ⟩ := hd e he0
      have hmin : IsLocalMin (fun x : V => ‖x‖ - (‖ψ‖⁻¹ • ψ) x) e := by
        refine Filter.Eventually.of_forall fun x => ?_
        have h7 := (le_abs_self _).trans (ψ.le_opNorm x)
        have h8 : ‖ψ‖⁻¹ * ψ x ≤ ‖x‖ := by
          rw [inv_mul_le_iff₀ hn]; exact h7
        have h9 : ‖ψ‖⁻¹ * ψ e = 1 := by rw [hee]; field_simp
        simp only [smul_apply, smul_eq_mul, h9, he1]
        linarith
      have hz := hmin.hasFDerivAt_eq_zero (hφ.sub (‖ψ‖⁻¹ • ψ).hasFDerivAt)
      have hφψ : φ = ‖ψ‖⁻¹ • ψ := sub_eq_zero.mp hz
      refine key hφ h3 (s := ‖ψ‖⁻¹ * s) (fun a ha => ?_) ?_
      · rw [hφψ, smul_apply, smul_eq_mul]
        have := hs a ha
        gcongr
      · rw [hφψ, smul_apply, smul_eq_mul]
        gcongr

end

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

lemma compact_convexHull {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  have h : convexHull ℝ K = ⋃ m ∈ Finset.range (Module.finrank ℝ E + 2),
      (fun q : (Fin m → ℝ) × (Fin m → E) => ∑ i, q.1 i • q.2 i) ''
        (stdSimplex ℝ (Fin m) ×ˢ Set.univ.pi fun _ => K) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, _, z, w, hz, hai, hw, hw1, hx⟩ := eq_pos_convex_span_of_mem_convexHull hx
      have hc := hai.card_le_finrank_succ
      have hc2 := Submodule.finrank_le (vectorSpan ℝ (Set.range z))
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨Fintype.card ι, by omega, ?_⟩
      let e := (Fintype.equivFin ι).symm
      refine ⟨(w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · rw [← hw1]; exact Equiv.sum_comp e w
      · intro i _; exact hz ⟨_, rfl⟩
      · rw [← hx]; exact Equiv.sum_comp e fun i => w i • z i
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨m, _, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := hx
      exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw.1 i) hw.2
        fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i))
  rw [h]
  refine Finset.isCompact_biUnion _ fun m _ => ?_
  refine ((isCompact_stdSimplex ℝ (Fin m)).prod (isCompact_univ_pi fun _ => hK)).image ?_
  fun_prop

/-- derivatives of the norm -/
def D (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] : Set (StrongDual ℝ V) :=
  {φ | ∃ p : V, HasFDerivAt (fun y : V => ‖y‖) φ p}

lemma dense_diff : Dense {x : V | DifferentiableAt ℝ (fun y : V => ‖y‖) x} := by
  borelize V
  exact MeasureTheory.Measure.dense_of_ae
    ((lipschitzWith_one_norm).ae_differentiableAt (μ := MeasureTheory.Measure.addHaar))

lemma double_dual (f : StrongDual ℝ (StrongDual ℝ V)) : ∃ x : V, ∀ φ, f φ = φ x := by
  let g : Module.Dual ℝ (Module.Dual ℝ V) :=
    f.toLinearMap ∘ₗ (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := ℝ)).toLinearMap
  refine ⟨(Module.evalEquiv ℝ V).symm g, fun φ => ?_⟩
  have h : (Module.evalEquiv ℝ V) ((Module.evalEquiv ℝ V).symm g) φ.toLinearMap
      = g φ.toLinearMap := by rw [LinearEquiv.apply_symm_apply]
  have h2 : g φ.toLinearMap = f φ := by
    simp only [g, LinearMap.comp_apply]
    exact congrArg f (by ext; rfl)
  rw [← h2, ← h]
  rfl

/-- extreme functionals are limits of derivatives of the norm -/
lemma ext_subset : extremeFunctionals V ⊆ closure (D V) := by
  have hDB : D V ⊆ closedBall (0 : StrongDual ℝ V) 1 := by
    rintro φ ⟨p, hp⟩
    simpa using deriv_norm_le hp
  have hcl : closure (D V) ⊆ closedBall (0 : StrongDual ℝ V) 1 :=
    closure_minimal hDB isClosed_closedBall
  have hK : IsCompact (closure (D V)) :=
    (isCompact_closedBall (0 : StrongDual ℝ V) 1).of_isClosed_subset isClosed_closure hcl
  have hQ := compact_convexHull hK
  have heq : closedBall (0 : StrongDual ℝ V) 1 = convexHull ℝ (closure (D V)) := by
    refine Set.Subset.antisymm (fun φ hφ => ?_) (convexHull_min hcl (convex_closedBall _ _))
    by_contra hn
    obtain ⟨f, u, hu, huφ⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hQ.isClosed hn
    obtain ⟨x, hx⟩ := double_dual f
    have hφ1 : ‖φ‖ ≤ 1 := by simpa using hφ
    have h1 : φ x ≤ ‖x‖ := by
      have := (le_abs_self _).trans (φ.le_opNorm x)
      nlinarith [norm_nonneg x]
    rw [hx] at huφ
    obtain ⟨p, hp, hpx⟩ := (dense_diff (V := V)).exists_dist_lt x
      (show 0 < (φ x - u) / 2 by linarith)
    obtain ⟨ψ, hψ⟩ := hp
    have h2 := hu ψ (subset_convexHull ℝ _ (subset_closure ⟨p, hψ⟩))
    rw [hx] at h2
    have h3 := deriv_self hψ
    have h4 : ψ (p - x) ≤ ‖p - x‖ := by
      have := (le_abs_self _).trans (ψ.le_opNorm (p - x))
      nlinarith [norm_nonneg (p - x), deriv_norm_le hψ]
    rw [map_sub, h3] at h4
    have h5 : ‖x‖ ≤ ‖p‖ + ‖p - x‖ := by
      have := norm_sub_norm_le x p
      rw [norm_sub_rev] at this
      linarith
    rw [dist_comm, dist_eq_norm] at hpx
    linarith
  unfold extremeFunctionals
  rw [heq]
  exact extremePoints_convexHull_subset

/-- every vector is normed by an extreme functional -/
lemma exists_ext (y : V) : ∃ φ ∈ extremeFunctionals V, φ y = ‖y‖ := by
  have hB : IsCompact (closedBall (0 : StrongDual ℝ V) 1) := isCompact_closedBall _ _
  let F : Set (StrongDual ℝ V) := {φ ∈ closedBall (0 : StrongDual ℝ V) 1 | φ y = ‖y‖}
  have hle : ∀ φ ∈ closedBall (0 : StrongDual ℝ V) 1, φ y ≤ ‖y‖ := by
    intro φ hφ
    have hφ1 : ‖φ‖ ≤ 1 := by simpa using hφ
    have := (le_abs_self _).trans (φ.le_opNorm y)
    nlinarith [norm_nonneg y]
  have hF : IsCompact F := by
    refine hB.inter_right (t := {φ : StrongDual ℝ V | φ y = ‖y‖}) ?_
    exact isClosed_eq (by fun_prop) continuous_const
  have hne : F.Nonempty := by
    obtain ⟨g, hg, hgy⟩ := exists_dual_vector'' ℝ y
    exact ⟨g, by simpa using hg, by simpa using hgy⟩
  obtain ⟨φ, hφ⟩ := hF.extremePoints_nonempty hne
  refine ⟨φ, ?_, hφ.1.2⟩
  have hE : IsExtreme ℝ (closedBall (0 : StrongDual ℝ V) 1) F := by
    refine ⟨fun φ h => h.1, ?_⟩
    rintro φ₁ h1 φ₂ h2 φ₀ h0 ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨h1, ?_⟩
    have e := h0.2
    simp only [add_apply, smul_apply, smul_eq_mul] at e
    have h3 := hle _ h1
    have h4 := hle _ h2
    have : b = 1 - a := by linarith
    subst this
    nlinarith
  exact hE.extremePoints_subset_extremePoints hφ

lemma neg_ext {φ : StrongDual ℝ V} (h : φ ∈ extremeFunctionals V) :
    -φ ∈ extremeFunctionals V := by
  unfold extremeFunctionals at *
  rw [mem_extremePoints_iff_left] at *
  refine ⟨by simpa using h.1, ?_⟩
  intro x hx y hy hxy
  have := h.2 (-x) (by simpa using hx) (-y) (by simpa using hy) (by
    obtain ⟨a, b, ha, hb, hab, e⟩ := hxy
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [smul_neg, smul_neg, ← neg_add, e, neg_neg])
  rw [← this, neg_neg]

/-- half-spaces with extreme normals are enough -/
lemma range_of_halfspaces {C : Set V} (hb : Bornology.IsBounded C)
    (h : ∀ y, y ∉ C → ∃ φ ∈ extremeFunctionals V, ∃ c : ℝ, (∀ a ∈ C, φ a ≤ c) ∧ c < φ y) :
    C ∈ Set.range (O (V := V)) := by
  refine mem_range_of_sep fun y hy => ?_
  obtain ⟨φ, hφ, c, hc, hcy⟩ := h y hy
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ a ∈ C, ‖a‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb.exists_norm_le
    exact ⟨max M 1, by positivity, fun a ha => (hM a ha).trans (le_max_left _ _)⟩
  have hpos : 0 < M + ‖y‖ := by positivity
  obtain ⟨ψ, ⟨p, hp⟩, hψ⟩ := Metric.mem_closure_iff.mp (ext_subset hφ)
    ((φ y - c) / (M + ‖y‖)) (div_pos (by linarith) hpos)
  rw [dist_eq_norm] at hψ
  have hψ2 : ‖φ - ψ‖ * (M + ‖y‖) < φ y - c := (lt_div_iff₀ hpos).mp hψ
  have hdiff : ∀ z : V, |φ z - ψ z| ≤ ‖φ - ψ‖ * ‖z‖ := fun z => (φ - ψ).le_opNorm z
  refine key hp hb (s := c + ‖φ - ψ‖ * M) (fun a ha => ?_) ?_
  · have h1 := (abs_le.mp (hdiff a)).1
    have h2 := hc a ha
    have h3 : ‖φ - ψ‖ * ‖a‖ ≤ ‖φ - ψ‖ * M := by
      have := hM a ha
      gcongr
    linarith
  · have h1 := (abs_le.mp (hdiff y)).2
    linarith

lemma part1 (C : Set V) : C ∈ Set.range (O (V := V)) ↔
    C = Set.univ ∨ (Bornology.IsBounded C ∧
      ∃ H : Set (StrongDual ℝ V × ℝ), (∀ h ∈ H, h.1 ∈ extremeFunctionals V) ∧
        C = ⋂ h ∈ H, {y : V | h.1 y ≤ h.2}) := by
  constructor
  · rintro ⟨A, rfl⟩
    rcases O_cases A with h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, {h | h.1 ∈ extremeFunctionals V ∧ O A ⊆ {y : V | h.1 y ≤ h.2}},
        fun h hh => hh.1, Set.Subset.antisymm ?_ ?_⟩
      · exact Set.subset_iInter₂ fun h hh => hh.2
      · intro y hy
        simp only [Set.mem_iInter] at hy
        simp only [O, Set.mem_iInter]
        intro x r hA
        obtain ⟨φ, hφ, hφy⟩ := exists_ext (y - x)
        have h1 := hy (φ, φ x + r) ⟨hφ, fun z hz => ?_⟩
        · simp only [Set.mem_ofPred_eq] at h1
          rw [mem_closedBall, dist_eq_norm, ← hφy, map_sub]
          linarith
        · simp only [O, Set.mem_iInter] at hz
          have h2 := hz x r hA
          rw [mem_closedBall, dist_eq_norm] at h2
          have h3 : ‖φ‖ ≤ 1 := by simpa using hφ.1
          have h4 := (le_abs_self _).trans (φ.le_opNorm (z - x))
          rw [map_sub] at h4
          simp only [Set.mem_ofPred_eq]
          nlinarith [norm_nonneg (z - x)]
  · rintro (rfl | ⟨hb, H, hH, hC⟩)
    · exact univ_mem_range
    · refine range_of_halfspaces hb fun y hy => ?_
      have h1 : ¬ ∀ h ∈ H, h.1 y ≤ h.2 := by
        intro h2
        apply hy
        rw [hC]
        simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using h2
      push Not at h1
      obtain ⟨h, hh, hlt⟩ := h1
      refine ⟨h.1, hH h hh, h.2, fun a ha => ?_, hlt⟩
      rw [hC] at ha
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at ha
      exact ha h hh

lemma seg {φ ψ : StrongDual ℝ V} (hφ : φ ∈ extremeFunctionals V)
    (hψ : ψ ∈ extremeFunctionals V) {u v : V} (h1 : φ u = 0) (h2 : ψ u ≠ 0) (h3 : φ v ≠ 0)
    (h4 : ψ v = 0) (hspan : ∀ z : V, ∃ α β : ℝ, z = α • u + β • v) (a : V) (t : ℝ) :
    segment ℝ a (a + t • u) ∈ Set.range (O (V := V)) := by
  have hmem : ∀ z ∈ segment ℝ a (a + t • u), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ z = a + (θ * t) • u := by
    intro z hz
    rw [segment_eq_image'] at hz
    obtain ⟨θ, hθ, rfl⟩ := hz
    exact ⟨θ, hθ.1, hθ.2, by simp [smul_smul]⟩
  have hφc : ∀ z ∈ segment ℝ a (a + t • u), φ z = φ a := by
    intro z hz
    obtain ⟨θ, _, _, rfl⟩ := hmem z hz
    simp [h1]
  have hψ1 : ∀ z ∈ segment ℝ a (a + t • u), ψ z ≤ ψ a + max 0 (t * ψ u) := by
    intro z hz
    obtain ⟨θ, h0, h1, rfl⟩ := hmem z hz
    simp only [map_add, map_smul, smul_eq_mul]
    rcases le_total 0 (t * ψ u) with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  have hψ2 : ∀ z ∈ segment ℝ a (a + t • u), ψ a + min 0 (t * ψ u) ≤ ψ z := by
    intro z hz
    obtain ⟨θ, h0, h1, rfl⟩ := hmem z hz
    simp only [map_add, map_smul, smul_eq_mul]
    rcases le_total 0 (t * ψ u) with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  refine range_of_halfspaces ?_ fun y hy => ?_
  · rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isBounded
  by_contra hcon
  push Not at hcon
  apply hy
  have c1 := hcon φ hφ (φ a) (fun z hz => (hφc z hz).le)
  have c2 := hcon (-φ) (neg_ext hφ) (-φ a) (fun z hz => by simp [hφc z hz])
  have c3 := hcon ψ hψ _ hψ1
  have c4 := hcon (-ψ) (neg_ext hψ) (-(ψ a + min 0 (t * ψ u)))
    (fun z hz => by simpa using hψ2 z hz)
  simp only [neg_apply, neg_le_neg_iff] at c2 c4
  obtain ⟨α, β, hαβ⟩ := hspan (y - a)
  have hy' : y = a + α • u + β • v := by rw [add_assoc, ← hαβ]; abel
  have hβ : β = 0 := by
    have : φ y = φ a := le_antisymm c1 c2
    rw [hy'] at this
    simpa [h1, h3] using this
  subst hβ
  rw [zero_smul, add_zero] at hy'
  subst hy'
  simp only [map_add, map_smul, smul_eq_mul, add_le_add_iff_left] at c3 c4
  rw [segment_eq_image']
  by_cases ht : t = 0
  · subst ht
    have : α = 0 := by
      have : α * ψ u = 0 := le_antisymm (by simpa using c3) (by simpa using c4)
      simpa [h2] using this
    subst this
    exact ⟨0, by simp, by simp⟩
  · refine ⟨α / t, ?_, ?_⟩
    · have hx : t * ψ u ≠ 0 := mul_ne_zero ht h2
      have e : α / t = (α * ψ u) / (t * ψ u) := by field_simp
      rw [e]
      rcases lt_or_gt_of_ne hx with h | h
      · rw [max_eq_left h.le] at c3
        rw [min_eq_right h.le] at c4
        exact ⟨div_nonneg_of_nonpos c3 h.le, (div_le_one_of_neg h).mpr c4⟩
      · rw [max_eq_right h.le] at c3
        rw [min_eq_left h.le] at c4
        exact ⟨div_nonneg c4 h.le, (div_le_one h).mpr c3⟩
    · simp [smul_smul, div_mul_cancel₀ _ ht]

lemma exists_ker (h2 : Module.finrank ℝ V = 2) (φ : StrongDual ℝ V) :
    ∃ u : V, u ≠ 0 ∧ φ u = 0 := by
  by_contra hcon
  push Not at hcon
  have hinj : Function.Injective φ.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    by_contra h
    exact hcon m h hm
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simp [h2] at this

lemma part2 (h2 : Module.finrank ℝ V = 2) :
    ∃ u v : V, LinearIndependent ℝ ![u, v] ∧ ∀ (a : V) (t : ℝ),
      segment ℝ a (a + t • u) ∈ Set.range (O (V := V)) ∧
      segment ℝ a (a + t • v) ∈ Set.range (O (V := V)) := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨y0, hy0⟩ := exists_ne (0 : V)
  obtain ⟨φ, hφ, hφy⟩ := exists_ext y0
  obtain ⟨u, hu, hφu⟩ := exists_ker h2 φ
  obtain ⟨ψ, hψ, hψu⟩ := exists_ext u
  obtain ⟨v, hv, hψv⟩ := exists_ker h2 ψ
  have hψu0 : ψ u ≠ 0 := by rw [hψu]; exact norm_ne_zero_iff.mpr hu
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h5 := congrArg ψ hst
    have hs : s = 0 := by simpa [hψv, hψu0] using h5
    subst hs
    exact ⟨rfl, by simpa [hv] using hst⟩
  have hspan : ∀ z : V, ∃ α β : ℝ, z = α • u + β • v := by
    intro z
    have h6 := hli.span_eq_top_of_card_eq_finrank' (by simp [h2])
    have hz : z ∈ Submodule.span ℝ (Set.range ![u, v]) := by rw [h6]; trivial
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union, Submodule.mem_span_pair] at hz
    obtain ⟨α, β, h⟩ := hz
    exact ⟨α, β, h.symm⟩
  have hφv : φ v ≠ 0 := by
    intro h7
    obtain ⟨α, β, h⟩ := hspan y0
    have h8 : φ y0 = 0 := by rw [h]; simp [hφu, h7]
    rw [h8] at hφy
    exact hy0 (norm_eq_zero.mp hφy.symm)
  refine ⟨u, v, hli, fun a t => ⟨?_, ?_⟩⟩
  · exact seg hφ hψ hφu hψu0 hφv hψv hspan a t
  · refine seg hψ hφ hψv hφv hψu0 hφu (fun z => ?_) a t
    obtain ⟨α, β, h⟩ := hspan z
    exact ⟨β, α, by rw [h, add_comm]⟩

end

end OMA.P_mo_409105_c2

theorem OMA.solution : type_of% @OMA.S_mo_409105_c2.main := by
  refine ⟨fun V _ _ _ C => OMA.P_mo_409105_c2.part1 C, fun V _ _ h2 => ?_,
    fun V _ _ hatt hd C => OMA.P_mo_409105_c2.part3 hatt hd C⟩
  have : FiniteDimensional ℝ V := Module.finite_of_finrank_pos (by omega)
  exact OMA.P_mo_409105_c2.part2 h2
