import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1

-- Credit: @kumagi
/-! Affine overlap via Hausdorff measure of pairs of rooted slope sets. -/
namespace OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R2

open Filter Topology MeasureTheory Erdos120 Set
open scoped ENNReal NNReal

/-- The radial projection is smooth away from its pole. No uniform
separation from zero is needed. -/
lemma radial_null (S : Set (ℝ × ℝ)) (hd : μH[1] S = 0) (hz : ∀ p ∈ S, p.1 ≠ 0) :
    volume ((fun p : ℝ × ℝ => p.2 / p.1) '' S) = 0 := by
  let f := fun p : ℝ × ℝ => p.2 / p.1
  have loc (p : ℝ × ℝ) (hp : p ∈ S) : ∃ C, ∃ t ∈ 𝓝[S] p, LipschitzOnWith C f t := by
    have hc : ContDiffAt ℝ 1 f p := contDiffAt_snd.div contDiffAt_fst (hz p hp)
    obtain ⟨C, t, ht, hC⟩ := hc.exists_lipschitzOnWith
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hC⟩
  choose! C t ht hC using loc
  obtain ⟨u, hus, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin ht
  have cover : f '' S ⊆ ⋃ p ∈ u, f '' (S ∩ t p) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨w, hw, hwp⟩ := mem_iUnion₂.mp (hu hp)
    exact mem_iUnion₂.mpr ⟨w, hw, p, ⟨hp, hwp⟩, rfl⟩
  apply measure_mono_null cover
  apply (measure_biUnion_null_iff huc).mpr
  intro p hp
  have h := ((hC p (hus hp)).mono (show S ∩ t p ⊆ t p from inter_subset_right)).hausdorffMeasure_image_le
    (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real, measure_mono_null inter_subset_left hd, mul_zero] at h
  exact nonpos_iff_eq_zero.mp h

/-- Projection of a closed incidence with a nonzero slope is Borel here.
Introduce an inverse variable so all equations upstairs are closed. -/
lemma measurable_miss {X : Type} [TopologicalSpace X] [T2Space X] [SigmaCompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (P : X → ℝ → Prop)
    (hc : IsClosed {z : X × ℝ | P z.1 z.2}) :
    MeasurableSet {x | ¬ ∃ s : ℝ, s ≠ 0 ∧ P x s} := by
  let T : Set (X × ℝ × ℝ) := {z | z.2.1 * z.2.2 = 1 ∧ P z.1 z.2.1}
  have ht : IsClosed T :=
    (isClosed_eq (show Continuous (fun z : X × ℝ × ℝ => z.2.1 * z.2.2) by fun_prop)
      continuous_const).inter (hc.preimage (show Continuous
        (fun z : X × ℝ × ℝ => (z.1, z.2.1)) by fun_prop))
  have he : {x | ¬ ∃ s : ℝ, s ≠ 0 ∧ P x s} = (Prod.fst '' T)ᶜ := by
    ext x
    change (¬ ∃ s : ℝ, s ≠ 0 ∧ P x s) ↔ ¬ x ∈ Prod.fst '' T
    apply not_congr
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨(x, s, s⁻¹), ⟨mul_inv_cancel₀ hs, h⟩, rfl⟩
    · rintro ⟨⟨x, s, u⟩, ⟨hu, h⟩, rfl⟩
      exact ⟨s, left_ne_zero_of_mul_eq_one hu, h⟩
  have hi := (isSigmaCompact_univ.of_isClosed_subset ht (subset_univ T)).image continuous_fst
  obtain ⟨K, hK, hcov⟩ := hi
  rw [he, ← hcov]
  exact (MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet).compl

/-- Transfer an almost-everywhere property of two roots and a dilation to
the graph of almost every affine map, with almost every first root. -/
lemma shear (P : ℝ → ℝ → ℝ → Prop)
    (hm : MeasurableSet {z : ℝ × ℝ × ℝ | P z.1 z.2.1 z.2.2})
    (h : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᵐ r : ℝ, P x y r) :
    ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure ℝ),
      ∀ᵐ x : ℝ, P x (q.1 * x + q.2) q.1 := by
  have hm' : MeasurableSet {z : ℝ × ℝ × ℝ | P z.1 (z.2.1 * z.1 + z.2.2) z.2.1} :=
    hm.preimage (show Measurable (fun z : ℝ × ℝ × ℝ =>
      (z.1, z.2.1 * z.1 + z.2.2, z.2.1)) by fun_prop)
  apply (Measure.ae_ae_comm (p := fun x (q : ℝ × ℝ) => P x (q.1 * x + q.2) q.1) hm').mp
  filter_upwards [h] with x hx
  have hx' : ∀ᵐ r : ℝ, ∀ᵐ y : ℝ, P x y r :=
    (Measure.ae_ae_comm (p := fun y r => P x y r)
      (hm.preimage (show Measurable (fun z : ℝ × ℝ => (x, z)) by fun_prop))).mp hx
  apply (Measure.ae_prod_iff_ae_ae (p := fun q : ℝ × ℝ => P x (q.1 * x + q.2) q.1)
    (hm'.preimage (show Measurable (fun z : ℝ × ℝ => (x, z)) by fun_prop))).mpr
  filter_upwards [hx'] with r hr
  exact (measurePreserving_add_left volume (r*x)).quasiMeasurePreserving.ae hr

/-- A positive-measure patch of root pairs meets some affine graph in
positive length, even with the dilation restricted to a prescribed set
of positive measure and a null family of graphs excluded. -/
lemma select_overlap {U : Set (ℝ × ℝ)} {D : Set ℝ} (hu : MeasurableSet U)
    (vu : 0 < volume U) (vd : 0 < volume D) (P : (ℝ × ℝ) → Prop)
    (h : ∀ᵐ q ∂(volume : Measure ℝ).prod (volume : Measure ℝ), P q) :
    ∃ q : ℝ × ℝ, q.1 ∈ D ∧ P q ∧ 0 < volume {x | (x, q.1 * x + q.2) ∈ U} := by
  by_contra fail
  apply vd.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Measure.ae_ae_of_ae_prod h] with r hr hD
  have hzero : ∀ᵐ t : ℝ, ∀ᵐ x : ℝ, (x, r * x + t) ∉ U := by
    filter_upwards [hr] with t ht
    exact measure_eq_zero_iff_ae_notMem.mp (nonpos_iff_eq_zero.mp
      (le_of_not_gt (fun hpos => fail ⟨(r, t), hD, ht, hpos⟩)) :
        volume {x | (x, r * x + t) ∈ U} = 0)
  have hm : MeasurableSet {z : ℝ × ℝ | (z.2, r * z.2 + z.1) ∉ U} :=
    (hu.preimage (show Measurable (fun z : ℝ × ℝ => (z.2, r*z.2+z.1)) by fun_prop)).compl
  have hx := (Measure.ae_ae_comm (p := fun t x => (x, r*x+t) ∉ U) hm).mp hzero
  apply vu.ne'
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null hu
  filter_upwards [hx] with x ht
  change volume (Prod.mk x ⁻¹' U) = 0
  rw [← (measurePreserving_add_left volume (r*x)).measure_preimage
    (hu.preimage (show Measurable (Prod.mk x : ℝ → ℝ × ℝ) by fun_prop)).nullMeasurableSet]
  exact measure_eq_zero_iff_ae_notMem.mpr ht

/-- An affine copy rooted in a positive overlap would induce a common
slope in the two sets. Discard the exceptional roots, which are null. -/
lemma avoid_of_overlap (b : ℕ → ℝ) (hb : b 0 = 1)
    {E F D : Set ℝ} {U : Set (ℝ × ℝ)} (hu : MeasurableSet U)
    (sub : U ⊆ E ×ˢ F) (vu : 0 < volume U) (vd : 0 < volume D)
    (P : ℝ → ℝ → ℝ → Prop)
    (hm : MeasurableSet {z : ℝ × ℝ × ℝ | P z.1 z.2.1 z.2.2})
    (ha : ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, ∀ᵐ r : ℝ, P x y r)
    (miss : ∀ x y r : ℝ, P x y r → (x,y) ∈ U → r ∈ D → ∀ s : ℝ, s ≠ 0 →
      (∀ n : ℕ, x + s * (b n - 1) ∈ E) →
      ¬ (∀ n : ℕ, y + r * s * (b n - 1) ∈ F)) :
    Erdos120For (Set.range b) := by
  obtain ⟨⟨r, t⟩, hr, hgood, hpos⟩ :=
    select_overlap hu vu vd (fun q => ∀ᵐ x : ℝ, P x (q.1 * x + q.2) q.1) (shear P hm ha)
  let A : Set ℝ := {x | (x, r*x+t) ∈ U}
  let G : Set ℝ := {x | P x (r*x+t) r}
  have ma : MeasurableSet A :=
    hu.preimage (show Measurable (fun x : ℝ => (x, r*x+t)) by fun_prop)
  have mg : MeasurableSet G :=
    hm.preimage (show Measurable (fun x : ℝ => (x, r*x+t, r)) by fun_prop)
  have heq : (A ∩ G : Set ℝ) =ᵐ[volume] A := by
    filter_upwards [hgood] with x hx
    exact propext (show x ∈ A ∩ G ↔ x ∈ A from ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩)
  refine ⟨A ∩ G, ma.inter mg, by rw [measure_congr heq]; exact hpos, ?_⟩
  intro s u hs hsub
  have mem (n : ℕ) : s * b n + u ∈ A ∩ G := hsub ⟨b n, ⟨n, rfl⟩, rfl⟩
  have hx := mem 0
  rw [hb, mul_one] at hx
  apply miss (s+u) (r*(s+u)+t) r hx.2 hx.1 hr s hs
  · intro n
    rw [show s + u + s * (b n - 1) = s * b n + u by ring]
    exact (sub (mem n).1).1
  · intro n
    rw [show r*(s+u)+t + r*s*(b n - 1) = r*(s * b n + u)+t by ring]
    exact (sub (mem n).1).2

/-- It suffices to control pairs of rooted slopes on a positive-measure
patch U of root pairs and in a positive-measure sector D of ratios.
The slope pairs need only be null for one-dimensional Hausdorff measure. -/
def H1 : Prop :=
  ∀ b : ℕ → ℝ, StrictAnti b → (∀ n, 0 < b n) → b 0 = 1 →
    (∀ n, b (n + 1) ≤ (1 / 2) * b n) →
    Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 0) →
    (∃ η : ℝ, 0 < η ∧ ∀ R : ℕ, 1 ≤ R → ∃ N₀ : ℕ, 16 ≤ N₀ ∧
      ∀ k₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∃ u v : ℕ, k₀ ≤ u ∧ u + R ≤ v ∧ v ≤ k₀ + N ∧
          ((Real.log (N : ℝ)) ^ η) ^ (v - u) < b u / b v) →
    ∃ (E F : Set ℝ) (U : Set (ℝ × ℝ)) (D : Set ℝ), IsClosed E ∧ IsClosed F ∧
      MeasurableSet U ∧ U ⊆ E ×ˢ F ∧ 0 < volume U ∧ MeasurableSet D ∧ 0 < volume D ∧
      ∀ᵐ x : ℝ, ∀ᵐ y : ℝ, (x,y) ∈ U →
      μH[1] {p : ℝ × ℝ | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 / p.1 ∈ D ∧
        (∀ n : ℕ, x + p.1 * (b n - 1) ∈ E) ∧
        (∀ n : ℕ, y + p.2 * (b n - 1) ∈ F)} = 0

/-- Radial projection at the critical Hausdorff exponent. -/
def H2 : Prop :=
  ∀ S : Set (ℝ × ℝ), μH[1] S = 0 → (∀ p ∈ S, p.1 ≠ 0) →
    volume ((fun p : ℝ × ℝ => p.2 / p.1) '' S) = 0

theorem H2_holds : H2 := radial_null

theorem main : H1 → H2 → OMA.R_Erdos120_erdos_120_R2_H2_R1.H2 := by
  intro construct radial b hb hp h0 hh hlim hj
  obtain ⟨E, F, U, D, he, hf, hu, sub, vu, hd, vd, thin⟩ := construct b hb hp h0 hh hlim hj
  let P := fun x y r : ℝ => (x,y) ∈ U ∧ r ∈ D → ¬ ∃ s : ℝ, s ≠ 0 ∧
    (∀ n : ℕ, x + s * (b n - 1) ∈ E) ∧ (∀ n : ℕ, y + r*s * (b n - 1) ∈ F)
  refine avoid_of_overlap b h0 hu sub vu vd P ?_ ?_ ?_
  · have ma : MeasurableSet {z : ℝ × ℝ × ℝ | (z.1,z.2.1) ∈ U ∧ z.2.2 ∈ D} :=
      (hu.preimage (show Measurable (fun z : ℝ × ℝ × ℝ => (z.1,z.2.1)) by fun_prop)).inter
        (hd.preimage (show Measurable (fun z : ℝ × ℝ × ℝ => z.2.2) by fun_prop))
    simp only [P, imp_iff_not_or, Set.ofPred_or]
    apply ma.compl.union
    apply measurable_miss (fun z : ℝ × ℝ × ℝ => fun s : ℝ =>
      (∀ n : ℕ, z.1 + s * (b n - 1) ∈ E) ∧
      (∀ n : ℕ, z.2.1 + z.2.2*s * (b n - 1) ∈ F))
    rw [Set.ofPred_and, Set.ofPred_forall, Set.ofPred_forall]
    exact (isClosed_iInter fun n => he.preimage
      (show Continuous (fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.1 + q.2 * (b n - 1)) by fun_prop)).inter
        (isClosed_iInter fun n => hf.preimage (show Continuous
          (fun q : (ℝ × ℝ × ℝ) × ℝ => q.1.2.1 + q.1.2.2*q.2 * (b n - 1)) by fun_prop))
  · filter_upwards [thin] with x hx
    filter_upwards [hx] with y hy
    by_cases hxy : (x,y) ∈ U
    · have hnull := radial _ (hy hxy) (fun _ h => h.1)
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull, volume.ae_ne 0] with r hr hr0
      rintro ⟨_, hrD⟩ ⟨s, hs, hE, hF⟩
      have eq : r*s / s = r := mul_div_cancel_right₀ r hs
      exact hr ⟨(s, r*s), ⟨hs, mul_ne_zero hr0 hs, eq.symm ▸ hrD, hE, hF⟩, eq⟩
    · exact ae_of_all _ fun _ h => (hxy h.1).elim
  · intro x y r h hxy hr s hs hE hF
    exact h ⟨hxy, hr⟩ ⟨s, hs, hE, hF⟩

end OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R2
