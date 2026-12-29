import OMAStatements.S_mo_296905_c2

namespace OMA.P_mo_296905_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_296905_c2
open scoped ENNReal

section general

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

lemma dis_bind {f : X → Y} {μ : Measure X} {K : Kernel Y X} (h : IsDisintegration f μ K) :
    μ = (μ.map f).bind K := by
  ext B hB
  rw [Measure.bind_apply hB K.aemeasurable]
  exact h.2.2 B hB

lemma dis_compProd {f : X → Y} (hf : Measurable f) {μ : Measure X} [IsProbabilityMeasure μ]
    {K : Kernel Y X} (h : IsDisintegration f μ K) :
    (μ.map f) ⊗ₘ K = μ.map (fun x => (f x, x)) := by
  have := h.1
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  ext S hS
  have hm : Measurable (fun x => (f x, x)) := by fun_prop
  rw [Measure.compProd_apply hS, Measure.map_apply hm hS, h.2.2 _ (hm hS)]
  apply lintegral_congr_ae
  filter_upwards [h.2.1] with y hy
  apply measure_congr
  have : ∀ᵐ x ∂(K y), f x = y := by
    rw [ae_iff]
    exact hy
  filter_upwards [this] with x hx
  apply propext
  change (y, x) ∈ S ↔ (f x, x) ∈ S
  rw [hx]

lemma dis_unique [MeasurableSpace.CountableOrCountablyGenerated Y X]
    {f : X → Y} (hf : Measurable f) {μ : Measure X} [IsProbabilityMeasure μ]
    {K K' : Kernel Y X} (h : IsDisintegration f μ K) (h' : IsDisintegration f μ K') :
    ∀ᵐ y ∂(μ.map f), K y = K' y := by
  have := h.1
  have := h'.1
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  exact Kernel.ae_eq_of_compProd_eq ((dis_compProd hf h).trans (dis_compProd hf h').symm)

lemma dis_exists [StandardBorelSpace X] [Nonempty X] [MeasurableEq Y]
    {f : X → Y} (hf : Measurable f) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∃ K, IsDisintegration f μ K := by
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have key : (μ.map f) ⊗ₘ (condDistrib id f μ) = μ.map (fun x => (f x, x)) :=
    compProd_map_condDistrib (by fun_prop)
  have hm : Measurable (fun x => (f x, x)) := by fun_prop
  refine ⟨condDistrib id f μ, inferInstance, ?_, ?_⟩
  · have hS : MeasurableSet {z : Y × X | f z.2 = z.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have h0 : ((μ.map f) ⊗ₘ (condDistrib id f μ)) {z : Y × X | f z.2 = z.1}ᶜ = 0 := by
      rw [key, Measure.map_apply hm hS.compl]
      have e : (fun x => (f x, x)) ⁻¹' {z : Y × X | f z.2 = z.1}ᶜ = ∅ := by
        ext x
        constructor
        · intro hx
          exact hx rfl
        · intro hx
          exact hx.elim
      rw [e, measure_empty]
    rw [Measure.compProd_apply hS.compl, lintegral_eq_zero_iff
      (Kernel.measurable_kernel_prodMk_left hS.compl)] at h0
    filter_upwards [h0] with y hy
    exact hy
  · intro B hB
    have := congrArg (fun m => m (Prod.snd ⁻¹' B)) key
    rw [Measure.compProd_apply (measurable_snd hB), Measure.map_apply hm (measurable_snd hB)] at this
    exact this.symm

lemma dis_map {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Y] {t : X → Z}
    (ht : Measurable t) {g : Z → Y} (hg : Measurable g) {μ : Measure X} {K : Kernel Y X}
    (h : IsDisintegration (fun x => g (t x)) μ K) :
    IsDisintegration g (μ.map t) (K.map t) := by
  have := h.1
  have e : (μ.map t).map g = μ.map (fun x => g (t x)) := Measure.map_map hg ht
  refine ⟨Kernel.IsMarkovKernel.map _ ht, ?_, ?_⟩
  · rw [e]
    filter_upwards [h.2.1] with y hy
    rw [Kernel.map_apply' _ ht _ (hg (measurableSet_singleton y)).compl]
    exact hy
  · intro B hB
    rw [e, Measure.map_apply ht hB, h.2.2 _ (ht hB)]
    apply lintegral_congr
    intro y
    rw [Kernel.map_apply' _ ht _ hB]

lemma dis_atom [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {f : X → Y} {μ : Measure X} {K : Kernel Y X}
    (h : IsDisintegration f μ K) (x : X) :
    μ {x} = K (f x) {x} * (μ.map f) {f x} := by
  rw [h.2.2 _ (measurableSet_singleton x), ← lintegral_indicator_const (measurableSet_singleton (f x))]
  apply lintegral_congr_ae
  filter_upwards [h.2.1] with y hy
  by_cases hxy : y = f x
  · subst hxy
    simp
  · rw [Set.indicator_of_notMem (by simpa using hxy)]
    apply measure_mono_null _ hy
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    subst hz
    simpa using fun h => hxy h.symm

end general

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    [MeasurableSpace G] [BorelSpace G] (N : Subgroup G) [N.Normal]

lemma proj_mul (a b : G) : proj N (a * b) = proj N a * proj N b := rfl

lemma proj_meas : Measurable (proj N) := measurable_quotient_mk''

/-- the product kernel followed by multiplication -/
noncomputable def P (K L : Kernel (G ⧸ N) G) : Kernel ((G ⧸ N) × (G ⧸ N)) G :=
  (K.parallelComp L).map (fun z : G × G => z.1 * z.2)

lemma P_apply (K L : Kernel (G ⧸ N) G) [IsMarkovKernel K] [IsMarkovKernel L] (q) :
    P N K L q = (K q.1).mconv (L q.2) := by
  rw [P, Kernel.map_apply _ (by fun_prop), Kernel.parallelComp_apply]
  rfl

lemma prod_bind {μ ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K L : Kernel (G ⧸ N) G} (hK : IsDisintegration (proj N) μ K)
    (hL : IsDisintegration (proj N) ν L) :
    μ.mconv ν = ((μ.map (proj N)).prod (ν.map (proj N))).bind (P N K L) := by
  have := hK.1
  have := hL.1
  have hp := proj_meas N
  have : IsProbabilityMeasure (μ.map (proj N)) := Measure.isProbabilityMeasure_map hp.aemeasurable
  have : IsProbabilityMeasure (ν.map (proj N)) := Measure.isProbabilityMeasure_map hp.aemeasurable
  have h1 : μ.prod ν = ((μ.map (proj N)).prod (ν.map (proj N))).bind (K.parallelComp L) := by
    apply Measure.prod_eq
    intro s t hs ht
    rw [Measure.bind_apply (hs.prod ht) (Kernel.aemeasurable _)]
    simp_rw [Kernel.parallelComp_apply_prod]
    rw [lintegral_prod_mul (K.measurable_coe hs).aemeasurable (L.measurable_coe ht).aemeasurable,
      ← hK.2.2 s hs, ← hL.2.2 t ht]
  have hmul : Measurable (fun z : G × G => z.1 * z.2) := by fun_prop
  ext B hB
  rw [Measure.mconv, Measure.map_apply hmul hB, h1,
    Measure.bind_apply (hmul hB) (Kernel.aemeasurable _), Measure.bind_apply hB (Kernel.aemeasurable _)]
  apply lintegral_congr
  intro q
  rw [P, Kernel.map_apply' _ hmul _ hB]

variable [hN : IsClosed (N : Set G)]

lemma map_conv (μ ν : Measure G) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.mconv ν).map (proj N) =
      ((μ.map (proj N)).prod (ν.map (proj N))).map (fun q => q.1 * q.2) :=
  Measure.map_mconv_monoidHom (QuotientGroup.mk' N) (proj_meas N)

lemma formula_dis {μ ν : Measure G} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K L : Kernel (G ⧸ N) G} {γ : Kernel (G ⧸ N) ((G ⧸ N) × (G ⧸ N))}
    (hK : IsDisintegration (proj N) μ K)
    (hL : IsDisintegration (proj N) ν L)
    (hγ : IsDisintegration (fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2)
          ((μ.map (proj N)).prod (ν.map (proj N))) γ) :
    IsDisintegration (proj N) (μ.mconv ν) ((P N K L).comp γ) := by
  have := hK.1
  have := hL.1
  have := hγ.1
  have hp := proj_meas N
  have : IsProbabilityMeasure (μ.map (proj N)) := Measure.isProbabilityMeasure_map hp.aemeasurable
  have : IsProbabilityMeasure (ν.map (proj N)) := Measure.isProbabilityMeasure_map hp.aemeasurable
  have hmul : Measurable (fun z : G × G => z.1 * z.2) := by fun_prop
  have : IsMarkovKernel (P N K L) := Kernel.IsMarkovKernel.map _ hmul
  refine ⟨inferInstance, ?_, ?_⟩
  · rw [map_conv]
    have h1 : ∀ᵐ q ∂((μ.map (proj N)).prod (ν.map (proj N))),
        K q.1 (proj N ⁻¹' {q.1})ᶜ = 0 ∧ L q.2 (proj N ⁻¹' {q.2})ᶜ = 0 :=
      (Measure.quasiMeasurePreserving_fst.ae hK.2.1).and
        (Measure.quasiMeasurePreserving_snd.ae hL.2.1)
    rw [dis_bind hγ] at h1
    have h2 := Measure.ae_ae_of_ae_bind (Kernel.aemeasurable _) h1
    filter_upwards [h2, hγ.2.1] with h hh hh'
    have hms : MeasurableSet (proj N ⁻¹' {h})ᶜ := (hp (measurableSet_singleton h)).compl
    rw [Kernel.comp_apply' _ _ _ hms]
    rw [lintegral_eq_zero_iff ((P N K L).measurable_coe hms)]
    have h3 : ∀ᵐ q ∂(γ h), q.1 * q.2 = h := by
      rw [ae_iff]; exact hh'
    filter_upwards [hh, h3] with q hq hq'
    have e1 : ∀ᵐ x ∂(K q.1), proj N x = q.1 := by rw [ae_iff]; exact hq.1
    have e2 : ∀ᵐ x ∂(L q.2), proj N x = q.2 := by rw [ae_iff]; exact hq.2
    change P N K L q _ = 0
    rw [P_apply, Measure.mconv, Measure.map_apply hmul hms]
    have e3 : ∀ᵐ z ∂((K q.1).prod (L q.2)), proj N (z.1 * z.2) = h := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae e1,
        Measure.quasiMeasurePreserving_snd.ae e2] with z h1 h2
      rw [proj_mul, h1, h2, hq']
    rw [ae_iff] at e3
    exact e3
  · intro B hB
    rw [map_conv]
    conv_lhs => rw [prod_bind N hK hL, dis_bind hγ]
    rw [Measure.bind_bind (Kernel.aemeasurable _) (Kernel.aemeasurable _),
      Measure.bind_apply hB]
    · rfl
    · exact ((P N K L).comp γ).aemeasurable

/-- two-point measures -/
noncomputable def tp (a b : ℝ≥0∞) (x g : G) : Measure G :=
  a • Measure.dirac x + b • Measure.dirac g

omit [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G] [Group G] in
lemma tp_prob {a b : ℝ≥0∞} (hab : a + b = 1) (x g : G) : IsProbabilityMeasure (tp a b x g) := by
  constructor
  simp [tp, hab]

lemma tp_map (a b : ℝ≥0∞) (x g : G) :
    (tp a b x g).map (proj N) = a • Measure.dirac (proj N x) + b • Measure.dirac (proj N g) := by
  have hp := proj_meas N
  rw [tp, Measure.map_add _ _ hp, Measure.map_smul, Measure.map_smul, Measure.map_dirac' hp,
    Measure.map_dirac' hp]

lemma tp_ac {a b a' b' : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) (x g : G) :
    (tp a' b' x g).map (proj N) ≪ (tp a b x g).map (proj N) := by
  rw [tp_map, tp_map]
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero, ha, hb,
    false_or] at h ⊢
  exact ⟨Or.inr h.1, Or.inr h.2⟩

open Classical in
noncomputable def ker (x g : G) : Kernel (G ⧸ N) G :=
  Kernel.piecewise (measurableSet_singleton (proj N g)) (Kernel.const _ (Measure.dirac g))
    (Kernel.const _ (Measure.dirac x))

lemma ker_dis (a b : ℝ≥0∞) {x g : G} (hxg : proj N x ≠ proj N g) :
    IsDisintegration (proj N) (tp a b x g) (ker N x g) := by
  classical
  have hp := proj_meas N
  have h1 : ker N x g (proj N g) = Measure.dirac g := by
    simp [ker, Kernel.piecewise_apply]
  have h2 : ker N x g (proj N x) = Measure.dirac x := by
    simp [ker, Kernel.piecewise_apply, hxg]
  have hd : ∀ y : G, Measure.dirac y (proj N ⁻¹' {proj N y})ᶜ = 0 := by
    intro y
    rw [Measure.dirac_apply' _ (hp (measurableSet_singleton _)).compl]
    simp
  refine ⟨by unfold ker; infer_instance, ?_, ?_⟩
  · rw [tp_map, ae_add_measure_iff]
    constructor
    · apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      change ker N x g (proj N x) _ = 0
      rw [h2]
      exact hd x
    · apply Measure.ae_smul_measure
      rw [ae_dirac_eq]
      change ker N x g (proj N g) _ = 0
      rw [h1]
      exact hd g
  · intro B hB
    rw [tp_map, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac, lintegral_dirac, h1, h2]
    simp [tp]

omit [PolishSpace G] [IsTopologicalGroup G] [BorelSpace G] [TopologicalSpace G] in
lemma tp_conv [MeasurableMul₂ G] (a b c d : ℝ≥0∞) (x g y k : G) (B : Set G) (hB : MeasurableSet B) :
    ((tp a b x g).mconv (tp c d y k)) B =
      a * (c * B.indicator 1 (x * y) + d * B.indicator 1 (x * k)) +
      b * (c * B.indicator 1 (g * y) + d * B.indicator 1 (g * k)) := by
  have hm : Measurable (fun z : G × G => z.1 * z.2) := by fun_prop
  have : ∀ z, Measurable (fun w : G => z * w) := fun z => by fun_prop
  have hf : Measurable (fun z : G => (tp c d y k) (Prod.mk z ⁻¹' ((fun z : G × G => z.1 * z.2) ⁻¹' B))) := by
    have : SFinite (tp c d y k) := by unfold tp; infer_instance
    exact measurable_measure_prodMk_left (hm hB)
  have : SFinite (tp c d y k) := by unfold tp; infer_instance
  rw [Measure.mconv, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  conv_lhs => rw [tp]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  have e : ∀ z w : G, Measure.dirac w (Prod.mk z ⁻¹' ((fun z : G × G => z.1 * z.2) ⁻¹' B)) =
      B.indicator 1 (z * w) := by
    intro z w
    rw [Measure.dirac_apply' _ (measurable_prodMk_left (hm hB))]
    rfl
  simp only [tp, Measure.add_apply, Measure.smul_apply, smul_eq_mul, e]

lemma not_det (h1 : N ≠ ⊥) (h2 : N ≠ ⊤) : ¬ FamiliesDetermine N := by
  classical
  intro H
  obtain ⟨n, hnN, hn⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp h1 : ∃ a : N, a ≠ 1).elim
    (fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ n, n ∈ N ∧ n ≠ 1))
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra hc
    push Not at hc
    exact h2 ((Subgroup.eq_top_iff' N).2 hc)
  have hp := proj_meas N
  have p1 : proj N 1 = 1 := rfl
  have pn : proj N n = 1 := (QuotientGroup.eq_one_iff n).2 hnN
  have pg : proj N g ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).1 h)
  have h14 : (1/4 : ℝ≥0∞) + 3/4 = 1 := by
    rw [← ENNReal.add_div]; norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have h12 : (1/2 : ℝ≥0∞) + 1/2 = 1 := ENNReal.add_halves 1
  have n14 : (1/4 : ℝ≥0∞) ≠ 0 := by simp
  have n34 : (3/4 : ℝ≥0∞) ≠ 0 := by simp
  have n12 : (1/2 : ℝ≥0∞) ≠ 0 := by simp
  have := tp_prob h14 1 g
  have := tp_prob h12 1 g
  have := tp_prob h12 n g
  have : IsProbabilityMeasure ((tp (1/2) (1/2) 1 g).mconv (tp (1/2) (1/2) n g)) := inferInstance
  have : IsProbabilityMeasure ((tp (1/4) (3/4) 1 g).mconv (tp (1/2) (1/2) n g)) := inferInstance
  obtain ⟨M, hM⟩ := dis_exists hp ((tp (1/2) (1/2) 1 g).mconv (tp (1/2) (1/2) n g))
  obtain ⟨M', hM'⟩ := dis_exists hp ((tp (1/4) (3/4) 1 g).mconv (tp (1/2) (1/2) n g))
  have hae := H (tp (1/2) (1/2) 1 g) (tp (1/4) (3/4) 1 g) (tp (1/2) (1/2) n g) (tp (1/2) (1/2) n g)
    (ker N 1 g) (ker N n g) M M' (tp_ac N n14 n34 _ _) (tp_ac N n12 n12 _ _)
    (tp_ac N n12 n12 _ _) (tp_ac N n12 n12 _ _)
    (ker_dis N _ _ (by rw [p1]; exact pg.symm)) (ker_dis N _ _ (by rw [p1]; exact pg.symm))
    (ker_dis N _ _ (by rw [pn]; exact pg.symm)) (ker_dis N _ _ (by rw [pn]; exact pg.symm)) hM hM'
  have w : ∀ a b : ℝ≥0∞, a + b = 1 →
      (((tp a b 1 g).mconv (tp (1/2) (1/2) n g)).map (proj N)) {proj N g} = 1/2 := by
    intro a b hab
    rw [Measure.map_apply hp (measurableSet_singleton _), tp_conv _ _ _ _ _ _ _ _ _
      (hp (measurableSet_singleton _))]
    have e1 : (1 * n) ∉ (proj N ⁻¹' {proj N g}) := by
      simpa [pn] using pg.symm
    have e2 : (1 * g) ∈ (proj N ⁻¹' {proj N g}) := by simp
    have e3 : (g * n) ∈ (proj N ⁻¹' {proj N g}) := by simp [proj_mul, pn]
    have e4 : (g * g) ∉ (proj N ⁻¹' {proj N g}) := by simpa [proj_mul] using pg
    rw [Set.indicator_of_notMem e1, Set.indicator_of_mem e2, Set.indicator_of_mem e3,
      Set.indicator_of_notMem e4]
    simp only [mul_zero, zero_add, add_zero, Pi.one_apply, mul_one]
    rw [← add_mul, hab, one_mul]
  have v : ∀ a b : ℝ≥0∞, ((tp a b 1 g).mconv (tp (1/2) (1/2) n g)) {g} = a * (1/2) := by
    intro a b
    rw [tp_conv _ _ _ _ _ _ _ _ _ (measurableSet_singleton _)]
    have e1 : (1 * n) ∉ ({g} : Set G) := by
      intro h
      rw [one_mul, Set.mem_singleton_iff] at h
      exact hg (h ▸ hnN)
    have e2 : (1 * g) ∈ ({g} : Set G) := by simp
    have e3 : (g * n) ∉ ({g} : Set G) := by simpa using hn
    have e4 : (g * g) ∉ ({g} : Set G) := by
      intro h
      apply hg
      have : g = 1 := by simpa using h
      rw [this]; exact N.one_mem
    rw [Set.indicator_of_notMem e1, Set.indicator_of_mem e2, Set.indicator_of_notMem e3,
      Set.indicator_of_notMem e4]
    simp
  have hh : M (proj N g) = M' (proj N g) := by
    by_contra hc
    have h0 := measure_mono_null (Set.singleton_subset_iff.2 hc) (ae_iff.1 hae)
    rw [w _ _ h12] at h0
    exact n12 h0
  have a1 := dis_atom hM g
  have a2 := dis_atom hM' g
  rw [w _ _ h12, v] at a1
  rw [w _ _ h14, v] at a2
  rw [hh, ← a2] at a1
  have h3 := (ENNReal.mul_left_inj n12 (by simp)).1 a1
  have h4 := congrArg ENNReal.toReal h3
  norm_num at h4

lemma det_bot (h : N = ⊥) : FamiliesDetermine N := by
  intro μ μ' ν ν' _ _ _ _ K L M M' h1 _ h3 _ _ _ _ _ hM hM'
  have hp := proj_meas N
  have := hM.1
  have := hM'.1
  have hac : (μ.mconv ν).map (proj N) ≪ (μ'.mconv ν').map (proj N) := by
    rw [map_conv, map_conv]
    exact (h1.prod h3).map (by fun_prop)
  filter_upwards [hM.2.1, hac.ae_le hM'.2.1] with y hy hy'
  obtain ⟨x, rfl⟩ : ∃ x, proj N x = y := QuotientGroup.mk_surjective y
  have hs : proj N ⁻¹' {proj N x} = {x} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hz
      have := QuotientGroup.eq.1 hz
      rw [h, Subgroup.mem_bot] at this
      exact inv_mul_eq_one.1 this
    · rintro rfl; rfl
  rw [hs] at hy hy'
  have e : ∀ ρ : Measure G, IsProbabilityMeasure ρ → ρ {x}ᶜ = 0 → ρ = Measure.dirac x := by
    intro ρ _ h0
    have h5 : ∀ᵐ z ∂ρ, z = x := by rw [ae_iff]; exact h0
    ext B hB
    by_cases hx : x ∈ B
    · rw [Measure.dirac_apply_of_mem hx, ← measure_univ (μ := ρ)]
      apply measure_congr
      filter_upwards [h5] with z hz
      apply propext
      change z ∈ B ↔ z ∈ Set.univ
      simp [hz, hx]
    · rw [Measure.dirac_apply' _ hB, Set.indicator_of_notMem hx]
      apply measure_mono_null _ h0
      intro z hz hzx
      exact hx (hzx ▸ hz)
  rw [e _ inferInstance hy, e _ inferInstance hy']

lemma det_top (h : N = ⊤) : FamiliesDetermine N := by
  intro μ μ' ν ν' _ _ _ _ K L M M' _ _ _ _ hK hK' hL hL' hM hM'
  have hp := proj_meas N
  have hs : ∀ y : G ⧸ N, y = 1 := by
    intro y
    obtain ⟨x, rfl⟩ : ∃ x, proj N x = y := QuotientGroup.mk_surjective y
    exact (QuotientGroup.eq_one_iff x).2 (h ▸ Subgroup.mem_top x)
  have e : ∀ (ρ : Measure G) [IsProbabilityMeasure ρ] (T : Kernel (G ⧸ N) G),
      IsDisintegration (proj N) ρ T → ρ = T 1 := by
    intro ρ _ T hT
    have : IsProbabilityMeasure (ρ.map (proj N)) := Measure.isProbabilityMeasure_map hp.aemeasurable
    ext B hB
    rw [hT.2.2 B hB]
    have : ∀ y, T y B = T 1 B := fun y => by rw [hs y]
    simp [this]
  have e1 : μ = μ' := (e μ K hK).trans (e μ' K hK').symm
  have e2 : ν = ν' := (e ν L hL).trans (e ν' L hL').symm
  subst e1 e2
  exact dis_unique hp hM hM'

end OMA.P_mo_296905_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_296905_c2 OMA.P_mo_296905_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_296905_c2.main := by
  intro G _ _ _ _ _ _ N _ hN
  have hp := proj_meas N
  refine ⟨fun μ _ => dis_exists hp μ, ?_, ?_⟩
  · intro μ ν _ _
    constructor
    · have hf : Measurable (fun z : G × G => proj N z.1 * proj N z.2) := by fun_prop
      obtain ⟨K, hK⟩ := dis_exists hf (μ.prod ν)
      have ht : Measurable (Prod.map (proj N) (proj N)) := hp.prodMap hp
      have := dis_map (t := Prod.map (proj N) (proj N))
        (g := fun q : (G ⧸ N) × (G ⧸ N) => q.1 * q.2) ht (by fun_prop) hK
      rw [← Measure.map_prod_map _ _ hp hp] at this
      exact ⟨_, this⟩
    · intro K L M γ hK hL hM hγ
      have := hK.1
      have := hL.1
      filter_upwards [dis_unique hp hM (formula_dis N hK hL hγ)] with h hh B hB
      rw [hh, Kernel.comp_apply' _ _ _ hB]
      apply lintegral_congr
      intro q
      rw [P_apply]
  · constructor
    · intro H
      by_contra hc
      push Not at hc
      exact not_det N hc.1 hc.2 H
    · rintro (h | h)
      · exact det_bot N h
      · exact det_top N h
