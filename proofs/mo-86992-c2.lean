import OMAStatements.S_mo_86992_c2
open MeasureTheory Set TopologicalSpace OMA.S_mo_86992_c2
namespace OMA.P_mo_86992_c2

abbrev N := ℕ → ℕ

/-- a diagonal analytic set that is not Borel, as the projection of a closed set -/
theorem exists_closed_proj_not_borel :
    ∃ C : Set (N × N), IsClosed C ∧ ¬ MeasurableSet {z : N | ∃ t, (z, t) ∈ C} := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis (N × N)
  have hb' : (insert ∅ b).Countable := hbc.insert _
  obtain ⟨U, hU⟩ := hb'.exists_eq_range (insert_nonempty _ _)
  have hUo : ∀ n, IsOpen (U n) := by
    intro n
    have : U n ∈ insert ∅ b := hU ▸ mem_range_self n
    rcases this with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  have huniv : ∀ O : Set (N × N), IsOpen O → ∃ z : N, O = ⋃ n, U (z n) := by
    intro O hO
    classical
    obtain ⟨n0, hn0⟩ : (∅ : Set (N × N)) ∈ range U := hU ▸ mem_insert _ _
    refine ⟨fun n => if U n ⊆ O then n else n0, ?_⟩
    apply Subset.antisymm
    · intro p hp
      obtain ⟨v, hv, hpv, hvO⟩ := hb.exists_subset_of_mem_open hp hO
      obtain ⟨n, hn⟩ : v ∈ range U := hU ▸ mem_insert_of_mem _ hv
      refine mem_iUnion.2 ⟨n, ?_⟩
      have : U n ⊆ O := hn ▸ hvO
      simp only [this, if_true]
      exact hn ▸ hpv
    · refine iUnion_subset fun n => ?_
      dsimp only
      split_ifs with h
      · exact h
      · rw [hn0]; exact empty_subset _
  refine ⟨{p | ∀ n, p ∉ U (p.1 n)}, ?_, ?_⟩
  · have : {p : N × N | ∀ n, p ∉ U (p.1 n)} = ⋂ n, ⋂ m, ({p : N × N | p.1 n = m}ᶜ ∪ (U m)ᶜ) := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
      constructor
      · intro h n m
        by_cases hm : p.1 n = m
        · right; exact hm ▸ h n
        · left; exact hm
      · intro h n
        rcases h n (p.1 n) with h | h
        · exact absurd rfl h
        · exact h
    rw [this]
    refine isClosed_iInter fun n => isClosed_iInter fun m => IsClosed.union ?_ (hUo m).isClosed_compl
    rw [isClosed_compl_iff]
    have hc : Continuous (fun p : N × N => p.1 n) := (continuous_apply n).comp continuous_fst
    exact (isOpen_discrete ({m} : Set ℕ)).preimage hc
  · intro hA
    have hAc := hA.compl.analyticSet
    have key : ∃ O : Set (N × N), IsOpen O ∧
        ∀ z, z ∈ {z : N | ∃ t, (z, t) ∈ {p : N × N | ∀ n, p ∉ U (p.1 n)}}ᶜ ↔ ∃ t, (z, t) ∉ O := by
      rw [AnalyticSet] at hAc
      rcases hAc with h | ⟨f, hf, hfr⟩
      · refine ⟨univ, isOpen_univ, fun z => ?_⟩
        rw [h]; simp
      · refine ⟨{p : N × N | p.1 = f p.2}ᶜ, (isClosed_eq continuous_fst (hf.comp continuous_snd)).isOpen_compl, fun z => ?_⟩
        rw [← hfr]
        simp only [mem_range, mem_compl_iff, mem_ofPred_eq, not_not]
        exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩
    obtain ⟨O, hO, hO'⟩ := key
    obtain ⟨z, hz⟩ := huniv O hO
    have h1 := hO' z
    simp only [hz, mem_iUnion, not_exists, mem_compl_iff, mem_ofPred_eq] at h1
    rw [← not_exists] at h1
    exact iff_not_self h1.symm

theorem liouville_unc : ¬ ({x : ℝ | Liouville x} ∩ Ioo 0 1).Countable := by
  intro h
  have h1 : ({x : ℝ | Liouville x} ∩ Ioo 0 1)ᶜ ∈ residual ℝ := by
    have : ({x : ℝ | Liouville x} ∩ Ioo 0 1)ᶜ = ⋂ a ∈ ({x : ℝ | Liouville x} ∩ Ioo 0 1), {a}ᶜ := by
      ext x; simp
      grind
    rw [this]
    refine (countable_bInter_mem h).2 fun a _ => ?_
    exact residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton a)
  have h2 := dense_of_mem_residual (Filter.inter_mem h1 eventually_residual_liouville)
  obtain ⟨x, hx, hx'⟩ := h2.exists_mem_open isOpen_Ioo (⟨1/2, by norm_num, by norm_num⟩ : (Ioo (0:ℝ) 1).Nonempty)
  exact hx.1 ⟨hx.2, hx'⟩


theorem leb_apply (s : Set I) (hs : MeasurableSet s) : leb s = volume (Subtype.val '' s) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun _ h => (MeasurableEmbedding.subtype_coe measurableSet_Ioo).measurableSet_image.2 h) _ hs

theorem leb_univ : leb univ = 1 := by
  rw [leb_apply _ MeasurableSet.univ, image_univ, Subtype.range_coe]
  simp

instance : IsProbabilityMeasure leb := ⟨leb_univ⟩

theorem leb_pos (s : Set I) (hs : IsOpen s) (hn : s.Nonempty) : 0 < leb s := by
  rw [leb_apply _ hs.measurableSet]
  exact (isOpen_Ioo.isOpenMap_subtype_val s hs).measure_pos _ (hn.image _)

theorem leb_singleton (y : I) : leb {y} = 0 := by
  rw [leb_apply _ (measurableSet_singleton y), image_singleton]
  simp

instance : Nonempty I := ⟨⟨1/2, by norm_num, by norm_num⟩⟩

theorem bdd {κ : I → Measure I} {ρ : I → I → ℝ} (h : IsDensity κ ρ) (y : I) :
    BddBelow (range fun x => ρ x y) := ⟨0, by rintro _ ⟨x, rfl⟩; exact (h y).2.1 x⟩

/-! ### Part 1 -/

theorem part1 (κ : I → Measure I) (hp : ∀ y, IsProbabilityMeasure (κ y))
    (hm : ∀ B : Set I, MeasurableSet B → Measurable (fun y => κ y B)) (ρ₀ : I → I → ℝ)
    (h₀ : IsDensity κ ρ₀) : ∃ ρ, IsDensity κ ρ ∧ JointlyBorel ρ ∧ InfBorel ρ := by
  let k : ProbabilityTheory.Kernel I I := ⟨κ, Measure.measurable_of_measurable_coe _ hm⟩
  have hk : ∀ y, k y = κ y := fun _ => rfl
  have : ProbabilityTheory.IsMarkovKernel k := ⟨hp⟩
  let η : ProbabilityTheory.Kernel I I := ProbabilityTheory.Kernel.const I leb
  let g : I → I → ℝ := fun x y => (k.rnDeriv η y x).toReal
  have hg : Measurable (fun z : I × I => g z.1 z.2) :=
    ((ProbabilityTheory.Kernel.measurable_rnDeriv k η).comp measurable_swap).ennreal_toReal
  have hgx : ∀ y, Measurable (fun x => g x y) := fun y => hg.comp measurable_prodMk_right
  have hg0 : ∀ y, ∀ᵐ x ∂leb, g x y = ρ₀ x y := by
    intro y
    have h1 := ProbabilityTheory.Kernel.rnDeriv_eq_rnDeriv_measure (κ := k) (η := η) (a := y)
    have h2 : η y = leb := rfl
    rw [h2, hk, (h₀ y).2.2] at h1
    have h3 := Measure.rnDeriv_withDensity leb (h₀ y).1.ennreal_ofReal
    filter_upwards [h1, h3] with x hx hx'
    simp only [g]
    rw [hx, hx', ENNReal.toReal_ofReal ((h₀ y).2.1 x)]
  let G : I → I → ENNReal := fun y x => ENNReal.ofReal (g x y)
  have hG : Measurable (fun z : I × I => G z.2 z.1) := hg.ennreal_ofReal
  let e : I → ENNReal := fun y => essInf (G y) leb
  have hae : ∀ y, ∀ᵐ x ∂leb, e y ≤ G y x := fun y => ae_essInf_le
  have hle : ∀ y a, a ≤ e y ↔ leb {x | G y x < a} = 0 := by
    intro y a
    constructor
    · intro h
      have := hae y
      rw [ae_iff] at this
      refine measure_mono_null (fun x hx => ?_) this
      exact not_le.2 (lt_of_lt_of_le hx h)
    · intro h
      refine le_essInf_of_ae_le a ?_
      rw [Filter.EventuallyLE, ae_iff]
      simpa only [not_le] using h
  have he : Measurable e := by
    refine measurable_of_Ici fun a => ?_
    have : e ⁻¹' Ici a = (fun y => leb ((fun x => (x, y)) ⁻¹' {z : I × I | G z.2 z.1 < a})) ⁻¹' {0} := by
      ext y
      exact hle y a
    rw [this]
    exact measurable_measure_prodMk_right (measurableSet_lt hG measurable_const)
      (measurableSet_singleton 0)
  have hκ : ∀ y, κ y = leb.withDensity (G y) := by
    intro y
    rw [(h₀ y).2.2]
    refine withDensity_congr_ae ?_
    filter_upwards [hg0 y] with x hx
    simp only [G, hx]
  have he1 : ∀ y, e y ≤ 1 := by
    intro y
    have h1 : κ y univ = 1 := (hp y).measure_univ
    rw [hκ y, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    calc e y = ∫⁻ _, e y ∂leb := by simp
      _ ≤ ∫⁻ x, G y x ∂leb := lintegral_mono_ae (hae y)
      _ = 1 := h1
  have het : ∀ y, e y ≠ ⊤ := fun y => ne_top_of_le_ne_top ENNReal.one_ne_top (he1 y)
  have hinf : ∀ y, ⨅ x, max (g x y) (e y).toReal = (e y).toReal := by
    intro y
    have hb : BddBelow (range fun x => max (g x y) (e y).toReal) :=
      ⟨(e y).toReal, by rintro _ ⟨x, rfl⟩; exact le_max_right _ _⟩
    refine le_antisymm ?_ (le_ciInf fun x => le_max_right _ _)
    by_contra hc
    rw [not_le] at hc
    have h1 : ∀ x, (⨅ x, max (g x y) (e y).toReal) ≤ g x y := by
      intro x
      rcases le_max_iff.1 (ciInf_le hb x) with h | h
      · exact h
      · exact absurd h (not_le.2 hc)
    have h2 : ENNReal.ofReal (⨅ x, max (g x y) (e y).toReal) ≤ e y :=
      le_essInf_of_ae_le _ (Filter.Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (h1 x))
    exact absurd ((ENNReal.ofReal_le_iff_le_toReal (het y)).1 h2) (not_le.2 hc)
  refine ⟨fun x y => max (g x y) (e y).toReal, fun y => ⟨(hgx y).max measurable_const,
    fun x => le_max_of_le_left ENNReal.toReal_nonneg, ?_⟩, ?_, ?_⟩
  · rw [hκ y]
    refine withDensity_congr_ae ?_
    filter_upwards [hae y] with x hx
    have : (e y).toReal ≤ g x y := ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg hx
    simp only [G, max_eq_left this]
  · exact hg.max (he.ennreal_toReal.comp measurable_snd)
  · unfold InfBorel
    simp only [hinf]
    exact he.ennreal_toReal

/-! ### Part 2 -/

theorem part2 (κ : I → Measure I)
    (hm : ∀ B : Set I, MeasurableSet B → Measurable (fun y => κ y B)) (ρ : I → I → ℝ)
    (h : IsDensity κ ρ) (hc : ∀ y, Continuous (fun x => ρ x y)) : JointlyBorel ρ ∧ InfBorel ρ := by
  have hx : ∀ x, Measurable (ρ x) := by
    intro x
    let B : ℕ → Set I := fun m => Metric.ball x (1 / ((m : ℝ) + 1))
    have hBo : ∀ m, IsOpen (B m) := fun m => Metric.isOpen_ball
    have hBm : ∀ m, MeasurableSet (B m) := fun m => (hBo m).measurableSet
    have hB0 : ∀ m, 0 < leb (B m) := fun m => leb_pos _ (hBo m) ⟨x, Metric.mem_ball_self (by positivity)⟩
    have hnear : ∀ s ∈ nhds x, ∃ n, ∀ m, n ≤ m → B m ⊆ s := by
      intro s hs
      obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hs
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun m hnm => (Metric.ball_subset_ball ?_).trans hs⟩
      exact (Nat.one_div_le_one_div hnm).trans hn.le
    have hκ : ∀ y m, κ y (B m) = ∫⁻ x in B m, ENNReal.ofReal (ρ x y) ∂leb := by
      intro y m
      rw [(h y).2.2, withDensity_apply _ (hBm m)]
    refine measurable_of_Ioi fun a => ?_
    have : ρ x ⁻¹' Ioi a = ⋃ r : ℚ, ⋃ _ : a < r, ⋃ n : ℕ, ⋂ m : ℕ, ⋂ _ : n ≤ m,
        {y | ENNReal.ofReal r * leb (B m) ≤ κ y (B m)} := by
      ext y
      simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop]
      constructor
      · intro hy
        obtain ⟨r, har, hr⟩ := exists_rat_btwn hy
        obtain ⟨n, hn⟩ := hnear _ ((hc y).continuousAt.eventually (lt_mem_nhds hr))
        refine ⟨r, har, n, fun m hm => ?_⟩
        rw [hκ, ← setLIntegral_const]
        exact setLIntegral_mono' (hBm m) fun z hz => ENNReal.ofReal_le_ofReal (le_of_lt (hn m hm hz))
      · rintro ⟨r, har, n, hn⟩
        by_contra hy
        rw [not_lt] at hy
        have h0 := (h y).2.1 x
        have h1 : ρ x y < (a + r) / 2 := by linarith
        obtain ⟨n', hn'⟩ := hnear _ ((hc y).continuousAt.eventually (gt_mem_nhds h1))
        have h2 := hn (max n n') (le_max_left _ _)
        have h3 : κ y (B (max n n')) ≤ ENNReal.ofReal ((a + r) / 2) * leb (B (max n n')) := by
          rw [hκ, ← setLIntegral_const]
          exact setLIntegral_mono' (hBm _) fun z hz =>
            ENNReal.ofReal_le_ofReal (le_of_lt (hn' _ (le_max_right _ _) hz))
        have h4 := (ENNReal.mul_le_mul_iff_left (hB0 _).ne' (measure_ne_top _ _)).1 (h2.trans h3)
        rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at h4
        linarith
    rw [this]
    refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun n =>
      MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le measurable_const (hm _ (hBm m))
  refine ⟨measurable_uncurry_of_continuous_of_measurable hc hx, ?_⟩
  have hd : ∀ y, ⨅ x, ρ x y = ⨅ n, ρ (denseSeq I n) y := by
    intro y
    have hb : BddBelow (range fun n => ρ (denseSeq I n) y) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact (h y).2.1 _⟩
    refine le_antisymm (le_ciInf fun n => ciInf_le (bdd h y) _) (le_ciInf fun x => ?_)
    have hcl : IsClosed {x | ⨅ n, ρ (denseSeq I n) y ≤ ρ x y} := isClosed_le continuous_const (hc y)
    have := (denseRange_denseSeq I).closure_eq ▸
      hcl.closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact ciInf_le hb n)
    exact this (mem_univ x)
  unfold InfBorel
  simp only [hd]
  exact Measurable.iInf fun n => hx _

/-! ### Parts 3 and 4 -/

theorem disint : IsDisintegration (leb.prod leb) leb (fun _ => leb) where
  prob := inferInstance
  prob_factor := inferInstance
  prob_cond := fun _ => inferInstance
  measurable_cond := fun _ _ => measurable_const
  disintegrate := fun _ hB => Measure.prod_apply_symm hB

theorem dens (T : Set (I × I)) [DecidablePred (· ∈ T)] (hT : ∀ y, MeasurableSet {x | (x, y) ∈ T})
    (h0 : ∀ y, leb {x | (x, y) ∈ T} = 0) :
    IsDensity (fun _ => leb) (fun x y => if (x, y) ∈ T then 0 else 1) := by
  intro y
  refine ⟨Measurable.ite (hT y) measurable_const measurable_const, fun x => by dsimp only; split_ifs <;> simp, ?_⟩
  have : (fun x => ENNReal.ofReal (if (x, y) ∈ T then 0 else 1)) =ᵐ[leb] 1 := by
    have h1 : ∀ᵐ x ∂leb, (x, y) ∉ T := by
      rw [ae_iff]; simpa only [not_not] using h0 y
    filter_upwards [h1] with x hx
    simp [hx]
  exact (withDensity_one (μ := leb)).symm.trans (withDensity_congr_ae this).symm

/-- A Borel subset of the square with null horizontal sections and a projection that is not Borel. -/
theorem exists_null_proj : ∃ T : Set (I × I), MeasurableSet T ∧ (∀ y, leb {x | (x, y) ∈ T} = 0) ∧
    ¬ MeasurableSet {y : I | ∃ x, (x, y) ∈ T} := by
  classical
  obtain ⟨C, hC, hCn⟩ := exists_closed_proj_not_borel
  let K : Set I := {x | Liouville x}
  have hKm : MeasurableSet K := by
    have : MeasurableSet {x : ℝ | Liouville x} := by
      rw [setOfPred_liouville_eq_iInter_iUnion]
      exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
        MeasurableSet.iUnion fun _ => Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)
    exact measurable_subtype_coe this
  have himg : Subtype.val '' K = {x : ℝ | Liouville x} ∩ Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  have hK0 : leb K = 0 := by
    rw [leb_apply _ hKm, himg]
    exact measure_mono_null inter_subset_left volume_setOfPred_liouville
  have hKu : ¬ Countable K := by
    intro h
    exact liouville_unc (himg ▸ (countable_coe_iff.1 h).image _)
  have hIu : ¬ Countable I := by
    intro h
    exact hKu (countable_coe_iff.2 (to_countable K))
  have hNu : ¬ Countable N := by
    intro hc
    obtain ⟨f, hf⟩ := exists_surjective_nat N
    obtain ⟨n, hn⟩ := hf (fun n => f n n + 1)
    have := congrFun hn n
    omega
  have : StandardBorelSpace I := measurableSet_Ioo.standardBorel
  have : StandardBorelSpace K := hKm.standardBorel
  let e : I ≃ᵐ N := PolishSpace.measurableEquivOfNotCountable hIu hNu
  let h : K ≃ᵐ N := PolishSpace.measurableEquivOfNotCountable hKu hNu
  let h' : I → N := fun x => if hx : x ∈ K then h ⟨x, hx⟩ else fun _ => 0
  have hh' : Measurable h' := Measurable.dite h.measurable measurable_const hKm
  refine ⟨{z | z.1 ∈ K ∧ (e z.2, h' z.1) ∈ C}, ?_, fun y => ?_, fun hA => hCn ?_⟩
  · exact (measurable_fst hKm).inter
      (((e.measurable.comp measurable_snd).prodMk (hh'.comp measurable_fst)) hC.measurableSet)
  · exact measure_mono_null (fun x hx => hx.1) hK0
  · convert! e.symm.measurable hA using 1
    ext z
    simp only [mem_ofPred_eq, mem_preimage, MeasurableEquiv.apply_symm_apply]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨(h.symm t : I), (h.symm t).2, ?_⟩
      have : h' (h.symm t : I) = t := by
        simp only [h', (h.symm t).2, dif_pos, Subtype.coe_eta, MeasurableEquiv.apply_symm_apply]
      rw [this]; exact ht
    · rintro ⟨x, -, hx⟩
      exact ⟨_, hx⟩

theorem part3 : ∃ ρ, IsDensity (fun _ => leb) ρ ∧ ¬ JointlyBorel ρ := by
  classical
  obtain ⟨T, -, -, hA⟩ := exists_null_proj
  let A : Set I := {y : I | ∃ x, (x, y) ∈ T}
  refine ⟨_, dens {z | z.1 = z.2 ∧ z.2 ∈ A} (fun y => ?_) (fun y => ?_), fun hJ => hA ?_⟩
  · exact (Set.Subsingleton.measurableSet fun a ha b hb => ha.1.trans hb.1.symm)
  · exact measure_mono_null (fun x hx => hx.1) (leb_singleton y)
  · have h1 := (hJ.comp (measurable_id.prodMk measurable_id)) (measurableSet_singleton (0 : ℝ))
    convert! h1 using 1
    ext y
    change y ∈ A ↔ (if y = y ∧ y ∈ A then (0 : ℝ) else 1) = 0
    by_cases hy : y ∈ A <;> simp [hy]

theorem part4 : ∃ ρ, IsDensity (fun _ => leb) ρ ∧ JointlyBorel ρ ∧ ¬ InfBorel ρ := by
  classical
  obtain ⟨T, hT, hT0, hA⟩ := exists_null_proj
  have hd := dens T (fun y => measurable_prodMk_right hT) hT0
  refine ⟨_, hd, Measurable.ite hT measurable_const measurable_const, fun hJ => hA ?_⟩
  have h1 := hJ (measurableSet_Iio (a := (1 : ℝ)))
  convert! h1 using 1
  ext y
  simp only [mem_ofPred_eq, mem_preimage, mem_Iio]
  constructor
  · rintro ⟨x, hx⟩
    refine (ciInf_le (bdd hd y) x).trans_lt ?_
    simp [hx]
  · intro h
    by_contra hn
    push Not at hn
    simp [hn] at h

end OMA.P_mo_86992_c2

open OMA.P_mo_86992_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_86992_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro μ P κ h ⟨ρ, hρ⟩
    exact part1 κ h.prob_cond h.measurable_cond ρ hρ
  · intro μ P κ ρ h hρ hc
    exact part2 κ h.measurable_cond ρ hρ hc
  · obtain ⟨ρ, h1, h2⟩ := part3
    exact ⟨_, _, _, ρ, disint, h1, h2⟩
  · obtain ⟨ρ, h1, h2, h3⟩ := part4
    exact ⟨_, _, _, ρ, disint, h1, h2, h3⟩
