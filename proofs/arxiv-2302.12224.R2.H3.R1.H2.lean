import OMAReductions.R_arxiv_2302_12224_R2_H3_R1

-- Credit: @bigdegenenergy

namespace OMA.P_arxiv_2302_12224_R2_H3_R1_H2

open OMA.R_arxiv_2302_12224_R2_H3_R1 MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Topology

private def lateMeeting {V : Type} (n : ℕ) : Set ((ℕ → V) × (ℕ → V)) :=
  {w | ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}

private def infiniteSite {V : Type} (G : SimpleGraph V) (x : V) : Prop :=
  (G.connectedComponentMk x).supp.Infinite

private theorem pair_preserving {A : Type} [MeasurableSpace A]
    (ρ : Measure A) [IsProbabilityMeasure ρ] {m : ℕ} {i j : Fin m} (hij : i ≠ j) :
    MeasurePreserving (fun w : Fin m → A => (w i, w j))
      (Measure.pi fun _ : Fin m => ρ) (ρ.prod ρ) := by
  have he (l : Fin m) := measurePreserving_eval (μ := fun _ : Fin m => ρ) l
  have hi : iIndepFun (fun (l : Fin m) (w : Fin m → A) => w l)
      (Measure.pi fun _ : Fin m => ρ) :=
    iIndepFun_pi (X := fun _ => id) (μ := fun _ : Fin m => ρ)
      (fun _ => measurable_id.aemeasurable)
  refine ⟨(he i).measurable.prodMk (he j).measurable, ?_⟩
  rw [(hi.indepFun hij).map_prod_eq_prod_map_map (he i).measurable.aemeasurable
    (he j).measurable.aemeasurable, (he i).map_eq, (he j).map_eq]

private theorem preserve_right {A B Ω : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace Ω] {m₁ : Measure A} {m₂ : Measure B} [SFinite m₁] [SFinite m₂]
    (σ : Measure Ω) [SFinite σ] {f : A → B} (h : MeasurePreserving f m₁ m₂) :
    MeasurePreserving (Prod.map id f) (σ.prod m₁) (σ.prod m₂) := by
  refine ⟨measurable_id.prodMap h.measurable, ?_⟩
  rw [← Measure.map_prod_map _ _ measurable_id h.measurable, Measure.map_id, h.map_eq]

private theorem tail_measurable {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (n : ℕ) :
    MeasurableSet (lateMeeting (V := V) n) := by
  classical
  change MeasurableSet {w : (ℕ → V) × (ℕ → V) |
    ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j}
  rw [show {w : (ℕ → V) × (ℕ → V) |
    ∃ i j : ℕ, n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j} =
    ⋃ i : ℕ, ⋃ j : ℕ, {w | n ≤ i ∧ n ≤ j ∧ w.1 i = w.2 j} from by ext; simp]
  refine MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_
  by_cases h : n ≤ i ∧ n ≤ j
  · simpa [h.1, h.2] using
      (measurableSet_eq_fun ((measurable_pi_apply i).comp measurable_fst)
        ((measurable_pi_apply j).comp measurable_snd) :
        MeasurableSet {w : (ℕ → V) × (ℕ → V) | w.1 i = w.2 j})
  · simp [← and_assoc, h]

private theorem tail_tendsto {V : Type} [MeasurableSpace V] [MeasurableSingletonClass V]
    [Countable V] (ρ : Measure (ℕ → V)) [IsProbabilityMeasure ρ]
    (h : ∀ᵐ w ∂ρ.prod ρ, {t : ℕ × ℕ | w.1 t.1 = w.2 t.2}.Finite) :
    Tendsto (fun n => (ρ.prod ρ) (lateMeeting n)) atTop (𝓝 0) := by
  have hmono : Antitone (lateMeeting (V := V)) := by
    intro a b hab w ⟨i, j, hi, hj, he⟩
    exact ⟨i, j, hab.trans hi, hab.trans hj, he⟩
  have hnull : (ρ.prod ρ) (⋂ n : ℕ, lateMeeting n) = 0 := by
    refine measure_mono_null (t := {w | ¬ {t : ℕ × ℕ | w.1 t.1 = w.2 t.2}.Finite}) ?_
      (ae_iff.mp h)
    intro w hw hf
    classical
    let s := hf.toFinset
    let n := s.sup Prod.fst + 1
    obtain ⟨i, j, hi, _, he⟩ := Set.mem_iInter.mp hw n
    have hm : (i, j) ∈ s := hf.mem_toFinset.mpr he
    have hle : i ≤ s.sup Prod.fst := Finset.le_sup (f := Prod.fst) hm
    omega
  have ht := tendsto_measure_iInter_atTop (μ := ρ.prod ρ)
    (fun n => (tail_measurable (V := V) n).nullMeasurableSet) hmono
    ⟨0, measure_ne_top _ _⟩
  simpa [Function.comp_def, hnull] using ht

private theorem amp : H2 := by
  classical
  intro Ω V _ _ _ _ G σ _ ρ _ hfinite hsite hpair
  let C (ω : Ω) := {c : (G ω).ConnectedComponent | c.supp.Infinite}
  let bad (m : ℕ) : Set Ω := {ω | ¬ Nonempty (Fin m ↪ C ω)}
  have hbad (m : ℕ) : σ (bad m) = 0 := by
    let π := Measure.pi fun _ : Fin m => ρ
    let τ := σ.prod π
    have hbound (n : ℕ) : σ (bad m) ≤ (m : ℝ≥0∞)^2 * (ρ.prod ρ) (lateMeeting n) := by
      let connected (i j : Fin m) : Set (Ω × (Fin m → ℕ → V)) :=
        if i = j then ∅ else {q | (G q.1).Reachable (q.2 i n) (q.2 j n)}
      have hu (i : Fin m) : ∀ᵐ q ∂τ, infiniteSite (G q.1) (q.2 i n) := by
        have hp := preserve_right σ (measurePreserving_eval (μ := fun _ : Fin m => ρ) i)
        exact hp.quasiMeasurePreserving.ae (hsite n)
      have hall : ∀ᵐ q ∂τ, ∀ i, infiniteSite (G q.1) (q.2 i n) :=
        ae_all_iff.mpr hu
      have hs : σ (bad m) ≤ τ (⋃ i, ⋃ j, connected i j) := by
        have hm : τ (bad m ×ˢ (Set.univ : Set (Fin m → ℕ → V))) = σ (bad m) := by
          change (σ.prod π) _ = _
          rw [Measure.prod_prod, measure_univ, mul_one]
        rw [← hm]
        apply measure_mono_ae
        filter_upwards [hall] with q hq hqbad
        by_contra hnone
        apply hqbad.1
        let f (i : Fin m) : C q.1 := ⟨(G q.1).connectedComponentMk (q.2 i n), hq i⟩
        refine ⟨⟨f, fun i j h => ?_⟩⟩
        by_contra hij
        apply hnone
        refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, ?_⟩⟩
        have he := congrArg Subtype.val h
        simpa [connected, hij, f, SimpleGraph.ConnectedComponent.eq] using he
      have hc (i j : Fin m) : τ (connected i j) ≤ (ρ.prod ρ) (lateMeeting n) := by
        by_cases hij : i = j
        · simp [connected, hij]
        · have hp := preserve_right σ (pair_preserving ρ hij)
          simp only [connected, if_neg hij, τ, π]
          exact (hp.measure_preimage_le
            {q | (G q.1).Reachable (q.2.1 n) (q.2.2 n)}).trans (hpair n)
      calc
        σ (bad m) ≤ τ (⋃ i, ⋃ j, connected i j) := hs
        _ ≤ ∑ i : Fin m, ∑ j : Fin m, τ (connected i j) := by
          refine (measure_iUnion_le _).trans ?_
          simp only [tsum_fintype]
          exact Finset.sum_le_sum fun i _ => by
            simpa only [tsum_fintype] using (measure_iUnion_le (μ := τ) (connected i))
        _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, (ρ.prod ρ) (lateMeeting n) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hc i j
        _ = _ := by simp [pow_two, nsmul_eq_mul, mul_assoc]
    have ht' := ENNReal.Tendsto.mul_const (tail_tendsto ρ hfinite) (b := (m : ℝ≥0∞)^2) (by simp)
    have hz : Tendsto (fun n => (m : ℝ≥0∞)^2 * (ρ.prod ρ) (lateMeeting n))
        atTop (𝓝 0) := by simpa [mul_comm] using ht'
    exact le_antisymm (ge_of_tendsto' hz hbound) bot_le
  have hae (m : ℕ) : ∀ᵐ ω ∂σ, Nonempty (Fin m ↪ C ω) := ae_iff.mpr (hbad m)
  filter_upwards [ae_all_iff.mpr hae] with ω hω
  intro hωfinite
  let _ : Finite (C ω) := Set.finite_coe_iff.mpr hωfinite
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (C ω)
  obtain ⟨f⟩ := hω (m+1)
  have h := Fintype.card_le_of_injective (e ∘ f) (e.injective.comp f.injective)
  simp at h

end OMA.P_arxiv_2302_12224_R2_H3_R1_H2

theorem OMA.solution : OMA.R_arxiv_2302_12224_R2_H3_R1.H2 :=
  OMA.P_arxiv_2302_12224_R2_H3_R1_H2.amp
