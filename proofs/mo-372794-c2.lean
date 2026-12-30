import OMAStatements.S_mo_372794_c2

namespace OMA.P_mo_372794_c2
open OMA.S_mo_372794_c2 MeasureTheory

lemma code_eq_iff {u v u' v' : ℕ → ℕ} {n m : ℕ} (h : code u v n = code u' v' m) :
    n = m ∧ ∀ i < n, u i = u' i ∧ v i = v' i := by
  have h1 := Encodable.encode_injective h
  rw [Prod.mk.injEq] at h1
  obtain ⟨h1, h2⟩ := h1
  have hn : n = m := by simpa using congrArg List.length h1
  subst hn
  refine ⟨rfl, fun i hi => ⟨?_, ?_⟩⟩
  · exact List.map_inj_left.1 h1 i (List.mem_range.2 hi)
  · exact List.map_inj_left.1 h2 i (List.mem_range.2 hi)

lemma continuous_prefix (n : ℕ) :
    Continuous (fun x : ℕ → ℕ => (List.range n).map x) := by
  induction n with
  | zero => simpa using continuous_const
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    have h : Continuous (fun q : List ℕ × ℕ => q.1 ++ [q.2]) := continuous_of_discreteTopology
    exact h.comp (ih.prodMk (continuous_apply n))

lemma measurable_code (n : ℕ) :
    Measurable (fun p : (ℕ → ℕ) × (ℕ → ℕ) => code p.1 p.2 n) := by
  have h : Continuous (fun q : List ℕ × List ℕ => Encodable.encode q) :=
    continuous_of_discreteTopology
  exact (h.comp (((continuous_prefix n).comp continuous_fst).prodMk
    ((continuous_prefix n).comp continuous_snd))).measurable

lemma measurable_diag : MeasurableSet diagSet := by
  have : diagSet = ⋂ n : ℕ, {p | p.1 (code p.1 p.2 n) = 0} := by
    ext p; simp [diagSet]
  rw [this]
  refine MeasurableSet.iInter fun n => ?_
  have h2 : Measurable (fun q : ℕ × (ℕ → ℕ) => q.2 q.1) :=
    measurable_from_prod_countable_right fun i => measurable_pi_apply i
  exact (h2.comp ((measurable_code n).prodMk measurable_fst)) (measurableSet_singleton 0)

/-- Every closed set of pairs is coded by a sequence. -/
lemma exists_code (F : Set ((ℕ → ℕ) × (ℕ → ℕ))) (hF : IsClosed F) :
    ∃ c : ℕ → ℕ, ∀ u v, (u, v) ∈ F ↔ ∀ n, c (code u v n) = 0 := by
  classical
  refine ⟨fun m => if ∃ u v n, m = code u v n ∧ (u, v) ∈ F then 0 else 1, fun u v => ⟨?_, ?_⟩⟩
  · intro h n
    exact if_pos ⟨u, v, n, rfl, h⟩
  · intro h
    have key : ∀ n, ∃ p ∈ F, ∀ i < n, u i = p.1 i ∧ v i = p.2 i := by
      intro n
      have hn := h n
      by_cases hc : ∃ u' v' m, code u v n = code u' v' m ∧ (u', v') ∈ F
      · obtain ⟨u', v', m, e, hm⟩ := hc
        exact ⟨_, hm, (code_eq_iff e).2⟩
      · simp only [if_neg hc] at hn
        exact absurd hn one_ne_zero
    choose p hpF hp using key
    refine hF.mem_of_tendsto (b := Filter.atTop) (f := p) ?_ (Filter.Eventually.of_forall hpF)
    refine Filter.Tendsto.prodMk_nhds (?_ : Filter.Tendsto (fun n => (p n).1) _ _) (?_ : Filter.Tendsto (fun n => (p n).2) _ _)
    · refine tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop i] with n hn using (hp n i hn).1
    · refine tendsto_pi_nhds.2 fun i => tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop i] with n hn using (hp n i hn).2

lemma exists_closed (s : Set (ℕ → ℕ)) (hs : AnalyticSet s) :
    ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧ ∀ u, u ∈ s ↔ ∃ v, (u, v) ∈ F := by
  rw [AnalyticSet] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  · exact ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst, by simp⟩

lemma not_measurable_proj : ¬ MeasurableSet (Prod.fst '' diagSet) := by
  intro h
  obtain ⟨F, hF, hs⟩ := exists_closed _ h.compl.analyticSet
  obtain ⟨c, hc⟩ := exists_code F hF
  have h1 : c ∈ Prod.fst '' diagSet ↔ ∃ v, (c, v) ∈ F := by
    simp only [hc]
    simp [diagSet]
  have h2 := hs c
  rw [← h1, Set.mem_compl_iff] at h2
  tauto

end OMA.P_mo_372794_c2

open OMA.S_mo_372794_c2 OMA.P_mo_372794_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_372794_c2.main := by
  refine ⟨⟨measurable_diag, not_measurable_proj⟩, ?_⟩
  have hN : ¬ Countable (ℕ → ℕ) := fun _ => not_measurable_proj (Set.to_countable _).measurableSet
  have hR : ¬ Countable ℝ := not_countable
  let e : (ℕ → ℕ) ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable hN hR
  refine ⟨(e.prodCongr e) '' diagSet, (e.prodCongr e).measurableSet_image.2 measurable_diag, ?_⟩
  have : Prod.fst '' ((e.prodCongr e) '' diagSet) = e '' (Prod.fst '' diagSet) := by
    rw [Set.image_image, Set.image_image]
    rfl
  rw [this, e.measurableSet_image]
  exact not_measurable_proj
