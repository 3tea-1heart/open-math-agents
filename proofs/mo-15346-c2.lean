import OMAStatements.S_mo_15346_c2

namespace OMA.P_mo_15346_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_15346_c2

lemma pi_count (μ : Measure ℝ) [IsProbabilityMeasure μ] {l : ℕ} (A B : Set ℝ)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B)
    [DecidablePred (· ∈ A)] (k : ℕ) :
    (Measure.pi fun _ : Fin l => μ).real
      {z | (∀ j, z j ∈ A ∨ z j ∈ B) ∧ (Finset.univ.filter fun j => z j ∈ A).card = k} =
    (l.choose k : ℝ) * μ.real A ^ k * μ.real B ^ (l - k) := by
  classical
  have hset : {z : Fin l → ℝ | (∀ j, z j ∈ A ∨ z j ∈ B) ∧
      (Finset.univ.filter fun j => z j ∈ A).card = k} =
      ⋃ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin l)),
        Set.univ.pi (fun j => if j ∈ J then A else B) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_powersetCard_univ, exists_prop,
      Set.mem_univ_pi]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨_, h2, fun j => ?_⟩
      by_cases hj : z j ∈ A
      · simp [hj]
      · simpa [hj] using (h1 j).resolve_left hj
    · rintro ⟨J, hJ, h⟩
      have key : ∀ j, z j ∈ A ↔ j ∈ J := by
        intro j
        have := h j
        by_cases hj : j ∈ J
        · simpa [hj] using this
        · simp only [hj, if_false] at this
          simp only [hj, iff_false]
          exact fun h' => Set.disjoint_left.1 hAB h' this
      refine ⟨fun j => ?_, ?_⟩
      · have := h j
        by_cases hj : j ∈ J
        · left; simpa [hj] using this
        · right; simpa [hj] using this
      · rw [← hJ]; congr 1; ext j; simp [key]
  rw [hset, measureReal_biUnion_finset]
  · have : ∀ J ∈ Finset.powersetCard k (Finset.univ : Finset (Fin l)),
        (Measure.pi fun _ : Fin l => μ).real (Set.univ.pi (fun j => if j ∈ J then A else B)) =
        μ.real A ^ k * μ.real B ^ (l - k) := by
      intro J hJ
      rw [Finset.mem_powersetCard_univ] at hJ
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      have : ∀ j : Fin l, (μ (if j ∈ J then A else B)).toReal =
          if j ∈ J then μ.real A else μ.real B := by
        intro j; split_ifs <;> rfl
      simp only [this]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Finset.univ.filter fun j => j ∈ J) = J := by ext; simp
      have h2 : (Finset.univ.filter fun j => j ∉ J) = Jᶜ := by ext; simp
      rw [h1, h2, Finset.card_compl, hJ, Fintype.card_fin]
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard]
    simp [mul_assoc]
  · intro J hJ K hK hne
    refine Set.disjoint_left.2 fun z hz hz' => hne ?_
    ext j
    have a := Set.mem_univ_pi.1 hz j
    have b := Set.mem_univ_pi.1 hz' j
    by_cases h1 : j ∈ J <;> by_cases h2 : j ∈ K <;> simp only [h1, h2, if_true, if_false] at a b ⊢
    · exact (Set.disjoint_left.1 hAB a b).elim
    · exact (Set.disjoint_left.1 hAB b a).elim
  · intro J hJ
    exact MeasurableSet.univ_pi fun j => by split_ifs <;> assumption

lemma orderStat_le_iff {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    orderStat x i ≤ t ↔ i.val < (Finset.univ.filter fun j => x j ≤ t).card := by
  have h := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := t) (Tuple.monotone_sort x)
  have h2 : (Finset.univ.filter fun j => (x ∘ Tuple.sort x) j ≤ t).card =
      (Finset.univ.filter fun j => x j ≤ t).card := by
    refine Finset.card_bij (fun j _ => Tuple.sort x j) ?_ ?_ ?_
    · intro a ha; simpa using ha
    · intro a _ b _ h; simpa using h
    · intro b hb; exact ⟨(Tuple.sort x).symm b, by simpa using hb, by simp⟩
  rw [h2] at h
  exact h.symm

lemma measurable_count {n : ℕ} (t : ℝ) :
    Measurable fun x : Fin n → ℝ => (Finset.univ.filter fun j => x j ≤ t).card := by
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le (measurable_pi_apply j) measurable_const

lemma measurable_orderStat {n : ℕ} (i : Fin n) : Measurable fun x : Fin n → ℝ => orderStat x i := by
  refine measurable_of_Iic fun t => ?_
  have : (fun x : Fin n → ℝ => orderStat x i) ⁻¹' Set.Iic t =
      (fun x : Fin n → ℝ => (Finset.univ.filter fun j => x j ≤ t).card) ⁻¹' Set.Ioi i.val := by
    ext x; simpa using orderStat_le_iff x i t
  rw [this]
  exact measurable_count t (measurableSet_Ioi)

/-- the tail of the order statistic -/
noncomputable def g (F : ℝ → ℝ) (n i : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (i + 1), binomialMass F n k t

lemma tail_orderStat (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) (t : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {x | t < orderStat x i} = g (cdf μ) n i t := by
  have hset : {x : Fin n → ℝ | t < orderStat x i} = ⋃ k ∈ Finset.range (i.val + 1),
      {x | (∀ j, x j ∈ Set.Iic t ∨ x j ∈ Set.Ioi t) ∧
        (Finset.univ.filter fun j => x j ∈ Set.Iic t).card = k} := by
    ext x
    have h := orderStat_le_iff x i t
    have h' : ∀ j, x j ≤ t ∨ t < x j := fun j => le_or_gt _ _
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_Iic,
      Set.mem_Ioi, h', implies_true, true_and, exists_eq_right']
    rw [← not_le, h]; omega
  have hdisj : Disjoint (Set.Iic t) (Set.Ioi t) := by
    rw [Set.disjoint_left]; intro a ha hb; exact absurd (Set.mem_Ioi.1 hb) (not_lt.2 (Set.mem_Iic.1 ha))
  rw [hset, measureReal_biUnion_finset]
  · unfold g binomialMass
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pi_count μ _ _ measurableSet_Iic measurableSet_Ioi hdisj, cdf_eq_real]
    congr 2
    rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  · intro a _ b _ hab
    refine Set.disjoint_left.2 fun z hz hz' => hab ?_
    exact hz.2.symm.trans hz'.2
  · intro k _
    have h' : ∀ (x : Fin n → ℝ) j, x j ≤ t ∨ t < x j := fun x j => le_or_gt _ _
    simp only [Set.mem_Iic, Set.mem_Ioi, h', implies_true, true_and]
    exact measurable_count t (measurableSet_singleton k)

lemma sum_g (F : ℝ → ℝ) (n m : ℕ) (hmn : m ≤ n) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), g F n i t = meanIntegrand F n m t := by
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), g F n i t =
      ∑ i ∈ Finset.range m, g F n i t := by
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi; simpa using hi
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb
      have : b < m := by simpa using hb
      exact ⟨⟨b, by omega⟩, by simpa using this, rfl⟩
    · intros; rfl
  rw [h1]
  clear h1 hmn
  unfold meanIntegrand g
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (n := m), Finset.sum_range_succ (n := m),
      ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    · push_cast; ring

/-- mean of an integrable real random variable by its two tails -/
lemma mean_tails {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (Y : α → ℝ) (hm : Measurable Y) (hY : Integrable Y ν) :
    IntegrableOn (fun t => ν.real {a | t < Y a}) (Set.Ioi 0) ∧
    IntegrableOn (fun t => 1 - ν.real {a | t < Y a}) (Set.Iic 0) ∧
    ∫ a, Y a ∂ν = (∫ t in Set.Ioi 0, ν.real {a | t < Y a}) -
      ∫ t in Set.Iic 0, (1 - ν.real {a | t < Y a}) := by
  have hpos : Integrable (fun a => max (Y a) 0) ν := hY.pos_part
  have hneg : Integrable (fun a => max (-Y a) 0) ν := hY.neg_part
  have intb : ∀ f : α → ℝ, Integrable f ν → (∀ a, 0 ≤ f a) →
      IntegrableOn (fun t => ν.real {a | t < f a}) (Set.Ioi 0) := by
    intro f hf h0
    have hanti : Antitone fun t : ℝ => ν {a | t < f a} :=
      fun _ _ hst => measure_mono fun _ h => lt_of_le_of_lt hst h
    refine integrable_toReal_of_lintegral_ne_top hanti.measurable.aemeasurable ?_
    rw [← lintegral_eq_lintegral_meas_lt ν (Filter.Eventually.of_forall h0) hf.aemeasurable]
    exact hf.lintegral_lt_top.ne
  have e1 : ∀ t ∈ Set.Ioi (0:ℝ), ν.real {a | t < max (Y a) 0} = ν.real {a | t < Y a} := by
    intro t ht
    have ht : 0 < t := ht
    congr 1; ext a; simp [not_lt.2 ht.le]
  have e2 : ∀ t : ℝ, 1 - ν.real {a | t < Y a} = ν.real {a | Y a ≤ t} := by
    intro t
    rw [← probReal_compl_eq_one_sub (measurableSet_lt measurable_const hm)]
    congr 1; ext a; simp
  have e3 : ∀ t ∈ Set.Ioi (0:ℝ), ν.real {a | t ≤ max (-Y a) 0} = ν.real {a | Y a ≤ -t} := by
    intro t ht
    have ht : 0 < t := ht
    congr 1; ext a; simp only [Set.mem_ofPred_eq, le_max_iff, not_le.2 ht, or_false]
    constructor <;> intro h <;> linarith
  have i1 : IntegrableOn (fun t => ν.real {a | t < Y a}) (Set.Ioi 0) :=
    (intb _ hpos fun a => le_max_right _ _).congr_fun e1 measurableSet_Ioi
  have i2 : IntegrableOn (fun t => ν.real {a | Y a ≤ -t}) (Set.Ioi 0) := by
    have := intb _ hneg fun a => le_max_right _ _
    refine Integrable.congr this ?_
    have h := meas_le_ae_eq_meas_lt ν (volume.restrict (Set.Ioi 0)) (fun a => max (-Y a) 0)
    filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with t ht ht'
    rw [← e3 t ht', measureReal_def, measureReal_def, ht]
  refine ⟨i1, ?_, ?_⟩
  · simp only [e2]
    rw [integrableOn_Iic_iff_integrableOn_Iio]
    have := i2.comp_neg
    simpa using this
  · have h1 : ∫ a, Y a ∂ν = ∫ a, max (Y a) 0 ∂ν - ∫ a, max (-Y a) 0 ∂ν := by
      rw [← integral_sub hpos hneg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      simp only
      rcases le_total (Y a) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    rw [h1, hpos.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun a => le_max_right _ _),
      hneg.integral_eq_integral_meas_le (Filter.Eventually.of_forall fun a => le_max_right _ _),
      setIntegral_congr_fun measurableSet_Ioi e1, setIntegral_congr_fun measurableSet_Ioi e3]
    simp only [e2]
    congr 1
    have := integral_comp_neg_Ioi (0:ℝ) (fun t => ν.real {a | Y a ≤ t})
    simpa using this

lemma abs_orderStat_le {n : ℕ} (x : Fin n → ℝ) (i : Fin n) : |orderStat x i| ≤ ∑ j, |x j| :=
  Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ _)

lemma mean_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] {n m : ℕ} (hmn : m ≤ n)
    (h0 : ∀ᵐ x ∂μ, 0 ≤ x) :
    ∫⁻ x, ENNReal.ofReal (sumSmallest m x) ∂(Measure.pi fun _ : Fin n => μ) =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (meanIntegrand (cdf μ) n m t) := by
  set ν := Measure.pi fun _ : Fin n => μ
  have hall : ∀ᵐ x ∂ν, ∀ j, 0 ≤ x j := by
    rw [ae_all_iff]
    intro j
    exact (Measure.quasiMeasurePreserving_eval (μ := fun _ : Fin n => μ) j).ae h0
  have hg0 : ∀ i : Fin n, ∀ t, 0 ≤ g (cdf μ) n i t := fun i t => by
    rw [← tail_orderStat]; exact measureReal_nonneg
  have hanti : ∀ i : Fin n, Antitone fun t => ν {x | t < orderStat x i} := fun i =>
      fun _ _ hst => measure_mono fun _ h => lt_of_le_of_lt hst h
  have hconv : ∀ i : Fin n, ∀ t, ENNReal.ofReal (g (cdf μ) n i t) = ν {x | t < orderStat x i} :=
    fun i t => by
      rw [← tail_orderStat, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  calc _ = ∫⁻ x, ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
        ENNReal.ofReal (orderStat x i) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hall] with x hx
        exact ENNReal.ofReal_sum_of_nonneg fun i _ => hx _
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m),
        ∫⁻ t in Set.Ioi 0, ν {x | t < orderStat x i} := by
        rw [lintegral_finsetSum _ fun i _ => (measurable_orderStat i).ennreal_ofReal]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine lintegral_eq_lintegral_meas_lt ν ?_ (measurable_orderStat i).aemeasurable
        filter_upwards [hall] with x hx using hx _
    _ = _ := by
        rw [← lintegral_finsetSum _ fun i _ => (hanti i).measurable]
        refine lintegral_congr fun t => ?_
        rw [← sum_g _ _ _ hmn, ENNReal.ofReal_sum_of_nonneg fun i _ => hg0 i t]
        exact Finset.sum_congr rfl fun i _ => (hconv i t).symm

lemma mean_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {n m : ℕ} (hmn : m ≤ n)
    (hi : Integrable (fun x : ℝ => x) μ) :
    ∫ x, sumSmallest m x ∂(Measure.pi fun _ : Fin n => μ) =
        (∫ t in Set.Ioi 0, meanIntegrand (cdf μ) n m t) -
          ∫ t in Set.Iic 0, ((m : ℝ) - meanIntegrand (cdf μ) n m t) := by
  set ν := Measure.pi fun _ : Fin n => μ
  have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => orderStat x i) ν := by
    intro i
    have : Integrable (fun x : Fin n → ℝ => ∑ j, |x j|) ν := by
      refine integrable_finsetSum _ fun j _ => Integrable.abs ?_
      exact (measurePreserving_eval (fun _ : Fin n => μ) j).integrable_comp_of_integrable hi
    refine this.mono' (measurable_orderStat i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => abs_orderStat_le x i)
  have ht := fun i : Fin n => mean_tails ν _ (measurable_orderStat i) (hint i)
  simp only [ν, tail_orderStat] at ht
  have hm : ∀ t, (m : ℝ) - meanIntegrand (cdf μ) n m t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), (1 - g (cdf μ) n i t) := by
    intro t
    rw [Finset.sum_sub_distrib, sum_g _ _ _ hmn]
    congr 1
    have : (Finset.univ.filter (fun i : Fin n => i.val < m)).card = m := by
      rw [Fin.card_filter_val_lt]; omega
    simp [this]
  simp only [hm]
  simp only [← sum_g _ _ _ hmn, sumSmallest]
  rw [integral_finsetSum _ fun i _ => hint i, integral_finsetSum _ fun i _ => (ht i).1,
    integral_finsetSum _ fun i _ => (ht i).2.1, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (ht i).2.2

end OMA.P_mo_15346_c2

namespace OMA.P_mo_15346_c2
open MeasureTheory ProbabilityTheory OMA.S_mo_15346_c2

/-- `A` carries smallest values of `x`. -/
def IsMin {n : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) : Prop := ∀ i ∈ A, ∀ j ∉ A, x i ≤ x j

lemma sum_eq_of_isMin {n : ℕ} (x : Fin n → ℝ) (A B : Finset (Fin n)) (hc : A.card = B.card)
    (hA : IsMin x A) (hB : IsMin x B) : ∑ i ∈ A, x i = ∑ i ∈ B, x i := by
  classical
  have hcd : (A \ B).card = (B \ A).card := by
    have h1 := Finset.card_sdiff_add_card_inter A B
    have h2 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h2; omega
  have key : ∑ i ∈ A \ B, x i = ∑ i ∈ B \ A, x i := by
    rcases (A \ B).eq_empty_or_nonempty with h | ⟨a, ha⟩
    · have : B \ A = ∅ := by rw [← Finset.card_eq_zero, ← hcd, h, Finset.card_empty]
      rw [h, this]
    · have hb : (B \ A).Nonempty := by
        rw [← Finset.card_pos, ← hcd]; exact Finset.card_pos.2 ⟨a, ha⟩
      obtain ⟨b, hb⟩ := hb
      have h3 : ∀ i ∈ A \ B, ∀ j ∈ B \ A, x i = x j := by
        intro i hi j hj
        rw [Finset.mem_sdiff] at hi hj
        exact le_antisymm (hA i hi.1 j hj.2) (hB j hj.1 i hi.2)
      rw [Finset.sum_congr rfl fun i hi => h3 i hi b hb,
        Finset.sum_congr rfl fun j hj => ((h3 a ha j hj).symm.trans (h3 a ha b hb)),
        Finset.sum_const, Finset.sum_const, hcd]
  have hA2 := Finset.sum_sdiff (f := x) (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have hB2 := Finset.sum_sdiff (f := x) (Finset.inter_subset_left (s₁ := B) (s₂ := A))
  rw [Finset.sdiff_inter_self_left] at hA2 hB2
  rw [← hA2, ← hB2, key, Finset.inter_comm]

/-- the positions of the first `m` sorted values -/
noncomputable def firstSet {n : ℕ} (m : ℕ) (x : Fin n → ℝ) : Finset (Fin n) :=
  (Finset.univ.filter fun i : Fin n => i.val < m).map (Tuple.sort x).toEmbedding

lemma firstSet_card {n m : ℕ} (hmn : m ≤ n) (x : Fin n → ℝ) : (firstSet m x).card = m := by
  rw [firstSet, Finset.card_map, Fin.card_filter_val_lt]; omega

lemma firstSet_isMin {n m : ℕ} (x : Fin n → ℝ) : IsMin x (firstSet m x) := by
  intro i hi j hj
  simp only [firstSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.coe_toEmbedding] at hi hj
  obtain ⟨a, ha, rfl⟩ := hi
  have h2 : ¬ ((Tuple.sort x).symm j).val < m := fun h => hj ⟨_, h, by simp⟩
  have h3 : a ≤ (Tuple.sort x).symm j := by rw [Fin.le_def]; omega
  simpa using Tuple.monotone_sort x h3

lemma sum_firstSet {n m : ℕ} (x : Fin n → ℝ) : ∑ i ∈ firstSet m x, x i = sumSmallest m x := by
  rw [firstSet, Finset.sum_map]; rfl

open Classical in
lemma card_isMin {n m : ℕ} (x : Fin n → ℝ) (A : Finset (Fin n)) (hc : A.card = m)
    (hA : IsMin x A) (M : ℝ) (hM : ∀ i ∈ A, x i ≤ M) (hM' : ∃ i ∈ A, x i = M) :
    ((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card =
      ((A.filter fun i => x i = M).card + (Aᶜ.filter fun i => x i = M).card).choose
        (Aᶜ.filter fun i => x i = M).card := by
  have hA' : ∀ j ∉ A, M ≤ x j := by
    obtain ⟨i, hi, rfl⟩ := hM'
    exact fun j hj => hA i hi j hj
  set L := Finset.univ.filter fun i => x i < M with hL
  set T := Finset.univ.filter fun i => x i = M with hT
  set r := (A.filter fun i => x i = M).card with hr
  have memL : ∀ i, i ∈ L ↔ x i < M := by simp [hL]
  have memT : ∀ i, i ∈ T ↔ x i = M := by simp [hT]
  have hLA : L ⊆ A := by
    intro i hi
    by_contra h
    exact absurd ((memL i).1 hi) (not_lt.2 (hA' i h))
  have hdA : A \ L = A.filter fun i => x i = M := by
    ext i
    simp only [Finset.mem_sdiff, memL, Finset.mem_filter, not_lt]
    exact ⟨fun h => ⟨h.1, le_antisymm (hM i h.1) h.2⟩, fun h => ⟨h.1, h.2.ge⟩⟩
  have hLr : L.card + r = m := by
    rw [hr, ← hdA, Finset.card_sdiff_of_subset hLA, hc]
    have := Finset.card_le_card hLA
    omega
  have hTc : T.card = r + (Aᶜ.filter fun i => x i = M).card := by
    rw [hr, ← Finset.card_union_of_disjoint]
    · congr 1; ext i
      simp only [memT, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]; tauto
    · rw [Finset.disjoint_left]; intro i hi hi'
      simp only [Finset.mem_filter, Finset.mem_compl] at hi hi'
      exact hi'.1 hi.1
  have hchar : ∀ B : Finset (Fin n), B.card = m → (IsMin x B ↔ L ⊆ B ∧ ∀ i ∈ B, x i ≤ M) := by
    intro B hB
    constructor
    · intro h
      constructor
      · intro i hi
        by_contra hiB
        have hBA : B ⊆ A := fun b hb => hLA ((memL b).2 (lt_of_le_of_lt (h b hb i hiB) ((memL i).1 hi)))
        have := Finset.eq_of_subset_of_card_le hBA (by rw [hc, hB])
        exact hiB (this ▸ hLA hi)
      · intro i hi
        by_contra hiM
        push Not at hiM
        have hAB : A ⊆ B := by
          intro a ha
          by_contra haB
          exact absurd (h i hi a haB) (not_le.2 (lt_of_le_of_lt (hM a ha) hiM))
        have := Finset.eq_of_subset_of_card_le hAB (by rw [hc, hB])
        rw [← this] at hi
        exact absurd (hM i hi) (not_le.2 hiM)
    · rintro ⟨h1, h2⟩ i hi j hj
      refine (h2 i hi).trans ?_
      by_contra h
      exact hj (h1 ((memL j).2 (not_le.1 h)))
  have hdLT : ∀ R ⊆ T, Disjoint L R := by
    intro R hR
    rw [Finset.disjoint_left]; intro i hi hi'
    exact absurd ((memL i).1 hi) (not_lt.2 ((memT i).1 (hR hi')).ge)
  have hbij : ((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card =
      (Finset.powersetCard r T).card := by
    refine Finset.card_nbij' (fun B => B \ L) (fun R => L ∪ R) ?_ ?_ ?_ ?_
    · intro B hB
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard_univ] at hB
      obtain ⟨h1, h2⟩ := (hchar B hB.1).1 hB.2
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      constructor
      · intro i hi
        rw [Finset.mem_sdiff, memL, not_lt] at hi
        exact (memT i).2 (le_antisymm (h2 i hi.1) hi.2)
      · rw [Finset.card_sdiff_of_subset h1, hB.1]; omega
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hR
      have hcard : (L ∪ R).card = m := by
        rw [Finset.card_union_of_disjoint (hdLT R hR.1), hR.2, hLr]
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard_univ]
      refine ⟨hcard, (hchar _ hcard).2 ⟨Finset.subset_union_left, fun i hi => ?_⟩⟩
      rcases Finset.mem_union.1 hi with h | h
      · exact ((memL i).1 h).le
      · exact ((memT i).1 (hR.1 h)).le
    · intro B hB
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powersetCard_univ] at hB
      exact Finset.union_sdiff_of_subset ((hchar B hB.1).1 hB.2).1
    · intro R hR
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hR
      exact Finset.union_sdiff_cancel_left (hdLT R hR.1)
  rw [hbij, Finset.card_powersetCard, hTc, Nat.choose_symm_add]

/-- number of entries of `y` equal to the largest one -/
noncomputable def cnt {m : ℕ} (M : ℝ) (y : Fin m → ℝ) : ℕ :=
  (Finset.univ.filter fun i => y i = M).card

open Classical in
noncomputable def H {m l : ℕ} (s : ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ) : ℝ :=
  if (∑ i, y i ≤ s) ∧ ∀ j, (⨆ i, y i) ≤ z j then
    1 / ((cnt (⨆ i, y i) y + cnt (⨆ i, y i) z).choose (cnt (⨆ i, y i) z) : ℝ) else 0

/-- splitting the positions -/
def eA {n m : ℕ} (A : {A : Finset (Fin n) // A.card = m}) : Fin m ⊕ Fin (n - m) ≃ Fin n :=
  finSumEquivOfFinset A.2 (by rw [Finset.card_compl, A.2, Fintype.card_fin])

lemma eA_inl {n m : ℕ} (A : {A : Finset (Fin n) // A.card = m}) (i : Fin m) :
    eA A (Sum.inl i) ∈ A.1 := by
  simp [eA]

lemma eA_inr {n m : ℕ} (A : {A : Finset (Fin n) // A.card = m}) (i : Fin (n - m)) :
    eA A (Sum.inr i) ∉ A.1 := by
  rw [← Finset.mem_compl]; simp only [eA, finSumEquivOfFinset_inr]; exact Finset.orderEmbOfFin_mem _ _ _

lemma eA_surj_inl {n m : ℕ} (A : {A : Finset (Fin n) // A.card = m}) (a : Fin n) (ha : a ∈ A.1) :
    ∃ i, eA A (Sum.inl i) = a := by
  obtain ⟨i | i, hi⟩ := (eA A).surjective a
  · exact ⟨i, hi⟩
  · exact absurd (hi ▸ ha) (eA_inr A i)

lemma eA_surj_inr {n m : ℕ} (A : {A : Finset (Fin n) // A.card = m}) (a : Fin n) (ha : a ∉ A.1) :
    ∃ i, eA A (Sum.inr i) = a := by
  obtain ⟨i | i, hi⟩ := (eA A).surjective a
  · exact absurd (eA_inl A i) (hi ▸ ha)
  · exact ⟨i, hi⟩

open Classical in
lemma H_eA {n m : ℕ} (hm : 1 ≤ m) (s : ℝ) (x : Fin n → ℝ)
    (A : {A : Finset (Fin n) // A.card = m}) :
    H s (fun i => x (eA A (Sum.inl i))) (fun j => x (eA A (Sum.inr j))) =
      if IsMin x A.1 then (if sumSmallest m x ≤ s then
        1 / (((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card : ℝ) else 0)
      else 0 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set M := ⨆ i, x (eA A (Sum.inl i)) with hMdef
  have hM : ∀ i ∈ A.1, x i ≤ M := by
    intro i hi
    obtain ⟨k, rfl⟩ := eA_surj_inl A i hi
    exact le_ciSup (f := fun i => x (eA A (Sum.inl i))) (Set.finite_range _).bddAbove k
  have hM' : ∃ i ∈ A.1, x i = M := by
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun i => x (eA A (Sum.inl i)))
    exact ⟨_, eA_inl A k, hk⟩
  have hiff : (∀ j, M ≤ x (eA A (Sum.inr j))) ↔ IsMin x A.1 := by
    constructor
    · intro h i hi j hj
      obtain ⟨k, rfl⟩ := eA_surj_inr A j hj
      exact (hM i hi).trans (h k)
    · intro h j
      obtain ⟨i, hi, h'⟩ := hM'
      rw [← h']; exact h i hi _ (eA_inr A j)
  have hsum : ∑ i, x (eA A (Sum.inl i)) = ∑ i ∈ A.1, x i := by
    refine Finset.sum_bij (fun i _ => eA A (Sum.inl i)) (fun i _ => eA_inl A i) ?_ ?_ ?_
    · intro a _ b _ h; simpa using h
    · intro b hb; obtain ⟨i, hi⟩ := eA_surj_inl A b hb; exact ⟨i, Finset.mem_univ _, hi⟩
    · intros; rfl
  have hc1 : cnt M (fun i => x (eA A (Sum.inl i))) = (A.1.filter fun i => x i = M).card := by
    unfold cnt
    refine Finset.card_bij (fun i _ => eA A (Sum.inl i)) ?_ ?_ ?_
    · intro i hi; simpa [eA_inl] using hi
    · intro a _ b _ h; simpa using h
    · intro b hb
      rw [Finset.mem_filter] at hb
      obtain ⟨i, rfl⟩ := eA_surj_inl A b hb.1; exact ⟨i, by simpa using hb.2, rfl⟩
  have hc2 : cnt M (fun i => x (eA A (Sum.inr i))) = (A.1ᶜ.filter fun i => x i = M).card := by
    unfold cnt
    refine Finset.card_bij (fun i _ => eA A (Sum.inr i)) ?_ ?_ ?_
    · intro i hi; simpa [eA_inr] using hi
    · intro a _ b _ h; simpa using h
    · intro b hb
      rw [Finset.mem_filter, Finset.mem_compl] at hb
      obtain ⟨i, rfl⟩ := eA_surj_inr A b hb.1; exact ⟨i, by simpa using hb.2, rfl⟩
  simp only [H, ← hMdef, hiff, hsum, hc1, hc2]
  by_cases h : IsMin x A.1
  · have hn : m ≤ n := by
      have := Finset.card_le_univ A.1; rw [A.2, Fintype.card_fin] at this; exact this
    rw [card_isMin x A.1 A.2 h M hM hM', sum_eq_of_isMin x A.1 (firstSet m x)
      (by rw [A.2, firstSet_card hn]) h (firstSet_isMin x), sum_firstSet]
    simp [h]
  · simp [h]

open Classical in
lemma sum_H {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (s : ℝ) (x : Fin n → ℝ) :
    ∑ A : {A : Finset (Fin n) // A.card = m},
      H s (fun i => x (eA A (Sum.inl i))) (fun j => x (eA A (Sum.inr j))) =
      if sumSmallest m x ≤ s then 1 else 0 := by
  simp only [H_eA hm]
  set c : ℝ := if sumSmallest m x ≤ s then
        1 / (((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card : ℝ) else 0 with hc
  have h1 : ∑ A : {A : Finset (Fin n) // A.card = m}, (if IsMin x A.1 then c else 0) =
      ∑ A ∈ Finset.powersetCard m Finset.univ, if IsMin x A then c else 0 := by
    exact (Finset.sum_subtype (Finset.powersetCard m Finset.univ)
      (p := fun A : Finset (Fin n) => A.card = m)
      (fun A => by simp) (fun A => if IsMin x A then c else 0)).symm
  rw [h1, ← Finset.sum_filter, Finset.sum_const, hc]
  have hpos : 0 < ((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card :=
    Finset.card_pos.2 ⟨firstSet m x, by simp [firstSet_card hmn, firstSet_isMin]⟩
  have : (((Finset.powersetCard m Finset.univ).filter fun B => IsMin x B).card : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  split_ifs
  · rw [nsmul_eq_mul]; field_simp
  · simp

lemma measurable_cnt {α : Type*} [MeasurableSpace α] {m : ℕ} (M : α → ℝ) (hM : Measurable M)
    (y : α → Fin m → ℝ) (hy : Measurable y) : Measurable fun a => cnt (M a) (y a) := by
  unfold cnt
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_eq_fun ((measurable_pi_apply j).comp hy) hM

lemma measurable_H {m l : ℕ} (s : ℝ) :
    Measurable fun p : (Fin m → ℝ) × (Fin l → ℝ) => H s p.1 p.2 := by
  classical
  have hM : Measurable fun p : (Fin m → ℝ) × (Fin l → ℝ) => ⨆ i, p.1 i :=
    Measurable.iSup fun i => (measurable_pi_apply i).comp measurable_fst
  have hsum : MeasurableSet {p : (Fin m → ℝ) × (Fin l → ℝ) | ∑ i, p.1 i ≤ s} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_fst)
      measurable_const
  have hall : MeasurableSet {p : (Fin m → ℝ) × (Fin l → ℝ) | ∀ j, (⨆ i, p.1 i) ≤ p.2 j} := by
    have : {p : (Fin m → ℝ) × (Fin l → ℝ) | ∀ j, (⨆ i, p.1 i) ≤ p.2 j} =
      ⋂ j, {p | (⨆ i, p.1 i) ≤ p.2 j} := by ext; simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_le hM ((measurable_pi_apply j).comp measurable_snd)
  refine Measurable.ite (hsum.inter hall) ?_ measurable_const
  · have h1 := measurable_cnt _ hM (fun p : (Fin m → ℝ) × (Fin l → ℝ) => p.1) measurable_fst
    have h2 := measurable_cnt _ hM (fun p : (Fin m → ℝ) × (Fin l → ℝ) => p.2) measurable_snd
    have h3 : Measurable (fun q : ℕ × ℕ => 1 / (((q.1 + q.2).choose q.2 : ℕ) : ℝ)) :=
      measurable_of_countable _
    have h4 := h3.comp (h1.prodMk h2)
    simpa only [Function.comp_def] using h4

lemma abs_H_le {m l : ℕ} (s : ℝ) (y : Fin m → ℝ) (z : Fin l → ℝ) : ‖H s y z‖ ≤ 1 := by
  unfold H
  split_ifs
  · rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast Nat.choose_pos (Nat.le_add_left _ _)
  · simp

lemma inner_H (μ : Measure ℝ) [IsProbabilityMeasure μ] {m l : ℕ} (s : ℝ) (y : Fin m → ℝ) :
    ∫ z, H s y z ∂(Measure.pi fun _ : Fin l => μ) =
      Set.indicator {y : Fin m → ℝ | ∑ i, y i ≤ s} (weight μ l) y := by
  classical
  by_cases hs : ∑ i, y i ≤ s
  swap
  · simp [H, hs]
  rw [Set.indicator_of_mem (by exact hs)]
  set M := ⨆ i, y i with hM
  set E : ℕ → Set (Fin l → ℝ) := fun k => {z | (∀ j, z j ∈ ({M} : Set ℝ) ∨ z j ∈ Set.Ioi M) ∧
      (Finset.univ.filter fun j => z j ∈ ({M} : Set ℝ)).card = k} with hE
  have hEm : ∀ k, MeasurableSet (E k) := by
    intro k
    have h1 : E k = (⋂ j, {z : Fin l → ℝ | M ≤ z j}) ∩ {z | cnt M z = k} := by
      ext z
      simp only [hE, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_inter_iff,
        Set.mem_iInter, cnt, le_iff_lt_or_eq, eq_comm (a := M), or_comm]
    rw [h1]
    refine (MeasurableSet.iInter fun j => measurableSet_le measurable_const (by fun_prop)).inter ?_
    exact measurable_cnt (fun _ => M) measurable_const (fun z : Fin l → ℝ => z) measurable_id
      (measurableSet_singleton k)
  have hH : ∀ z : Fin l → ℝ, H s y z = ∑ k ∈ Finset.range (l + 1),
      (E k).indicator (fun _ => 1 / ((cnt M y + k).choose k : ℝ)) z := by
    intro z
    have hle : cnt M z < l + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin l)) fun i => z i = M
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact Nat.lt_succ_of_le this
    have hmem : ∀ k, z ∈ E k ↔ (∀ j, M ≤ z j) ∧ cnt M z = k := by
      intro k
      simp only [hE, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_Ioi,
        cnt, le_iff_lt_or_eq, eq_comm (a := M), or_comm]
    simp only [Set.indicator_apply, hmem]
    unfold H
    rw [← hM]
    by_cases h : ∀ j, M ≤ z j
    · simp [hs, h, hle]
    · simp [h]
  simp only [hH]
  rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (hEm k)]
  unfold weight
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_indicator_const _ (hEm k), hE]
  simp only
  rw [pi_count μ {M} (Set.Ioi M) (measurableSet_singleton _) measurableSet_Ioi (by simp) k,
    cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, Set.compl_Iic, smul_eq_mul, cnt]
  ring

lemma mp_eA (μ : Measure ℝ) [IsProbabilityMeasure μ] {n m : ℕ}
    (A : {A : Finset (Fin n) // A.card = m}) :
    MeasurePreserving (fun x : Fin n → ℝ => ((fun i => x (eA A (Sum.inl i))),
      (fun j => x (eA A (Sum.inr j))))) (Measure.pi fun _ : Fin n => μ)
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin (n - m) => μ)) := by
  have h1 := (measurePreserving_piCongrLeft (α := fun _ : Fin n => ℝ) (fun _ => μ) (eA A)).symm
  have h2 := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin m ⊕ Fin (n - m) => ℝ)
    (fun _ => μ)
  exact h2.comp h1

lemma cdf_sum (μ : Measure ℝ) [IsProbabilityMeasure μ] {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (s : ℝ) :
    (Measure.pi fun _ : Fin n => μ).real {x | sumSmallest m x ≤ s} =
      (n.choose m : ℝ) * ∫ y in {y : Fin m → ℝ | ∑ i, y i ≤ s},
        weight μ (n - m) y ∂(Measure.pi fun _ => μ) := by
  classical
  set ν := Measure.pi fun _ : Fin n => μ
  have hSm : Measurable fun x : Fin n → ℝ => sumSmallest m x :=
    Finset.measurable_sum _ fun i _ => measurable_orderStat i
  have hset : MeasurableSet {x : Fin n → ℝ | sumSmallest m x ≤ s} :=
    measurableSet_le hSm measurable_const
  have h1 : ν.real {x | sumSmallest m x ≤ s} =
      ∫ x, ∑ A : {A : Finset (Fin n) // A.card = m},
        H s (fun i => x (eA A (Sum.inl i))) (fun j => x (eA A (Sum.inr j))) ∂ν := by
    simp only [sum_H hm hmn]
    rw [← integral_indicator_one hset]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Set.indicator_apply]
  have hI : Integrable (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) => H s p.1 p.2)
      ((Measure.pi fun _ : Fin m => μ).prod (Measure.pi fun _ : Fin (n - m) => μ)) :=
    Integrable.of_bound (measurable_H s).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => abs_H_le s _ _)
  have h2 : ∀ A : {A : Finset (Fin n) // A.card = m},
      Integrable (fun x : Fin n → ℝ =>
        H s (fun i => x (eA A (Sum.inl i))) (fun j => x (eA A (Sum.inr j)))) ν ∧
      ∫ x, H s (fun i => x (eA A (Sum.inl i))) (fun j => x (eA A (Sum.inr j))) ∂ν =
      ∫ y in {y : Fin m → ℝ | ∑ i, y i ≤ s}, weight μ (n - m) y ∂(Measure.pi fun _ => μ) := by
    intro A
    refine ⟨(mp_eA μ A).integrable_comp_of_integrable hI, ?_⟩
    rw [← integral_indicator (measurableSet_le (by fun_prop) measurable_const)]
    simp only [← inner_H]
    rw [← integral_prod _ hI, ← (mp_eA μ A).map_eq,
      integral_map (mp_eA μ A).measurable.aemeasurable (measurable_H s).aestronglyMeasurable]
  rw [h1, integral_finsetSum _ fun A _ => (h2 A).1, Finset.sum_congr rfl fun A _ => (h2 A).2,
    Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]

lemma weight_atomless (μ : Measure ℝ) (h : ∀ x : ℝ, μ {x} = 0) {m : ℕ} (l : ℕ) (y : Fin m → ℝ) :
    weight μ l y = (1 - cdf μ (⨆ i, y i)) ^ l := by
  unfold weight
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [measureReal_def, h, hj]
  · simp

end OMA.P_mo_15346_c2

open MeasureTheory ProbabilityTheory OMA.S_mo_15346_c2 OMA.P_mo_15346_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_15346_c2.main := by
  intro Ω _ P _ μ _ n m X hm hmn hX hind hlaw
  have hmX : Measurable fun ω i => X i ω := measurable_pi_iff.2 hX
  have hmap : P.map (fun ω i => X i ω) = Measure.pi fun _ : Fin n => μ := by
    rw [hind.map_fun_eq_pi_map fun i => (hX i).aemeasurable]
    simp only [hlaw]
  have hSm : Measurable fun x : Fin n → ℝ => sumSmallest m x :=
    Finset.measurable_sum _ fun i _ => measurable_orderStat i
  have h3 : ∀ s : ℝ, P.real {ω | sumSmallest m (fun i => X i ω) ≤ s} =
      (n.choose m : ℝ) * ∫ y in {y : Fin m → ℝ | ∑ i, y i ≤ s},
        weight μ (n - m) y ∂(Measure.pi fun _ => μ) := by
    intro s
    rw [← cdf_sum μ hm hmn s, ← hmap,
      map_measureReal_apply hmX (measurableSet_le hSm measurable_const)]
    rfl
  refine ⟨fun h0 => ?_, fun hi => ?_, h3, fun h s => ?_⟩
  · rw [← mean_nonneg μ hmn h0, ← hmap, lintegral_map hSm.ennreal_ofReal hmX]
  · rw [← mean_integrable μ hmn hi, ← hmap,
      integral_map hmX.aemeasurable hSm.aestronglyMeasurable]
  · rw [h3 s]
    simp only [weight_atomless μ h]
