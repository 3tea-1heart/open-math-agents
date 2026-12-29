import OMAStatements.S_mo_231237_c2

namespace OMA.P_mo_231237_c2

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- A finite family of half-open intervals splits into two disjoint families with the same union. -/
lemma two_families (r : ℝ → ℝ) : ∀ (n : ℕ) (A : Finset ℝ), A.card = n → (∀ x ∈ A, x < r x) →
    ∃ B C : Finset ℝ, B ⊆ A ∧ C ⊆ A ∧
      (B : Set ℝ).PairwiseDisjoint (fun x => Ico x (r x)) ∧
      (C : Set ℝ).PairwiseDisjoint (fun x => Ico x (r x)) ∧
      (⋃ x ∈ A, Ico x (r x)) ⊆ (⋃ x ∈ B, Ico x (r x)) ∪ ⋃ x ∈ C, Ico x (r x) := by
  classical
  intro n
  induction n with
  | zero =>
    intro A hA _
    have : A = ∅ := Finset.card_eq_zero.mp hA
    subst this
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    intro A hA hr
    by_cases hred : ∃ x ∈ A, Ico x (r x) ⊆ ⋃ y ∈ A.erase x, Ico y (r y)
    · obtain ⟨x, hx, hsub⟩ := hred
      obtain ⟨B, C, hB, hC, dB, dC, hU⟩ := ih (A.erase x)
        (by rw [Finset.card_erase_of_mem hx, hA]; rfl)
        (fun y hy => hr y (Finset.mem_of_mem_erase hy))
      refine ⟨B, C, hB.trans (Finset.erase_subset _ _), hC.trans (Finset.erase_subset _ _),
        dB, dC, ?_⟩
      refine Subset.trans ?_ hU
      refine iUnion₂_subset fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; exact hsub
      · exact subset_biUnion_of_mem (u := fun y => Ico y (r y))
          (show y ∈ A.erase x from Finset.mem_erase.mpr ⟨hyx, hy⟩)
    · push Not at hred
      have key : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x < y → y < z → r x ≤ z := by
        intro x hx y hy z hz hxy hyz
        by_contra hlt
        push Not at hlt
        by_cases h1 : r z ≤ r y
        · apply hred z hz
          intro w hw
          exact mem_biUnion (show y ∈ A.erase z from Finset.mem_erase.mpr ⟨hyz.ne, hy⟩)
            ⟨hyz.le.trans hw.1, hw.2.trans_le h1⟩
        · push Not at h1
          apply hred y hy
          intro w hw
          rcases lt_or_ge w z with hwz | hwz
          · exact mem_biUnion (show x ∈ A.erase y from Finset.mem_erase.mpr ⟨hxy.ne, hx⟩)
              ⟨hxy.le.trans hw.1, hwz.trans hlt⟩
          · exact mem_biUnion (show z ∈ A.erase y from Finset.mem_erase.mpr ⟨hyz.ne', hz⟩)
              ⟨hwz, hw.2.trans h1⟩
      let c : ℝ → ℕ := fun x => (A.filter (· < x)).card
      have hc : ∀ x ∈ A, ∀ z ∈ A, x < z → c x % 2 = c z % 2 → r x ≤ z := by
        intro x hx z hz hxz hpar
        have hsub : insert x (A.filter (· < x)) ⊆ A.filter (· < z) := by
          intro w hw
          simp only [Finset.mem_insert, Finset.mem_filter] at hw ⊢
          rcases hw with rfl | hw
          · exact ⟨hx, hxz⟩
          · exact ⟨hw.1, hw.2.trans hxz⟩
        have hcard : (insert x (A.filter (· < x))).card = c x + 1 :=
          Finset.card_insert_of_notMem (by simp)
        have hle := Finset.card_le_card hsub
        have hlt : (insert x (A.filter (· < x))).card < (A.filter (· < z)).card := by
          change _ ≤ c z at hle
          change _ < c z
          omega
        obtain ⟨y, hy, hy'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_filter, not_or, not_and, not_lt] at hy hy'
        exact key x hx y hy.1 z hz (lt_of_le_of_ne (hy'.2 hy.1) (Ne.symm hy'.1)) hy.2
      have hdis : ∀ k : ℕ, ((A.filter (fun x => c x % 2 = k) : Finset ℝ) : Set ℝ).PairwiseDisjoint
          (fun x => Ico x (r x)) := by
        intro k x hx z hz hne
        simp only [Finset.coe_filter, mem_ofPred_eq] at hx hz
        rw [Function.onFun, Set.disjoint_left]
        intro w hw hw'
        rcases lt_or_gt_of_ne hne with h | h
        · have := hc x hx.1 z hz.1 h (hx.2.trans hz.2.symm)
          exact absurd (hw.2.trans_le (this.trans hw'.1)) (lt_irrefl _)
        · have := hc z hz.1 x hx.1 h (hz.2.trans hx.2.symm)
          exact absurd (hw'.2.trans_le (this.trans hw.1)) (lt_irrefl _)
      refine ⟨A.filter (fun x => c x % 2 = 0), A.filter (fun x => c x % 2 = 1),
        Finset.filter_subset _ _, Finset.filter_subset _ _, hdis 0, hdis 1, ?_⟩
      refine iUnion₂_subset fun y hy => ?_
      rcases Nat.mod_two_eq_zero_or_one (c y) with h | h
      · exact subset_union_of_subset_left (subset_biUnion_of_mem (u := fun y => Ico y (r y))
          (show y ∈ A.filter (fun x => c x % 2 = 0) from Finset.mem_filter.mpr ⟨hy, h⟩)) _
      · exact subset_union_of_subset_right (subset_biUnion_of_mem (u := fun y => Ico y (r y))
          (show y ∈ A.filter (fun x => c x % 2 = 1) from Finset.mem_filter.mpr ⟨hy, h⟩)) _

/-- The intervals `[x, r x)`, `x ∈ s`, have a countable subfamily that covers `s`. -/
lemma countable_cover (s : Set ℝ) (r : ℝ → ℝ) (hr : ∀ x ∈ s, x < r x) :
    ∃ T ⊆ s, T.Countable ∧ s ⊆ ⋃ x ∈ T, Ico x (r x) := by
  obtain ⟨T, hTs, hTc, hT⟩ := TopologicalSpace.isOpen_biUnion_countable s
    (fun x => Ioo x (r x)) (fun _ _ => isOpen_Ioo)
  let D := s \ ⋃ x ∈ s, Ioo x (r x)
  have hD : D.Countable := by
    refine Set.PairwiseDisjoint.countable_of_Ioo (y := r) ?_ (fun x hx => hr x hx.1)
    have aux : ∀ x ∈ D, ∀ y ∈ D, x < y → r x ≤ y := by
      intro x hx y hy hxy
      by_contra h
      push Not at h
      exact hy.2 (mem_biUnion hx.1 ⟨hxy, h⟩)
    intro x hx y hy hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw hw'
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [aux x hx y hy h, hw.2, hw'.1]
    · linarith [aux y hy x hx h, hw'.2, hw.1]
  refine ⟨T ∪ D, union_subset hTs sdiff_subset, hTc.union hD, ?_⟩
  intro x hx
  by_cases h : x ∈ ⋃ x ∈ s, Ioo x (r x)
  · rw [← hT] at h
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
    exact mem_biUnion (Or.inl hy) ⟨hxy.1.le, hxy.2⟩
  · exact mem_biUnion (Or.inr ⟨hx, h⟩) ⟨le_rfl, hr x hx⟩

/-- A disjoint finite subfamily catches at least a quarter of `s`. -/
lemma catch_quarter (ν : Measure ℝ) [IsFiniteMeasure ν] (s : Set ℝ) (r : ℝ → ℝ)
    (hr : ∀ x ∈ s, x < r x) :
    ∃ T : Finset ℝ, (T : Set ℝ) ⊆ s ∧ (T : Set ℝ).PairwiseDisjoint (fun x => Ico x (r x)) ∧
      ν (s \ ⋃ x ∈ T, Ico x (r x)) ≤ (3 / 4 : ℝ≥0∞) * ν s := by
  classical
  by_cases h0 : ν s = 0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  obtain ⟨T, hTs, hTc, hcov⟩ := countable_cover s r hr
  have hne : T.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    apply h0
    have : s = ∅ := by simpa using hcov
    simp [this]
  obtain ⟨e, he⟩ := hTc.exists_eq_range hne
  let A : ℕ → Finset ℝ := fun n => (Finset.range n).image e
  have hAs : ∀ n, ∀ x ∈ A n, x ∈ s := by
    intro n x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hTs (he ▸ mem_range_self i)
  have hmono : Monotone fun n => s ∩ ⋃ x ∈ A n, Ico x (r x) := by
    intro m n hmn
    refine inter_subset_inter_right _ (biUnion_subset_biUnion_left ?_)
    intro x hx
    exact Finset.image_subset_image (Finset.range_mono hmn) hx
  have hun : (⋃ n, s ∩ ⋃ x ∈ A n, Ico x (r x)) = s := by
    apply Subset.antisymm (iUnion_subset fun n => inter_subset_left)
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    rw [he] at hy
    obtain ⟨i, rfl⟩ := hy
    refine mem_iUnion.mpr ⟨i + 1, hx, mem_biUnion (?_ : e i ∈ A (i + 1)) hxy⟩
    exact Finset.mem_image_of_mem _ (by simp)
  have hsup := hmono.measure_iUnion (μ := ν)
  rw [hun] at hsup
  have hhalf : ν s / 2 < ν s := ENNReal.half_lt_self h0 (measure_ne_top _ _)
  rw [hsup] at hhalf
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hhalf
  rw [← hsup] at hn
  obtain ⟨B, C, hB, hC, dB, dC, hU⟩ := two_families r _ (A n) rfl (fun x hx => hr x (hAs n x hx))
  have hle : ν (s ∩ ⋃ x ∈ A n, Ico x (r x)) ≤
      ν (s ∩ ⋃ x ∈ B, Ico x (r x)) + ν (s ∩ ⋃ x ∈ C, Ico x (r x)) := by
    refine (measure_mono ?_).trans (measure_union_le _ _)
    rw [← inter_union_distrib_left]
    exact inter_subset_inter_right _ hU
  have fin : ∀ E : Finset ℝ, ν s / 4 ≤ ν (s ∩ ⋃ x ∈ E, Ico x (r x)) →
      ν (s \ ⋃ x ∈ E, Ico x (r x)) ≤ (3 / 4 : ℝ≥0∞) * ν s := by
    intro E hE
    have hm : MeasurableSet (⋃ x ∈ E, Ico x (r x)) :=
      E.measurableSet_biUnion fun _ _ => measurableSet_Ico
    have hsum := measure_inter_add_sdiff (μ := ν) s hm
    have f1 := measure_ne_top ν s
    have f2 := measure_ne_top ν (s ∩ ⋃ x ∈ E, Ico x (r x))
    have f3 := measure_ne_top ν (s \ ⋃ x ∈ E, Ico x (r x))
    generalize ν (s ∩ ⋃ x ∈ E, Ico x (r x)) = a at *
    generalize ν (s \ ⋃ x ∈ E, Ico x (r x)) = b at *
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)] at hE ⊢
    rw [← hsum] at hE ⊢
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_add f2 f3,
      ENNReal.toReal_ofNat] at hE ⊢
    linarith
  have hor : ν s / 4 ≤ ν (s ∩ ⋃ x ∈ B, Ico x (r x)) ∨
      ν s / 4 ≤ ν (s ∩ ⋃ x ∈ C, Ico x (r x)) := by
    by_contra h
    push Not at h
    have h2 := hn.trans_le (hle.trans (add_le_add h.1.le h.2.le))
    have : ν s / 4 + ν s / 4 = ν s / 2 := by
      have f1 := measure_ne_top ν s
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_add (by finiteness) (by finiteness)]
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
      ring
    rw [this] at h2
    exact lt_irrefl _ h2
  rcases hor with h | h
  · exact ⟨B, fun x hx => hAs n x (hB hx), dB, fin B h⟩
  · exact ⟨C, fun x hx => hAs n x (hC hx), dC, fin C h⟩

/-- The finite disjoint families built in the exhaustion. -/
def Good (s : Set ℝ) (f : ℝ → Set (Set ℝ)) (t : Finset (ℝ × ℝ)) : Prop :=
  (∀ p ∈ t, p.1 ∈ s ∧ Ico p.1 p.2 ∈ f p.1) ∧
    (t : Set (ℝ × ℝ)).PairwiseDisjoint (fun p => Ico p.1 p.2)

lemma step (ν : Measure ℝ) [IsFiniteMeasure ν] (s : Set ℝ) (f : ℝ → Set (Set ℝ))
    (hf : ∀ x ∈ s, ∀ ε > 0, ∃ y, x < y ∧ y ≤ x + ε ∧ Ico x y ∈ f x)
    (t : Finset (ℝ × ℝ)) (ht : Good s f t) :
    ∃ t' : Finset (ℝ × ℝ), t ⊆ t' ∧ Good s f t' ∧
      ν (s \ ⋃ p ∈ t', Ico p.1 p.2) ≤ (3 / 4 : ℝ≥0∞) * ν (s \ ⋃ p ∈ t, Ico p.1 p.2) := by
  classical
  let U := ⋃ p ∈ t, Ico p.1 p.2
  have h1 : ∀ x, ∃ y, x ∈ s \ U → x < y ∧ Ico x y ∈ f x ∧ Disjoint (Ico x y) U := by
    intro x
    by_cases hx : x ∈ s \ U
    swap
    · exact ⟨0, fun h => absurd h hx⟩
    have hmem : (⋂ p ∈ t, (Ico p.1 p.2)ᶜ) ∈ 𝓝[≥] x := by
      rw [Filter.biInter_finset_mem]
      intro p hp
      have hxp : x ∉ Ico p.1 p.2 := fun h => hx.2 (mem_biUnion hp h)
      rcases lt_or_ge x p.1 with h | h
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with w hw hw'
        exact absurd hw'.1 (not_le.mpr hw)
      · have h2 : p.2 ≤ x := by
          by_contra h3
          exact hxp ⟨h, not_le.mp h3⟩
        filter_upwards [self_mem_nhdsWithin] with w hw hw'
        exact absurd (hw'.2.trans_le (h2.trans hw)) (lt_irrefl _)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hmem
    obtain ⟨y, hxy, hy, hyf⟩ := hf x hx.1 (u - x) (sub_pos.mpr hu)
    refine ⟨y, fun _ => ⟨hxy, hyf, ?_⟩⟩
    rw [Set.disjoint_left]
    intro w hw hwU
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.mp hwU
    have := hsub ⟨hw.1, hw.2.trans_le (by linarith)⟩
    exact (mem_iInter₂.mp this p hp) hwp
  choose r hr using h1
  obtain ⟨T, hTs, hTd, hTm⟩ := catch_quarter ν (s \ U) r (fun x hx => (hr x hx).1)
  refine ⟨t ∪ T.image (fun x => (x, r x)), Finset.subset_union_left, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ht.1 p hp
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨(hTs hx).1, (hr x (hTs hx)).2.1⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    refine ⟨ht.2, ?_, ?_⟩
    · intro p hp q hq hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact hTd hx hy (fun h => hne (by rw [h]))
    · intro p hp q hq _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact ((hr x (hTs hx)).2.2.symm).mono_left
        (subset_biUnion_of_mem (u := fun p : ℝ × ℝ => Ico p.1 p.2) hp)
  · refine (measure_mono ?_).trans hTm
    intro x hx
    refine ⟨⟨hx.1, fun h => hx.2 ?_⟩, fun h => hx.2 ?_⟩
    · obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp h
      exact mem_biUnion (Finset.mem_union_left _ hp : p ∈ t ∪ T.image (fun x => (x, r x))) hxp
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨(y, r y),
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy), hxy⟩

/-- Vitali covering for right half-open intervals and an arbitrary finite measure. -/
lemma covering (ν : Measure ℝ) [IsFiniteMeasure ν] (s : Set ℝ) (f : ℝ → Set (Set ℝ))
    (hf : ∀ x ∈ s, ∀ ε > 0, ∃ y, x < y ∧ y ≤ x + ε ∧ Ico x y ∈ f x) :
    ∃ t : Set (ℝ × ℝ), (∀ p ∈ t, p.1 ∈ s ∧ Ico p.1 p.2 ∈ f p.1) ∧
      t.PairwiseDisjoint (fun p => Ico p.1 p.2) ∧ ν (s \ ⋃ p ∈ t, Ico p.1 p.2) = 0 := by
  classical
  choose! g hg using step ν s f hf
  let u : ℕ → Finset (ℝ × ℝ) := fun n => g^[n] ∅
  have us : ∀ n, u (n + 1) = g (u n) := fun n => Function.iterate_succ_apply' g n ∅
  have uG : ∀ n, Good s f (u n) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [u], by simp [u]⟩
    | succ n ih => rw [us]; exact (hg _ ih).2.1
  have umono : Monotone u := monotone_nat_of_le_succ fun n => by
    rw [us]; exact (hg _ (uG n)).1
  have um : ∀ n, ν (s \ ⋃ p ∈ u n, Ico p.1 p.2) ≤ (3 / 4 : ℝ≥0∞) ^ n * ν s := by
    intro n
    induction n with
    | zero => simpa using measure_mono sdiff_subset
    | succ n ih =>
      rw [us, pow_succ', mul_assoc]
      exact (hg _ (uG n)).2.2.trans (mul_le_mul_right ih _)
  refine ⟨⋃ n, (u n : Set (ℝ × ℝ)), ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    exact (uG n).1 p hn
  · intro p hp q hq hne
    obtain ⟨n, hn⟩ := mem_iUnion.mp hp
    obtain ⟨m, hm⟩ := mem_iUnion.mp hq
    exact (uG (max n m)).2 (umono (le_max_left n m) hn) (umono (le_max_right n m) hm) hne
  · have hlim : Tendsto (fun n : ℕ => (3 / 4 : ℝ≥0∞) ^ n * ν s) atTop (𝓝 0) := by
      have h34 : (3 / 4 : ℝ≥0∞) < 1 := by
        rw [ENNReal.div_lt_iff (by simp) (by simp)]
        norm_num
      have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h34)
        (Or.inr (measure_ne_top ν s))
      simpa using this
    refine le_antisymm (ge_of_tendsto' hlim fun n => ?_) bot_le
    refine (measure_mono ?_).trans (um n)
    refine sdiff_subset_sdiff_right ?_
    exact biUnion_subset_biUnion_left (subset_iUnion (fun n => (u n : Set (ℝ × ℝ))) n)

/-- The right half-open intervals form a Vitali family for every s-finite measure. -/
def fam (μ : Measure ℝ) [SFinite μ] : VitaliFamily μ where
  setsAt x := {a | ∃ y, x < y ∧ a = Ico x y}
  measurableSet := by
    rintro x a ⟨y, _, rfl⟩
    exact measurableSet_Ico
  nonempty_interior := by
    rintro x a ⟨y, hy, rfl⟩
    rw [interior_Ico]
    exact nonempty_Ioo.mpr hy
  nontrivial := by
    intro x ε hε
    refine ⟨Ico x (x + ε), ⟨x + ε, by linarith, rfl⟩, ?_⟩
    rw [Real.closedBall_eq_Icc]
    intro w hw
    exact ⟨by linarith [hw.1], hw.2.le⟩
  covering := by
    intro s f hfs hf
    obtain ⟨ν, hν, hac, -⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
    obtain ⟨t, h1, h2, h3⟩ := covering ν s f (by
      intro x hx ε hε
      obtain ⟨a, ha, hsub⟩ := hf x hx (ε / 2) (by linarith)
      obtain ⟨y, hy, rfl⟩ := hfs x hx ha
      refine ⟨y, hy, ?_, ha⟩
      by_contra h
      push Not at h
      have : x + ε ∈ Metric.closedBall x (ε / 2) := hsub ⟨by linarith, h⟩
      rw [Real.closedBall_eq_Icc] at this
      linarith [this.2])
    refine ⟨(fun p : ℝ × ℝ => (p.1, Ico p.1 p.2)) '' t, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact (h1 p hp).1
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hne
      exact h2 hp hq (fun h => hne (by rw [h]))
    · rintro _ ⟨p, hp, rfl⟩
      exact (h1 p hp).2
    · rw [biUnion_image]
      exact hac h3

lemma tendsto_fam (μ : Measure ℝ) [SFinite μ] (x : ℝ) :
    Tendsto (fun h : ℝ => Ico x (x + h)) (𝓝[>] 0) ((fam μ).filterAt x) := by
  rw [VitaliFamily.tendsto_filterAt_iff]
  constructor
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact ⟨x + h, by linarith [mem_Ioi.mp hh], rfl⟩
  · intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hε] with h hh
    rw [Real.closedBall_eq_Icc]
    intro w hw
    exact ⟨by linarith [hw.1], by linarith [hw.2, hh.2]⟩

end OMA.P_mo_231237_c2

open MeasureTheory Filter Set Topology OMA.P_mo_231237_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_231237_c2.main := by
  intro F G hF hG _
  filter_upwards [(fam G).ae_tendsto_rnDeriv F, (fam G).ae_eventually_measure_pos] with x hx hpos
  refine ⟨fun h hh => ?_, hx.comp (tendsto_fam G x)⟩
  obtain ⟨k, hk, hk'⟩ := (((tendsto_fam G x).eventually hpos).and (Ioo_mem_nhdsGT hh)).exists
  exact hk.trans_le (measure_mono (Ico_subset_Ico_right (by linarith [hk'.2])))
