import OMAStatements.S_mo_470520_c2

namespace OMA.P_mo_470520_c2

open Filter Topology MeasureTheory OMA.S_mo_470520_c2

theorem lowerSigma_singleton {P : Type} [PartialOrder P] [Countable P] (p : P) :
    @MeasurableSet P (lowerSigma P) {p} := by
  let _ := lowerSigma P
  have hI : ∀ q : P, MeasurableSet (Set.Iic q) := fun q =>
    MeasurableSpace.measurableSet_generateFrom ⟨q, rfl⟩
  have : ({p} : Set P) = Set.Iic p \ ⋃ q ∈ {q : P | q < p}, Set.Iic q := by
    ext x
    simp only [Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Iic, Set.mem_iUnion, Set.mem_ofPred_eq,
      not_exists]
    constructor
    · rintro rfl
      exact ⟨le_rfl, fun q hq h => absurd hq (not_lt_of_ge h)⟩
    · rintro ⟨h1, h2⟩
      by_contra hne
      exact h2 x (lt_of_le_of_ne h1 hne) le_rfl
  rw [this]
  exact (hI p).diff (MeasurableSet.biUnion (Set.to_countable _) fun q _ => hI q)

/-- `f` is a CDF iff it is given by nonnegative weights with sum one. -/
theorem isCdf_iff {P : Type} [PartialOrder P] [Countable P] (f : P → ℝ) :
    IsCdf f ↔ ∃ m : P → ℝ, (∀ p, 0 ≤ m p) ∧ HasSum m 1 ∧
      ∀ p, HasSum ((Set.Iic p).indicator m) (f p) := by
  let _ := lowerSigma P
  have : MeasurableSingletonClass P := ⟨lowerSigma_singleton⟩
  constructor
  · rintro ⟨μ, hμ, hf⟩
    have key : ∀ s : Set P, HasSum (s.indicator fun p => (μ {p}).toReal) (μ s).toReal := by
      intro s
      have h1 := μ.tsum_indicator_apply_singleton s (Set.to_countable s).measurableSet
      have h2 := ENNReal.hasSum_toReal (f := s.indicator fun x => μ {x})
        (by rw [h1]; exact measure_ne_top _ _)
      rw [← ENNReal.tsum_toReal_eq, h1] at h2
      · convert h2 using 1
        ext x
        by_cases hx : x ∈ s <;> simp [hx]
      · intro x
        by_cases hx : x ∈ s <;> simp [hx]
    refine ⟨fun p => (μ {p}).toReal, fun p => ENNReal.toReal_nonneg, ?_, fun p => ?_⟩
    · simpa using key Set.univ
    · rw [← hf p]; exact key _
  · rintro ⟨m, h0, h1, hf⟩
    have hs : HasSum (fun p => ENNReal.ofReal (m p)) 1 := by
      have := ENNReal.ofReal_tsum_of_nonneg h0 h1.summable
      rw [h1.tsum_eq, ENNReal.ofReal_one] at this
      rw [this]
      exact ENNReal.summable.hasSum
    let ν : PMF P := ⟨_, hs⟩
    refine ⟨ν.toMeasure, inferInstance, fun p => ?_⟩
    rw [PMF.toMeasure_apply _ (Set.to_countable _).measurableSet]
    have h2 : ∀ x, 0 ≤ (Set.Iic p).indicator m x := fun x =>
      Set.indicator_nonneg (fun x _ => h0 x) x
    have h3 := ENNReal.ofReal_tsum_of_nonneg h2 (hf p).summable
    rw [(hf p).tsum_eq] at h3
    have h4 : (fun x => (Set.Iic p).indicator ν x) =
        fun x => ENNReal.ofReal ((Set.Iic p).indicator m x) := by
      ext x
      by_cases hx : x ∈ Set.Iic p
      · simp only [Set.indicator_of_mem hx]; rfl
      · simp only [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    rw [h4, ← h3, ENNReal.toReal_ofReal]
    exact (hf p).nonneg h2

/-- Möbius inversion for inclusion-exclusion combinations. -/
theorem hasSum_inclExcl {P : Type} [Lattice P] (f g : P → ℝ) (C : Set P)
    (hC : ∀ a ∈ C, ∀ b ∈ C, a ⊓ b ∈ C)
    (hf : ∀ x ∈ C, HasSum ((Set.Iic x).indicator g) (f x))
    (F : Finset P) (p : P) (hp : p ∈ C) (hF : ∀ q ∈ F, q ∈ C) :
    HasSum ({r | r ≤ p ∧ ∀ q ∈ F, ¬ r ≤ q}.indicator g) (inclExcl f F p) := by
  classical
  have h1 : ∀ T ∈ F.powerset, HasSum (fun r => (-1 : ℝ) ^ T.card *
      (Set.Iic ((insert p T).inf' (Finset.insert_nonempty p T) id)).indicator g r)
      ((-1 : ℝ) ^ T.card * f ((insert p T).inf' (Finset.insert_nonempty p T) id)) := by
    intro T hT
    refine (hf _ ?_).mul_left _
    refine Finset.inf'_mem C (fun a ha b hb => hC a ha b hb) _ _ _ ?_
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hp
    · exact hF _ (Finset.mem_powerset.1 hT hi)
  have h2 := hasSum_sum h1
  have h3 : inclExcl f F p = ∑ T ∈ F.powerset, (-1 : ℝ) ^ T.card *
      f ((insert p T).inf' (Finset.insert_nonempty p T) id) := by
    unfold inclExcl
    refine Finset.sum_congr rfl fun T _ => ?_
    congr!
  rw [h3]
  convert h2 using 1
  ext r
  have hmem : ∀ T : Finset P, r ∈ Set.Iic ((insert p T).inf' (Finset.insert_nonempty p T) id) ↔
      r ≤ p ∧ ∀ q ∈ T, r ≤ q := by
    intro T; simp
  by_cases hr : r ≤ p
  · have h4 : ∀ T ∈ F.powerset, (-1 : ℝ) ^ T.card *
        (Set.Iic ((insert p T).inf' (Finset.insert_nonempty p T) id)).indicator g r =
        if T ⊆ F.filter (r ≤ ·) then (-1 : ℝ) ^ T.card * g r else 0 := by
      intro T hT
      have h5 : T ⊆ F.filter (r ≤ ·) ↔ ∀ q ∈ T, r ≤ q := by
        constructor
        · intro h q hq; exact (Finset.mem_filter.1 (h hq)).2
        · intro h q hq; exact Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hT hq, h q hq⟩
      by_cases h6 : ∀ q ∈ T, r ≤ q
      · rw [if_pos (h5.2 h6), Set.indicator_of_mem ((hmem T).2 ⟨hr, h6⟩)]
      · rw [if_neg (fun h => h6 (h5.1 h)),
          Set.indicator_of_notMem (fun h => h6 ((hmem T).1 h).2), mul_zero]
    rw [Finset.sum_congr rfl h4, ← Finset.sum_filter]
    have h7 : F.powerset.filter (· ⊆ F.filter (r ≤ ·)) = (F.filter (r ≤ ·)).powerset := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
    rw [h7, ← Finset.sum_mul]
    have h8 : ∑ T ∈ (F.filter (r ≤ ·)).powerset, (-1 : ℝ) ^ T.card =
        if F.filter (r ≤ ·) = ∅ then 1 else 0 := by
      have := Finset.sum_powerset_neg_one_pow_card (x := F.filter (r ≤ ·))
      exact_mod_cast this
    rw [h8]
    by_cases h9 : F.filter (r ≤ ·) = ∅
    · rw [if_pos h9, one_mul, Set.indicator_of_mem]
      exact ⟨hr, fun q hq h => by
        have : q ∈ F.filter (r ≤ ·) := Finset.mem_filter.2 ⟨hq, h⟩
        rw [h9] at this; simp at this⟩
    · rw [if_neg h9, zero_mul, Set.indicator_of_notMem]
      rintro ⟨_, h⟩
      exact h9 (Finset.filter_eq_empty_iff.2 fun q hq => h q hq)
  · rw [Set.indicator_of_notMem (fun h => hr h.1)]
    symm
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [Set.indicator_of_notMem (fun h => hr ((hmem T).1 h).1), mul_zero]

/-- Möbius inversion on a finite set. -/
theorem exists_weights {P : Type} [PartialOrder P] (f : P → ℝ) (n : ℕ) :
    ∀ G : Finset P, G.card = n → ∃ g : P → ℝ, (∀ r, r ∉ G → g r = 0) ∧
      ∀ x ∈ G, HasSum ((Set.Iic x).indicator g) (f x) := by
  classical
  induction n with
  | zero =>
    intro G hG
    rw [Finset.card_eq_zero] at hG
    subst hG
    exact ⟨0, fun _ _ => rfl, by simp⟩
  | succ n ih =>
    intro G hG
    obtain ⟨x, hx⟩ := G.exists_maximal (Finset.card_pos.1 (by omega))
    obtain ⟨g, hg0, hg⟩ := ih (G.erase x) (by rw [Finset.card_erase_of_mem hx.1]; omega)
    have hgx : g x = 0 := hg0 x (by simp)
    have hsum : Summable ((Set.Iic x).indicator g) := by
      refine summable_of_ne_finset_zero (s := G.erase x) fun r hr => ?_
      rw [Set.indicator_apply, hg0 r hr, ite_self]
    refine ⟨Function.update g x (f x - ∑' r, (Set.Iic x).indicator g r), ?_, ?_⟩
    · intro r hr
      have hne : r ≠ x := fun h => hr (h ▸ hx.1)
      rw [Function.update_of_ne hne]
      exact hg0 r (fun h => hr (Finset.mem_of_mem_erase h))
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        have h1 := hsum.hasSum.update y (f y - ∑' r, (Set.Iic y).indicator g r)
        rw [Set.indicator_of_mem (Set.mem_Iic.2 le_rfl), hgx] at h1
        have e1 : (Set.Iic y).indicator
            (Function.update g y (f y - ∑' r, (Set.Iic y).indicator g r)) =
            Function.update ((Set.Iic y).indicator g) y
              (f y - ∑' r, (Set.Iic y).indicator g r) := by
          ext r
          by_cases hr : r = y
          · subst hr; simp
          · simp [Function.update_of_ne hr, Set.indicator_apply]
        rw [e1]
        rwa [sub_zero, sub_add_cancel] at h1
      · convert hg y (Finset.mem_erase.2 ⟨hyx, hy⟩) using 1
        ext r
        by_cases hr : r = x
        · subst hr
          have : r ∉ Set.Iic y := fun h => hyx (le_antisymm (hx.2 hy h) h)
          simp [this]
        · simp [Function.update_of_ne hr, Set.indicator_apply]

theorem exists_closed {P : Type} [Lattice P] (S : Finset P) :
    ∃ G : Finset P, S ⊆ G ∧ ∀ a ∈ G, ∀ b ∈ G, a ⊓ b ∈ G := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | insert x S _ ih =>
    obtain ⟨G, h1, h2⟩ := ih
    refine ⟨insert x (G ∪ G.image (x ⊓ ·)), ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · simp
      · simp [h1 hy]
    · have hx : ∀ b ∈ G, x ⊓ b ∈ insert x (G ∪ G.image (x ⊓ ·)) := fun b hb =>
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb))
      intro a ha b hb
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image] at ha hb
      rcases ha with rfl | ha | ⟨a, ha, rfl⟩ <;> rcases hb with rfl | hb | ⟨b, hb, rfl⟩
      · simp
      · exact hx b hb
      · rw [← inf_assoc, inf_idem]; exact hx b hb
      · rw [inf_comm]; exact hx a ha
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (h2 a ha b hb))
      · rw [inf_left_comm]; exact hx _ (h2 a ha b hb)
      · rw [inf_comm, ← inf_assoc, inf_idem]; exact hx a ha
      · rw [inf_assoc]; exact hx _ (h2 a ha b hb)
      · rw [← inf_inf_distrib_left]; exact hx _ (h2 a ha b hb)

/-- The condition of part 2 on nonnegativity. -/
def Pos {P : Type} [Lattice P] (f : P → ℝ) : Prop :=
  ∀ (p : P) (F : Finset P), (∀ q ∈ F, q < p) → 0 ≤ inclExcl f F p

theorem pos_bdd {P : Type} [Lattice P] {f : P → ℝ} (h : Pos f) (p : P) :
    BddBelow (Set.range fun F : {F : Finset P // ∀ q ∈ F, q < p} => inclExcl f F.1 p) :=
  ⟨0, by rintro _ ⟨F, rfl⟩; exact h p F.1 F.2⟩

theorem pointMass_nonneg {P : Type} [Lattice P] {f : P → ℝ} (h : Pos f) (p : P) :
    0 ≤ pointMass f p :=
  have : Nonempty {F : Finset P // ∀ q ∈ F, q < p} := ⟨⟨∅, by simp⟩⟩
  le_ciInf fun F => h p F.1 F.2

/-- Weights on a finite set closed under meets dominate the point masses. -/
theorem weights_ge {P : Type} [Lattice P] {f : P → ℝ} (h : Pos f) (G : Finset P)
    (hG : ∀ a ∈ G, ∀ b ∈ G, a ⊓ b ∈ G) (g : P → ℝ) (hg0 : ∀ r, r ∉ G → g r = 0)
    (hg : ∀ x ∈ G, HasSum ((Set.Iic x).indicator g) (f x)) :
    (∀ r, 0 ≤ g r) ∧ ∀ r ∈ G, pointMass f r ≤ g r := by
  classical
  have key : ∀ q ∈ G, inclExcl f (G.filter (· < q)) q = g q := by
    intro q hq
    have h1 := hasSum_inclExcl f g G hG hg (G.filter (· < q)) q hq
      (fun r hr => (Finset.mem_filter.1 hr).1)
    refine h1.unique ?_
    have h2 : {r | r ≤ q ∧ ∀ s ∈ G.filter (· < q), ¬ r ≤ s}.indicator g =
        fun r => if r = q then g q else 0 := by
      ext r
      by_cases hrq : r = q
      · subst hrq
        rw [if_pos rfl, Set.indicator_of_mem]
        exact ⟨le_rfl, fun s hs => not_le_of_gt (Finset.mem_filter.1 hs).2⟩
      · rw [if_neg hrq]
        by_cases hrG : r ∈ G
        · rw [Set.indicator_of_notMem]
          rintro ⟨h3, h4⟩
          exact h4 r (Finset.mem_filter.2 ⟨hrG, lt_of_le_of_ne h3 hrq⟩) le_rfl
        · rw [Set.indicator_apply, hg0 r hrG, ite_self]
    rw [h2]
    exact hasSum_ite_eq q (g q)
  constructor
  · intro r
    by_cases hr : r ∈ G
    · rw [← key r hr]; exact h r _ fun q hq => (Finset.mem_filter.1 hq).2
    · rw [hg0 r hr]
  · intro r hr
    rw [← key r hr]
    exact ciInf_le (pos_bdd h r) ⟨G.filter (· < r), fun q hq => (Finset.mem_filter.1 hq).2⟩

theorem isCdf_of_pos {P : Type} [Lattice P] [Countable P] {f : P → ℝ} (h1 : ∀ p, f p ≤ 1)
    (h : Pos f) (hs : HasSum (pointMass f) 1) : IsCdf f := by
  classical
  refine (isCdf_iff f).2 ⟨pointMass f, pointMass_nonneg h, hs, fun p => ?_⟩
  have hA : Summable ((Set.Iic p).indicator (pointMass f)) := hs.summable.indicator _
  have hB : Summable ((Set.Iic p)ᶜ.indicator (pointMass f)) := hs.summable.indicator _
  have hAB : ∑' r, (Set.Iic p).indicator (pointMass f) r +
      ∑' r, (Set.Iic p)ᶜ.indicator (pointMass f) r = 1 := by
    rw [← hA.tsum_add hB, ← hs.tsum_eq]
    congr 1; ext r
    exact congrFun (Set.indicator_self_add_compl (Set.Iic p) (pointMass f)) r
  have key : ∀ G0 : Finset P, ∑ r ∈ G0, (Set.Iic p).indicator (pointMass f) r ≤ f p ∧
      ∑ r ∈ G0, (Set.Iic p)ᶜ.indicator (pointMass f) r ≤ 1 - f p := by
    intro G0
    let t := (insert p G0).sup' (Finset.insert_nonempty p G0) id
    have ht : ∀ r ∈ insert p G0, r ≤ t := fun r hr => Finset.le_sup' id hr
    obtain ⟨G, hG1, hG2⟩ := exists_closed (insert t (insert p G0))
    obtain ⟨g, hg0, hg⟩ := exists_weights f _ G rfl
    obtain ⟨hpos, hge⟩ := weights_ge h G hG2 g hg0 hg
    have hpG : p ∈ G := hG1 (by simp)
    have htG : t ∈ G := hG1 (by simp)
    have hG0 : ∀ r ∈ G0, r ∈ G := fun r hr => hG1 (by simp [hr])
    have e1 := hg p hpG
    have e2 := (hg t htG).sub e1
    constructor
    · refine le_trans (Finset.sum_le_sum fun r hr => ?_)
        (sum_le_hasSum G0 (fun r _ => Set.indicator_nonneg (fun r _ => hpos r) r) e1)
      exact Set.indicator_le_indicator (hge r (hG0 r hr))
    · have hpt : p ≤ t := ht p (by simp)
      have e3 : ∀ r, (Set.Iic t).indicator g r - (Set.Iic p).indicator g r =
          (Set.Iic t \ Set.Iic p).indicator g r := by
        intro r
        by_cases a1 : r ≤ p
        · simp [Set.indicator_apply, a1, a1.trans hpt]
        · simp [Set.indicator_apply, a1]
      simp only [e3] at e2
      refine le_trans (le_trans (Finset.sum_le_sum fun r hr => ?_)
        (sum_le_hasSum G0 (fun r _ => Set.indicator_nonneg (fun r _ => hpos r) r) e2))
        (sub_le_sub_right (h1 t) _)
      have hrt : r ≤ t := ht r (by simp [hr])
      by_cases a1 : r ≤ p
      · simp [Set.indicator_apply, a1]
      · simp only [Set.indicator_apply, Set.mem_compl_iff, Set.mem_Iic, a1, not_false_eq_true,
          if_true, Set.mem_sdiff, hrt, and_self]
        exact hge r (hG0 r hr)
  have k1 := hasSum_le_of_sum_le hA.hasSum fun s => (key s).1
  have k2 := hasSum_le_of_sum_le hB.hasSum fun s => (key s).2
  have : f p = ∑' r, (Set.Iic p).indicator (pointMass f) r := by linarith
  rw [this]
  exact hA.hasSum

theorem pos_of_isCdf {P : Type} [Lattice P] [Countable P] {f : P → ℝ} (hc : IsCdf f) :
    (∀ p, f p ≤ 1) ∧ Pos f ∧ HasSum (pointMass f) 1 := by
  classical
  obtain ⟨m, h0, h1, hf⟩ := (isCdf_iff f).1 hc
  have hD : ∀ (p : P) (F : Finset P), HasSum ({r | r ≤ p ∧ ∀ q ∈ F, ¬ r ≤ q}.indicator m)
      (inclExcl f F p) := fun p F =>
    hasSum_inclExcl f m Set.univ (by simp) (fun x _ => hf x) F p trivial (by simp)
  have hpos : Pos f := fun p F _ => (hD p F).nonneg fun r => Set.indicator_nonneg (fun r _ => h0 r) r
  refine ⟨fun p => ?_, hpos, ?_⟩
  · exact hasSum_le (fun r => Set.indicator_le_self' (fun r _ => h0 r) r) (hf p) h1
  · have : pointMass f = m := by
      ext p
      have : Nonempty {F : Finset P // ∀ q ∈ F, q < p} := ⟨⟨∅, by simp⟩⟩
      apply le_antisymm
      · have hI : Summable ((Set.Iio p).indicator m) := h1.summable.indicator _
        have e1 : f p = m p + ∑' r, (Set.Iio p).indicator m r := by
          refine (hf p).unique ?_
          convert (hasSum_ite_eq p (m p)).add hI.hasSum using 1
          ext r
          by_cases hr : r = p
          · subst hr; simp
          · simp [Set.indicator_apply, hr, le_iff_lt_or_eq]
        have e2 : ∑' r, (Set.Iio p).indicator m r ≤ f p - pointMass f p := by
          refine hasSum_le_of_sum_le hI.hasSum fun s => ?_
          have e3 := (hf p).sub (hD p (s.filter (· < p)))
          have e4 : pointMass f p ≤ inclExcl f (s.filter (· < p)) p :=
            ciInf_le (pos_bdd hpos p) ⟨s.filter (· < p), fun q hq => (Finset.mem_filter.1 hq).2⟩
          have e5 : ∀ r, 0 ≤ (Set.Iic p).indicator m r -
              {r | r ≤ p ∧ ∀ q ∈ s.filter (· < p), ¬ r ≤ q}.indicator m r := by
            intro r
            rw [sub_nonneg]
            exact Set.indicator_le_indicator_of_subset (fun x hx => hx.1) h0 r
          have e6 := sum_le_hasSum s (fun r _ => e5 r) e3
          refine le_trans (le_trans (Finset.sum_le_sum fun r hr => ?_) e6) (by linarith)
          by_cases hrp : r < p
          · rw [Set.indicator_of_mem (Set.mem_Iio.2 hrp), Set.indicator_of_mem (Set.mem_Iic.2 hrp.le),
              Set.indicator_of_notMem, sub_zero]
            rintro ⟨_, h⟩
            exact h r (Finset.mem_filter.2 ⟨hr, hrp⟩) le_rfl
          · rw [Set.indicator_of_notMem (show r ∉ Set.Iio p from hrp)]
            exact e5 r
        linarith
      · refine le_ciInf fun F => ?_
        have := le_hasSum (hD p F.1) p fun r _ => Set.indicator_nonneg (fun r _ => h0 r) r
        rwa [Set.indicator_of_mem] at this
        exact ⟨le_rfl, fun q hq => not_le_of_gt (F.2 q hq)⟩
    rw [this]; exact h1

theorem pointMass_eq_covers {P : Type} [Lattice P] {f : P → ℝ} (h : Pos f)
    (hfin : ∀ p : P, {q : P | q ⋖ p}.Finite)
    (hcov : ∀ p q : P, q < p → ∃ c, q ≤ c ∧ c ⋖ p) (p : P) :
    pointMass f p = inclExcl f (hfin p).toFinset p := by
  classical
  have : Nonempty {F : Finset P // ∀ q ∈ F, q < p} := ⟨⟨∅, by simp⟩⟩
  apply le_antisymm
  · exact ciInf_le (pos_bdd h p) ⟨(hfin p).toFinset, fun q hq => ((hfin p).mem_toFinset.1 hq).lt⟩
  · refine le_ciInf fun F => ?_
    obtain ⟨G, hG1, hG2⟩ := exists_closed (insert p (F.1 ∪ (hfin p).toFinset))
    obtain ⟨g, hg0, hg⟩ := exists_weights f _ G rfl
    obtain ⟨hpos, -⟩ := weights_ge h G hG2 g hg0 hg
    have hpG : p ∈ G := hG1 (by simp)
    have a1 := hasSum_inclExcl f g G hG2 hg (hfin p).toFinset p hpG
      (fun q hq => hG1 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hq)))
    have a2 := hasSum_inclExcl f g G hG2 hg F.1 p hpG
      (fun q hq => hG1 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hq)))
    refine hasSum_le (Set.indicator_le_indicator_of_subset ?_ hpos) a1 a2
    rintro r ⟨hr, hr2⟩
    refine ⟨hr, fun q hq hrq => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := hcov p q (F.2 q hq)
    exact hr2 c ((hfin p).mem_toFinset.2 hc2) (hrq.trans hc1)

/-- An upper set that is bounded below and whose indicator is a CDF has a least element. -/
theorem least_of_forall {P : Type} [Lattice P] [Countable P]
    (H : ∀ f : P → ℝ, CdfLike f → IsCdf f) (U : Set P) (hU : IsUpperSet U) (hne : U.Nonempty)
    (z : P) (hz : ∀ u ∈ U, z ≤ u) : ∃ r ∈ U, ∀ u ∈ U, r ≤ u := by
  classical
  have hlike : CdfLike (U.indicator (1 : P → ℝ)) := by
    refine ⟨fun p => ?_, fun a b hab => ?_, fun p hp hall => ?_, fun p hp hall => ?_⟩
    · by_cases hp : p ∈ U <;> simp [hp]
    · by_cases ha : a ∈ U
      · simp [ha, hU hab ha]
      · by_cases hb : b ∈ U <;> simp [ha, hb]
    · obtain ⟨u, hu⟩ := hne
      have : u ∈ ⋃ n, Set.Iic (p n) := by rw [hall]; trivial
      obtain ⟨N, hN⟩ := Set.mem_iUnion.1 this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : u ≤ p n := hp hn hN
      simp [hU this hu]
    · have : ∃ N, p N ∉ U := by
        by_contra hcon
        push Not at hcon
        have : z ∈ ⋂ n, Set.Iic (p n) := Set.mem_iInter.2 fun n => hz _ (hcon n)
        rw [hall] at this
        exact this
      obtain ⟨N, hN⟩ := this
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 : p n ≤ p N := hp hn (Set.mem_Iic.2 le_rfl)
      have : p n ∉ U := fun h => hN (hU h1 h)
      simp [this]
  obtain ⟨m, h0, h1, hf⟩ := (isCdf_iff _).1 (H _ hlike)
  by_contra hcon
  push Not at hcon
  have hz0 : ∀ r, m r = 0 := by
    intro r
    by_cases hr : r ∈ U
    · obtain ⟨u, hu, hru⟩ := hcon r hr
      have h2 := hf u
      rw [Set.indicator_of_mem hu, Pi.one_apply] at h2
      have h3 := h1.sub h2
      rw [sub_self] at h3
      have h4 := le_hasSum h3 r fun s _ => sub_nonneg.2
        (Set.indicator_le_self' (fun s _ => h0 s) s)
      rw [Set.indicator_of_notMem (show r ∉ Set.Iic u from hru), sub_zero] at h4
      exact le_antisymm h4 (h0 r)
    · have h2 := hf r
      rw [Set.indicator_of_notMem hr] at h2
      have h4 := le_hasSum h2 r fun s _ => Set.indicator_nonneg (fun s _ => h0 s) s
      rw [Set.indicator_of_mem (Set.mem_Iic.2 le_rfl)] at h4
      exact le_antisymm h4 (h0 r)
  have : m = fun _ => 0 := funext hz0
  rw [this] at h1
  exact zero_ne_one (hasSum_zero.unique h1)

theorem volume_aux (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    volume (Set.Ioo (0 : ℝ) 1 ∩ Set.Iic x) = ENNReal.ofReal x := by
  apply le_antisymm
  · refine (measure_mono (t := Set.Ioc 0 x) fun u hu => ⟨hu.1.1, hu.2⟩).trans ?_
    simp
  · refine le_trans ?_ (measure_mono (s := Set.Ioo 0 x)
      fun u hu => ⟨⟨hu.1, hu.2.trans_le h1⟩, hu.2.le⟩)
    simp

/-- The quantile transform. -/
theorem isCdf_of_chain {P : Type} [Lattice P] [Countable P] [Nonempty P]
    (htot : ∀ a b : P, a ≤ b ∨ b ≤ a) (hwf : ∀ p : P, (Set.Ici p).IsWF) (f : P → ℝ)
    (hf : CdfLike f) : IsCdf f := by
  classical
  have hlow : ∀ u : Set.Ioo (0 : ℝ) 1, ∃ q : P, ∀ p, u.1 ≤ f p → q ≤ p := by
    intro u
    by_cases hbot : ∃ b : P, ∀ p, b ≤ p
    · obtain ⟨b, hb⟩ := hbot
      exact ⟨b, fun p _ => hb p⟩
    · push Not at hbot
      have : IsCodirectedOrder P := inferInstance
      obtain ⟨s, hs1, hs2⟩ := exists_seq_antitone_tendsto_atTop_atBot P
      have h1 := hf.to_zero s (fun a b hab => Set.Iic_subset_Iic.2 (hs1 hab)) (by
        rw [Set.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨y, hy⟩ := hbot x
        obtain ⟨n, hn⟩ := (hs2.eventually (eventually_le_atBot y)).exists
        exact hy ((Set.mem_iInter.1 hx n).trans hn))
      obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds u.2.1)).exists
      refine ⟨s n, fun p hp => ?_⟩
      rcases htot (s n) p with h | h
      · exact h
      · exact absurd (hp.trans (hf.mono h)) (not_le_of_gt hn)
  have hex : ∀ u : Set.Ioo (0 : ℝ) 1, ∃ p, u.1 ≤ f p := by
    intro u
    obtain ⟨s, hs1, hs2⟩ := exists_seq_monotone_tendsto_atTop_atTop P
    have h1 := hf.to_one s (fun a b hab => Set.Iic_subset_Iic.2 (hs1 hab)) (by
      rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨n, hn⟩ := (hs2.eventually (eventually_ge_atTop x)).exists
      exact Set.mem_iUnion.2 ⟨n, hn⟩)
    obtain ⟨n, hn⟩ := (h1.eventually (lt_mem_nhds u.2.2)).exists
    exact ⟨s n, hn.le⟩
  have hT : ∀ u : Set.Ioo (0 : ℝ) 1, ∃ t : P, ∀ p, t ≤ p ↔ u.1 ≤ f p := by
    intro u
    obtain ⟨q, hq⟩ := hlow u
    have hw : {p | u.1 ≤ f p}.IsWF := (hwf q).mono fun p hp => hq p hp
    rw [Set.isWF_iff_no_descending_seq] at hw
    by_contra hcon
    push Not at hcon
    have step : ∀ t : {p | u.1 ≤ f p}, ∃ t' : {p | u.1 ≤ f p}, t'.1 < t.1 := by
      intro t
      obtain ⟨p, hp⟩ := hcon t.1
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (t.2.trans (hf.mono h1)) (not_le_of_gt h2)
      · rcases htot t.1 p with h | h
        · exact absurd h h1
        · exact ⟨⟨p, h2⟩, lt_of_le_of_ne h fun e => h1 e.ge⟩
    choose next hnext using step
    obtain ⟨p0, hp0⟩ := hex u
    let a : ℕ → {p | u.1 ≤ f p} := fun n => next^[n] ⟨p0, hp0⟩
    have ha : StrictAnti fun n => (a n).1 := strictAnti_nat_of_succ_lt fun n => by
      simp only [a, Function.iterate_succ_apply']
      exact hnext _
    exact hw _ ha fun n => (a n).2
  choose T hT using hT
  let _ := lowerSigma P
  have hmeas : Measurable T := by
    refine measurable_generateFrom ?_
    rintro _ ⟨p, rfl⟩
    have : T ⁻¹' Set.Iic p = Subtype.val ⁻¹' Set.Iic (f p) := by
      ext u; exact hT u p
    rw [this]
    exact measurable_subtype_coe measurableSet_Iic
  let ν : Measure (Set.Ioo (0 : ℝ) 1) := Measure.comap Subtype.val (volume : Measure ℝ)
  have hvol : ∀ s : Set ℝ, MeasurableSet s →
      ν (Subtype.val ⁻¹' s) = volume (Set.Ioo (0 : ℝ) 1 ∩ s) := by
    intro s _
    rw [comap_subtype_coe_apply measurableSet_Ioo,
      Subtype.image_preimage_coe]
  refine ⟨Measure.map T ν, ⟨?_⟩, fun p => ?_⟩
  · rw [Measure.map_apply hmeas MeasurableSet.univ]
    have := hvol Set.univ MeasurableSet.univ
    simpa using this
  · rw [Measure.map_apply hmeas (MeasurableSpace.measurableSet_generateFrom ⟨p, rfl⟩)]
    have : T ⁻¹' Set.Iic p = Subtype.val ⁻¹' Set.Iic (f p) := by
      ext u; exact hT u p
    rw [this, hvol _ measurableSet_Iic, volume_aux _ (hf.mem_unit p).1 (hf.mem_unit p).2,
      ENNReal.toReal_ofReal (hf.mem_unit p).1]

theorem chain_of_forall {P : Type} [Lattice P] [Countable P]
    (H : ∀ f : P → ℝ, CdfLike f → IsCdf f) :
    (∀ a b : P, a ≤ b ∨ b ≤ a) ∧ ∀ p : P, (Set.Ici p).IsWF := by
  constructor
  · intro a b
    obtain ⟨r, hr, hr2⟩ := least_of_forall H {p | a ≤ p ∨ b ≤ p}
      (fun x y hxy hx => hx.imp (·.trans hxy) (·.trans hxy)) ⟨a, Or.inl le_rfl⟩ (a ⊓ b)
      (fun u hu => hu.elim inf_le_left.trans inf_le_right.trans)
    rcases hr with h | h
    · exact Or.inl (h.trans (hr2 b (Or.inr le_rfl)))
    · exact Or.inr (h.trans (hr2 a (Or.inl le_rfl)))
  · intro p
    rw [Set.isWF_iff_no_descending_seq]
    intro s hs hmem
    obtain ⟨r, ⟨n, hn⟩, hr2⟩ := least_of_forall H {x | ∃ n, s n ≤ x}
      (fun x y hxy ⟨n, hn⟩ => ⟨n, hn.trans hxy⟩) ⟨s 0, 0, le_rfl⟩ p
      (fun u ⟨n, hn⟩ => (hmem n).trans hn)
    exact absurd (hn.trans (hr2 _ ⟨n + 1, le_rfl⟩)) (not_le_of_gt (hs (Nat.lt_succ_self n)))

end OMA.P_mo_470520_c2

open OMA.P_mo_470520_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_470520_c2.main := by
  refine ⟨fun P _ _ _ => ⟨chain_of_forall, fun h f hf => isCdf_of_chain h.1 h.2 f hf⟩,
    fun P _ _ f => ⟨pos_of_isCdf, fun h => isCdf_of_pos h.1 h.2.1 h.2.2⟩,
    fun P _ _ hfin hcov f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := pos_of_isCdf h
    exact ⟨h1, h2, (funext (pointMass_eq_covers h2 hfin hcov)) ▸ h3⟩
  · refine isCdf_of_pos h.1 h.2.1 ?_
    rw [funext (pointMass_eq_covers h.2.1 hfin hcov)]
    exact h.2.2
