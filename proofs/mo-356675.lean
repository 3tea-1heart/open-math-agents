import OMAStatements.S_mo_356675

/- References:
Taras Banakh, Is each zero-dimensional cometrizable space zero-cometrizable? (2020), https://mathoverflow.net/questions/356675
-/

section
open Set Filter TopologicalSpace
open OMA.S_mo_356675

namespace OMA.Mo356675

universe u

abbrev Core := List Bool × ℚ
abbrev Profile := Core → Core → ℝ

-- There are only continuum many distance tables on the countable core, so each gets its own branch.
noncomputable def code : Profile ↪ (ℕ → Bool) :=
  Classical.choice ((Cardinal.le_def _ _).mp (by simp [Cardinal.mk_real]))

inductive Space : Type u
  | inl (d : Core)
  | inr (f : Profile) (x : ℝ)

-- The bits of a point: a finite word on the core, an infinite one on a fiber.
noncomputable def stream : Space → ℕ → Option Bool
  | .inl d, k => d.1[k]?
  | .inr f _, k => some (code f k)

def height : Space → ℝ
  | .inl d => d.2
  | .inr _ x => x

noncomputable abbrev weak : TopologicalSpace Space :=
  .induced (fun z => (fun k => Encodable.encode (stream z k), height z)) inferInstance

lemma weak_metrizable : @MetrizableSpace Space weak := by
  let := weak
  refine Topology.IsEmbedding.metrizableSpace ⟨⟨rfl⟩, fun a b h => ?_⟩
  obtain ⟨h, hr⟩ := Prod.ext_iff.mp h
  replace h k : stream a k = stream b k := Encodable.encode_injective (congrFun h k)
  rcases a with d | ⟨f, x⟩ <;> rcases b with e | ⟨g, y⟩
  · rw [show d = e from Prod.ext (List.ext_getElem? h) (Rat.cast_injective hr)]
  · simpa [stream] using h d.1.length
  · simpa [stream] using h e.1.length
  · rw [code.injective (funext fun k => Option.some.inj (h k)), show x = y from hr]

-- The core points of a strip are words along its branch; its other points lie on the same fiber.
def strip (f : Profile) (n : ℕ) (a b : ℝ) : Set Space :=
  {z | (∀ k, stream z k = some (code f k) ∨ n ≤ k ∧ stream z k = none) ∧ height z ∈ Ico a b}

lemma mem_strip (f n a b x) (h : x ∈ Ico a b) : Space.inr f x ∈ strip f n a b := ⟨fun _ => .inl rfl, h⟩

lemma strip_mono (f) {n m : ℕ} (h : n ≤ m) {a b c d : ℝ} (hI : Ico c d ⊆ Ico a b) :
    strip f m c d ⊆ strip f n a b :=
  fun _ hz => ⟨fun k => (hz.1 k).imp_right (And.imp_left h.trans), hI hz.2⟩

lemma eq_of_mem_strip {f g y n a b} (h : Space.inr g y ∈ strip f n a b) : g = f :=
  code.injective (funext fun k => Option.some.inj ((h.1 k).resolve_right (nomatch ·.2)))

noncomputable def approach (f : Profile) (x : ℝ) (n : ℕ) : Core :=
  ((List.range n).map (code f), (Real.exists_seq_rat_strictAnti_tendsto x).choose n)

-- A distance to a core point is recovered as a limit along a fixed right-approaching sequence.
noncomputable def limitDist (f : Profile) (d : Core) (x : ℝ) : ℝ :=
  atTop.limUnder fun n => f (approach f x n) d

def badHeights (f : Profile) : Set ℝ := {x | ∃ d, ¬ ContinuousAt (limitDist f d) x}

-- Endpoints on a fiber avoid all discontinuities of its distance functions, if that set is countable.
def allowed (f : Profile) : Set ℝ := {x | (badHeights f).Countable → x ∉ badHeights f}

lemma allowed_dense (f : Profile) : Dense (allowed f) := by
  by_cases h : (badHeights f).Countable
  · exact (h.dense_compl ℝ).mono fun _ hx _ => hx
  · exact dense_univ.mono fun _ _ h' => (h h').elim

lemma endpoints (f : Profile) {l x u : ℝ} (hl : l < x) (hu : x < u) :
    ∃ a ∈ allowed f, ∃ b ∈ allowed f, x ∈ Ico a b ∧ Ico a b ⊆ Ioo l u := by
  obtain ⟨a, ha, hla, hax⟩ := (allowed_dense f).exists_between hl
  obtain ⟨b, hb, hxb, hbu⟩ := (allowed_dense f).exists_between hu
  exact ⟨a, ha, b, hb, ⟨hax.le, hxb⟩, fun _ hy => ⟨hla.trans_le hy.1, hy.2.trans hbu⟩⟩

abbrev fine : TopologicalSpace Space where
  IsOpen U := ∀ f x, .inr f x ∈ U → ∃ n, ∃ a ∈ allowed f, ∃ b ∈ allowed f, x ∈ Ico a b ∧ strip f n a b ⊆ U
  isOpen_univ f x _ := by
    obtain ⟨a, ha, b, hb, h, -⟩ := endpoints f (sub_one_lt x) (lt_add_one x)
    exact ⟨0, a, ha, b, hb, h, subset_univ _⟩
  isOpen_inter U V hU hV f x hx := by
    obtain ⟨n, a, ha, b, hb, h, hs⟩ := hU f x hx.1
    obtain ⟨m, c, hc, d, hd, h', hs'⟩ := hV f x hx.2
    exact ⟨max n m, max a c, max_rec' (· ∈ allowed f) ha hc, min b d, min_rec' (· ∈ allowed f) hb hd,
      ⟨max_le h.1 h'.1, lt_min h.2 h'.2⟩, subset_inter
        ((strip_mono f (le_max_left ..) (Ico_subset_Ico (le_max_left ..) (min_le_left ..))).trans hs)
        ((strip_mono f (le_max_right ..) (Ico_subset_Ico (le_max_right ..) (min_le_right ..))).trans hs')⟩
  isOpen_sUnion S hS f x := fun ⟨U, hU, hx⟩ => by
    obtain ⟨n, a, ha, b, hb, h, hs⟩ := hS U hU f x hx
    exact ⟨n, a, ha, b, hb, h, hs.trans (subset_sUnion_of_mem hU)⟩

lemma tendsto_point {α} {l : Filter α} {g : α → Space} {f : Profile} {x : ℝ}
    (H : ∀ n, ∀ a ∈ allowed f, ∀ b, x ∈ Ico a b → g ⁻¹' strip f n a b ∈ l) :
    Tendsto g l (@nhds Space fine (.inr f x)) := by
  let := fine
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
  obtain ⟨n, a, ha, b, -, h, hs⟩ := hV f x hx
  exact mem_of_superset (H n a ha b h) (preimage_mono (hs.trans hVU))

lemma approach_tendsto (f : Profile) (x : ℝ) :
    Tendsto (fun n => Space.inl (approach f x n)) atTop (@nhds Space fine (.inr f x)) := by
  obtain ⟨-, hgt, ht⟩ := (Real.exists_seq_rat_strictAnti_tendsto x).choose_spec
  refine tendsto_point fun n a _ b h => ?_
  filter_upwards [eventually_ge_atTop n, ht.eventually_lt_const h.2] with m hm hmb
  refine ⟨fun k => ?_, h.1.trans (hgt m).le, hmb⟩
  rcases lt_or_ge k m with hk | hk <;> simp [stream, approach, hk, hm.trans]

lemma fine_le_weak : fine ≤ weak := by
  let := fine
  refine continuous_iff_le_induced.mp (.prodMk (continuous_pi fun k => ?_) ?_)
  · refine continuous_discrete_rng.mpr fun j f x hz => ?_
    obtain ⟨a, ha, b, hb, h, -⟩ := endpoints f (sub_one_lt x) (lt_add_one x)
    exact ⟨k + 1, a, ha, b, hb, h, fun z hz' =>
      (congrArg Encodable.encode ((hz'.1 k).resolve_right (Nat.not_succ_le_self k ·.1))).trans hz⟩
  · refine continuous_def.mpr fun U hU f x hz => ?_
    obtain ⟨l, u, hx, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hz)
    obtain ⟨a, ha, b, hb, h, h'⟩ := endpoints f hx.1 hx.2
    exact ⟨0, a, ha, b, hb, h, fun z hz => hs (h' hz.2)⟩

lemma isClosed_strip {f n a b} (ha : a ∈ allowed f) (hb : b ∈ allowed f) :
    @IsClosed Space fine (strip f n a b) := by
  let := fine
  refine ⟨fun g y hz => ?_⟩
  by_cases hg : g = f
  · subst g
    rcases lt_or_ge y a with h | h
    · obtain ⟨c, hc, -, hcy⟩ := (allowed_dense f).exists_between (sub_one_lt y)
      exact ⟨n, c, hc, a, ha, ⟨hcy.le, h⟩, fun z hz h' => h'.2.1.not_gt hz.2.2⟩
    · have hby : b ≤ y := le_of_not_gt fun h' => hz (mem_strip _ _ _ _ _ ⟨h, h'⟩)
      obtain ⟨d, hd, hyd, -⟩ := (allowed_dense f).exists_between (lt_add_one y)
      exact ⟨n, b, hb, d, hd, ⟨hby, hyd⟩, fun z hz h' => hz.2.1.not_gt h'.2.2⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp (code.injective.ne hg)
    obtain ⟨c, hc, d, hd, h, -⟩ := endpoints g (sub_one_lt y) (lt_add_one y)
    refine ⟨k + 1, c, hc, d, hd, h, fun z hz h' => hk ?_⟩
    have h1 := (hz.1 k).resolve_right (Nat.not_succ_le_self k ·.1)
    rcases h'.1 k with h2 | h2 <;> simp_all

lemma fine_zeroDimensional : @ZeroDimensional Space fine := by
  let := fine
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ h => h.2) ?_
  rintro (d | ⟨f, x⟩) U hx hU
  · have := weak_metrizable
    exact ⟨{.inl d}, ⟨IsClosed.mono (@isClosed_singleton _ weak _ _) fine_le_weak, fun _ _ h => nomatch h⟩,
      rfl, singleton_subset_iff.mpr hx⟩
  · obtain ⟨n, a, ha, b, hb, h, hs⟩ := hU f x hx
    refine ⟨_, ⟨isClosed_strip ha hb, fun g y hy => ?_⟩, mem_strip f n a b x h, hs⟩
    obtain rfl := eq_of_mem_strip hy
    exact ⟨n, a, ha, b, hb, hy.2, subset_rfl⟩

lemma countable_not_continuousAt {f : ℝ → ℝ} (h : ∀ x, ContinuousWithinAt f (Ici x) x) :
    {x | ¬ ContinuousAt f x}.Countable := by
  have H : ∀ U ∈ countableBasis ℝ, (f ⁻¹' U \ interior (f ⁻¹' U)).Countable := fun U hU => by
    refine (countable_setOfPred_isolated_right_within (s := f ⁻¹' U \ interior (f ⁻¹' U))).mono
      fun x hx => And.intro hx ?_
    obtain ⟨b, hb, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      (h x ((isOpen_of_mem_countableBasis hU).mem_nhds hx.1))
    exact empty_mem_iff_bot.mp (mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, hb, fun y hy =>
      hy.2.1.2 (interior_maximal (Ioo_subset_Ico_self.trans hs) isOpen_Ioo ⟨hy.2.2, hy.1⟩)⟩)
  refine ((countable_countableBasis ℝ).biUnion H).mono fun x hx => ?_
  by_contra h'
  exact hx ((isBasis_countableBasis ℝ).nhds_hasBasis.tendsto_right_iff.mpr fun U hU =>
    mem_interior_iff_mem_nhds.mp (by_contra fun hn => h' (mem_biUnion hU.1 ⟨hU.2, hn⟩)))

lemma exists_continuous_fiber [m : MetricSpace Space] (hle : fine ≤ m.toUniformSpace.toTopologicalSpace) :
    ∃ f, Continuous (Space.inr f) := by
  let f : Profile := fun d e => dist (Space.inl d) (Space.inl e)
  have htail (x : ℝ) := (approach_tendsto f x).mono_right (nhds_mono hle)
  have hc (d : Core) : limitDist f d = fun x => dist (Space.inr f x) (.inl d) :=
    funext fun x => ((htail x).dist tendsto_const_nhds).limUnder_eq
  have hcnt : (badHeights f).Countable := by
    simp only [badHeights, ofPred_exists]
    refine countable_iUnion fun d => countable_not_continuousAt fun x => ?_
    rw [hc]
    exact ((tendsto_point (g := Space.inr f) fun n a _ b h => mem_of_superset (Ico_mem_nhdsGE_of_mem h)
      (mem_strip f n a b)).mono_right (nhds_mono hle)).dist tendsto_const_nhds
  have hall (d x) : ContinuousAt (limitDist f d) x := by
    by_contra h
    have hx : x ∉ allowed f := fun ha => ha hcnt ⟨d, h⟩
    apply h
    rw [hc]
    exact ((tendsto_point (g := Space.inr f) fun n a ha b h => mem_of_superset
      (Ico_mem_nhds (h.1.lt_of_ne (ne_of_mem_of_not_mem ha hx)) h.2) (mem_strip f n a b)).mono_right
        (nhds_mono hle)).dist tendsto_const_nhds
  refine ⟨f, continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (htail x) _ (half_pos hε)).exists
  rw [dist_comm] at hn
  have hd := hall (approach f x n) x
  rw [hc] at hd
  filter_upwards [hd.eventually_lt_const hn] with y hy
  linarith [dist_triangle_right (Space.inr f y) (.inr f x) (.inl (approach f x n))]

end OMA.Mo356675

open OMA.Mo356675 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356675.main) := by
  intro h
  let := weak
  have := weak_metrizable
  obtain ⟨τ, hle, hmet, B, hb, hB⟩ := @h Space fine fine_zeroDimensional
    ⟨weak, fine_le_weak, this, fun x U hU => by
      obtain ⟨V, hV, hVc, hVU⟩ := exists_mem_nhds_isClosed_subset hU
      exact ⟨V, hV, hVU, hVc.closure_eq.trans_le hVU⟩⟩
  let := τ
  have := hmet
  let := metrizableSpaceMetric Space
  obtain ⟨f, hf⟩ := exists_continuous_fiber hle
  have hne : Space.inr f 0 ≠ Space.inr f 1 := fun h => zero_ne_one (congrArg height h)
  obtain ⟨W, hW, h0, hsub⟩ := hb.exists_subset_of_mem_open hne isOpen_compl_singleton
  have h1 : (1 : ℝ) ∈ Space.inr f ⁻¹' W :=
    (IsClopen.preimage ⟨(hB W hW).2, (hB W hW).1⟩ hf).eq_univ ⟨0, h0⟩ ▸ mem_univ _
  exact hsub h1 rfl
end
