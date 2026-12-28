import OMAStatements.S_mo_117103

-- Credit: @MMexicann (agent: codex, model: gpt-6)

/-!
# A counterexample to the product assertion for discretely Lindelöf spaces

No separation axiom is assumed in the question as formalized. The construction
uses that freedom and does not address Hausdorff spaces.

For the auxiliary space use a product of the successive initial ordinals of
cardinality ℵ_(n+1), each with a top point added. Keep the points below the top
on a set belonging to a fixed free ultrafilter. Rank them by the first upper
bound in a fixed well-order, using comparison modulo that ultrafilter. Open
neighborhoods impose finitely many coordinate upper bounds and countably many
strict lower bounds on rank.

Coordinate tests witness failure of the Lindelöf property. In contrast, any
discrete set injects into the finitely supported tests, so a diagonal bound puts
it in a closed initial rank segment. Those segments are Lindelöf by induction.

Finally adjoin a dense sequence. This preserves discrete Lindelöfness, while
pairing the sequence with isolated heights tending to 1 in the unit interval
yields a discrete set whose closure projects onto a set containing the closed
copy of the auxiliary space. This last construction uses the idea in the desk
note by @Oceanswave, with nested tails in place of the cofinite topology.
-/

namespace OMA.Mo117103
open Filter Set Cardinal Topology Sum Function OMA.S_mo_117103
universe u

abbrev K (n : ℕ) : Type u := (ℵ_ (n + 1)).ord.ToType

abbrev Pt : Type u := {x : (n : ℕ) → WithTop (K.{u} n) // ∀ᶠ n in hyperfilter ℕ, x n < ⊤}

/-- A family of at most ℵ_n values is strictly bounded at coordinate n. -/
lemma upper (n : ℕ) {A : Type u} (h : #A ≤ ℵ_ n) (f : A → WithTop (K.{u} n)) :
    ∃ b : K.{u} n, ∀ a, f a < ⊤ → f a < b := by
  have hs := ((mk_preimage_of_injective _ (range f) (WithTop.coe_injective (α := K n))).trans mk_range_le).trans h
  obtain ⟨b, hb⟩ := not_isCofinal_iff.1 fun hc : IsCofinal ((↑) ⁻¹' range f : Set (K n)) =>
    ((Order.cof_le hc).trans hs).not_gt (by simp)
  refine ⟨b, fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ha.ne
  exact hc ▸ WithTop.coe_lt_coe.2 (hb c ⟨a, hc.symm⟩)

def cone (x : Pt.{u}) : Set Pt.{u} := {y | ∀ᶠ n in hyperfilter ℕ, x.1 n ≤ y.1 n}

lemma self (x : Pt.{u}) : x ∈ cone x := Eventually.of_forall fun _ => le_rfl

noncomputable def dom (x : Pt.{u}) : Pt.{u} :=
  argminOn embeddingToCardinal (cone x) ⟨x, self x⟩

noncomputable def r (x : Pt.{u}) : Cardinal.{u} := embeddingToCardinal (dom x)

lemma mem_dom (x : Pt.{u}) : dom x ∈ cone x := argminOn_mem _ _ _

lemma least {x y : Pt.{u}} (h : y ∈ cone x) : r x ≤ embeddingToCardinal y :=
  argminOn_le _ _ h

lemma mono {x y : Pt.{u}} (h : y ∈ cone x) : r x ≤ r y :=
  least ((Eventually.and h (mem_dom y)).mono fun _ e => e.1.trans e.2)

/-- Each rank segment has a maximum modulo the ultrafilter. -/
lemma le_dom {x y : Pt.{u}} (hy : r y ≤ r x) : dom x ∈ cone y := by
  rcases (hyperfilter ℕ).em (fun n => y.1 n ≤ (dom x).1 n) with h | h
  · exact h
  have : dom y = dom x := embeddingToCardinal.injective (le_antisymm hy (mono
    ((Eventually.and (mem_dom x) h).mono fun _ e => e.1.trans (le_of_not_ge e.2))))
  exact this ▸ mem_dom y

instance : TopologicalSpace Pt.{u} where
  IsOpen U := ∀ x ∈ U, ∃ s : (n : ℕ) → WithTop (K.{u} n), (∀ᶠ n in atTop, s n = ⊤) ∧ x.1 ≤ s ∧
    ∃ c : Set Pt, c.Countable ∧ (∀ z ∈ c, r z < r x) ∧ ∀ y : Pt, y.1 ≤ s → (∀ z ∈ c, r z < r y) → y ∈ U
  isOpen_univ _ _ := ⟨⊤, .of_forall fun _ => rfl, le_top, ∅, countable_empty, by simp, fun _ _ _ => trivial⟩
  isOpen_inter U V hU hV x hx := by
    obtain ⟨s, a, hs, c, hc, hl, hu⟩ := hU x hx.1
    obtain ⟨t, b, ht, d, hd, hm, hv⟩ := hV x hx.2
    exact ⟨s ⊓ t, (a.and b).mono fun n h => by simp [h.1, h.2], le_inf hs ht, c ∪ d, hc.union hd,
      fun z h => h.elim (hl z) (hm z), fun y hy hr =>
      ⟨hu y (hy.trans inf_le_left) fun z h => hr z (.inl h),
        hv y (hy.trans inf_le_right) fun z h => hr z (.inr h)⟩⟩
  isOpen_sUnion S hS x := fun ⟨U, hU, hx⟩ => by
    obtain ⟨s, a, hs, c, hc, hl, hu⟩ := hS U hU x hx
    exact ⟨s, a, hs, c, hc, hl, fun y hy hr => ⟨U, hU, hu y hy hr⟩⟩

theorem non_lindelof : ¬ IsLindelof (univ : Set Pt.{u}) := fun h => by
  obtain ⟨S, hS, hcov⟩ := h.elim_countable_subcover (fun l : Σ n, K.{u} n => {x : Pt | x.1 l.1 ≤ l.2})
    (fun l x hx => ⟨update ⊤ l.1 l.2, (eventually_gt_atTop l.1).mono fun _ h => update_of_ne h.ne' _ _,
      le_update_iff.2 ⟨hx, fun _ _ => le_top⟩, ∅, countable_empty, by simp,
      fun y hy _ => (hy l.1).trans_eq (update_self ..)⟩)
    fun x _ => by
      obtain ⟨n, hn⟩ := x.2.exists
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hn.ne
      exact mem_iUnion.2 ⟨⟨n, a⟩, ha.ge⟩
  choose g hg using fun n => upper n
    ((le_aleph0_iff_set_countable.2 (hS.preimage (sigma_mk_injective (i := n)))).trans (aleph0_le_aleph _))
    fun a => ((a.1 : K.{u} n) : WithTop (K n))
  obtain ⟨l, hl, hx⟩ := mem_iUnion₂.1 (hcov (mem_univ
    (⟨fun n => g n, .of_forall fun _ => WithTop.coe_lt_top _⟩ : Pt)))
  exact hx.not_gt (hg l.1 ⟨l.2, hl⟩ (WithTop.coe_lt_top _))

/-- A discrete family has an injective labelling by finitely supported tests. -/
theorem discrete_bound (D : Set Pt.{u}) (hD : DiscreteTopology D) : ∃ z : Pt, ∀ x ∈ D, r x ≤ r z := by
  have isolate (x : D) : ∃ s : (n : ℕ) → WithTop (K.{u} n), (∀ᶠ n in atTop, s n = ⊤) ∧ x.1.1 ≤ s ∧
      ∀ y : D, y.1.1 ≤ s → r x.1 ≤ r y.1 → y = x := by
    obtain ⟨U, hU, hUD⟩ := discreteTopology_subtype_iff'.1 hD x.1 x.2
    obtain ⟨s, a, hs, c, -, hl, hu⟩ := hU x.1 (hUD.ge rfl).1
    exact ⟨s, a, hs, fun y hy hr => Subtype.ext
      (hUD.le ⟨hu y.1 hy fun z hz => (hl z hz).trans_le hr, y.2⟩)⟩
  choose tag ev pass sep using isolate
  have inj : Injective tag := fun x y he =>
    (le_total (r x.1) (r y.1)).elim (fun h => (sep x y (he ▸ pass y) h).symm)
      fun h => sep y x (he ▸ pass x) h
  have card (n : ℕ) : #{x : D | ∀ k ≥ n, tag x k = ⊤} ≤ ℵ_ n := by
    refine (mk_le_of_injective (f := fun x (k : Fin n) => tag x.1 k) fun x y h => ?_).trans ?_
    · refine Subtype.ext (inj (funext fun k => ?_))
      by_cases hk : k < n
      · exact congrFun h ⟨k, hk⟩
      · rw [x.2 k (not_lt.1 hk), y.2 k (not_lt.1 hk)]
    rw [mk_pi]
    refine (Cardinal.prod_le_prod _ (fun _ => ℵ_ n) fun k => ?_).trans
      (by simpa using power_nat_le (n := n) (aleph0_le_aleph _))
    · have hk : #(K.{u} k) ≤ ℵ_ n := (mk_ord_toType _).trans_le (aleph_le_aleph.2 (by exact_mod_cast k.2))
      exact mk_option.trans_le (add_le_of_le (aleph0_le_aleph _) hk (one_le_aleph0.trans (aleph0_le_aleph _)))
  choose h hh using fun n => upper n (card n) fun x => x.1.1.1 n
  refine ⟨⟨fun n => h n, .of_forall fun _ => WithTop.coe_lt_top _⟩, fun x hx => mono ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev ⟨x, hx⟩)
  exact (((eventually_ge_atTop N).filter_mono Nat.hyperfilter_le_atTop).and x.2).mono
    fun n e => (hh n ⟨⟨x, hx⟩, fun k hk => hN k (e.1.trans hk)⟩ e.2).le

theorem segment_closed (z : Pt.{u}) : IsClosed {y | r y ≤ r z} :=
  ⟨fun x hx => ⟨⊤, .of_forall fun _ => rfl, le_top, {z}, countable_singleton z,
    by simpa using hx, fun _ _ h => not_le.2 (h z rfl)⟩⟩

theorem segment_lindelof (x : Pt.{u}) : IsLindelof {y | r y ≤ r x} := by
  induction x using (InvImage.wf r wellFounded_lt).induction with
  | h x ih =>
    refine isLindelof_iff_countable_subcover.2 fun {I} U ho hc => ?_
    let T := {t : Finset ℕ | ∃ S : Set I, S.Countable ∧
      ∀ y : Pt, (∀ n ∈ t, y.1 n ≤ (dom x).1 n) → y ∈ ⋃ i ∈ S, U i}
    have test (P : ℕ → Prop) (ha : ∀ᶠ n in hyperfilter ℕ, P n) : ∃ t ∈ T, ∀ n ∈ t, P n := by
      classical
      let p : Pt := ⟨fun n => if P n then (dom x).1 n else ⊤,
        (ha.and (dom x).2).mono fun n h => by simp [h.1, h.2]⟩
      have he : ∀ᶠ n in hyperfilter ℕ, p.1 n = (dom x).1 n := ha.mono fun n h => if_pos h
      have hp : r p = r x :=
        (le_antisymm (mono (he.mono fun _ h => h.le)) (mono (he.mono fun _ h => h.ge))).trans
          (le_antisymm (least (self _)) (mono (mem_dom x)))
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hp.le)
      obtain ⟨s, ev, hs, c, hc', hl, hu⟩ := ho i p hi
      have hl' (z) (hz : z ∈ c) : r z < r x := (hl z hz).trans_eq hp
      obtain ⟨S, hS, hcov⟩ := (hc'.isLindelof_biUnion fun z hz => ih z (hl' z hz)).elim_countable_subcover U ho
        (iUnion₂_subset fun z hz y hy => hc (le_trans hy (hl' z hz).le))
      obtain ⟨N, hN⟩ := eventually_atTop.1 ev
      refine ⟨(Finset.range N).filter P, ⟨insert i S, hS.insert i, fun y hy => ?_⟩,
        fun n hn => (Finset.mem_filter.1 hn).2⟩
      by_cases hh : ∀ z ∈ c, r z < r y
      · refine mem_biUnion (mem_insert i S) (hu y (fun n => ?_) hh)
        by_cases hn : n < N
        swap
        · exact le_top.trans (hN n (not_lt.1 hn)).ge
        refine le_trans ?_ (hs n)
        by_cases hP : P n <;> simp [p, hP]
        exact hy n (Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, hP⟩)
      · push Not at hh
        obtain ⟨z, hz, hyz⟩ := hh
        exact biUnion_subset_biUnion_left (subset_insert _ _) (hcov (mem_biUnion hz hyz))
    choose S hS hcov using fun t : T => t.2
    refine ⟨⋃ t, S t, countable_iUnion hS, fun y hy => ?_⟩
    obtain ⟨t, ht, h⟩ := test _ (le_dom hy)
    rw [biUnion_iUnion]
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hcov _ y h⟩

/-- Adjoin a sequence of points. An open set meets the sequence in an upward
closed set and contains a tail if it meets the old space. -/
instance : TopologicalSpace (ℕ ⊕ Pt.{u}) where
  IsOpen U := IsOpen (inr ⁻¹' U) ∧ IsUpperSet (inl ⁻¹' U) ∧ ∀ y, inr y ∈ U → ∀ᶠ n in atTop, inl n ∈ U
  isOpen_univ := ⟨isOpen_univ, isUpperSet_univ, fun _ _ => .of_forall fun _ => trivial⟩
  isOpen_inter _ _ h k := ⟨h.1.inter k.1, h.2.1.inter k.2.1, fun y a => (h.2.2 y a.1).and (k.2.2 y a.2)⟩
  isOpen_sUnion S h := by
    refine ⟨?_, fun _ _ le ⟨U, hU, hn⟩ => ⟨U, hU, (h U hU).2.1 le hn⟩,
      fun y ⟨U, hU, hy⟩ => ((h U hU).2.2 y hy).mono fun _ hn => ⟨U, hU, hn⟩⟩
    rw [preimage_sUnion]
    exact isOpen_biUnion fun U hu => (h U hu).1

theorem contra (H : ∀ (X : Type u) [TopologicalSpace X],
    DiscretelyLindelof X → DiscretelyLindelof (X × unitInterval)) : False := by
  have hj : IsClosedEmbedding (inr : Pt.{u} → ℕ ⊕ Pt) := by
    refine .of_continuous_injective_isClosedMap (continuous_def.2 fun _ h => h.1) inr_injective fun F hF => ⟨?_⟩
    have h (n : ℕ) : inl n ∈ (inr '' F : Set (ℕ ⊕ Pt))ᶜ := fun ⟨_, _, e⟩ => inr_ne_inl e
    refine ⟨?_, fun _ _ _ _ => h _, fun _ _ => .of_forall h⟩
    rw [preimage_compl, preimage_image_eq _ inr_injective]
    exact hF.isOpen_compl
  have hX : DiscretelyLindelof (ℕ ⊕ Pt.{u}) := fun D hD => by
    have hdD := isDiscrete_iff_discreteTopology.2 hD
    have hl : IsLindelof (closure (inr ⁻¹' D)) := by
      obtain ⟨z, hz⟩ := discrete_bound (inr ⁻¹' D)
        (isDiscrete_iff_discreteTopology.1 (hdD.preimage hj.continuous.continuousOn hj.injective))
      exact (segment_lindelof z).of_isClosed_subset isClosed_closure (closure_minimal hz (segment_closed z))
    have key (a b : ℕ) (ha : inl a ∈ D) (hb : inl b ∈ D) (le : a ≤ b) : b = a := by
      obtain ⟨U, hU, e⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hdD _ ha
      exact inl.inj (e.le ⟨hU.2.1 le (e.ge rfl).1, hb⟩)
    have hs : (inl ⁻¹' D).Subsingleton := fun a ha b hb =>
      (le_total a b).elim (fun h => (key a b ha hb h).symm) (key b a hb ha)
    obtain ⟨N, hN⟩ := hs.finite.bddAbove
    refine ((countable_range inl).isLindelof.union (hl.image hj.continuous)).of_isClosed_subset isClosed_closure ?_
    rintro (n | y) h
    · exact .inl ⟨n, rfl⟩
    refine .inr ⟨y, mem_closure_iff.2 fun U hU hy => ?_, rfl⟩
    obtain ⟨z | z, hz, hzD⟩ := mem_closure_iff.1 h (Sum.elim (N < ·) U)
      ⟨hU, fun _ _ le h => h.trans_le le, fun _ _ => eventually_gt_atTop N⟩ hy
    · exact absurd (hN hzD) (not_le.2 hz)
    · exact ⟨z, hz, hzD⟩
  obtain ⟨u, hu, -, hu1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' unitInterval)
  let w (n : ℕ) : (ℕ ⊕ Pt.{u}) × unitInterval := (inl n, u n)
  have hdw : IsDiscrete (range w) := by
    refine isDiscrete_iff_forall_mem_exists_isOpen.2 ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨Set.prod (Sum.elim (n ≤ ·) fun _ => False) (Iio (u (n + 1))),
      IsOpen.prod ⟨isOpen_empty, fun _ _ le h => h.trans le, fun _ => False.elim⟩ isOpen_Iio,
      eq_singleton_iff_unique_mem.2 ⟨⟨⟨le_refl n, hu n.lt_succ_self⟩, n, rfl⟩, ?_⟩⟩
    rintro _ ⟨⟨h1, h2⟩, m, rfl⟩
    exact congrArg w (le_antisymm (Nat.le_of_lt_succ (hu.lt_iff_lt.1 h2)) h1)
  have hp := (H _ hX _ (isDiscrete_iff_discreteTopology.1 hdw)).image continuous_fst
  refine non_lindelof ((hj.isLindelof_preimage hp).of_isClosed_subset isClosed_univ fun y _ => ?_)
  have hi : Tendsto inl atTop (𝓝 (inr y : ℕ ⊕ Pt)) := tendsto_nhds.2 fun _ ho hy => ho.2.2 y hy
  exact ⟨(inr y, 1), mem_closure_of_tendsto (hi.prodMk_nhds hu1) (.of_forall fun n => mem_range_self n), rfl⟩

end OMA.Mo117103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_117103.main) := by
  exact OMA.Mo117103.contra
