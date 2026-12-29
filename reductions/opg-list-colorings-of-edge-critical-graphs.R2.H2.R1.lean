import OMAReductions.R_opg_list_colorings_of_edge_critical_graphs_R2

-- Reduction opg-list-colorings-of-edge-critical-graphs.R2.H2.R1
-- Credit: @qixingyiguan

namespace OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H2_R1

open OMA.S_opg_list_colorings_of_edge_critical_graphs SimpleGraph Finset

/-- At any maximizer of the Hall deficiency, the rest can be given
distinct colours avoiding the entire palette of the maximizer. -/
private lemma fresh {E : Type} [DecidableEq E] (L : E → Finset ℕ)
    (S T : Finset E) (sub : T ⊆ S)
    (best : ∀ A ⊆ S, (A.card : ℤ) - (A.biUnion L).card ≤
      (T.card : ℤ) - (T.biUnion L).card) :
    ∃ d : E → ℕ, (∀ e ∈ S \ T, d e ∈ L e \ T.biUnion L) ∧
      Set.InjOn d (↑(S \ T) : Set E) := by
  let W := S \ T
  let M := fun e : ↥W => L e.val \ T.biUnion L
  have hall (X : Finset ↥W) : X.card ≤ (X.biUnion M).card := by
    let Y := X.image Subtype.val
    have ys : Y ⊆ W := by
      intro e he
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      exact y.property
    have dis : Disjoint T Y :=
      disjoint_left.mpr fun _ ht hy => (mem_sdiff.mp (ys hy)).2 ht
    have sz : Y.card = X.card := card_image_of_injective _ Subtype.val_injective
    have high := best (T ∪ Y) (union_subset sub (ys.trans sdiff_subset))
    rw [card_union_of_disjoint dis,sz] at high
    have inc : (T ∪ Y).biUnion L ⊆ T.biUnion L ∪ X.biUnion M := by
      intro a ha
      by_cases h : a ∈ T.biUnion L
      · exact mem_union_left _ h
      obtain ⟨e,he,ae⟩ := mem_biUnion.mp ha
      have ey := (mem_union.mp he).resolve_left (fun et => h (mem_biUnion.mpr ⟨e,et,ae⟩))
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ey
      exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_sdiff.mpr ⟨ae,h⟩⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    omega
  obtain ⟨c,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' M).mp hall
  let d := fun e => if h : e ∈ W then c ⟨e,h⟩ else 0
  have eq (e) (he : e ∈ W) : d e = c ⟨e,he⟩ := dif_pos he
  refine ⟨d, fun e he => ?_, ?_⟩
  · rw [eq e he]
    exact good ⟨e,he⟩
  · intro e he f hf h
    rw [eq e he,eq f hf] at h
    exact congrArg Subtype.val (inj h)

/-- A minimal obstruction strictly maximizes deficiency, and every
listed colour is locally supported by a conflicting edge. -/
private lemma core {E : Type} [DecidableEq E] (L : E → Finset ℕ)
    (R : E → E → Prop) (sym : ∀ e f, R e f → R f e) (irr : ∀ e, ¬ R e e)
    (U : Finset E) :
    let ok := fun S : Finset E => ∃ c : E → ℕ, (∀ e ∈ S, c e ∈ L e) ∧
      ∀ e ∈ S, ∀ f ∈ S, R e f → c e ≠ c f
    ¬ ok U → ∃ S ⊆ U, ¬ ok S ∧ (S.biUnion L).card < S.card ∧
      (∀ T ⊂ S, (S.biUnion L).card + T.card < (T.biUnion L).card + S.card) ∧
      (∀ e ∈ S, ∀ x ∈ L e, ∃ f ∈ S, R e f ∧ x ∈ L f) := by
  classical
  intro ok fail
  let bad := U.powerset.filter fun S => ¬ ok S
  obtain ⟨S,hS,least⟩ := exists_min_image bad Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,fail⟩⟩
  obtain ⟨su,impossible⟩ := mem_filter.mp hS
  have sub := mem_powerset.mp su
  have smaller (T) (h : T ⊂ S) : ok T := by
    by_contra no
    exact (card_lt_card h).not_ge (least T
      (mem_filter.mpr ⟨mem_powerset.mpr (h.1.trans sub),no⟩))
  let score := fun T : Finset E => (T.card : ℤ) - (T.biUnion L).card
  have unique (T) (ts : T ⊆ S) (best : ∀ A ⊆ S, score A ≤ score T) : T = S := by
    by_contra ne
    obtain ⟨c,lists,proper⟩ := smaller T (lt_iff_le_and_ne.mpr ⟨ts,ne⟩)
    obtain ⟨d,good,inj⟩ := fresh L S T ts best
    have avoid (e) (he : e ∈ T) (f) (hf : f ∈ S \ T) : c e ≠ d f := by
      intro eq
      exact (mem_sdiff.mp (good f hf)).2
        (mem_biUnion.mpr ⟨e,he,eq ▸ lists e he⟩)
    apply impossible
    refine ⟨fun e => if e ∈ T then c e else d e, ?_, ?_⟩
    · intro e he
      dsimp only
      split
      · next h => exact lists e h
      · next h => exact (mem_sdiff.mp (good e (mem_sdiff.mpr ⟨he,h⟩))).1
    · intro e he f hf r
      dsimp only
      split <;> split
      · next a b => exact proper e a f b r
      · next a b => exact avoid e a f (mem_sdiff.mpr ⟨hf,b⟩)
      · next a b => exact (avoid f b e (mem_sdiff.mpr ⟨he,a⟩)).symm
      · next a b =>
          intro eq
          have same : e = f := inj (mem_sdiff.mpr ⟨he,a⟩) (mem_sdiff.mpr ⟨hf,b⟩) eq
          exact irr f (same ▸ r)
  obtain ⟨T,hT,maximal⟩ := exists_max_image S.powerset score
    ⟨S,mem_powerset.mpr Subset.rfl⟩
  have eq := unique T (mem_powerset.mp hT) (fun A a => maximal A (mem_powerset.mpr a))
  subst T
  have strict (A) (a : A ⊂ S) :
      (S.biUnion L).card + A.card < (A.biUnion L).card + S.card := by
    have lt : score A < score S := by
      by_contra! h
      exact (lt_iff_le_and_ne.mp a).2 (unique A a.1 (fun D d => (maximal D (mem_powerset.mpr d)).trans h))
    unfold score at lt
    omega
  have ne : S ≠ ∅ := by
    rintro rfl
    exact impossible ⟨fun _ => 0, by simp⟩
  refine ⟨S,sub,impossible,?_,strict,?_⟩
  · simpa using strict ∅ (lt_iff_le_and_ne.mpr ⟨empty_subset _,ne.symm⟩)
  intro e he x hx
  by_contra! miss
  obtain ⟨c,lists,proper⟩ := smaller _ (erase_ssubset he)
  apply impossible
  refine ⟨fun f => if f = e then x else c f, ?_, ?_⟩
  · intro f hf
    dsimp only
    split
    · next eq => rw [eq]; exact hx
    · next ne => exact lists f (mem_erase.mpr ⟨ne,hf⟩)
  · intro f hf g hg r
    dsimp only
    split <;> split
    · next a b => exact (irr e (by rwa [a,b] at r)).elim
    · next a b =>
        intro eq
        exact miss g hg (a ▸ r) (eq.symm ▸ lists g (mem_erase.mpr ⟨b,hg⟩))
    · next a b =>
        intro eq
        exact miss f hf (sym f e (b ▸ r)) (eq ▸ lists f (mem_erase.mpr ⟨a,hf⟩))
    · next a b => exact proper f (mem_erase.mpr ⟨a,hf⟩) g (mem_erase.mpr ⟨b,hg⟩) r

/-- A proper edge subset with strict Hall deficiency. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    (∀ p ∈ G.edgeSet, ∃ e ∈ G.edgeSet, 2 ≤ (L e \ L p).card) →
    let R := fun e f : Sym2 V => e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f
    ∀ S ⊂ G.edgeFinset, (S.biUnion L).card < S.card →
    (∀ T ⊂ S, (S.biUnion L).card + T.card < (T.biUnion L).card + S.card) →
    (∀ e ∈ S, ∀ x ∈ L e, ∃ f ∈ S, R e f ∧ x ∈ L f) →
    ∃ c : Sym2 V → ℕ, (∀ e ∈ S, c e ∈ L e) ∧ ∀ e ∈ S, ∀ f ∈ S, R e f → c e ≠ c f

/-- A spanning obstruction whose full edge set uniquely maximizes deficiency. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ¬ EdgeColorable G G.maxDegree →
    (∀ e ∈ G.edgeSet, EdgeColorable (G.deleteEdges {e}) G.maxDegree) →
    ∀ L : Sym2 V → Finset ℕ, (∀ e ∈ G.edgeSet, (L e).card = G.maxDegree) →
    (∀ p ∈ G.edgeSet, ∃ e ∈ G.edgeSet, 2 ≤ (L e \ L p).card) →
    let R := fun e f : Sym2 V => e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f
    let S := G.edgeFinset
    (S.biUnion L).card < S.card →
    (∀ T ⊂ S, (S.biUnion L).card + T.card < (T.biUnion L).card + S.card) →
    (∀ e ∈ S, ∀ x ∈ L e, ∃ f ∈ S, R e f ∧ x ∈ L f) →
    ∃ c : Sym2 V → ℕ, (∀ e ∈ S, c e ∈ L e) ∧ ∀ e ∈ S, ∀ f ∈ S, R e f → c e ≠ c f

theorem main : H1 → H2 → OMA.R_opg_list_colorings_of_edge_critical_graphs_R2.H2 := by
  intro partialCase fullCase V _ _ G _ crit del L size far _
  let R := fun e f : Sym2 V => e ≠ f ∧ ∃ v, v ∈ e ∧ v ∈ f
  have sym (e f) : R e f → R f e := by
    rintro ⟨ne,v,h,k⟩
    exact ⟨ne.symm,v,k,h⟩
  have ok : ∃ c : Sym2 V → ℕ, (∀ e ∈ G.edgeFinset, c e ∈ L e) ∧
      ∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, R e f → c e ≠ c f := by
    by_contra bad
    obtain ⟨S,sub,fail,small,strict,localHit⟩ :=
      core L R sym (fun _ h => h.1 rfl) G.edgeFinset bad
    apply fail
    by_cases eq : S = G.edgeFinset
    · subst S
      exact fullCase V G crit del L size far small strict localHit
    · exact partialCase V G crit del L size far S (lt_iff_le_and_ne.mpr ⟨sub,eq⟩)
        small strict localHit
  obtain ⟨c,lists,proper⟩ := ok
  refine ⟨c,?_,fun e he => lists e (mem_edgeFinset.mpr he)⟩
  intro u v w hv hw ne
  refine proper _ (mem_edgeFinset.mpr hv) _ (mem_edgeFinset.mpr hw)
    ⟨?_,u,Sym2.mem_iff.mpr (.inl rfl),Sym2.mem_iff.mpr (.inl rfl)⟩
  intro eq
  rcases Sym2.eq_iff.mp eq with a|a
  · exact ne a.2
  · exact hw.ne a.1

end OMA.R_opg_list_colorings_of_edge_critical_graphs_R2_H2_R1
