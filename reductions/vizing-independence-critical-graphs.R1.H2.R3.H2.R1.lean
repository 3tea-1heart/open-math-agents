import OMAReductions.R_vizing_independence_critical_graphs_R1_H2_R3

-- Reduction vizing-independence-critical-graphs.R1.H2.R3.H2.R1 of step vizing-independence-critical-graphs.R1.H2.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_vizing_independence_critical_graphs_R1_H2_R3_H2_R1

/-!
# A density bound and a one-round matching test

The separate prefix tests need not synchronize on an arbitrary bipartite
cut. See the examples recorded on this step by @scipher888 and @Furanmai.
We keep criticality and minimality in both local questions.

Write B for the complement of A and w for its induced degrees. Select
the min(|A|, |B|) vertices of B with smallest w, forming C. At the
threshold s separating C from the rest, the test at d - s charges every
unused edge to C. An edge deletion gives a coloring outside the cut.
Counting endpoints in each color on B minus C proves

    |E(G)| + |E(C)| ≤ d (|C| + floor((|B| - |C|)/2)) ≤ d floor(n/2).

In particular the overfull case is settled here.

For the remaining graphs, a tight right vertex must lose one unused edge
in the next round. N lists the left endpoints that can absorb this edge.
H1 asks about pairs with only one choice each. H2 is an expansion bound
for the flexible vertices after reserving all forced left endpoints.
Each question concerns one inclusion-maximal state at one interior time.
They are sufficient local conditions. They do not assume the existence
of any chain of prefixes.

The proof combines these bounds using Hall's theorem, verifies both
loads after an increment and constructs the full monotone family.
The two local graph inequalities remain open in this reduction.
-/

open Finset OMA.S_vizing_independence_critical_graphs
open scoped Classical

variable {V E : Type}
variable {V E : Type}

/-- Choose the k smallest external degrees together with a separating threshold. -/
private lemma lowPart (d : ℕ) (w : V → ℕ) (B : Finset V) (k : ℕ)
    (h : k ≤ B.card) (hb : ∀ y ∈ B, w y ≤ d) :
    ∃ C ⊆ B, C.card = k ∧ ∃ s ≤ d, (∀ y ∈ C, w y ≤ s) ∧
      ∀ y ∈ B, y ∉ C → s ≤ w y := by
  classical
  induction k generalizing B with
  | zero => exact ⟨∅, empty_subset _, rfl, 0, Nat.zero_le _, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,hmin⟩ := B.exists_min_image w (card_pos.mp (by omega))
    have hk : k ≤ (B.erase x).card := by rw [card_erase_of_mem hx]; omega
    obtain ⟨C,hC,hcard,s,hs,hlo,hhi⟩ :=
      ih _ hk (fun y hy => hb _ (mem_erase.mp hy).2)
    have hn : x ∉ C := fun h' => notMem_erase _ _ (hC h')
    refine ⟨insert x C, insert_subset hx (hC.trans (erase_subset _ _)),
      by rw [card_insert_of_notMem hn, hcard], max (w x) s, max_le (hb x hx) hs, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_max_left _ _
      · exact le_max_of_le_right (hlo y hy)
    · intro y hy hnot
      simp only [mem_insert, not_or] at hnot
      exact max_le (hmin y hy) (hhi _ (mem_erase.mpr ⟨hnot.1, hy⟩) hnot.2)

private lemma countFibers [DecidableEq V] (T : Finset E) (R : Finset V) (f : E → V)
    (h : ∀ e ∈ T, f e ∈ R) :
    T.card = ∑ y ∈ R, (T.filter fun e => y = f e).card := by
  classical
  simpa only [eq_comm] using
    (card_eq_sum_card_fiberwise (f := f) (s := T) (t := R) (fun e he => h e he))

/-- The test at d - s charges every remaining edge to a low vertex. -/
private lemma payCut [DecidableEq E] [DecidableEq V] (l r : E → V) (U : Finset E) (A B : Finset V)
    (side : ∀ e ∈ U, l e ∈ A ∧ r e ∈ B)
    (d : ℕ) (w : V → ℕ) (hw : ∀ y ∈ B, w y ≤ d)
    (tests : ∀ t ≤ d, ∃ F ⊆ U, (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
      ∀ e ∈ U, e ∉ F → t + ((U \ F).filter fun f => r e = r f).card + w (r e) ≤ d) :
    ∃ C ⊆ B, C.card = min A.card B.card ∧ U.card + ∑ y ∈ C, w y ≤ d * C.card := by
  classical
  obtain ⟨C,hC,hsize,s,hs,hl,hr,heq⟩ : ∃ C ⊆ B, C.card = min A.card B.card ∧
      ∃ s ≤ d, (∀ y ∈ C, w y ≤ s) ∧ (∀ y ∈ B, y ∉ C → s ≤ w y) ∧
      (C.card = A.card ∨ s = d) := by
    by_cases h : A.card ≤ B.card
    · obtain ⟨C,hC,hk,s,hs,hl,hr⟩ := lowPart d w B _ h hw
      exact ⟨C,hC,hk.trans (min_eq_left h).symm,s,hs,hl,hr,.inl hk⟩
    · exact ⟨B,Subset.rfl,(min_eq_right (by omega)).symm,d,le_rfl,hw,
        fun _ hy hn => (hn hy).elim,.inr rfl⟩
  refine ⟨C,hC,hsize,?_⟩
  obtain ⟨F,hF,hL,hR⟩ := tests (d-s) (Nat.sub_le ..)
  have hleft : F.card ≤ C.card * (d-s) := by
    rw [countFibers F A l (fun e he => (side e (hF he)).1)]
    have hmul : C.card * (d-s) = A.card * (d-s) := by
      rcases heq with h|h <;> simp [h]
    rw [hmul, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun x _ => hL x
  have hright : ∀ e ∈ U \ F, r e ∈ C := by
    intro e he
    obtain ⟨hu,hf⟩ := mem_sdiff.mp he
    by_contra hn
    have h1 := hr _ (side e hu).2 hn
    have h2 := hR e hu hf
    have h3 : 0 < ((U \ F).filter fun f => r e = r f).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    omega
  have hrest : (U \ F).card + ∑ y ∈ C, w y ≤ C.card * s := by
    rw [countFibers _ C r hright, ← sum_add_distrib, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ ?_
    intro y hy
    by_cases h0 : ((U \ F).filter fun f => y = r f).card = 0
    · rw [h0, zero_add]
      exact hl y hy
    obtain ⟨e,he⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
    obtain ⟨hef,rfl⟩ := mem_filter.mp he
    have ht := hR _ (mem_sdiff.mp hef).1 (mem_sdiff.mp hef).2
    omega
  have htotal : C.card * (d-s) + C.card * s = d * C.card := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hs, Nat.mul_comm]
  have := card_sdiff_add_card_eq_card hF
  omega

variable {n : ℕ}

/-- A deleted cut edge leaves a proper coloring on every edge outside the cut. -/
private lemma offColor (G : SimpleGraph (Fin n)) (hc : IsCritical G)
    (hd : 0 < G.maxDegree) (U : Finset G.edgeSet) (hu : U.Nonempty) :
    ∃ c : G.edgeSet → Fin G.maxDegree, ∀ e ∉ U, ∀ f ∉ U, c e = c f →
      ∀ y : Fin n, y ∈ e.val → y ∈ f.val → e = f := by
  obtain ⟨z,hz⟩ := hu
  obtain ⟨p,hp⟩ := hc.2.2 z.val z.property
  let lift (e : G.edgeSet) (he : e ∉ U) : (G.deleteEdges {z.val}).edgeSet :=
    ⟨e.val, by
      rw [SimpleGraph.edgeSet_deleteEdges]
      refine ⟨e.property, ?_⟩
      intro heq
      have : e = z := Subtype.ext (Set.mem_singleton_iff.mp heq)
      exact he (this.symm ▸ hz)⟩
  refine ⟨fun e => if h : e ∈ U then ⟨0,hd⟩ else p (lift e h), ?_⟩
  intro e he f hf heq y hey hfy
  simp only [dif_neg he, dif_neg hf] at heq
  by_contra hne
  exact hp (lift e he) (lift f hf) (fun h => hne (Subtype.ext (congrArg (fun a : (G.deleteEdges {z.val}).edgeSet => a.val) h)))
    ⟨y,hey,hfy⟩ heq

private lemma matchCount (G : SimpleGraph (Fin n)) (Z : Finset (Fin n))
    (W : Finset G.edgeSet) (c : G.edgeSet → Fin G.maxDegree)
    (proper : ∀ e ∈ W, ∀ f ∈ W, c e = c f →
      ∀ y : Fin n, y ∈ e.val → y ∈ f.val → e = f)
    (place : ∀ e ∈ W, ∀ y : Fin n, y ∈ e.val → y ∈ Z) :
    W.card ≤ G.maxDegree * (Z.card / 2) := by
  classical
  rw [countFibers W univ c (fun _ _ => mem_univ _)]
  refine le_trans (sum_le_card_nsmul _ _ (Z.card / 2) ?_) (by simp)
  intro i _
  let T := W.filter fun e => i = c e
  let ends : G.edgeSet → Finset (Fin n) := fun e => e.val.toFinset
  have inside : T.biUnion ends ⊆ Z := by
    intro y hy
    obtain ⟨e,he,hey⟩ := mem_biUnion.mp hy
    exact place e (mem_filter.mp he).1 _ (Sym2.mem_toFinset.mp hey)
  have apart : (↑T : Set G.edgeSet).PairwiseDisjoint ends := by
    intro e he f hf hne
    change Disjoint (ends e) (ends f)
    rw [disjoint_left]
    intro y hey hfy
    obtain ⟨hew,hei⟩ := mem_filter.mp he
    obtain ⟨hfw,hfi⟩ := mem_filter.mp hf
    exact hne (proper e hew f hfw (hei.symm.trans hfi) _
      (Sym2.mem_toFinset.mp hey) (Sym2.mem_toFinset.mp hfy))
  have h := card_le_card inside
  rw [card_biUnion apart, sum_const_nat (m := 2) (fun e _ =>
    e.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property))] at h
  change T.card ≤ _
  omega

/-- Outside edges touching C are charged at least once and internal edges twice. -/
private lemma countOutside (G : SimpleGraph (Fin n)) (O : Finset G.edgeSet)
    (C : Finset (Fin n)) :
    O.card + (O.filter (fun e => e.val.toFinset ⊆ C)).card ≤
      (O.filter (fun e => ∀ y ∈ C, y ∉ e.val)).card +
      ∑ y ∈ C, (O.filter (fun e => y ∈ e.val)).card := by
  classical
  have h : O.card = ∑ _e ∈ O, (1:ℕ) := by simp
  rw [h, card_filter, card_filter]
  simp_rw [card_filter]
  rw [sum_comm (s := C) (t := O), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e he
  rw [← card_filter]
  by_cases sub : e.val.toFinset ⊆ C
  · have eq : (C.filter fun y => y ∈ e.val) = e.val.toFinset := by
      ext y
      simp only [mem_filter, Sym2.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨sub (Sym2.mem_toFinset.mpr h),h⟩⟩
    rw [if_pos sub,eq,e.val.card_toFinset_of_not_isDiag (G.not_isDiag_of_mem_edgeSet e.property)]
    omega
  · rw [if_neg sub]
    by_cases h0 : ∀ y ∈ C, y ∉ e.val
    · rw [if_pos h0]; omega
    · push Not at h0
      obtain ⟨y,hy,hy'⟩ := h0
      have : 0 < (C.filter fun y => y ∈ e.val).card :=
        card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hy'⟩⟩
      omega

/-- A feasible cut in a critical graph cannot occur in the overfull regime.
The excess slack even pays for every internal edge in a suitable low part. -/
private lemma cutDensity (G : SimpleGraph (Fin n)) (hc : IsCritical G)
    (hd : 0 < G.maxDegree) (A : Finset (Fin n)) (U : Finset G.edgeSet)
    (hu : U.Nonempty) (l r : G.edgeSet → Fin n)
    (side : ∀ e ∈ U, l e ∈ A ∧ r e ∉ A)
    (away : ∀ e ∉ U, ∀ y : Fin n, y ∈ e.val → y ∉ A)
    (tests : ∀ t ≤ G.maxDegree, ∃ F ⊆ U, (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
      ∀ e ∈ U, e ∉ F → t + ((U \ F).filter fun f => r e = r f).card +
        ((univ \ U).filter fun f => r e ∈ f.val).card ≤ G.maxDegree) :
    ∃ C ⊆ univ \ A, C.card = min A.card (n-A.card) ∧
      G.edgeFinset.card + ((univ \ U).filter fun e => e.val.toFinset ⊆ C).card ≤
        G.maxDegree * (C.card + ((n - A.card - C.card) / 2)) := by
  classical
  let B := univ \ A
  let O := univ \ U
  let w := fun y : Fin n => (O.filter fun f => y ∈ f.val).card
  obtain ⟨c,hc'⟩ := offColor G hc hd U hu
  have hw (y : Fin n) (_ : y ∈ B) : w y ≤ G.maxDegree := by
    have h : Set.InjOn c ↑(O.filter fun f => y ∈ f.val) := by
      intro e he f hf eq
      obtain ⟨he,hey⟩ := mem_filter.mp he
      obtain ⟨hf,hfy⟩ := mem_filter.mp hf
      exact hc' e (mem_sdiff.mp he).2 f (mem_sdiff.mp hf).2 eq y hey hfy
    unfold w
    rw [← card_image_iff.mpr h]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have hside (e) (he : e ∈ U) : l e ∈ A ∧ r e ∈ B :=
    ⟨(side e he).1,mem_sdiff.mpr ⟨mem_univ _,(side e he).2⟩⟩
  obtain ⟨C,hC,hsize,hbound⟩ := payCut l r U A B hside G.maxDegree w hw tests
  have hb : B.card = n - A.card := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin]
  rw [hb] at hsize
  refine ⟨C,hC,hsize,?_⟩
  let W := O.filter fun e => ∀ y ∈ C, y ∉ e.val
  have hw' (e) (he : e ∈ W) : e ∉ U := (mem_sdiff.mp (mem_filter.mp he).1).2
  have hmatch : W.card ≤ G.maxDegree * ((B \ C).card / 2) := by
    apply matchCount G (B \ C) W c
    · intro e he f hf
      exact hc' e (hw' e he) f (hw' f hf)
    · intro e he y hy
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, away _ (hw' e he) y hy⟩,
        fun hyC => (mem_filter.mp he).2 _ hyC hy⟩
  rw [card_sdiff_of_subset hC, hb] at hmatch
  have hcount : O.card + (O.filter (fun e => e.val.toFinset ⊆ C)).card ≤
      W.card + ∑ y ∈ C, w y := countOutside G O C
  have hu' : O.card + U.card = G.edgeFinset.card := by
    simpa only [card_univ, SimpleGraph.card_edgeSet] using
      (card_sdiff_add_card_eq_card (subset_univ U))
  rw [Nat.mul_add]
  change G.edgeFinset.card + (O.filter (fun e => e.val.toFinset ⊆ C)).card ≤ _
  omega

variable {V E : Type}

/-- Reserve the forced slots, then match all other demands in their complement. -/
private lemma pickSlots [DecidableEq V] (T : Finset V) (N : V → Finset V)
    (collision : ∀ y ∈ T, ∀ z ∈ T, (N y).card = 1 → (N z).card = 1 →
      ∀ x ∈ N y, x ∈ N z → y = z)
    (expand : let P := T.filter fun y => (N y).card = 1
              ∀ S ⊆ T \ P, S.card ≤ ((S.biUnion N) \ (P.biUnion N)).card) :
    ∃ f : T → V, Function.Injective f ∧ ∀ y : T, f y ∈ N y.val := by
  classical
  let P := T.filter fun y => (N y).card = 1
  have hall (S : Finset V) (hs : S ⊆ T) : S.card ≤ (S.biUnion N).card := by
    let A := S ∩ P
    let B := S \ P
    have hd : (↑A : Set V).PairwiseDisjoint N := by
      intro y hy z hz hne
      change Disjoint (N y) (N z)
      rw [disjoint_left]
      intro x hxy hxz
      obtain ⟨hyS,hyP⟩ := mem_inter.mp hy
      obtain ⟨hzS,hzP⟩ := mem_inter.mp hz
      exact hne (collision y (hs hyS) z (hs hzS)
        (mem_filter.mp hyP).2 (mem_filter.mp hzP).2 x hxy hxz)
    have ha : (A.biUnion N).card = A.card := by
      rw [card_biUnion hd, sum_const_nat (m := 1)
        (fun _ h => (mem_filter.mp (mem_inter.mp h).2).2), mul_one]
    have hb : B.card ≤ ((B.biUnion N) \ (P.biUnion N)).card :=
      expand B (fun _ h => mem_sdiff.mpr ⟨hs (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
    have sub (R : Finset V) (h : R ⊆ S) : R.biUnion N ⊆ S.biUnion N := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨y,h hy,hxy⟩
    have inj : A.biUnion N ∪ ((B.biUnion N) \ (P.biUnion N)) ⊆ S.biUnion N :=
      union_subset (sub A inter_subset_left)
        ((sdiff_subset).trans (sub B sdiff_subset))
    have dis : Disjoint (A.biUnion N) ((B.biUnion N) \ (P.biUnion N)) := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
      exact (mem_sdiff.mp hx').2 (mem_biUnion.mpr ⟨y,(mem_inter.mp hy).2,hxy⟩)
    have h := card_le_card inj
    rw [card_union_of_disjoint dis,ha] at h
    have eq : B.card + A.card = S.card := card_sdiff_add_card_inter S P
    omega
  apply (all_card_le_biUnion_card_iff_existsInjective' (fun y : T => N y.val)).mp
  intro W
  have h := hall (W.image Subtype.val) (by
    intro y hy
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    exact z.property)
  rw [card_image_of_injective _ Subtype.val_injective] at h
  apply h.trans
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_biUnion.mpr ⟨z,hz,hxy⟩

/-- Select a single new edge at every tight right endpoint. Their left
endpoints are distinct, so the left loads grow by at most one. -/
private lemma advance [Fintype V] [DecidableEq V] [DecidableEq E]
    (l r : E → V) (w : V → ℕ) (U F : Finset E) (d t : ℕ)
    (hs : F ⊆ U) (hl : ∀ x, (F.filter fun e => x = l e).card ≤ t)
    (hr : ∀ e ∈ U, e ∉ F → t + ((U \ F).filter fun f => r e = r f).card + w (r e) ≤ d)
    (slots :
      let R := fun y => (U \ F).filter fun e => y = r e
      let T := univ.filter fun y => (R y).Nonempty ∧ t + (R y).card + w y = d
      ∃ f : T → V, Function.Injective f ∧ ∀ y : T, f y ∈ (R y.val).image l) :
    ∃ K, F ⊆ K ∧ K ⊆ U ∧ (∀ x, (K.filter fun e => x = l e).card ≤ t+1) ∧
      ∀ e ∈ U, e ∉ K → t+1 + ((U \ K).filter fun f => r e = r f).card + w (r e) ≤ d := by
  classical
  let R := fun y => (U \ F).filter fun e => y = r e
  let T := univ.filter fun y => (R y).Nonempty ∧ t + (R y).card + w y = d
  obtain ⟨f,hinj,hf⟩ := slots
  have ex : ∀ y : T, ∃ e ∈ R y.val, l e = f y := fun y => mem_image.mp (hf y)
  choose p hp hpf using ex
  let L := univ.image p
  have hL : L ⊆ U := by
    intro e he
    obtain ⟨y,_,rfl⟩ := mem_image.mp he
    exact (mem_sdiff.mp (mem_filter.mp (hp y)).1).1
  refine ⟨F ∪ L, subset_union_left, union_subset hs hL, ?_, ?_⟩
  · intro x
    have small : (L.filter fun e => x = l e).card ≤ 1 := by
      rw [card_le_one]
      intro e he g hg
      obtain ⟨he,hxe⟩ := mem_filter.mp he
      obtain ⟨hg,hxg⟩ := mem_filter.mp hg
      obtain ⟨y,_,rfl⟩ := mem_image.mp he
      obtain ⟨z,_,rfl⟩ := mem_image.mp hg
      exact congrArg p (hinj (by rw [← hpf, ← hpf, ← hxe, ← hxg]))
    rw [filter_union]
    exact (card_union_le _ _).trans (Nat.add_le_add (hl x) small)
  · intro e he he'
    have hF : e ∉ F := fun h => he' (mem_union_left _ h)
    let Q := (U \ (F ∪ L)).filter fun g => r e = r g
    have sub : Q ⊆ R (r e) := by
      intro g hg
      obtain ⟨h,hg'⟩ := mem_filter.mp hg
      obtain ⟨hu,ho⟩ := mem_sdiff.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,fun h => ho (mem_union_left _ h)⟩,hg'⟩
    have le : t + (R (r e)).card + w (r e) ≤ d := hr e he hF
    change t+1 + Q.card + w (r e) ≤ d
    by_cases h : t + (R (r e)).card + w (r e) = d
    · have mem : r e ∈ T :=
        mem_filter.mpr ⟨mem_univ _,⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,hF⟩,rfl⟩⟩,h⟩
      let y : T := ⟨r e,mem⟩
      have lt : Q.card < (R (r e)).card := by
        apply card_lt_card
        refine ⟨sub,fun back => ?_⟩
        have hno := (mem_sdiff.mp (mem_filter.mp (back (hp y))).1).2
        exact hno (mem_union_right _ (mem_image_of_mem p (mem_univ y)))
      omega
    · have := card_le_card sub
      omega

/-- The induction only needs an extension criterion for inclusion-maximal
interior states. The first and last states can be supplied separately. -/
private lemma chainOfSteps [Fintype E] (P : ℕ → Finset E → Prop) (d : ℕ)
    (has : ∀ t ≤ d, ∃ F, P t F)
    (beginning : ∀ F, P 0 F → F = ∅)
    (last : ∀ F t, P t F → ∀ K, P d K → F ⊆ K)
    (go : ∀ t, 0 < t → t+1 < d → ∀ F, P t F →
      (∀ K, P t K → F ⊆ K → K ⊆ F) → ∃ L, F ⊆ L ∧ P (t+1) L) :
    ∃ F : ℕ → Finset E, Monotone F ∧ ∀ t ≤ d, P t (F t) := by
  classical
  have step (t : ℕ) (ht : t < d) (F : Finset E) (hf : P t F) :
      ∃ L, F ⊆ L ∧ P (t+1) L := by
    by_cases h0 : t = 0
    · subst t
      obtain ⟨L,hL⟩ := has 1 ht
      exact ⟨L,by rw [beginning F hf]; exact empty_subset _,hL⟩
    by_cases hend : t+1 = d
    · obtain ⟨K,hK⟩ := has d le_rfl
      exact ⟨K,last _ _ hf _ hK,hend.symm ▸ hK⟩
    let choices := univ.filter fun K : Finset E => P t K ∧ F ⊆ K
    obtain ⟨M,hM,hmax⟩ := choices.exists_max_image Finset.card
      ⟨F,mem_filter.mpr ⟨mem_univ _,hf,Subset.rfl⟩⟩
    obtain ⟨hm,hfm⟩ := (mem_filter.mp hM).2
    have sat : ∀ K, P t K → M ⊆ K → K ⊆ M := by
      intro K hK hmk
      have le := hmax K (mem_filter.mpr ⟨mem_univ _,hK,hfm.trans hmk⟩)
      exact (eq_of_subset_of_card_le hmk le).symm.subset
    obtain ⟨L,hml,hL⟩ := go t (by omega) (by omega) M hm sat
    exact ⟨L,hfm.trans hml,hL⟩
  have build : ∀ k ≤ d, ∃ F : ℕ → Finset E, Monotone F ∧ ∀ t ≤ k, P t (F t) := by
    intro k hk
    induction k with
    | zero =>
      obtain ⟨K,hK⟩ := has 0 hk
      exact ⟨fun _ => K,monotone_const,fun t ht => by
        have : t = 0 := by omega
        subst t; exact hK⟩
    | succ k ih =>
      obtain ⟨F,hm,hF⟩ := ih (by omega)
      obtain ⟨K,hK,hgood⟩ := step k hk (F k) (hF k le_rfl)
      refine ⟨fun t => if t ≤ k then F t else K,?_,?_⟩
      · intro i j hij
        dsimp only
        split <;> split
        · exact hm hij
        · exact (hm ‹i ≤ k›).trans hK
        · omega
        · exact le_rfl
      · intro i hi
        dsimp only
        split
        · exact hF _ ‹i ≤ k›
        · have : i = k+1 := by omega
          subst i; exact hgood
  exact build d le_rfl

/-- Exclude a collision of two compulsory slots in a maximal prefix. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → 7 ≤ G.maxDegree →
    ∀ (A : Finset (Fin n)) (l r : G.edgeSet → Fin n),
    let d := G.maxDegree
    let cut := fun B : Finset (Fin n) => (univ : Finset G.edgeSet).filter
      fun e => ∃ y ∈ B, y ∈ e.val
    let U := cut A
    let w := fun B (y : Fin n) => ((univ \ cut B).filter fun e => y ∈ e.val).card
    let pass := fun B (t : ℕ) (F : Finset G.edgeSet) =>
      F ⊆ cut B ∧ (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
      ∀ e ∈ cut B, e ∉ F → t + (((cut B) \ F).filter fun f => r e = r f).card + w B (r e) ≤ d
    U.Nonempty → (∀ e ∈ U, l e ∈ A ∧ r e ∉ A ∧ e.val = s(l e, r e)) →
    (∀ t ≤ d, ∃ F, pass A t F) →
    (∀ B ⊂ A, (cut B).Nonempty → ¬ ∀ t ≤ d, ∃ F, pass B t F) →
    (∃ C ⊆ univ \ A, C.card = min A.card (n-A.card) ∧
      G.edgeFinset.card + ((univ \ U).filter fun e => e.val.toFinset ⊆ C).card ≤
        d * (C.card + ((n - A.card - C.card) / 2))) →
    ∀ t, 0 < t → t+1 < d → ∀ F, pass A t F →
    (∀ K, pass A t K → F ⊆ K → K ⊆ F) →
    let R := fun y => (U \ F).filter fun e => y = r e
    let T := univ.filter fun y => (R y).Nonempty ∧ t + (R y).card + w A y = d
    let N := fun y => (R y).image l
    ∀ y ∈ T, ∀ z ∈ T, (N y).card = 1 → (N z).card = 1 →
      ∀ x ∈ N y, x ∈ N z → y = z

/-- For flexible tight demands, establish expansion after deleting the
left endpoints already required by the compulsory slots. -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsCritical G → 7 ≤ G.maxDegree →
    ∀ (A : Finset (Fin n)) (l r : G.edgeSet → Fin n),
    let d := G.maxDegree
    let cut := fun B : Finset (Fin n) => (univ : Finset G.edgeSet).filter
      fun e => ∃ y ∈ B, y ∈ e.val
    let U := cut A
    let w := fun B (y : Fin n) => ((univ \ cut B).filter fun e => y ∈ e.val).card
    let pass := fun B (t : ℕ) (F : Finset G.edgeSet) =>
      F ⊆ cut B ∧ (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
      ∀ e ∈ cut B, e ∉ F → t + (((cut B) \ F).filter fun f => r e = r f).card + w B (r e) ≤ d
    U.Nonempty → (∀ e ∈ U, l e ∈ A ∧ r e ∉ A ∧ e.val = s(l e, r e)) →
    (∀ t ≤ d, ∃ F, pass A t F) →
    (∀ B ⊂ A, (cut B).Nonempty → ¬ ∀ t ≤ d, ∃ F, pass B t F) →
    (∃ C ⊆ univ \ A, C.card = min A.card (n-A.card) ∧
      G.edgeFinset.card + ((univ \ U).filter fun e => e.val.toFinset ⊆ C).card ≤
        d * (C.card + ((n - A.card - C.card) / 2))) →
    ∀ t, 0 < t → t+1 < d → ∀ F, pass A t F →
    (∀ K, pass A t K → F ⊆ K → K ⊆ F) →
    let R := fun y => (U \ F).filter fun e => y = r e
    let T := univ.filter fun y => (R y).Nonempty ∧ t + (R y).card + w A y = d
    let N := fun y => (R y).image l
    let P := T.filter fun y => (N y).card = 1
    ∀ S ⊆ T \ P, S.card ≤ ((S.biUnion N) \ (P.biUnion N)).card

theorem main : H1 → H2 → OMA.R_vizing_independence_critical_graphs_R1_H2_R3.H2 := by
  classical
  intro h1 h2 n G hc hd A ha hmin
  obtain ⟨l,r,⟨hne,ho⟩,htests⟩ := ha
  let d := G.maxDegree
  let cut := fun B : Finset (Fin n) => (univ : Finset G.edgeSet).filter
    fun e => ∃ y ∈ B, y ∈ e.val
  let U := cut A
  let w := fun B (y : Fin n) => ((univ \ cut B).filter fun e => y ∈ e.val).card
  let pass := fun B (t : ℕ) (F : Finset G.edgeSet) =>
    F ⊆ cut B ∧ (∀ x, (F.filter fun e => x = l e).card ≤ t) ∧
    ∀ e ∈ cut B, e ∉ F → t + (((cut B) \ F).filter fun f => r e = r f).card + w B (r e) ≤ d
  let touch := fun e f : G.edgeSet => ∃ y : Fin n, y ∈ e.val ∧ y ∈ f.val
  let cost := fun B (e : G.edgeSet) => (@Finset.filter G.edgeSet (touch e) (fun f => Classical.propDecidable _) (univ \ cut B)).card
  let original := fun (X Y : Type) (a b : X → Y) (c : X → ℕ)
      (W : Finset X) (t : ℕ) (F : Finset X) =>
    F ⊆ W ∧ (∀ x, (F.filter fun f => x = a f).card ≤ t) ∧
    ∀ e ∈ W, e ∉ F → t + ((W \ F).filter fun f => b e = b f).card + c e ≤ d
  let raw := fun B => original G.edgeSet (Fin n) l r (cost B) (cut B)
  change ∀ t ≤ d, ∃ F, raw A t F at htests
  change ∀ e ∈ U, l e ∈ A ∧ r e ∉ A ∧ e.val = s(l e,r e) at ho
  have side (B : Finset (Fin n)) (hb : B ⊆ A) (e) (he : e ∈ cut B) :
      l e ∈ B ∧ r e ∉ B ∧ e.val = s(l e,r e) := by
    obtain ⟨y,hy,hey⟩ := (mem_filter.mp he).2
    obtain ⟨_,hr,heq⟩ := ho _ (mem_filter.mpr ⟨mem_univ _,y,hb hy,hey⟩)
    rw [heq,Sym2.mem_iff] at hey
    have : y = l e := hey.resolve_right (fun h => hr (h ▸ hb hy))
    exact ⟨this ▸ hy,fun hr' => hr (hb hr'),heq⟩
  have away (B : Finset (Fin n)) (e) (he : e ∉ cut B) (y) (hy : y ∈ e.val) : y ∉ B :=
    fun h => he (mem_filter.mpr ⟨mem_univ _,y,h,hy⟩)
  have charge (B) (hb : B ⊆ A) (e) (he : e ∈ cut B) : cost B e = w B (r e) := by
    unfold cost w
    congr 1
    ext f
    simp only [mem_filter,mem_sdiff,mem_univ,true_and]
    refine and_congr_right fun hf => ?_
    obtain ⟨hl,_,heq⟩ := side B hb e he
    constructor
    · rintro ⟨y,hey,hyf⟩
      rw [heq,Sym2.mem_iff] at hey
      rcases hey with h|h
      · exact (away B f hf _ hyf (h.symm ▸ hl)).elim
      · exact h ▸ hyf
    · exact fun h => ⟨r e, by rw [heq]; simp, h⟩
  have castTest (B) (hb : B ⊆ A) (t) (F) : raw B t F ↔ pass B t F := by
    dsimp only [raw, original, pass]
    apply and_congr_right
    intro _
    apply and_congr
    · congr!
    · apply forall_congr'
      intro e
      apply forall_congr'
      intro he
      rw [charge B hb e he]
      congr!
  have good : ∀ t ≤ d, ∃ F, pass A t F := by
    intro t ht
    obtain ⟨F,hF⟩ := htests t ht
    exact ⟨F,(castTest A Subset.rfl t F).mp hF⟩
  have least : ∀ B ⊂ A, (cut B).Nonempty → ¬ ∀ t ≤ d, ∃ F, pass B t F := by
    intro B hb hB hall
    apply hmin B hb
    refine ⟨l,r,⟨hB,side B hb.1⟩,?_⟩
    intro t ht
    obtain ⟨F,hF⟩ := hall t ht
    exact ⟨F,(castTest B hb.1 t F).mpr hF⟩

  have den := cutDensity G hc (by omega) A U hne l r
    (fun e he => ⟨(ho e he).1,(ho e he).2.1⟩) (away A) good
  have bot : ∀ F, pass A 0 F → F = ∅ := by
    intro F hf
    apply eq_empty_of_forall_notMem
    intro e he
    have h := hf.2.1 (l e)
    have : 0 < (F.filter fun f => l e = l f).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,rfl⟩⟩
    omega
  have top : ∀ F t, pass A t F → ∀ K, pass A d K → F ⊆ K := by
    intro F t hf K hk e he
    by_contra hn
    have h := hk.2.2 e (hf.1 he) hn
    have : 0 < ((cut A \ K).filter fun f => r e = r f).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hf.1 he, hn⟩,rfl⟩⟩
    omega
  have go : ∀ t, 0 < t → t+1 < d → ∀ F, pass A t F →
      (∀ K, pass A t K → F ⊆ K → K ⊆ F) → ∃ L, F ⊆ L ∧ pass A (t+1) L := by
    intro t ht htd F hf hm
    have simple := h1 n G hc hd A l r hne ho good least den t ht htd F hf hm
    have multi := h2 n G hc hd A l r hne ho good least den t ht htd F hf hm
    apply advance l r (w A) U F d t hf.1 hf.2.1 hf.2.2
    dsimp only
    exact pickSlots _ _ simple multi
  obtain ⟨F,hm,hf⟩ := chainOfSteps (pass A) d good bot top go
  exact ⟨l,r,⟨hne,ho⟩,F,hm,fun t ht => (castTest A Subset.rfl t (F t)).mpr (hf t ht)⟩

end OMA.R_vizing_independence_critical_graphs_R1_H2_R3_H2_R1
