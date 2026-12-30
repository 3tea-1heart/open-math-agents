import OMAStatements.S_mse_23945_c2
import Mathlib

/-!
# Reduction mse-23945-c2.R1 of Reconstruction Conjecture and Partial 2-trees

Credit: @doncan-orozco

Here `H` is an arbitrary graph with the deck of `G`; it is not assumed to be free of `K₄` minors.

Proved in this file:
* edge count, degrees and connectedness agree along the deck bijection;
* disconnected graphs (Kelly): induced copies are counted over the deck, the number of components of
  each isomorphism type follows by downward induction on the order, and the components are glued;
* if some vertex of `H` has degree at most one, then `H` has no `K₄` minor (`b1_recognise`);
* the four hypotheses together are equivalent to the problem (`exact_equivalence`).

Reused, in the section `PartialTwoTree`, from the merged reduction of the sibling problem mse-23945:
the degree-forced case, the orders three and four, and the bound of Dirac (a graph without `K₄` minor
has a vertex of degree at most two).
Source: reductions/mse-23945.R1.H2.R1.lean

Left as steps:
* `H1`, open: a vertex of degree one, both graphs without `K₄` minor;
* `H2`, open: 2-connected, both graphs without `K₄` minor;
* `H3`, recognition: no graph with a `K₄` minor has the deck of a 2-connected graph without one;
* `H4`, known (Bondy, On Ulam's conjecture for separable graphs, Pacific J. Math. 31, 1969): a cut
  vertex and minimum degree at least two.
-/

namespace OMA.R_mse_23945_c2_R1

open OMA.S_mse_23945_c2

/-- edges of a card plus the degree of the deleted vertex -/
theorem ncard_card {V : Type} [Fintype V] (G : SimpleGraph V) (v : V) :
    (G.induce {u : V | u ≠ v}).edgeSet.ncard + (G.neighborSet v).ncard = G.edgeSet.ncard := by
  classical
  have h := (G.card_edgeFinset_induce_compl_singleton v).trans (G.card_edgeFinset_deleteIncidenceSet v)
  have h2 := G.degree_le_card_edgeFinset v
  have e : ({u : V | u ≠ v} : Set V) = {v}ᶜ := by ext; simp
  rw [e, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  simp only [SimpleGraph.edgeFinset, SimpleGraph.degree, SimpleGraph.neighborFinset] at h h2 ⊢
  convert Nat.sub_add_cancel h2 using 2

theorem sum_deg {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v, (G.neighborSet v).ncard = 2 * G.edgeSet.ncard := by
  classical
  have h := G.sum_degrees_eq_twice_card_edges
  simpa [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset, SimpleGraph.degree,
    SimpleGraph.neighborFinset] using h

theorem iso_edges {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard :=
  Nat.card_congr e.mapEdgeSet

theorem edges_eq {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V) {G H : SimpleGraph V}
    (σ : V ≃ V)
    (h : ∀ v, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have key : ∀ K : SimpleGraph V, ∑ v, (K.induce {u : V | u ≠ v}).edgeSet.ncard
      + 2 * K.edgeSet.ncard = Fintype.card V * K.edgeSet.ncard := by
    intro K
    rw [← sum_deg, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun v _ => ncard_card K v)]
    simp
  have e1 : ∑ v, (G.induce {u : V | u ≠ v}).edgeSet.ncard
      = ∑ v, (H.induce {u : V | u ≠ v}).edgeSet.ncard := by
    rw [← Equiv.sum_comp σ (fun v => (H.induce {u : V | u ≠ v}).edgeSet.ncard)]
    exact Finset.sum_congr rfl (fun v _ => iso_edges (h v).some)
  have a := key G
  have b := key H
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hV
  rw [hm] at a b
  nlinarith

theorem deg_eq {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V) {G H : SimpleGraph V}
    (σ : V ≃ V)
    (h : ∀ v, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard := by
  have a := ncard_card G v
  have b := ncard_card H (σ v)
  have c := iso_edges (h v).some
  have d := edges_eq hV σ h
  omega

theorem conn_of_conn {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V) {G H : SimpleGraph V}
    (σ : V ≃ V)
    (h : ∀ v, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hH : H.Connected) : G.Connected := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := hH.exists_connected_induce_compl_singleton_of_finite_nontrivial
  have e : ({u : V | u ≠ w} : Set V) = {w}ᶜ := by ext; simp
  have hc : (G.induce {u : V | u ≠ σ.symm w}).Connected := by
    have f := (h (σ.symm w)).some
    rw [σ.apply_symm_apply, e] at f
    exact (f.connected_iff).mpr hw
  have hd := deg_eq hV σ h (σ.symm w)
  rw [σ.apply_symm_apply] at hd
  obtain ⟨x, hx⟩ := hH.preconnected.exists_adj_of_nontrivial w
  have hpos : 0 < (H.neighborSet w).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, hx⟩
  obtain ⟨y, hy⟩ := (Set.ncard_pos (Set.toFinite _)).mp (hd ▸ hpos)
  have hy' : G.Adj (σ.symm w) y := hy
  have toY : ∀ z, G.Reachable z y := by
    intro z
    by_cases hz : z = σ.symm w
    · rw [hz]; exact hy'.reachable
    · have := hc.preconnected ⟨z, hz⟩ ⟨y, hy'.ne'⟩
      exact this.map (SimpleGraph.Embedding.induce _).toHom
  have : Nonempty V := ⟨w⟩
  exact ⟨fun a b => (toY a).trans (toY b).symm⟩

theorem iso_of_isolated {V : Type} {G H : SimpleGraph V} (v w : V)
    (e : (G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ w}))
    (hv : ∀ u, ¬ G.Adj v u) (hw : ∀ u, ¬ H.Adj w u) : Nonempty (G ≃g H) := by
  classical
  let f : V → V := fun x => if hx : x ≠ v then (e ⟨x, hx⟩).1 else w
  let g : V → V := fun x => if hx : x ≠ w then (e.symm ⟨x, hx⟩).1 else v
  have fne : ∀ x (hx : x ≠ v), f x = (e ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have fv : f v = w := dif_neg (by simp)
  have gne : ∀ x (hx : x ≠ w), g x = (e.symm ⟨x, hx⟩).1 := fun x hx => dif_pos hx
  have gw : g w = v := dif_neg (by simp)
  refine ⟨⟨⟨f, g, ?_, ?_⟩, ?_⟩⟩
  · intro x
    by_cases hx : x = v
    · rw [hx, fv, gw]
    · rw [fne x hx, gne _ (e ⟨x, hx⟩).2]; simp
  · intro x
    by_cases hx : x = w
    · rw [hx, gw, fv]
    · rw [gne x hx, fne _ (e.symm ⟨x, hx⟩).2]; simp
  · intro a b
    change H.Adj (f a) (f b) ↔ G.Adj a b
    by_cases ha : a = v
    · rw [ha, fv]; exact ⟨fun h => (hw _ h).elim, fun h => (hv _ h).elim⟩
    by_cases hb : b = v
    · rw [hb, fv]; exact ⟨fun h => (hw _ h.symm).elim, fun h => (hv _ h.symm).elim⟩
    rw [fne a ha, fne b hb]
    exact e.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)

theorem isolated_case {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V) {G H : SimpleGraph V}
    (σ : V ≃ V)
    (h : ∀ v, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (v : V) (hv : ∀ u, ¬ G.Adj v u) : Nonempty (G ≃g H) := by
  have hd := deg_eq hV σ h v
  have h0 : (G.neighborSet v) = ∅ := Set.eq_empty_of_forall_notMem hv
  rw [h0, Set.ncard_empty] at hd
  have h1 := (Set.ncard_eq_zero (Set.toFinite _)).mp hd.symm
  exact iso_of_isolated v (σ v) (h v).some hv
    (fun u hu => Set.eq_empty_iff_forall_notMem.mp h1 u hu)



theorem k1_img {V U : Type} {G : SimpleGraph V} {H : SimpleGraph U} (f : G ↪g H)
    (S : Set V) : Nonempty (G.induce S ≃g H.induce (f '' S)) :=
  ⟨⟨Equiv.Set.image f S f.injective, fun {a b} => f.map_rel_iff (a := a.1) (b := b.1)⟩⟩

theorem k1_le {V U W : Type} [Finite U] {G : SimpleGraph V} {H : SimpleGraph U} (f : G ↪g H)
    (F : SimpleGraph W) : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard ≤ {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ H ≃g F)}.ncard := by
  rw [← Set.ncard_image_of_injective _ (Set.image_injective.mpr f.injective)]
  apply Set.ncard_le_ncard _ (Set.toFinite _)
  rintro _ ⟨S, ⟨e⟩, rfl⟩
  exact ⟨(k1_img f S).some.symm.trans e⟩

theorem k1_iso {V U W : Type} [Finite V] [Finite U] {G : SimpleGraph V} {H : SimpleGraph U}
    (e : G ≃g H) (F : SimpleGraph W) : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ H ≃g F)}.ncard :=
  le_antisymm (k1_le e.toEmbedding F) (k1_le e.symm.toEmbedding F)

theorem k1_del {V W : Type} (G : SimpleGraph V) (F : SimpleGraph W) (v : V) :
    {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ (G.induce {u : V | u ≠ v}) ≃g F)}.ncard
      = {S : Set V | v ∉ S ∧ Nonempty (G.induce S ≃g F)}.ncard := by
  let f : G.induce {u : V | u ≠ v} ↪g G := SimpleGraph.Embedding.induce _
  have hf : ∀ x, f x = x.1 := fun x => rfl
  rw [← Set.ncard_image_of_injective _ (Set.image_injective.mpr f.injective)]
  congr 1
  ext S
  constructor
  · rintro ⟨T, ⟨e⟩, rfl⟩
    refine ⟨?_, ⟨(k1_img f T).some.symm.trans e⟩⟩
    rintro ⟨x, _, hx⟩
    exact x.2 hx
  · rintro ⟨hv, ⟨e⟩⟩
    have hS : f '' {x | x.1 ∈ S} = S := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hy
        exact ⟨⟨y, fun h => hv (h ▸ hy)⟩, hy, rfl⟩
    refine ⟨{x | x.1 ∈ S}, ?_, hS⟩
    have i := (k1_img f {x | x.1 ∈ S}).some
    rw [hS] at i
    exact ⟨i.trans e⟩

theorem k1_sum {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (F : SimpleGraph W) :
    ∑ v, {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ (G.induce {u : V | u ≠ v}) ≃g F)}.ncard
      = (Fintype.card V - Fintype.card W) * {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard := by
  classical
  have h1 : ∀ v, {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ (G.induce {u : V | u ≠ v}) ≃g F)}.ncard
      = ∑ S ∈ Finset.univ.filter (fun S : Set V => Nonempty (G.induce S ≃g F)),
          if v ∉ S then 1 else 0 := by
    intro v
    rw [k1_del, ← Finset.card_filter, Finset.filter_filter, ← Set.ncard_coe_finset]
    congr 1
    ext S
    simp [and_comm]
  have h2 : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard
      = (Finset.univ.filter (fun S : Set V => Nonempty (G.induce S ≃g F))).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext S
    simp
  rw [Finset.sum_congr rfl (fun v _ => h1 v), Finset.sum_comm, h2, mul_comm]
  apply Finset.sum_const_nat
  intro S hS
  obtain ⟨e⟩ := (Finset.mem_filter.mp hS).2
  have c : S.ncard = Fintype.card W := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr e.toEquiv
  have d := Set.ncard_add_ncard_compl S
  have k : ∑ v : V, (if v ∉ S then 1 else 0) = Sᶜ.ncard := by
    rw [← Finset.card_filter, ← Set.ncard_coe_finset]
    congr 1
    ext v
    simp
  rw [Nat.card_eq_fintype_card] at d
  rw [k]
  omega

theorem kelly {V W : Type} [Fintype V] [Fintype W] (hW : Fintype.card W < Fintype.card V)
    {G H : SimpleGraph V} (hd : SameDeck G H) (F : SimpleGraph W) : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ H ≃g F)}.ncard := by
  obtain ⟨σ, h⟩ := hd
  apply Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hW)
  rw [← k1_sum, ← k1_sum, ← Equiv.sum_comp σ (fun v => {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ (H.induce {u : V | u ≠ v}) ≃g F)}.ncard)]
  exact Finset.sum_congr rfl (fun v _ => k1_iso (h v).some F)


theorem k2_emb {A V : Type} {K : SimpleGraph A} {G : SimpleGraph V} (φ : K ↪g G) (T : Set A) :
    Nonempty (K.induce T ≃g G.induce (φ '' T)) :=
  ⟨⟨Equiv.Set.image φ T φ.injective, by intro a b; exact φ.map_rel_iff⟩⟩

theorem k2_cnt_le {A B W : Type} [Finite B] {K : SimpleGraph A} {K' : SimpleGraph B}
    (e : K ≃g K') (F : SimpleGraph W) : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K ≃g F)}.ncard ≤ {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K' ≃g F)}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun S => e '' S) ?_ ?_ (Set.toFinite _)
  · rintro S ⟨i⟩
    exact ⟨(k2_emb e.toEmbedding S).some.symm.trans i⟩
  · intro S _ T _ h
    exact e.injective.image_injective h

theorem k2_cnt_iso {A B W : Type} [Finite A] [Finite B] {K : SimpleGraph A} {K' : SimpleGraph B}
    (e : K ≃g K') (F : SimpleGraph W) : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K ≃g F)}.ncard = {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K' ≃g F)}.ncard :=
  le_antisymm (k2_cnt_le e F) (k2_cnt_le e.symm F)

theorem k2_sum {V W : Type} [Finite V] (G : SimpleGraph V) [Fintype G.ConnectedComponent]
    (F : SimpleGraph W) (hF : F.Connected) :
    {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = ∑ c : G.ConnectedComponent, {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.toSimpleGraph ≃g F)}.ncard := by
  have h1 : ∀ c : G.ConnectedComponent, {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.toSimpleGraph ≃g F)}.ncard
      = Nat.card {S : Set c.supp // Nonempty ((G.induce c.supp).induce S ≃g F)} := fun c => rfl
  rw [Finset.sum_congr rfl (fun c _ => h1 c), ← Nat.card_sigma]
  symm
  have key : ∀ (c : G.ConnectedComponent) (S : Set c.supp),
      Nonempty ((G.induce c.supp).induce S ≃g G.induce (Subtype.val '' S)) := fun c S =>
    k2_emb (SimpleGraph.Embedding.induce c.supp) S
  let f : (Σ c : G.ConnectedComponent,
      {S : Set c.supp // Nonempty ((G.induce c.supp).induce S ≃g F)}) →
      {S : Set V // Nonempty (G.induce S ≃g F)} :=
    fun x => ⟨Subtype.val '' x.2.1, ⟨(key x.1 x.2.1).some.symm.trans x.2.2.some⟩⟩
  refine Nat.card_eq_of_bijective f ⟨?_, ?_⟩
  · rintro ⟨c, S, hS⟩ ⟨d, T, hT⟩ h
    have h' : (Subtype.val '' S : Set V) = Subtype.val '' T := congrArg Subtype.val h
    obtain ⟨w⟩ := hF.nonempty
    have hx := (hS.some.symm w).2
    have hxT : ((hS.some.symm w).1 : V) ∈ (Subtype.val '' T : Set V) := h' ▸ ⟨_, hx, rfl⟩
    obtain ⟨y, _, hy⟩ := hxT
    have hc : G.connectedComponentMk ((hS.some.symm w).1 : V) = c := (hS.some.symm w).1.2
    have hd : G.connectedComponentMk (y : V) = d := y.2
    have hcd : c = d := by rw [← hc, ← hd, hy]
    subst hcd
    have : S = T := Subtype.val_injective.image_injective h'
    subst this
    rfl
  · rintro ⟨S, hS⟩
    have hconn : (G.induce S).Connected := hS.some.connected_iff.mpr hF
    obtain ⟨x⟩ := hconn.nonempty
    let c := G.connectedComponentMk (x : V)
    have hsub : S ⊆ c.supp := by
      intro y hy
      have r : (G.induce S).Reachable ⟨y, hy⟩ x := hconn.preconnected _ _
      exact SimpleGraph.ConnectedComponent.sound (r.map (SimpleGraph.Embedding.induce S).toHom)
    have him : (Subtype.val '' (Subtype.val ⁻¹' S : Set c.supp) : Set V) = S := by
      rw [Subtype.image_preimage_coe]
      exact Set.inter_eq_right.mpr hsub
    have hS' : Nonempty ((G.induce c.supp).induce (Subtype.val ⁻¹' S : Set c.supp) ≃g F) := by
      have k := key c (Subtype.val ⁻¹' S)
      rw [him] at k
      exact ⟨k.some.trans hS.some⟩
    exact ⟨⟨c, _, hS'⟩, Subtype.ext him⟩

theorem k2_small {A W : Type} [Finite A] [Finite W] (K : SimpleGraph A) (F : SimpleGraph W)
    (h : Nat.card A ≤ Nat.card W) [Decidable (Nonempty (K ≃g F))] :
    {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K ≃g F)}.ncard = if Nonempty (K ≃g F) then 1 else 0 := by
  have huniv : ∀ S : Set A, Nonempty (K.induce S ≃g F) → S = Set.univ := by
    rintro S ⟨i⟩
    have e : S.ncard = Nat.card W := Nat.card_congr i.toEquiv
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ S)
    rw [Set.ncard_univ, e]
    exact h
  split_ifs with hi
  · rw [Set.ncard_eq_one]
    refine ⟨Set.univ, Set.eq_singleton_iff_unique_mem.mpr ⟨?_, huniv⟩⟩
    exact ⟨(SimpleGraph.induceUnivIso K).trans hi.some⟩
  · rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
    intro S hS
    have hS' : Nonempty (K.induce S ≃g F) := hS
    have := huniv S hS'
    subst this
    exact hi ⟨(SimpleGraph.induceUnivIso K).symm.trans hS'.some⟩

theorem k2_split {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V)
    [Fintype G.ConnectedComponent]
    [Fintype {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp}]
    (F : SimpleGraph W) (hF : F.Connected) :
    {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard + ∑ c : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp},
      {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.1.toSimpleGraph ≃g F)}.ncard := by
  classical
  have h1 : {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard
      = ∑ c : G.ConnectedComponent, if Nonempty (c.toSimpleGraph ≃g F) then 1 else 0 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter]
  have h2 : ∑ c : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp},
      {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.1.toSimpleGraph ≃g F)}.ncard = ∑ c : G.ConnectedComponent,
        if Nat.card W < Nat.card c.supp then {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.toSimpleGraph ≃g F)}.ncard else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype
      (Finset.univ.filter (fun c : G.ConnectedComponent => Nat.card W < Nat.card c.supp))
      (fun c => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
      (fun c : G.ConnectedComponent => {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.toSimpleGraph ≃g F)}.ncard)).symm
  rw [k2_sum G F hF, h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases hc : Nat.card W < Nat.card c.supp
  · have hn : ¬ Nonempty (c.toSimpleGraph ≃g F) := by
      rintro ⟨i⟩
      have e : Nat.card c.supp = Nat.card W := Nat.card_congr i.toEquiv
      omega
    rw [if_neg hn, if_pos hc, zero_add]
  · rw [if_neg hc, add_zero]
    exact k2_small (A := c.supp) c.toSimpleGraph F (not_lt.mp hc)

theorem k2_transfer {A B : Type} [Fintype A] [Fintype B] {Q : Type 1} (f : A → Q) (g : B → Q)
    (h : ∀ q, Nonempty ({a // f a = q} ≃ {b // g b = q})) (w : Q → ℕ) :
    ∑ a, w (f a) = ∑ b, w (g b) := by
  let e : A ≃ B := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun q => (h q).some)).trans (Equiv.sigmaFiberEquiv g))
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  have : g (e a) = f a := ((h (f a)).some ⟨a, rfl⟩).2
  rw [this]

theorem k2_fib {V W W' : Type} (G : SimpleGraph V) (F' : SimpleGraph W')
    (hc : Nat.card W < Nat.card W') :
    Nat.card {a : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp} //
      Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨a.1.supp, a.1.toSimpleGraph⟩ = Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨W', F'⟩}
      = {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F')}.ncard := by
  refine Nat.card_congr (β := {c : G.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g F')})
    ⟨fun a => ⟨a.1.1, Quotient.exact a.2⟩, fun c => ⟨⟨c.1, ?_⟩, Quotient.sound c.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  have e : Nat.card c.1.supp = Nat.card W' := Nat.card_congr c.2.some.toEquiv
  omega

theorem k2_fib_empty {V W W' : Type} [Finite V] (G : SimpleGraph V) (F' : SimpleGraph W')
    (hn : ¬ (Finite W' ∧ F'.Connected ∧ Nat.card W < Nat.card W')) :
    IsEmpty {a : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp} //
      Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨a.1.supp, a.1.toSimpleGraph⟩ = Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨W', F'⟩} := by
  refine ⟨fun a => hn ?_⟩
  have hi : Nonempty (a.1.1.toSimpleGraph ≃g F') := Quotient.exact a.2
  obtain ⟨i⟩ := hi
  have e : Nat.card a.1.1.supp = Nat.card W' := Nat.card_congr i.toEquiv
  exact ⟨Finite.of_equiv a.1.1.supp i.toEquiv,
    i.connected_iff.mp a.1.1.connected_toSimpleGraph, e ▸ a.1.2⟩

theorem k2_big {V W : Type} [Finite V] {G : SimpleGraph V} (hG : ¬ G.Connected)
    (F : SimpleGraph W) (h : Nat.card V ≤ Nat.card W) : {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard = 0 := by
  rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
  rintro c ⟨i⟩
  have e : c.supp.ncard = Nat.card W := Nat.card_congr i.toEquiv
  have hu : c.supp = Set.univ := by
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, e]
    exact h
  have hc : (G.induce c.supp).Connected := c.connected_toSimpleGraph
  rw [hu] at hc
  exact hG ((SimpleGraph.induceUnivIso G).connected_iff.mp hc)

theorem comps_eq {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hG : ¬ G.Connected) (hH : ¬ H.Connected)
    (hk : ∀ (W : Type) [Fintype W] (F : SimpleGraph W), Fintype.card W < Fintype.card V →
      {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ H ≃g F)}.ncard)
    (W : Type) [Fintype W] (F : SimpleGraph W) (hF : F.Connected) : {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard = {c₀ : SimpleGraph.ConnectedComponent H | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard := by
  classical
  have main : ∀ (n : ℕ) (W : Type) [Finite W] (F : SimpleGraph W), F.Connected →
      Nat.card V - Nat.card W = n → {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard = {c₀ : SimpleGraph.ConnectedComponent H | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro W _ F hF hn
    by_cases hW : Nat.card V ≤ Nat.card W
    · rw [k2_big hG F hW, k2_big hH F hW]
    have : Fintype W := Fintype.ofFinite W
    have h0 : {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ G ≃g F)}.ncard = {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ H ≃g F)}.ncard := hk W F (by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; omega)
    have : Fintype G.ConnectedComponent := Fintype.ofFinite _
    have : Fintype H.ConnectedComponent := Fintype.ofFinite _
    rw [k2_split G F hF, k2_split H F hF] at h0
    let w : Quotient (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) → ℕ := fun q => {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ q.out.2 ≃g F)}.ncard
    have hw : ∀ (A : Type) [Finite A] (K : SimpleGraph A),
        {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ K ≃g F)}.ncard = w (Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨A, K⟩) := by
      intro A _ K
      have i : Nonempty ((Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨A, K⟩).out.2 ≃g K) :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨A, K⟩))
      have : Finite (Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨A, K⟩).out.1 := Finite.of_equiv A i.some.symm.toEquiv
      exact (k2_cnt_iso i.some F).symm
    have hs := k2_transfer
      (fun a : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp} =>
        Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨a.1.supp, a.1.toSimpleGraph⟩)
      (fun a : {c : H.ConnectedComponent // Nat.card W < Nat.card c.supp} =>
        Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨a.1.supp, a.1.toSimpleGraph⟩) (by
        intro q
        induction q using Quotient.inductionOn with
        | _ x =>
        obtain ⟨W', F'⟩ := x
        by_cases hq : Finite W' ∧ F'.Connected ∧ Nat.card W < Nat.card W'
        · obtain ⟨hfin, hconn, hlt⟩ := hq
          have := ih (Nat.card V - Nat.card W') (by omega) W' F' hconn rfl
          rw [← k2_fib (W := W) G F' hlt, ← k2_fib (W := W) H F' hlt] at this
          exact Finite.card_eq.mp this
        · have a := k2_fib_empty (W := W) G F' hq
          have b := k2_fib_empty (W := W) H F' hq
          exact ⟨@Equiv.equivOfIsEmpty _ _ a b⟩) w
    have h1 : ∑ c : {c : G.ConnectedComponent // Nat.card W < Nat.card c.supp},
        {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.1.toSimpleGraph ≃g F)}.ncard = ∑ c : {c : H.ConnectedComponent // Nat.card W < Nat.card c.supp},
        {S₀ : Set _ | Nonempty (SimpleGraph.induce S₀ c.1.toSimpleGraph ≃g F)}.ncard := by
      refine (Finset.sum_congr rfl (fun c _ => hw c.1.supp c.1.toSimpleGraph)).trans
        (hs.trans (Finset.sum_congr rfl (fun c _ => (hw c.1.supp c.1.toSimpleGraph).symm)))
    omega
  exact main _ W F hF rfl


theorem k3_match {α β : Type} {Q : Type 1} [Finite α] [Finite β] (f : α → Q) (g : β → Q)
    (h : ∀ q, {a | f a = q}.ncard = {b | g b = q}.ncard) :
    ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  classical
  have E : ∀ q, Nonempty ({a // f a = q} ≃ {b // g b = q}) := fun q =>
    Finite.card_eq.mp (h q)
  exact ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun q => (E q).some).trans (Equiv.sigmaFiberEquiv g)), fun a => ((E (f a)).some ⟨a, rfl⟩).2⟩

theorem k3_glue {V : Type} [Finite V] {G H : SimpleGraph V}
    (e : G.ConnectedComponent ≃ H.ConnectedComponent)
    (φ : ∀ c : G.ConnectedComponent, c.toSimpleGraph ≃g (e c).toSimpleGraph) :
    Nonempty (G ≃g H) := by
  let F : V → V := fun v => (φ (G.connectedComponentMk v) ⟨v, rfl⟩).1
  have hF : ∀ (c : G.ConnectedComponent) (v : V) (hv : v ∈ c), F v = (φ c ⟨v, hv⟩).1 := by
    intro c v hv
    have hv' : G.connectedComponentMk v = c := hv
    subst hv'
    rfl
  have hm : ∀ v, H.connectedComponentMk (F v) = e (G.connectedComponentMk v) := fun v =>
    (φ (G.connectedComponentMk v) ⟨v, rfl⟩).2
  have hinj : Function.Injective F := by
    intro v w hvw
    have h1 : G.connectedComponentMk v = G.connectedComponentMk w :=
      e.injective (by rw [← hm, ← hm, hvw])
    rw [hF _ v h1, hF _ w rfl] at hvw
    exact congrArg Subtype.val ((φ _).injective (Subtype.ext hvw))
  have hadj : ∀ a b, G.connectedComponentMk a = G.connectedComponentMk b →
      (H.Adj (F a) (F b) ↔ G.Adj a b) := by
    intro a b h1
    rw [hF _ a h1, hF _ b rfl]
    exact (φ (G.connectedComponentMk b)).map_rel_iff (a := ⟨a, h1⟩) (b := ⟨b, rfl⟩)
  refine ⟨⟨Equiv.ofBijective F (Finite.injective_iff_bijective.mp hinj), ?_⟩⟩
  intro a b
  change H.Adj (F a) (F b) ↔ G.Adj a b
  constructor
  · intro h
    refine (hadj a b (e.injective ?_)).mp h
    rw [← hm, ← hm]
    exact SimpleGraph.ConnectedComponent.sound h.reachable
  · intro h
    exact (hadj a b (SimpleGraph.ConnectedComponent.sound h.reachable)).mpr h

theorem iso_of_comps {V : Type} [Fintype V] {G H : SimpleGraph V}
    (hc : ∀ (W : Type) [Fintype W] (F : SimpleGraph W), F.Connected → {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard = {c₀ : SimpleGraph.ConnectedComponent H | Nonempty (c₀.toSimpleGraph ≃g F)}.ncard) :
    Nonempty (G ≃g H) := by
  classical
  have key : ∀ (K : SimpleGraph V) (d : K.ConnectedComponent),
      {c₀ : SimpleGraph.ConnectedComponent G | Nonempty (c₀.toSimpleGraph ≃g d.toSimpleGraph)}.ncard = {c₀ : SimpleGraph.ConnectedComponent H | Nonempty (c₀.toSimpleGraph ≃g d.toSimpleGraph)}.ncard := fun K d =>
    letI : Fintype d := Fintype.ofFinite _
    hc d d.toSimpleGraph d.connected_toSimpleGraph
  let cl : ∀ K : SimpleGraph V, K.ConnectedComponent → Quotient (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) :=
    fun K c => Quotient.mk (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)) ⟨c, c.toSimpleGraph⟩
  have hs : ∀ (K L : SimpleGraph V) (d : L.ConnectedComponent),
      {c | cl K c = cl L d}.ncard = {c₀ : SimpleGraph.ConnectedComponent K | Nonempty (c₀.toSimpleGraph ≃g d.toSimpleGraph)}.ncard := by
    intro K L d
    congr 1
    ext c
    exact Quotient.eq (r := (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)))
  obtain ⟨e, he⟩ := k3_match (cl G) (cl H) (by
    intro q
    by_cases h1 : ∃ a, cl G a = q
    · obtain ⟨a, rfl⟩ := h1
      rw [hs, hs]; exact key G a
    by_cases h2 : ∃ b, cl H b = q
    · obtain ⟨b, rfl⟩ := h2
      rw [hs, hs]; exact key H b
    have e1 : {a | cl G a = q} = ∅ := Set.eq_empty_of_forall_notMem fun a ha => h1 ⟨a, ha⟩
    have e2 : {b | cl H b = q} = ∅ := Set.eq_empty_of_forall_notMem fun b hb => h2 ⟨b, hb⟩
    rw [e1, e2, Set.ncard_empty, Set.ncard_empty])
  have hi : ∀ c, Nonempty (c.toSimpleGraph ≃g (e c).toSimpleGraph) := fun c =>
    (Quotient.eq (r := (⟨fun A B => Nonempty (A.2 ≃g B.2), ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩, fun h => ⟨h.some.symm⟩, fun h h' => ⟨h.some.trans h'.some⟩⟩⟩ : Setoid (Σ W : Type, SimpleGraph W)))).mp (he c).symm
  exact k3_glue e fun c => (hi c).some


/-- a `K₄` minor survives an embedding -/
theorem b1_minor_of_embedding {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (h : HasK4Minor G) : HasK4Minor H := by
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  refine ⟨fun i => f '' B i, fun i => (h1 i).image _, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · exact (Set.disjoint_image_iff f.injective).mpr (h2 i j hij)
  · have hs : Function.Surjective (fun x : B i => (⟨f x.1, x.1, x.2, rfl⟩ : f '' B i)) := by
      rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
    exact (h3 i).map (f := (⟨fun x : B i => (⟨f x.1, x.1, x.2, rfl⟩ : f '' B i),
      fun {a b} hab => f.map_rel_iff.mpr hab⟩ : G.induce (B i) →g H.induce (f '' B i))) hs
  · obtain ⟨u, hu, v, hv, huv⟩ := h4 i j hij
    exact ⟨f u, ⟨u, hu, rfl⟩, f v, ⟨v, hv, rfl⟩, f.map_rel_iff.mpr huv⟩

/-- if every branch set avoids `v`, the minor lives in the card -/
theorem b1_restrict {V : Type} {G : SimpleGraph V} (v : V) (B : Fin 4 → Set V)
    (h1 : ∀ i, (B i).Nonempty) (h2 : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (h3 : ∀ i, (G.induce (B i)).Connected)
    (h4 : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ w ∈ B j, G.Adj u w) (hv : ∀ i, v ∉ B i) :
    HasK4Minor (G.induce {u : V | u ≠ v}) := by
  have ne : ∀ i x, x ∈ B i → x ≠ v := fun i x hx e => hv i (e ▸ hx)
  refine ⟨fun i => {x | x.1 ∈ B i}, fun i => ?_, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · obtain ⟨x, hx⟩ := h1 i; exact ⟨⟨x, ne i x hx⟩, hx⟩
  · exact Set.disjoint_left.mpr fun x hx hx' => Set.disjoint_left.mp (h2 i j hij) hx hx'
  · refine (h3 i).map (f := (⟨fun x : B i => ⟨⟨x.1, ne i x.1 x.2⟩, x.2⟩, fun {a b} hab => hab⟩ :
      G.induce (B i) →g (G.induce {u : V | u ≠ v}).induce {x | x.1 ∈ B i})) ?_
    rintro ⟨⟨x, hx⟩, hx'⟩; exact ⟨⟨x, hx'⟩, rfl⟩
  · obtain ⟨u, hu, w, hw, huw⟩ := h4 i j hij
    exact ⟨⟨u, ne i u hu⟩, hu, ⟨w, ne j w hw⟩, hw, huw⟩

/-- a vertex with at most one neighbour is irrelevant for `K₄` minors -/
theorem b1_leaf {V : Type} {G : SimpleGraph V} (v : V)
    (hv : ∀ a b, G.Adj v a → G.Adj v b → a = b) (h : HasK4Minor G) :
    HasK4Minor (G.induce {u : V | u ≠ v}) := by
  classical
  obtain ⟨B, h1, h2, h3, h4⟩ := h
  by_cases hB : ∀ i, v ∉ B i
  · exact b1_restrict v B h1 h2 h3 h4 hB
  push Not at hB
  obtain ⟨i, hi⟩ := hB
  -- some other vertex of the branch set, adjacent to `v`
  have hex : ∃ a ∈ B i, G.Adj v a := by
    by_contra hno
    push Not at hno
    have hsing : ∀ x ∈ B i, x = v := by
      intro x hx
      by_contra hxv
      obtain ⟨p⟩ := (h3 i).preconnected ⟨v, hi⟩ ⟨x, hx⟩
      cases p with
      | nil => exact hxv rfl
      | @cons _ u _ hvu _ => exact hno u.1 u.2 hvu
    obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      have h' : ∀ i : Fin 4, ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
      exact h' i
    obtain ⟨u, hu, w, hw, huw⟩ := h4 i j hij
    obtain ⟨u', hu', w', hw', huw'⟩ := h4 i k hik
    rw [hsing u hu] at huw
    rw [hsing u' hu'] at huw'
    have := hv w w' huw huw'
    exact Set.disjoint_left.mp (h2 j k hjk) hw (this ▸ hw')
  obtain ⟨a, ha, hva⟩ := hex
  have hav : a ≠ v := hva.ne'
  have only : ∀ b, G.Adj v b → b = a := fun b hb => hv b a hb hva
  refine b1_restrict v (fun j => B j \ {v}) (fun j => ?_) (fun j k hjk => ?_) (fun j => ?_)
    (fun j k hjk => ?_) (fun j hj => hj.2 rfl)
  · by_cases hj : j = i
    · subst hj; exact ⟨a, ha, hav⟩
    · obtain ⟨x, hx⟩ := h1 j
      exact ⟨x, hx, fun e => Set.disjoint_left.mp (h2 j i hj) hx (by rw [e]; exact hi)⟩
  · exact (h2 j k hjk).mono Set.sdiff_subset Set.sdiff_subset
  · by_cases hj : j = i
    · subst hj
      have key : ∀ (x y : B j) (p : (G.induce (B j)).Walk x y), ∀ hy : y.1 ≠ v,
          (G.induce (B j \ {v})).Reachable
            (if hx : x.1 = v then ⟨a, ha, hav⟩ else ⟨x.1, x.2, hx⟩) ⟨y.1, y.2, hy⟩ := by
        intro x y p
        induction p with
        | nil => intro hy; rw [dif_neg hy]
        | @cons x u y hxu p ih =>
          intro hy
          have r := ih hy
          have hxu' : G.Adj x.1 u.1 := hxu
          by_cases hx : x.1 = v
          · have hu : u.1 = a := only _ (hx ▸ hxu')
            have hu' : u.1 ≠ v := hu ▸ hav
            rw [dif_neg hu'] at r
            rw [dif_pos hx]
            have e : (⟨a, ha, hav⟩ : (B j \ {v} : Set V)) = ⟨u.1, u.2, hu'⟩ := Subtype.ext hu.symm
            rw [e]; exact r
          · by_cases hu : u.1 = v
            · have hxa : x.1 = a := only _ (hu ▸ hxu'.symm)
              rw [dif_pos hu] at r
              rw [dif_neg hx]
              have e : (⟨x.1, x.2, hx⟩ : (B j \ {v} : Set V)) = ⟨a, ha, hav⟩ := Subtype.ext hxa
              rw [e]; exact r
            · rw [dif_neg hu] at r
              rw [dif_neg hx]
              have adj : (G.induce (B j \ {v})).Adj ⟨x.1, x.2, hx⟩ ⟨u.1, u.2, hu⟩ := hxu'
              exact adj.reachable.trans r
      have : Nonempty (B j \ {v} : Set V) := ⟨⟨a, ha, hav⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨p⟩ := (h3 j).preconnected ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩
      have r := key _ _ p y.2.2
      have hx : ¬ x.1 = v := x.2.2
      rw [dif_neg hx] at r
      exact r
    · have e : B j \ {v} = B j := Set.sdiff_singleton_eq_self
        (fun hv' => Set.disjoint_left.mp (h2 j i hj) hv' hi)
      show (G.induce (B j \ {v})).Connected
      rw [e]; exact h3 j
  · -- an edge between two branch sets that used `v` would go to `a`, which is in `B i`
    obtain ⟨u, hu, w, hw, huw⟩ := h4 j k hjk
    refine ⟨u, ⟨hu, fun e => ?_⟩, w, ⟨hw, fun e => ?_⟩, huw⟩
    · have e' : u = v := e
      rw [e'] at hu huw
      have hj : j = i := by
        by_contra hne; exact Set.disjoint_left.mp (h2 j i hne) hu hi
      have hw' : w = a := only _ huw
      rw [hw'] at hw
      exact Set.disjoint_left.mp (h2 j k hjk) (hj ▸ ha) hw
    · have e' : w = v := e
      rw [e'] at hw huw
      have hk : k = i := by
        by_contra hne; exact Set.disjoint_left.mp (h2 k i hne) hw hi
      have hu' : u = a := only _ huw.symm
      rw [hu'] at hu
      exact Set.disjoint_left.mp (h2 j k hjk) hu (hk ▸ ha)

/-- if `G` has no `K₄` minor and some vertex of `H` has at most one neighbour, then
`H` has no `K₄` minor either -/
theorem b1_recognise {V : Type} {G H : SimpleGraph V} (hG : ¬ HasK4Minor G) (σ : V ≃ V)
    (h : ∀ v, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v}))) (w : V)
    (hw : ∀ a b, H.Adj w a → H.Adj w b → a = b) : ¬ HasK4Minor H := by
  intro hH
  have h1 := b1_leaf w hw hH
  have e := (h (σ.symm w)).some
  rw [σ.apply_symm_apply] at e
  exact hG (b1_minor_of_embedding (SimpleGraph.Embedding.induce _)
    (b1_minor_of_embedding e.symm.toEmbedding h1))

/-- Kelly: disconnected graphs are determined by their deck -/
theorem disconnected_case {V : Type} [Fintype V] (hV : 3 ≤ Fintype.card V) {G H : SimpleGraph V}
    (hd : SameDeck G H) (hG : ¬ G.Connected) : Nonempty (G ≃g H) := by
  obtain ⟨σ, h⟩ := hd
  have hH : ¬ H.Connected := fun hc => hG (conn_of_conn hV σ h hc)
  exact iso_of_comps fun W _ F hF =>
    comps_eq hG hH (fun W' _ F' hW' => kelly hW' ⟨σ, h⟩ F') W F hF


namespace PartialTwoTree

open Finset OMA.S_mse_23945_c2

open Classical in
lemma theory_card_ncard_induce {V : Type} [Finite V] (G : SimpleGraph V) (v : V)
    (u : {u : V | u ≠ v}) :
    ((G.induce {u : V | u ≠ v}).neighborSet u).ncard + (if G.Adj u v then 1 else 0) =
      (G.neighborSet u).ncard := by
  have himg : Subtype.val '' ((G.induce {u : V | u ≠ v}).neighborSet u) =
      G.neighborSet u \ {v} := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw, w.2⟩
    · rintro ⟨hy, hyv⟩
      exact ⟨⟨y, hyv⟩, hy, rfl⟩
  have h1 := Set.ncard_image_of_injective ((G.induce {u : V | u ≠ v}).neighborSet u)
    Subtype.val_injective
  rw [himg] at h1
  rw [← h1]
  split_ifs with h
  · exact Set.ncard_sdiff_singleton_add_one h (Set.toFinite _)
  · simp [Set.sdiff_singleton_eq_self (show v ∉ G.neighborSet u from h)]

lemma theory_card_ncard_iso {α β : Type} {G : SimpleGraph α} {H : SimpleGraph β} (φ : G ≃g H)
    (u : α) : (H.neighborSet (φ u)).ncard = (G.neighborSet u).ncard := by
  have : φ '' G.neighborSet u = H.neighborSet (φ u) := by
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (φ.map_adj_iff).2 hw
    · intro hy
      refine ⟨φ.symm y, ?_, by simp⟩
      have : H.Adj (φ u) (φ (φ.symm y)) := by simpa using hy
      exact (φ.map_adj_iff).1 this
  rw [← this, Set.ncard_image_of_injective _ φ.injective]

-- Degree criterion from LDJAI, desk note 934055. Compare cumulative
-- degree counts at just the threshold where the extension would fail.
theorem theory_degree_forced_iso {V : Type} [Fintype V] (G H : SimpleGraph V) (σ : V ≃ V)
    (hσ : ∀ v : V, Nonempty ((G.induce {u : V | u ≠ v}) ≃g (H.induce {u : V | u ≠ σ v})))
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard)
    (hv : ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) :
    Nonempty (G ≃g H) := by
  classical
  obtain ⟨v,hv⟩ := hv
  obtain ⟨φ⟩ := hσ v
  let f : V → V := fun x => if h : x = v then σ v else (φ ⟨x, h⟩).1
  let g : V → V := fun y => if h : y = σ v then v else (φ.symm ⟨y, h⟩).1
  have fne : ∀ x (h : x ≠ v), f x = (φ ⟨x, h⟩).1 := fun x h => dif_neg h
  have gne : ∀ y (h : y ≠ σ v), g y = (φ.symm ⟨y, h⟩).1 := fun y h => dif_neg h
  have fv : f v = σ v := dif_pos rfl
  have gv : g (σ v) = v := dif_pos rfl
  have hl : Function.LeftInverse g f := by
    intro x
    by_cases hx : x = v
    · subst hx
      rw [fv, gv]
    · rw [fne x hx, gne _ (φ ⟨x, hx⟩).2]
      simp
  have hr : Function.RightInverse g f := by
    intro y
    by_cases hy : y = σ v
    · subst hy
      rw [gv, fv]
    · rw [gne y hy, fne _ (φ.symm ⟨y, hy⟩).2]
      simp
  let e : V ≃ V := ⟨f,g,hl,hr⟩
  let D := fun x => (G.neighborSet x).ncard
  let E := fun x => (H.neighborSet (f x)).ncard
  have bal (x : V) :
      D x + (if H.Adj (f x) (σ v) then 1 else 0) =
      E x + (if G.Adj x v then 1 else 0) := by
    by_cases h : x = v
    · subst x
      simp [D,E,fv,hdeg]
    let y : {u : V | u ≠ v} := ⟨x,h⟩
    have a := theory_card_ncard_induce G v y
    have b := theory_card_ncard_induce H (σ v) (φ y)
    rw [theory_card_ncard_iso φ y] at b
    dsimp [E,D]
    rw [fne x h]
    dsimp [y] at a b
    omega
  have count (P : ℕ → ℕ) : ∑ x, P (D x) = ∑ x, P (E x) := by
    simp only [D,E,hdeg]
    exact (σ.sum_comp (fun i => P (H.neighborSet i).ncard)).trans
      (e.sum_comp (fun i => P (H.neighborSet i).ncard)).symm
  have ne (x : V) (hx : G.Adj x v) : H.Adj (f x) (σ v) := by
    by_contra hb
    let P : ℕ → ℕ := fun t => if D x ≤ t then 1 else 0
    have strict : ∑ w, P (E w) < ∑ w, P (D w) := by
      apply Finset.sum_lt_sum
      · intro w _
        have step := bal w
        by_cases hw : w = v
        · subst w
          simp [P,E,D,fv,hdeg]
        by_cases ha : G.Adj w v
        · simp only [if_pos ha] at step
          dsimp [P]
          split_ifs at step ⊢ <;> omega
        · have hs : D w + 1 ≠ D x := hv x hx.symm w hw (fun h => ha h.symm)
          dsimp [P]
          split_ifs at step ⊢ <;> omega
      · refine ⟨x, Finset.mem_univ _, ?_⟩
        have h := bal x
        simp only [if_pos hx, if_neg hb] at h
        simp [P,show ¬ D x ≤ E x by omega]
    exact strict.ne (count P).symm
  have upper (x : V) : D x ≤ E x := by
    have h := bal x
    by_cases ha : G.Adj x v
    · rw [if_pos ha,if_pos (ne x ha)] at h
      omega
    · rw [if_neg ha] at h
      omega
  have key : ∀ u : {u : V | u ≠ v}, G.Adj u v ↔ H.Adj (φ u) (σ v) := by
    intro u
    have he : D u = E u := by
      by_contra hn
      have h : ∑ x, D x < ∑ x, E x := Finset.sum_lt_sum (fun x _ => upper x)
        ⟨u, Finset.mem_univ _, lt_of_le_of_ne (upper u) hn⟩
      exact h.ne (count id)
    have h := bal u
    rw [he, fne _ u.2] at h
    split_ifs at h <;> first | omega | tauto
  refine ⟨⟨⟨f, g, hl, hr⟩, ?_⟩⟩
  intro a b
  show H.Adj (f a) (f b) ↔ G.Adj a b
  by_cases ha : a = v <;> by_cases hb : b = v
  · subst ha; subst hb
    simp
  · subst ha
    rw [fv, fne b hb, H.adj_comm, ← key ⟨b, hb⟩, G.adj_comm]
  · subst hb
    rw [fv, fne a ha, ← key ⟨a, ha⟩]
  · rw [fne a ha, fne b hb]
    have := φ.map_adj_iff (v := ⟨a, ha⟩) (w := ⟨b, hb⟩)
    simpa using this

theorem degree_forced_of_universal {V : Type} [Fintype V] (G : SimpleGraph V)
    (v : V) (h : (G.neighborSet v).ncard + 1 = Fintype.card V) :
    ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard := by
  classical
  intro u _ w hwv hvw
  exfalso
  have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
  have hvnot : v ∉ G.neighborFinset v := by
    intro hm; exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
  have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
    have hcoe := SimpleGraph.coe_neighborFinset G v
    simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
  have hcard : (insert v (G.neighborFinset v)).card = Fintype.card V := by
    rw [Finset.card_insert_of_notMem hvnot]; omega
  have heq : insert v (G.neighborFinset v) = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hwmem : w ∈ insert v (G.neighborFinset v) := heq ▸ Finset.mem_univ w
  rcases Finset.mem_insert.mp hwmem with rfl | hw
  · exact hwv rfl
  · exact hvw ((SimpleGraph.mem_neighborFinset G v w).mp hw)

theorem path4_of_connected_card4 {V : Type} [Fintype V] (G : SimpleGraph V)
    (hV : Fintype.card V = 4) (hconn : G.Connected)
    (hmax : ∀ v : V, (G.neighborSet v).ncard ≤ 2)
    (hleaf : ∃ a : V, (G.neighborSet a).ncard = 1) :
    ∃ a c d b : V, a ≠ c ∧ a ≠ d ∧ a ≠ b ∧ c ≠ d ∧ c ≠ b ∧ d ≠ b ∧
      (∀ x : V, x = a ∨ x = c ∨ x = d ∨ x = b) ∧
      (∀ x y : V, G.Adj x y ↔
        (x = a ∧ y = c) ∨ (x = c ∧ y = a) ∨
        (x = c ∧ y = d) ∨ (x = d ∧ y = c) ∨
        (x = d ∧ y = b) ∨ (x = b ∧ y = d)) := by
  classical
  have hnc : ∀ v : V, (G.neighborSet v).ncard = (G.neighborFinset v).card := fun v => by
    have hcoe := SimpleGraph.coe_neighborFinset G v
    simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
  obtain ⟨a, ha1⟩ := hleaf
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (by rw [← hnc a]; exact ha1)
  have hac : G.Adj a c := (SimpleGraph.mem_neighborFinset G a c).mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hne_ac : a ≠ c := G.ne_of_adj hac
  have ha_nb : ∀ x : V, G.Adj a x ↔ x = c := fun x => by
    rw [← SimpleGraph.mem_neighborFinset, hc_eq, Finset.mem_singleton]
  have hc_ge2 : 2 ≤ (G.neighborFinset c).card := by
    by_contra hlt
    have hle1 : (G.neighborFinset c).card ≤ 1 := by omega
    have ha_in_c : a ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c a).mpr hac.symm
    have hc_sing : G.neighborFinset c = {a} :=
      (Finset.eq_singleton_iff_unique_mem.mpr ⟨ha_in_c, fun x hx => by
        by_contra hxa
        have hsub : ({a, x} : Finset V) ⊆ G.neighborFinset c := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl; exact ha_in_c; exact hx
        have := Finset.card_le_card hsub
        rw [Finset.card_pair (Ne.symm hxa)] at this; omega⟩)
    have hpos : 0 < (Finset.univ \ ({a, c} : Finset V)).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair hne_ac]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwn := (Finset.mem_sdiff.mp hw).2
    have hwa : w ≠ a := fun h => hwn (by simp [h])
    have hwc : w ≠ c := fun h => hwn (by simp [h])
    obtain ⟨p⟩ := hconn.preconnected a w
    have hstay : ∀ {u v : V}, G.Walk u v → (u = a ∨ u = c) → (v = a ∨ v = c) := by
      intro u v q
      induction q with
      | nil => exact id
      | @cons u x v hux _ ih =>
          intro hu
          apply ih
          rcases hu with hu | hu
          · right; rw [hu] at hux; exact (ha_nb x).mp hux
          · left
            rw [hu] at hux
            have : x ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c x).mpr hux
            rw [hc_sing, Finset.mem_singleton] at this; exact this
    rcases hstay p (Or.inl rfl) with h1 | h2
    · exact hwa h1
    · exact hwc h2
  have hc_card2 : (G.neighborFinset c).card = 2 := by have := hmax c; rw [hnc c] at this; omega
  obtain ⟨u₁, u₂, hu12, hc_pair⟩ := Finset.card_eq_two.mp hc_card2
  have ha_in_c : a ∈ ({u₁, u₂} : Finset V) := hc_pair ▸ (SimpleGraph.mem_neighborFinset G c a).mpr hac.symm
  have hex_d : ∃ d : V, d ≠ a ∧ G.neighborFinset c = {a, d} := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in_c
    rcases ha_in_c with rfl | rfl
    · exact ⟨u₂, hu12.symm, hc_pair⟩
    · exact ⟨u₁, hu12, by rw [hc_pair, Finset.pair_comm]⟩
  obtain ⟨d, hda, hc_nb_set⟩ := hex_d
  have hcd : G.Adj c d := (SimpleGraph.mem_neighborFinset G c d).mp (hc_nb_set ▸ by simp)
  have hne_cd : c ≠ d := G.ne_of_adj hcd
  have hc_nb : ∀ x : V, G.Adj c x ↔ x = a ∨ x = d := fun x => by
    rw [← SimpleGraph.mem_neighborFinset, hc_nb_set, Finset.mem_insert, Finset.mem_singleton]
  have h3card : ({a, c, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne_ac, hda.symm]), Finset.card_pair hne_cd]
  have hrem : (Finset.univ \ ({a, c, d} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h3card]; omega
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hrem
  have hb_not : b ∉ ({a, c, d} : Finset V) :=
    (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
  have hne_ab : a ≠ b := fun h => hb_not (by simp [h])
  have hne_cb : c ≠ b := fun h => hb_not (by simp [h])
  have hne_db : d ≠ b := fun h => hb_not (by simp [h])
  have hall : ∀ x : V, x = a ∨ x = c ∨ x = d ∨ x = b := by
    intro x
    by_cases hx : x ∈ ({a, c, d} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> tauto
    · have : x ∈ Finset.univ \ ({a, c, d} : Finset V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      rw [hb_eq, Finset.mem_singleton] at this; tauto
  have hdb : G.Adj d b := by
    obtain ⟨p⟩ := hconn.preconnected b a
    cases p with
    | nil => exact absurd rfl hne_ab.symm
    | @cons _ w _ hbw _ =>
        rcases hall w with hw | hw | hw | hw
        · rw [hw] at hbw; exact absurd ((ha_nb b).mp hbw.symm) hne_cb.symm
        · rw [hw] at hbw
          rcases (hc_nb b).mp hbw.symm with h1 | h2
          · exact absurd h1 hne_ab.symm
          · exact absurd h2 hne_db.symm
        · rw [hw] at hbw; exact hbw.symm
        · rw [hw] at hbw; exact absurd hbw (G.loopless.irrefl b)
  refine ⟨a, c, d, b, hne_ac, hda.symm, hne_ab, hne_cd, hne_cb, hne_db, hall, ?_⟩
  intro x y
  constructor
  · intro hxy
    rcases hall x with hx | hx | hx | hx
    · rw [hx] at hxy ⊢
      have hy := (ha_nb y).mp hxy
      exact Or.inl ⟨rfl, hy⟩
    · rw [hx] at hxy ⊢
      rcases (hc_nb y).mp hxy with hy | hy
      · exact Or.inr (Or.inl ⟨rfl, hy⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))
    · rw [hx] at hxy ⊢
      rcases hall y with hy | hy | hy | hy
      · rw [hy] at hxy; exact absurd ((ha_nb d).mp hxy.symm) hne_cd.symm
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩)))
      · rw [hy] at hxy; exact absurd hxy (G.loopless.irrefl d)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy⟩))))
    · rw [hx] at hxy ⊢
      rcases hall y with hy | hy | hy | hy
      · rw [hy] at hxy; exact absurd ((ha_nb b).mp hxy.symm) hne_cb.symm
      · rw [hy] at hxy
        rcases (hc_nb b).mp hxy.symm with h1 | h2
        · exact absurd h1 hne_ab.symm
        · exact absurd h2 hne_db.symm
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hy⟩))))
      · rw [hy] at hxy; exact absurd hxy (G.loopless.irrefl b)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hac
    · exact hac.symm
    · exact hcd
    · exact hcd.symm
    · exact hdb
    · exact hdb.symm

theorem small_order_iso {V : Type} [Fintype V] (hV3 : 3 ≤ Fintype.card V)
    (hV4 : Fintype.card V ≤ 4) (G H : SimpleGraph V) (hGc : G.Connected) (hHc : H.Connected)
    (σ : V ≃ V) (hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (σ v)).ncard)
    (hno_df : ¬ ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard) :
    Nonempty (G ≃g H) := by
  classical
  have hpos_deg : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := by
    intro v
    have hex : ∃ w : V, w ≠ v := by
      have hpos : 0 < (Finset.univ.erase v).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos; exact ⟨w, (Finset.mem_erase.mp hw).1⟩
    obtain ⟨w, hwv⟩ := hex
    obtain ⟨p⟩ := hGc.preconnected v w
    cases p with
    | nil => exact absurd rfl hwv.symm
    | @cons _ u _ hvu _ =>
        exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hvu⟩
  have hlt_univ : ∀ v : V, (G.neighborSet v).ncard + 1 < Fintype.card V := by
    intro v
    have hle : (G.neighborSet v).ncard + 1 ≤ Fintype.card V := by
      have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
        have hcoe := SimpleGraph.coe_neighborFinset G v
        simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
      have hvnot : v ∉ G.neighborFinset v := fun hm =>
        G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp hm)
      have hc := Finset.card_le_univ (insert v (G.neighborFinset v))
      rw [Finset.card_insert_of_notMem hvnot] at hc; omega
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exact absurd ⟨v, degree_forced_of_universal G v heq⟩ hno_df
  by_cases h3 : Fintype.card V = 3
  · exfalso
    have h1 : ∀ v : V, (G.neighborSet v).ncard = 1 := fun v => by
      have := hpos_deg v; have := hlt_univ v; omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v₀⟩ := hne
    exact hno_df ⟨v₀, fun u _ w _ _ => by rw [h1 w, h1 u]; omega⟩
  · have h4 : Fintype.card V = 4 := by omega
    have hmaxG : ∀ v : V, (G.neighborSet v).ncard ≤ 2 := fun v => by have := hlt_univ v; omega
    have hmaxH : ∀ v : V, (H.neighborSet v).ncard ≤ 2 := fun v => by
      have := hmaxG (σ.symm v); rw [hdeg (σ.symm v), σ.apply_symm_apply] at this; exact this
    have hleafG : ∃ a : V, (G.neighborSet a).ncard = 1 := by
      by_contra hno
      push Not at hno
      have hall2 : ∀ v : V, (G.neighborSet v).ncard = 2 := fun v => by
        have := hpos_deg v; have := hmaxG v; have := hno v; omega
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v₀⟩ := hne
      exact hno_df ⟨v₀, fun u _ w _ _ => by rw [hall2 w, hall2 u]; omega⟩
    obtain ⟨a, ha1⟩ := hleafG
    have hleafH : ∃ a' : V, (H.neighborSet a').ncard = 1 := ⟨σ a, (hdeg a).symm.trans ha1⟩
    obtain ⟨a1, c1, d1, b1, hac1, had1, hab1, hcd1, hcb1, hdb1, hall1, hadj1⟩ :=
      path4_of_connected_card4 G h4 hGc hmaxG ⟨a, ha1⟩
    obtain ⟨a2, c2, d2, b2, hac2, had2, hab2, hcd2, hcb2, hdb2, hall2, hadj2⟩ :=
      path4_of_connected_card4 H h4 hHc hmaxH hleafH
    let f : V → V := fun x =>
      if x = a1 then a2 else if x = c1 then c2 else if x = d1 then d2 else b2
    let g : V → V := fun y =>
      if y = a2 then a1 else if y = c2 then c1 else if y = d2 then d1 else b1
    have hleft : Function.LeftInverse g f := by
      intro x
      rcases hall1 x with rfl | rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hac1.symm, hac2.symm]
      · simp [f, g, had1.symm, hcd1.symm, had2.symm, hcd2.symm]
      · simp [f, g, hab1.symm, hcb1.symm, hdb1.symm, hab2.symm, hcb2.symm, hdb2.symm]
    have hright : Function.RightInverse g f := by
      intro y
      rcases hall2 y with rfl | rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hac1.symm, hac2.symm]
      · simp [f, g, had1.symm, hcd1.symm, had2.symm, hcd2.symm]
      · simp [f, g, hab1.symm, hcb1.symm, hdb1.symm, hab2.symm, hcb2.symm, hdb2.symm]
    refine ⟨⟨⟨f, g, hleft, hright⟩, ?_⟩⟩
    intro x y
    show H.Adj (f x) (f y) ↔ G.Adj x y
    rw [hadj2, hadj1]
    rcases hall1 x with rfl | rfl | rfl | rfl <;> rcases hall1 y with rfl | rfl | rfl | rfl <;>
      simp [f, hac1, had1, hab1, hcd1, hcb1, hdb1, hac2, had2, hab2, hcd2, hcb2, hdb2,
        hac1.symm, had1.symm, hab1.symm, hcd1.symm, hcb1.symm, hdb1.symm,
        hac2.symm, had2.symm, hab2.symm, hcd2.symm, hcb2.symm, hdb2.symm]

theorem walk_crosses_set {V : Type} {G : SimpleGraph V} (S : Set V) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∉ S → ∃ s ∈ S, ∃ w : V, w ∉ S ∧ G.Adj s w
  | _, _, .nil, ha, hb => absurd ha hb
  | a, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, ha, hb => by
      classical
      by_cases hmem : v' ∈ S
      · exact walk_crosses_set S p hmem hb
      · exact ⟨a, ha, v', hmem, h⟩

theorem hasK4Minor_of_induce {V : Type} {G : SimpleGraph V} {S : Set V}
    (h : HasK4Minor (G.induce S)) : HasK4Minor G := by
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := h
  refine ⟨fun i => Subtype.val '' B i, ?_, ?_, ?_, ?_⟩
  · intro i; exact (hne i).image _
  · intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    have heq : a = b := Subtype.ext hba.symm
    exact Set.disjoint_left.mp (hdisj i j hij) ha (heq ▸ hb)
  · intro i
    obtain ⟨a₀, ha₀⟩ := hne i
    have : Nonempty (Subtype.val '' B i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
    refine ⟨fun x y => ?_⟩
    obtain ⟨ax, hax, hx⟩ := x.2
    obtain ⟨ay, hay, hy⟩ := y.2
    obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
    have q := p.map (⟨fun t => ⟨t.1.1, t.1, t.2, rfl⟩, fun h => h⟩ :
      ((G.induce S).induce (B i)) →g (G.induce (Subtype.val '' B i)))
    have hx' : (⟨ax.1, ax, hax, rfl⟩ : Subtype.val '' B i) = x := Subtype.ext hx
    have hy' : (⟨ay.1, ay, hay, rfl⟩ : Subtype.val '' B i) = y := Subtype.ext hy
    rw [← hx', ← hy']
    exact ⟨q⟩
  · intro i j hij
    obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
    exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hab⟩

theorem hasK4Minor_of_add_edge_via_comp {V : Type} {G : SimpleGraph V}
    (U : Set V) (u v : V) (_hu : u ∈ U) (_hv : v ∈ U) (huv : u ≠ v)
    (C : Set V) (hCdisj : Disjoint U C) (hCconn : (G.induce C).Connected)
    (c₁ c₂ : V) (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (huc₁ : G.Adj u c₁) (hvc₂ : G.Adj v c₂)
    (hK4 : HasK4Minor ({
      Adj := fun a b : U => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
      symm := ⟨fun (a b : U) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨h2, h1⟩)
        · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
      loopless := ⟨fun (a : U) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact G.loopless.irrefl a.1 h
        · exact huv (h1.symm.trans h2)
        · exact huv (h2.symm.trans h1)⟩ } : SimpleGraph U)) :
    HasK4Minor G := by
  classical
  let G' : SimpleGraph U := {
    Adj := fun a b : U => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
    symm := ⟨fun (a b : U) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
    loopless := ⟨fun (a : U) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
      rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact G.loopless.irrefl a.1 h
      · exact huv (h1.symm.trans h2)
      · exact huv (h2.symm.trans h1)⟩ }
  obtain ⟨B, hne, hdisj, hconn, hadj⟩ := hK4
  let A : Fin 4 → Set V := fun i => Subtype.val '' B i
  have hAU : ∀ i, A i ⊆ U := by
    intro i x hx; obtain ⟨a, _, rfl⟩ := hx; exact a.2
  have hAdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact Set.disjoint_left.mp (hdisj i j hij) ha (Subtype.ext hba.symm ▸ hb)
  by_cases huB : ∃ i₀ : Fin 4, u ∈ A i₀
  · obtain ⟨i₀, hui₀⟩ := huB
    let A' : Fin 4 → Set V := fun i => if i = i₀ then A i ∪ C else A i
    refine ⟨A', ?_, ?_, ?_, ?_⟩
    · intro i
      obtain ⟨a, ha⟩ := hne i
      by_cases hi : i = i₀
      · subst hi; simp only [A', ↓reduceIte]; exact ⟨a.1, Or.inl ⟨a, ha, rfl⟩⟩
      · simp only [A', if_neg hi]; exact ⟨a.1, ⟨a, ha, rfl⟩⟩
    · intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ i := hij.symm
        simp only [A', if_pos rfl, if_neg hj] at hxi hxj
        rcases hxi with hxi | hxi
        · exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
        · exact Set.disjoint_left.mp hCdisj (hAU j hxj) hxi
      · by_cases hj : j = i₀
        · subst hj
          simp only [A', if_neg hi, if_pos rfl] at hxi hxj
          rcases hxj with hxj | hxj
          · exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
          · exact Set.disjoint_left.mp hCdisj (hAU i hxi) hxj
        · simp only [A', if_neg hi, if_neg hj] at hxi hxj
          exact Set.disjoint_left.mp (hAdisj i j hij) hxi hxj
    · intro i
      by_cases hi : i = i₀
      · subst hi
        change (G.induce (if i = i then A i ∪ C else A i)).Connected
        rw [if_pos rfl]
        have : Nonempty ((A i ∪ C : Set V)) := ⟨⟨u, Or.inl hui₀⟩⟩
        let embC : (G.induce C) →g (G.induce (A i ∪ C)) :=
          ⟨fun t => ⟨t.1, Or.inr t.2⟩, fun h => h⟩
        have hstep : ∀ {a b : B i}, (G'.induce (B i)).Adj a b →
            (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩
              ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ := by
          intro a b hab
          rcases hab with hG | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact SimpleGraph.Adj.reachable hG
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨c₁, Or.inr hc₁⟩ ⟨c₂, Or.inr hc₂⟩ :=
              ⟨pc.map embC⟩
            have ha' : a.1.1 = u := ha
            have hb' : b.1.1 = v := hb
            have r1 : (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩ ⟨c₁, Or.inr hc₁⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj a.1.1 c₁ by rw [ha']; exact huc₁)
            have r2 : (G.induce (A i ∪ C)).Reachable ⟨c₂, Or.inr hc₂⟩ ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj c₂ b.1.1 by rw [hb']; exact hvc₂.symm)
            exact (r1.trans pc').trans r2
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨c₂, hc₂⟩ ⟨c₁, hc₁⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨c₂, Or.inr hc₂⟩ ⟨c₁, Or.inr hc₁⟩ :=
              ⟨pc.map embC⟩
            have ha' : a.1.1 = v := ha
            have hb' : b.1.1 = u := hb
            have r1 : (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩ ⟨c₂, Or.inr hc₂⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj a.1.1 c₂ by rw [ha']; exact hvc₂)
            have r2 : (G.induce (A i ∪ C)).Reachable ⟨c₁, Or.inr hc₁⟩ ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ :=
              SimpleGraph.Adj.reachable (show G.Adj c₁ b.1.1 by rw [hb']; exact huc₁.symm)
            exact (r1.trans pc').trans r2
        have hwalk : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
            (G.induce (A i ∪ C)).Reachable ⟨a.1.1, Or.inl ⟨a.1, a.2, rfl⟩⟩
              ⟨b.1.1, Or.inl ⟨b.1, b.2, rfl⟩⟩ := by
          intro a b p
          induction p with
          | nil => exact SimpleGraph.Reachable.refl _
          | cons h _ ih => exact (hstep h).trans ih
        have hto_u : ∀ x : (A i ∪ C : Set V),
            (G.induce (A i ∪ C)).Reachable x ⟨u, Or.inl hui₀⟩ := by
          intro ⟨x, hx⟩
          rcases hx with ⟨ax, hax, rfl⟩ | hxC
          · have ⟨au, hau, hu_eq⟩ := hui₀
            obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨au, hau⟩
            have hr := hwalk p
            have hu' : (⟨au.1, Or.inl ⟨au, hau, rfl⟩⟩ : (A i ∪ C : Set V)) = ⟨u, Or.inl hui₀⟩ :=
              Subtype.ext hu_eq
            exact hu' ▸ hr
          · obtain ⟨pc⟩ := hCconn.preconnected ⟨x, hxC⟩ ⟨c₁, hc₁⟩
            have pc' : (G.induce (A i ∪ C)).Reachable ⟨x, Or.inr hxC⟩ ⟨c₁, Or.inr hc₁⟩ :=
              ⟨pc.map embC⟩
            exact pc'.trans (SimpleGraph.Adj.reachable huc₁.symm)
        exact ⟨fun x y => (hto_u x).trans (hto_u y).symm⟩
      · change (G.induce (if i = i₀ then A i ∪ C else A i)).Connected
        rw [if_neg hi]
        have hu_not : u ∉ A i := fun h => Set.disjoint_left.mp (hAdisj i i₀ hi) h hui₀
        obtain ⟨a₀, ha₀⟩ := hne i
        have : Nonempty (A i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
        refine ⟨fun x y => ?_⟩
        obtain ⟨ax, hax, hx⟩ := x.2
        obtain ⟨ay, hay, hy⟩ := y.2
        obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
        have hlift : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
            (G.induce (A i)).Reachable ⟨a.1.1, a.1, a.2, rfl⟩ ⟨b.1.1, b.1, b.2, rfl⟩ := by
          intro a b q
          induction q with
          | nil => exact SimpleGraph.Reachable.refl _
          | @cons a' m' b' h _ ih =>
              have hG : (G.induce (A i)).Adj ⟨a'.1.1, a'.1, a'.2, rfl⟩ ⟨m'.1.1, m'.1, m'.2, rfl⟩ := by
                rcases h with h | ⟨h1, _⟩ | ⟨_, h2⟩
                · exact h
                · exact absurd ⟨a'.1, a'.2, h1⟩ hu_not
                · exact absurd ⟨m'.1, m'.2, h2⟩ hu_not
              exact (SimpleGraph.Adj.reachable hG).trans ih
        have hx' : (⟨ax.1, ax, hax, rfl⟩ : A i) = x := Subtype.ext hx
        have hy' : (⟨ay.1, ay, hay, rfl⟩ : A i) = y := Subtype.ext hy
        rw [← hx', ← hy']
        exact hlift p
    · intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
      rcases hab with hG | ⟨ha_u, hb_v⟩ | ⟨ha_v, hb_u⟩
      · refine ⟨a.1, ?_, b.1, ?_, hG⟩
        · by_cases hi : i = i₀
          · simp only [A', if_pos hi]; exact Or.inl ⟨a, ha, rfl⟩
          · simp only [A', if_neg hi]; exact ⟨a, ha, rfl⟩
        · by_cases hj : j = i₀
          · simp only [A', if_pos hj]; exact Or.inl ⟨b, hb, rfl⟩
          · simp only [A', if_neg hj]; exact ⟨b, hb, rfl⟩
      · have hi : i = i₀ := by
          by_contra hne'
          exact Set.disjoint_left.mp (hAdisj i i₀ hne') ⟨a, ha, ha_u⟩ hui₀
        subst hi
        have hj : j ≠ i := hij.symm
        refine ⟨c₂, by simp [A', hc₂], b.1, by simp [A', hj]; exact ⟨b, hb, rfl⟩, ?_⟩
        rw [hb_v]; exact hvc₂.symm
      · have hj : j = i₀ := by
          by_contra hne'
          exact Set.disjoint_left.mp (hAdisj j i₀ hne') ⟨b, hb, hb_u⟩ hui₀
        subst hj
        refine ⟨a.1, by simp [A', hij]; exact ⟨a, ha, rfl⟩, c₂, by simp [A', hc₂], ?_⟩
        rw [ha_v]; exact hvc₂
  · push Not at huB
    refine ⟨A, fun i => (hne i).image _, hAdisj, ?_, ?_⟩
    · intro i
      obtain ⟨a₀, ha₀⟩ := hne i
      have : Nonempty (A i) := ⟨⟨a₀.1, a₀, ha₀, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨ax, hax, hx⟩ := x.2
      obtain ⟨ay, hay, hy⟩ := y.2
      obtain ⟨p⟩ := (hconn i).preconnected ⟨ax, hax⟩ ⟨ay, hay⟩
      have hlift : ∀ {a b : B i}, (G'.induce (B i)).Walk a b →
          (G.induce (A i)).Reachable ⟨a.1.1, a.1, a.2, rfl⟩ ⟨b.1.1, b.1, b.2, rfl⟩ := by
        intro a b q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a' m' b' h _ ih =>
            have hG : (G.induce (A i)).Adj ⟨a'.1.1, a'.1, a'.2, rfl⟩ ⟨m'.1.1, m'.1, m'.2, rfl⟩ := by
              rcases h with h | ⟨h1, _⟩ | ⟨_, h2⟩
              · exact h
              · exact absurd ⟨a'.1, a'.2, h1⟩ (huB i)
              · exact absurd ⟨m'.1, m'.2, h2⟩ (huB i)
            exact (SimpleGraph.Adj.reachable hG).trans ih
      have hx' : (⟨ax.1, ax, hax, rfl⟩ : A i) = x := Subtype.ext hx
      have hy' : (⟨ay.1, ay, hay, rfl⟩ : A i) = y := Subtype.ext hy
      rw [← hx', ← hy']
      exact hlift p
    · intro i j hij
      obtain ⟨a, ha, b, hb, hab⟩ := hadj i j hij
      have hG : G.Adj a.1 b.1 := by
        rcases hab with h | ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h
        · exact absurd ⟨a, ha, h1⟩ (huB i)
        · exact absurd ⟨b, hb, h2⟩ (huB j)
      exact ⟨a.1, ⟨a, ha, rfl⟩, b.1, ⟨b, hb, rfl⟩, hG⟩

theorem exists_cycle_of_min_deg_ge_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hne : Nonempty V) (hdeg : ∀ v : V, 2 ≤ (G.neighborSet v).ncard) :
    ∃ L : ℕ, ∃ hL : 3 ≤ L, ∃ c : Fin L → V, Function.Injective c ∧
      ∀ i : Fin L, G.Adj (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hnodup_le : ∀ l : List V, l.Nodup → l.length ≤ Fintype.card V := by
    intro l hnd
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  have hex : ∃ l : List V, l.Nodup ∧ l ≠ [] ∧ l.IsChain G.Adj ∧
      (∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → l'.length ≤ l.length) := by
    let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun k =>
      ∃ l : List V, l.Nodup ∧ l ≠ [] ∧ l.IsChain G.Adj ∧ l.length = k
    have hSne : S.Nonempty := by
      obtain ⟨v₀⟩ := hne
      refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        [v₀], List.nodup_singleton v₀, List.cons_ne_nil _ _, List.isChain_singleton _, rfl⟩⟩
      have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v₀⟩
      omega
    obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image S id hSne
    obtain ⟨l, hnd, hlne, hch, hlen⟩ := (Finset.mem_filter.mp hkS).2
    refine ⟨l, hnd, hlne, hch, fun l' hnd' hch' => ?_⟩
    by_cases hl'e : l' = []
    · subst hl'e; simp
    · have hmem : l'.length ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hnodup_le l' hnd')),
         l', hnd', hl'e, hch', rfl⟩
      have := hkmax l'.length hmem
      simpa [hlen] using this
  obtain ⟨l, hnd, hlne, hch, hmax⟩ := hex
  let v := l.getLast hlne
  have hnb_mem : ∀ w : V, G.Adj v w → w ∈ l := by
    intro w hvw
    by_contra hwn
    let l' := l ++ [w]
    have hnd' : l'.Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton w, fun a ha b hb => by
        rw [List.mem_singleton.mp hb]; intro h; exact hwn (h ▸ ha)⟩
    have hch' : l'.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hch, List.isChain_singleton w, fun x hx y hy => ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast hlne] at hx
      have hx' : x = v := Option.some.inj hx.symm
      rw [List.head?_cons, Option.mem_some_iff] at hy
      rw [hx', ← hy]; exact hvw
    have hle := hmax l' hnd' hch'
    simp [l'] at hle
  have hlen2 : 2 ≤ l.length := by
    have hpos : 0 < (G.neighborSet v).ncard := by have := hdeg v; omega
    obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (G.neighborSet v).ncard ≠ 0)
    have hwl : w ∈ l := hnb_mem w hw
    have hvl : v ∈ l := List.getLast_mem hlne
    have hvw : v ≠ w := G.ne_of_adj hw
    have hsub : ({v, w} : Finset V) ⊆ l.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair hvw, List.toFinset_card_of_nodup hnd] at hcard
    exact hcard
  let prev := l[l.length - 2]'(by omega)
  have hex_w : ∃ w : V, G.Adj v w ∧ w ≠ prev := by
    by_contra hno
    push Not at hno
    have hsub : G.neighborSet v ⊆ {prev} := fun w hw => Set.mem_singleton_iff.mpr (hno w hw)
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_singleton] at hle
    have := hdeg v
    omega
  obtain ⟨w, hvw, hwprev⟩ := hex_w
  have hwl : w ∈ l := hnb_mem w hvw
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwl
  have hidx_ne_last : idx ≠ l.length - 1 := by
    intro heq
    have h1 : l[idx]'hidx_lt = l[l.length - 1]'(by omega) := by congr 1
    have hwv : w = v := hidx_eq.symm.trans (h1.trans (List.getLast_eq_getElem hlne).symm)
    exact G.ne_of_adj hvw hwv.symm
  have hidx_ne_prev : idx ≠ l.length - 2 := by
    intro heq
    have h1 : l[idx]'hidx_lt = prev := by dsimp only [prev]; congr 1
    exact hwprev (hidx_eq.symm.trans h1)
  have hL : 3 ≤ l.length - idx := by omega
  let L := l.length - idx
  refine ⟨L, hL, fun i => l[idx + i.1]'(by omega), ?_, ?_⟩
  · intro i j hij
    have hinj_get := List.nodup_iff_injective_getElem.mp hnd
    have h := @hinj_get ⟨idx + i.1, by omega⟩ ⟨idx + j.1, by omega⟩ hij
    ext; simp only [Fin.mk.injEq] at h; omega
  · intro i
    by_cases hlast : i.1 + 1 < L
    · have hmod : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hlast
      simp only [hmod]
      have hrel := (List.isChain_iff_getElem.mp hch) (idx + i.1) (by omega)
      simpa [Nat.add_assoc] using hrel
    · have hi : i.1 = L - 1 := by omega
      have hmod : (i.1 + 1) % L = 0 := by rw [hi, Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [hmod, Nat.add_zero]
      have h1 : l[idx + i.1]'(by omega) = v := by
        have heq : idx + i.1 = l.length - 1 := by omega
        simp only [heq, ← List.getLast_eq_getElem hlne, v]
      rw [h1, hidx_eq]
      exact hvw

theorem cycle_arc_connected {V : Type} {G : SimpleGraph V} {L : ℕ} (hL : 3 ≤ L)
    (c : Fin L → V)
    (hadj : ∀ i : Fin L, G.Adj (c i) (c ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (a b : ℕ) (ha : a ≤ b) (hb : b < L) :
    (G.induce {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}).Connected := by
  have : Nonempty {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x} :=
    ⟨⟨c ⟨a, by omega⟩, ⟨a, by omega⟩, le_rfl, ha, rfl⟩⟩
  have hreach : ∀ k : ℕ, ∀ (hk1 : a ≤ k) (hk2 : k ≤ b),
      (G.induce {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}).Reachable
        ⟨c ⟨a, by omega⟩, ⟨a, by omega⟩, le_rfl, ha, rfl⟩
        ⟨c ⟨k, by omega⟩, ⟨k, by omega⟩, hk1, hk2, rfl⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk1 hk2
        have ha0 : a = 0 := by omega
        subst ha0; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
        intro hk1 hk2
        by_cases hka : k + 1 = a
        · subst hka; exact SimpleGraph.Reachable.refl _
        · have hk1' : a ≤ k := by omega
          have hprev := ih hk1' (by omega)
          have hmod : (k + 1) % L = k + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep : G.Adj (c ⟨k, by omega⟩) (c ⟨k + 1, by omega⟩) := by
            have := hadj ⟨k, by omega⟩
            simpa [hmod] using this
          exact hprev.trans (SimpleGraph.Adj.reachable hstep)
  refine ⟨fun x y => ?_⟩
  obtain ⟨ix, hix1, hix2, hx⟩ := x.2
  obtain ⟨iy, hiy1, hiy2, hy⟩ := y.2
  have rx := hreach ix.1 hix1 hix2
  have ry := hreach iy.1 hiy1 hiy2
  have hx' : (⟨c ix, ix, hix1, hix2, rfl⟩ : {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}) = x :=
    Subtype.ext hx
  have hy' : (⟨c iy, iy, hiy1, hiy2, rfl⟩ : {x : V | ∃ i : Fin L, a ≤ i.1 ∧ i.1 ≤ b ∧ c i = x}) = y :=
    Subtype.ext hy
  exact (hx' ▸ rx).symm.trans (hy' ▸ ry)

theorem hasK4Minor_of_three_connected {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hV : 4 ≤ Fintype.card V)
    (h3 : ∀ a b : V, (G.induce {x : V | x ≠ a ∧ x ≠ b}).Connected) :
    HasK4Minor G := by
  classical
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg3 : ∀ v : V, 3 ≤ (G.neighborSet v).ncard := by
    intro v
    by_contra hlt
    have hle : (G.neighborSet v).ncard ≤ 2 := by omega
    have hcard_nb : (G.neighborFinset v).card ≤ 2 := by
      have hcoe := SimpleGraph.coe_neighborFinset G v
      have hnc : (G.neighborSet v).ncard = (G.neighborFinset v).card := by
        simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v)
      omega
    have hex_ab : ∃ a b : V, a ≠ v ∧ b ≠ v ∧ G.neighborFinset v ⊆ {a, b} := by
      have hne_other : (Finset.univ.erase v).Nonempty := by
        have h1 : 0 < (Finset.univ.erase v).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
        exact Finset.card_pos.mp h1
      obtain ⟨w₀, hw₀⟩ := hne_other
      have hw₀v : w₀ ≠ v := (Finset.mem_erase.mp hw₀).1
      rcases Nat.lt_or_eq_of_le hcard_nb with hlt2 | heq2
      · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
        · have hemp : G.neighborFinset v = ∅ := Finset.card_eq_zero.mp (by omega)
          exact ⟨w₀, w₀, hw₀v, hw₀v, by simp [hemp]⟩
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
          have hav : a ≠ v := by
            have : a ∈ G.neighborFinset v := ha ▸ Finset.mem_singleton_self a
            exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v a).mp this)).symm
          exact ⟨a, a, hav, hav, by rw [ha]; intro x hx; simp [Finset.mem_singleton.mp hx]⟩
      · obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp heq2
        have hav : a ≠ v := by
          have : a ∈ G.neighborFinset v := hpair ▸ Finset.mem_insert_self a {b}
          exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v a).mp this)).symm
        have hbv : b ≠ v := by
          have : b ∈ G.neighborFinset v := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
          exact (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v b).mp this)).symm
        exact ⟨a, b, hav, hbv, hpair ▸ Subset.rfl⟩
    obtain ⟨a, b, hav, hbv, hsub⟩ := hex_ab
    have hex_z : ∃ z : V, z ≠ v ∧ z ≠ a ∧ z ≠ b := by
      have hc : ({v, a, b} : Finset V).card ≤ 3 := by
        calc ({v, a, b} : Finset V).card ≤ ({a, b} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
      have hpos : 0 < (Finset.univ \ ({v, a, b} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzn := (Finset.mem_sdiff.mp hz).2
      exact ⟨z, fun h => hzn (by simp [h]), fun h => hzn (by simp [h]), fun h => hzn (by simp [h])⟩
    obtain ⟨z, hzv, hza, hzb⟩ := hex_z
    obtain ⟨p⟩ := (h3 a b).preconnected ⟨v, hav.symm, hbv.symm⟩ ⟨z, hza, hzb⟩
    cases p with
    | nil => exact hzv rfl
    | @cons _ w _ hadj _ =>
        have hw_nb : w.1 ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v w.1).mpr hadj
        have hw_ab := hsub hw_nb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_ab
        rcases hw_ab with h1 | h2
        · exact w.2.1 h1
        · exact w.2.2 h2
  obtain ⟨L, hL, c, hinj, hadj⟩ := exists_cycle_of_min_deg_ge_two G hneV (fun v => by have := hdeg3 v; omega)
  let Cset : Finset V := Finset.univ.image c
  by_cases hall : Cset = Finset.univ
  · have hLcard : L = Fintype.card V := by
      have h1 : Cset.card = L := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
      rw [hall, Finset.card_univ] at h1; exact h1.symm
    have hL4 : 4 ≤ L := by omega
    let v0 := c ⟨0, by omega⟩
    let v1 := c ⟨1, by omega⟩
    let vL := c ⟨L - 1, by omega⟩
    have hex_k : ∃ k : Fin L, 2 ≤ k.1 ∧ k.1 ≤ L - 2 ∧ G.Adj v0 (c k) := by
      have hnb_card : 3 ≤ (G.neighborFinset v0).card := by
        have hcoe := SimpleGraph.coe_neighborFinset G v0
        have hnc : (G.neighborSet v0).ncard = (G.neighborFinset v0).card := by
          simpa [hcoe] using Set.ncard_coe_finset (G.neighborFinset v0)
        have := hdeg3 v0; omega
      have hpos : 0 < (G.neighborFinset v0 \ ({v1, vL} : Finset V)).card := by
        have hle : ({v1, vL} : Finset V).card ≤ 2 := Finset.card_le_two
        have hs : (G.neighborFinset v0).card ≤ (G.neighborFinset v0 \ {v1, vL}).card + ({v1, vL} : Finset V).card :=
          Finset.card_le_card_sdiff_add_card
        omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      have hwnb : G.Adj v0 w := (SimpleGraph.mem_neighborFinset G v0 w).mp (Finset.mem_sdiff.mp hw).1
      have hwnot : w ∉ ({v1, vL} : Finset V) := (Finset.mem_sdiff.mp hw).2
      have hwC : w ∈ Cset := hall ▸ Finset.mem_univ w
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwC
      have hk0 : k.1 ≠ 0 := fun h => G.ne_of_adj hwnb (by
        have hk' : (⟨0, by omega⟩ : Fin L) = k := Fin.ext h.symm
        exact congrArg c hk')
      have hk1 : k.1 ≠ 1 := fun h => hwnot (by simp [v1, show k = ⟨1, by omega⟩ from Fin.ext h])
      have hkL : k.1 ≠ L - 1 := fun h => hwnot (by simp [vL, show k = ⟨L - 1, by omega⟩ from Fin.ext h])
      exact ⟨k, by omega, by omega, hwnb⟩
    obtain ⟨k, hk2, hkL, hchord⟩ := hex_k
    let A : Set V := {x : V | ∃ i : Fin L, 1 ≤ i.1 ∧ i.1 ≤ k.1 - 1 ∧ c i = x}
    let B : Set V := {x : V | ∃ i : Fin L, k.1 + 1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}
    have hAconn : (G.induce A).Connected := cycle_arc_connected hL c hadj 1 (k.1 - 1) (by omega) (by omega)
    have hBconn : (G.induce B).Connected := cycle_arc_connected hL c hadj (k.1 + 1) (L - 1) (by omega) (by omega)
    have hAB_edge : ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
      have ha1 : c ⟨1, by omega⟩ ∈ A := ⟨⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have hb1 : c ⟨L - 1, by omega⟩ ∈ B := ⟨⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hne01 : c ⟨1, by omega⟩ ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); simp at this
      have hnek1 : c ⟨1, by omega⟩ ≠ c k := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      have hne0L : c ⟨L - 1, by omega⟩ ≠ v0 := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      have hnekL : c ⟨L - 1, by omega⟩ ≠ c k := fun h => by have := congrArg Fin.val (hinj h); simp at this; omega
      obtain ⟨p⟩ := (h3 v0 (c k)).preconnected ⟨c ⟨1, by omega⟩, hne01, hnek1⟩ ⟨c ⟨L - 1, by omega⟩, hne0L, hnekL⟩
      let S : Set {x : V | x ≠ v0 ∧ x ≠ c k} := {x | x.1 ∈ A}
      have hbnot : (⟨c ⟨L - 1, by omega⟩, hne0L, hnekL⟩ : {x : V | x ≠ v0 ∧ x ≠ c k}) ∉ S := by
        rintro ⟨i, hi1, hi2, hci⟩
        have := congrArg Fin.val (hinj hci); simp at this; omega
      obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set S p ha1 hbnot
      have htB : t.1 ∈ B := by
        have htC : t.1 ∈ Cset := hall ▸ Finset.mem_univ t.1
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp htC
        have hi0 : i.1 ≠ 0 := fun h => t.2.1 (by rw [← hi]; exact congrArg c (Fin.ext h))
        have hik : i.1 ≠ k.1 := fun h => t.2.2 (by rw [← hi]; exact congrArg c (Fin.ext h))
        have hinotA : ¬ (1 ≤ i.1 ∧ i.1 ≤ k.1 - 1) := fun h => ht ⟨i, h.1, h.2, hi⟩
        exact ⟨i, by omega, by omega, hi⟩
      exact ⟨s.1, hs, t.1, htB, hst⟩
    obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hAB_edge
    let br : Fin 4 → Set V := ![{v0}, {c k}, A, B]
    refine ⟨br, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨v0, rfl⟩
      · exact ⟨c k, rfl⟩
      · exact ⟨c ⟨1, by omega⟩, ⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      · exact ⟨c ⟨L - 1, by omega⟩, ⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        rw [Set.disjoint_left]
        intro x h1 h2
      · have h1' : x = v0 := h1; have h2' : x = c k := h2
        have := congrArg Fin.val (hinj (h1'.symm.trans h2')); simp at this; omega
      · have h1' : x = v0 := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); simp at this; omega
      · have h1' : x = v0 := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); simp at this; omega
      · have h1' : x = c k := h1; have h2' : x = v0 := h2
        have := congrArg Fin.val (hinj (h1'.symm.trans h2')); simp at this; omega
      · have h1' : x = c k := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); omega
      · have h1' : x = c k := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci2.trans h1')); omega
      · have h2' : x = v0 := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); simp at this; omega
      · have h2' : x = c k := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); omega
      · obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci1.trans hci2.symm)); omega
      · have h2' : x = v0 := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); simp at this; omega
      · have h2' : x = c k := h2; obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1
        have := congrArg Fin.val (hinj (hci1.trans h2')); omega
      · obtain ⟨i1, hi1a, hi1b, hci1⟩ := h1; obtain ⟨i2, hi2a, hi2b, hci2⟩ := h2
        have := congrArg Fin.val (hinj (hci1.trans hci2.symm)); omega
    · intro i
      fin_cases i
      · change (G.induce ({v0} : Set V)).Connected
        have : Nonempty ({v0} : Set V) := ⟨⟨v0, rfl⟩⟩
        exact ⟨fun x y => by rw [Subtype.ext (x.2.trans y.2.symm)]⟩
      · change (G.induce ({c k} : Set V)).Connected
        have : Nonempty ({c k} : Set V) := ⟨⟨c k, rfl⟩⟩
        exact ⟨fun x y => by rw [Subtype.ext (x.2.trans y.2.symm)]⟩
      · exact hAconn
      · exact hBconn
    · intro i j hij
      have h01 : G.Adj v0 (c k) := hchord
      have h02 : G.Adj v0 (c ⟨1, by omega⟩) := by
        have := hadj ⟨0, by omega⟩; simpa [Nat.mod_eq_of_lt (by omega : 1 < L)] using this
      have h03 : G.Adj v0 (c ⟨L - 1, by omega⟩) := by
        have := hadj ⟨L - 1, by omega⟩
        have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simpa [hm] using this.symm
      have h12 : G.Adj (c k) (c ⟨k.1 - 1, by omega⟩) := by
        have := hadj ⟨k.1 - 1, by omega⟩
        have hm : (k.1 - 1 + 1) % L = k.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2]
        simpa [hm] using this.symm
      have h13 : G.Adj (c k) (c ⟨k.1 + 1, by omega⟩) := by
        have := hadj k
        have hm : (k.1 + 1) % L = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simpa [hm] using this
      have ha1 : c ⟨1, by omega⟩ ∈ A := ⟨⟨1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have ha_k : c ⟨k.1 - 1, by omega⟩ ∈ A := ⟨⟨k.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hb_k : c ⟨k.1 + 1, by omega⟩ ∈ B := ⟨⟨k.1 + 1, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
      have hb_L : c ⟨L - 1, by omega⟩ ∈ B := ⟨⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨v0, rfl, c k, rfl, h01⟩
      · exact ⟨v0, rfl, c ⟨1, by omega⟩, ha1, h02⟩
      · exact ⟨v0, rfl, c ⟨L - 1, by omega⟩, hb_L, h03⟩
      · exact ⟨c k, rfl, v0, rfl, h01.symm⟩
      · exact ⟨c k, rfl, c ⟨k.1 - 1, by omega⟩, ha_k, h12⟩
      · exact ⟨c k, rfl, c ⟨k.1 + 1, by omega⟩, hb_k, h13⟩
      · exact ⟨c ⟨1, by omega⟩, ha1, v0, rfl, h02.symm⟩
      · exact ⟨c ⟨k.1 - 1, by omega⟩, ha_k, c k, rfl, h12.symm⟩
      · exact ⟨a₀, ha₀, b₀, hb₀, hab₀⟩
      · exact ⟨c ⟨L - 1, by omega⟩, hb_L, v0, rfl, h03.symm⟩
      · exact ⟨c ⟨k.1 + 1, by omega⟩, hb_k, c k, rfl, h13.symm⟩
      · exact ⟨b₀, hb₀, a₀, ha₀, hab₀.symm⟩
  · have hex_w : ∃ w : V, w ∉ Cset := by
      by_contra hno; push Not at hno; exact hall (Finset.eq_univ_iff_forall.mpr hno)
    obtain ⟨w, hw⟩ := hex_w
    let Out : Set V := {x : V | x ∉ Cset}
    let D : Set V := {x : V | ∃ hx : x ∈ Out, (G.induce Out).Reachable ⟨w, hw⟩ ⟨x, hx⟩}
    have hwD : w ∈ D := ⟨hw, SimpleGraph.Reachable.refl _⟩
    have hDconn : (G.induce D).Connected := by
      have : Nonempty D := ⟨⟨w, hwD⟩⟩
      have hto : ∀ x : D, (G.induce D).Reachable ⟨w, hwD⟩ x := by
        intro ⟨x, hxOut, hr⟩
        obtain ⟨p⟩ := hr
        have hlift : ∀ {a b : Out} (q : (G.induce Out).Walk a b)
            (hra : (G.induce Out).Reachable ⟨w, hw⟩ a),
            (G.induce D).Reachable ⟨a.1, a.2, hra⟩ ⟨b.1, b.2, hra.trans ⟨q⟩⟩ := by
          intro a b q
          induction q with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a m b ham q ih =>
              intro hra
              have hadj' : (G.induce D).Adj ⟨a.1, a.2, hra⟩
                  ⟨m.1, m.2, hra.trans (SimpleGraph.Adj.reachable ham)⟩ := ham
              exact (SimpleGraph.Adj.reachable hadj').trans
                (ih (hra.trans (SimpleGraph.Adj.reachable ham)))
        exact hlift p (SimpleGraph.Reachable.refl _)
      exact ⟨fun x y => (hto x).symm.trans (hto y)⟩
    let NC : Finset (Fin L) := Finset.univ.filter fun i : Fin L => ∃ d ∈ D, G.Adj (c i) d
    have hNC3 : 3 ≤ NC.card := by
      by_contra hlt
      have hle : NC.card ≤ 2 := by omega
      have hex_ab : ∃ a b : Fin L, NC ⊆ {a, b} := by
        let i0 : Fin L := ⟨0, by omega⟩
        rcases Nat.lt_or_eq_of_le hle with hlt2 | heq2
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt2) with hlt1 | heq1
          · have hemp : NC = ∅ := Finset.card_eq_zero.mp (by omega)
            exact ⟨i0, i0, hemp ▸ Finset.empty_subset _⟩
          · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp heq1
            exact ⟨a, a, by rw [ha]; intro x hx; simp [Finset.mem_singleton.mp hx]⟩
        · obtain ⟨a, b, _, hpair⟩ := Finset.card_eq_two.mp heq2
          exact ⟨a, b, hpair ▸ Subset.rfl⟩
      obtain ⟨a, b, hNCsub⟩ := hex_ab
      have hex_y : ∃ y : Fin L, y ≠ a ∧ y ≠ b := by
        have hpos : 0 < (Finset.univ \ ({a, b} : Finset (Fin L))).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          have := Finset.card_le_two (a := a) (b := b); omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
        have hyn := (Finset.mem_sdiff.mp hy).2
        exact ⟨y, fun h => hyn (by simp [h]), fun h => hyn (by simp [h])⟩
      obtain ⟨y, hya, hyb⟩ := hex_y
      have hwa : w ≠ c a := fun h => hw (h ▸ Finset.mem_image_of_mem c (Finset.mem_univ a))
      have hwb : w ≠ c b := fun h => hw (h ▸ Finset.mem_image_of_mem c (Finset.mem_univ b))
      have hyca : c y ≠ c a := fun h => hya (hinj h)
      have hycb : c y ≠ c b := fun h => hyb (hinj h)
      obtain ⟨p⟩ := (h3 (c a) (c b)).preconnected ⟨w, hwa, hwb⟩ ⟨c y, hyca, hycb⟩
      let SD : Set {x : V | x ≠ c a ∧ x ≠ c b} := {x | x.1 ∈ D}
      have hynotD : (⟨c y, hyca, hycb⟩ : {x : V | x ≠ c a ∧ x ≠ c b}) ∉ SD := by
        rintro ⟨hyOut, _⟩; exact hyOut (Finset.mem_image_of_mem c (Finset.mem_univ y))
      obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SD p hwD hynotD
      by_cases htC : t.1 ∈ Cset
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp htC
        have hiNC : i ∈ NC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.1, hs, by rw [hi]; exact hst.symm⟩
        have hmem := hNCsub hiNC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact t.2.1 hi.symm
        · exact t.2.2 hi.symm
      · apply ht
        obtain ⟨hsOut, hsReach⟩ := hs
        exact ⟨htC, hsReach.trans (SimpleGraph.Adj.reachable hst)⟩
    obtain ⟨i0, hi0NC, hi0min⟩ := Finset.exists_min_image NC (fun i : Fin L => i.1) (Finset.card_pos.mp (by omega))
    have hNC1_ne : (NC.erase i0).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi0NC]; omega
    obtain ⟨i1, hi1E, hi1min⟩ := Finset.exists_min_image (NC.erase i0) (fun i : Fin L => i.1) hNC1_ne
    have hi1NC : i1 ∈ NC := Finset.mem_of_mem_erase hi1E
    have hi1ne0 : i1 ≠ i0 := (Finset.mem_erase.mp hi1E).1
    have hNC2_ne : ((NC.erase i0).erase i1).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi1E, Finset.card_erase_of_mem hi0NC]; omega
    obtain ⟨i2, hi2E⟩ := hNC2_ne
    have hi2E1 : i2 ∈ NC.erase i0 := Finset.mem_of_mem_erase hi2E
    have hi2NC : i2 ∈ NC := Finset.mem_of_mem_erase hi2E1
    have hi2ne1 : i2 ≠ i1 := (Finset.mem_erase.mp hi2E).1
    have hi2ne0 : i2 ≠ i0 := (Finset.mem_erase.mp hi2E1).1
    have h01 : i0.1 < i1.1 := lt_of_le_of_ne (hi0min i1 hi1NC) (fun h => hi1ne0 (Fin.ext h.symm))
    have h12 : i1.1 < i2.1 := lt_of_le_of_ne (hi1min i2 hi2E1) (fun h => hi2ne1 (Fin.ext h.symm))
    obtain ⟨d0, hd0D, hd0adj⟩ := (Finset.mem_filter.mp hi0NC).2
    obtain ⟨d1, hd1D, hd1adj⟩ := (Finset.mem_filter.mp hi1NC).2
    obtain ⟨d2, hd2D, hd2adj⟩ := (Finset.mem_filter.mp hi2NC).2
    let A0 : Set V := {x : V | ∃ i : Fin L, i0.1 ≤ i.1 ∧ i.1 ≤ i1.1 - 1 ∧ c i = x}
    let A1 : Set V := {x : V | ∃ i : Fin L, i1.1 ≤ i.1 ∧ i.1 ≤ i2.1 - 1 ∧ c i = x}
    let A2 : Set V := {x : V | ∃ i : Fin L, (i2.1 ≤ i.1 ∨ i.1 < i0.1) ∧ c i = x}
    have hA0conn : (G.induce A0).Connected := cycle_arc_connected hL c hadj i0.1 (i1.1 - 1) (by omega) (by omega)
    have hA1conn : (G.induce A1).Connected := cycle_arc_connected hL c hadj i1.1 (i2.1 - 1) (by omega) (by omega)
    have hA2conn : (G.induce A2).Connected := by
      have : Nonempty A2 := ⟨⟨c i2, i2, Or.inl le_rfl, rfl⟩⟩
      have hhi : (G.induce {x : V | ∃ i : Fin L, i2.1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}).Connected :=
        cycle_arc_connected hL c hadj i2.1 (L - 1) (by omega) (by omega)
      have hlastA2 : c ⟨L - 1, by omega⟩ ∈ A2 :=
        ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩
      let embHi : (G.induce {x : V | ∃ i : Fin L, i2.1 ≤ i.1 ∧ i.1 ≤ L - 1 ∧ c i = x}) →g (G.induce A2) :=
        ⟨fun t => ⟨t.1, by obtain ⟨j, hj1, _, hj⟩ := t.2; exact ⟨j, Or.inl hj1, hj⟩⟩, fun h => h⟩
      have hto_last : ∀ x : A2,
          (G.induce A2).Reachable x ⟨c ⟨L - 1, by omega⟩, hlastA2⟩ := by
        intro ⟨x, ix, hix, hcx⟩
        subst hcx
        rcases hix with hge | hlt
        · obtain ⟨p⟩ := hhi.preconnected ⟨c ix, ix, hge, by omega, rfl⟩
            ⟨c ⟨L - 1, by omega⟩, ⟨L - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
          exact ⟨p.map embHi⟩
        · have hlo : (G.induce {x : V | ∃ i : Fin L, 0 ≤ i.1 ∧ i.1 ≤ i0.1 - 1 ∧ c i = x}).Connected :=
            cycle_arc_connected hL c hadj 0 (i0.1 - 1) (by omega) (by omega)
          let embLo : (G.induce {x : V | ∃ i : Fin L, 0 ≤ i.1 ∧ i.1 ≤ i0.1 - 1 ∧ c i = x}) →g (G.induce A2) :=
            ⟨fun t => ⟨t.1, by obtain ⟨j, _, hj2, hj⟩ := t.2; exact ⟨j, Or.inr (by omega), hj⟩⟩, fun h => h⟩
          obtain ⟨p⟩ := hlo.preconnected ⟨c ix, ix, Nat.zero_le _, by omega, rfl⟩
            ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, le_rfl, by dsimp only; omega, rfl⟩
          have r1 : (G.induce A2).Reachable ⟨c ix, ix, Or.inr hlt, rfl⟩
              ⟨c ⟨0, by omega⟩, ⟨0, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩ :=
            ⟨p.map embLo⟩
          have hadjL0 : G.Adj (c ⟨0, by omega⟩) (c ⟨L - 1, by omega⟩) := by
            have := hadj ⟨L - 1, by omega⟩
            have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            simpa [hm] using this.symm
          exact r1.trans (SimpleGraph.Adj.reachable hadjL0)
      exact ⟨fun x y => (hto_last x).trans (hto_last y).symm⟩
    let br : Fin 4 → Set V := ![A0, A1, A2, D]
    refine ⟨br, ?_, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨c i0, i0, le_rfl, by omega, rfl⟩
      · exact ⟨c i1, i1, le_rfl, by omega, rfl⟩
      · exact ⟨c i2, i2, Or.inl le_rfl, rfl⟩
      · exact ⟨w, hwD⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try contradiction
      all_goals
        rw [Set.disjoint_left]
        intro x h1 h2
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); omega
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk2 with hk2 | hk2 <;> omega
      · obtain ⟨k1, _, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); omega
      · obtain ⟨k1, hk1a, hk1b, hck1⟩ := h1; obtain ⟨k2, hk2, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk2 with hk2 | hk2 <;> omega
      · obtain ⟨k1, _, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k1, hk1, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk1 with hk1 | hk1 <;> omega
      · obtain ⟨k1, hk1, hck1⟩ := h1; obtain ⟨k2, hk2a, hk2b, hck2⟩ := h2
        have := congrArg Fin.val (hinj (hck1.trans hck2.symm)); rcases hk1 with hk1 | hk1 <;> omega
      · obtain ⟨k1, _, rfl⟩ := h1; exact h2.1 (Finset.mem_image_of_mem c (Finset.mem_univ k1))
      · obtain ⟨k2, _, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
      · obtain ⟨k2, _, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
      · obtain ⟨k2, _, rfl⟩ := h2; exact h1.1 (Finset.mem_image_of_mem c (Finset.mem_univ k2))
    · intro i
      fin_cases i
      · exact hA0conn
      · exact hA1conn
      · exact hA2conn
      · exact hDconn
    · intro i j hij
      have h01e : G.Adj (c ⟨i1.1 - 1, by omega⟩) (c i1) := by
        have := hadj ⟨i1.1 - 1, by omega⟩
        have hm : (i1.1 - 1 + 1) % L = i1.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i1.2]
        simpa [hm] using this
      have h12e : G.Adj (c ⟨i2.1 - 1, by omega⟩) (c i2) := by
        have := hadj ⟨i2.1 - 1, by omega⟩
        have hm : (i2.1 - 1 + 1) % L = i2.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i2.2]
        simpa [hm] using this
      have h20e : ∃ x ∈ A2, G.Adj x (c i0) := by
        by_cases h0 : i0.1 = 0
        · refine ⟨c ⟨L - 1, by omega⟩, ⟨⟨L - 1, by omega⟩, Or.inl (by dsimp only; omega), rfl⟩, ?_⟩
          have := hadj ⟨L - 1, by omega⟩
          have hm : (L - 1 + 1) % L = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have h0eq : (⟨0, by omega⟩ : Fin L) = i0 := Fin.ext h0.symm
          simpa [hm, h0eq] using this
        · refine ⟨c ⟨i0.1 - 1, by omega⟩, ⟨⟨i0.1 - 1, by omega⟩, Or.inr (by dsimp only; omega), rfl⟩, ?_⟩
          have := hadj ⟨i0.1 - 1, by omega⟩
          have hm : (i0.1 - 1 + 1) % L = i0.1 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i0.2]
          simpa [hm] using this
      obtain ⟨x20, hx20, h20adj⟩ := h20e
      have hA0_i1 : c ⟨i1.1 - 1, by omega⟩ ∈ A0 :=
        ⟨⟨i1.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      have hA1_i2 : c ⟨i2.1 - 1, by omega⟩ ∈ A1 :=
        ⟨⟨i2.1 - 1, by omega⟩, by dsimp only; omega, le_rfl, rfl⟩
      fin_cases i <;> fin_cases j <;> try contradiction
      · exact ⟨c ⟨i1.1 - 1, by omega⟩, hA0_i1, c i1, ⟨i1, le_rfl, by omega, rfl⟩, h01e⟩
      · exact ⟨c i0, ⟨i0, le_rfl, by omega, rfl⟩, x20, hx20, h20adj.symm⟩
      · exact ⟨c i0, ⟨i0, le_rfl, by omega, rfl⟩, d0, hd0D, hd0adj⟩
      · exact ⟨c i1, ⟨i1, le_rfl, by omega, rfl⟩, c ⟨i1.1 - 1, by omega⟩, hA0_i1, h01e.symm⟩
      · exact ⟨c ⟨i2.1 - 1, by omega⟩, hA1_i2, c i2, ⟨i2, Or.inl le_rfl, rfl⟩, h12e⟩
      · exact ⟨c i1, ⟨i1, le_rfl, by omega, rfl⟩, d1, hd1D, hd1adj⟩
      · exact ⟨x20, hx20, c i0, ⟨i0, le_rfl, by omega, rfl⟩, h20adj⟩
      · exact ⟨c i2, ⟨i2, Or.inl le_rfl, rfl⟩, c ⟨i2.1 - 1, by omega⟩, hA1_i2, h12e.symm⟩
      · exact ⟨c i2, ⟨i2, Or.inl le_rfl, rfl⟩, d2, hd2D, hd2adj⟩
      · exact ⟨d0, hd0D, c i0, ⟨i0, le_rfl, by omega, rfl⟩, hd0adj.symm⟩
      · exact ⟨d1, hd1D, c i1, ⟨i1, le_rfl, by omega, rfl⟩, hd1adj.symm⟩
      · exact ⟨d2, hd2D, c i2, ⟨i2, Or.inl le_rfl, rfl⟩, hd2adj.symm⟩

theorem dirac_aux :
    ∀ n : ℕ, ∀ (V : Type) [Fintype V], Fintype.card V = n → 3 ≤ n →
      ∀ G : SimpleGraph V, ¬ HasK4Minor G → ∀ x y : V, G.Adj x y →
        ∃ z : V, z ≠ x ∧ z ≠ y ∧ (G.neighborSet z).ncard ≤ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    classical
    intro V _ hVn hn3 G hK4 x y hxy
    by_cases hn4 : n = 3
    · have hpos : 0 < (Finset.univ \ ({x, y} : Finset V)).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair (G.ne_of_adj hxy)]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
      have hzn := (Finset.mem_sdiff.mp hz).2
      have hzx : z ≠ x := fun h => hzn (by simp [h])
      have hzy : z ≠ y := fun h => hzn (by simp [h])
      refine ⟨z, hzx, hzy, ?_⟩
      have hsub : G.neighborSet z ⊆ ({x, y} : Set V) := by
        intro w hw
        have hwz : w ≠ z := (G.ne_of_adj hw).symm
        by_contra hnot
        have hwx : w ≠ x := fun h => hnot (Or.inl h)
        have hwy : w ≠ y := fun h => hnot (Or.inr h)
        have hsub3 : ({z, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hsub4 : ({w, z, x, y} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
        have hc4 : ({w, z, x, y} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hwz, hwx, hwy]),
              Finset.card_insert_of_notMem (by simp [hzx, hzy]),
              Finset.card_pair (G.ne_of_adj hxy)]
        have := Finset.card_le_card hsub4
        rw [Finset.card_univ, hc4] at this; omega
      calc (G.neighborSet z).ncard ≤ (({x, y} : Finset V) : Set V).ncard := by
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              intro w hw; simpa using hsub hw
        _ = ({x, y} : Finset V).card := Set.ncard_coe_finset _
        _ ≤ 2 := Finset.card_le_two
    · have hn4' : 4 ≤ n := by omega
      by_cases hconn : G.Connected
      · by_cases h2 : ∀ c : V, (G.induce {u : V | u ≠ c}).Connected
        · by_cases h3 : ∀ a b : V, (G.induce {u : V | u ≠ a ∧ u ≠ b}).Connected
          · exact absurd (hasK4Minor_of_three_connected G (by omega) h3) hK4
          · push Not at h3
            obtain ⟨u, v, huv_disc⟩ := h3
            have huv : u ≠ v := by
              rintro rfl
              apply huv_disc
              have hset : ({t : V | t ≠ u ∧ t ≠ u} : Set V) = {t : V | t ≠ u} := by ext t; simp
              rw [hset]; exact h2 u
            let R : Set V := {t : V | t ≠ u ∧ t ≠ v}
            have hR_exists : ∃ D : Finset V, D.Nonempty ∧ (∀ t ∈ D, t ≠ u ∧ t ≠ v) ∧
                (∀ t ∈ D, t ≠ x ∧ t ≠ y) ∧
                (G.induce (D : Set V)).Connected ∧
                (∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = u ∨ b = v) ∧
                ∃ C : Finset V, C.Nonempty ∧ Disjoint D C ∧ (∀ t ∈ C, t ≠ u ∧ t ≠ v) ∧
                  (G.induce (C : Set V)).Connected ∧
                  (∀ a ∈ C, ∀ b : V, G.Adj a b → b ∈ C ∨ b = u ∨ b = v) := by
              have hRne : Nonempty R := by
                have hpos : 0 < (Finset.univ \ ({u, v} : Finset V)).card := by
                  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv]; omega
                obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
                have htn := (Finset.mem_sdiff.mp ht).2
                exact ⟨⟨t, fun h => htn (by simp [h]), fun h => htn (by simp [h])⟩⟩
              have hex_pair : ∃ p q : R, ¬ (G.induce R).Reachable p q := by
                by_contra hall; push Not at hall; exact huv_disc ⟨hall⟩
              obtain ⟨p₀, q₀, hpq⟩ := hex_pair
              have hcomp_props : ∀ r : R,
                  let K : Finset V := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r ⟨t, ht⟩
                  K.Nonempty ∧ (∀ t ∈ K, t ≠ u ∧ t ≠ v) ∧ (G.induce (K : Set V)).Connected ∧
                  (∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K ∨ b = u ∨ b = v) := by
                intro r K
                have hrK : r.1 ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2, SimpleGraph.Reachable.refl r⟩
                refine ⟨⟨r.1, hrK⟩, fun t ht => (Finset.mem_filter.mp ht).2.1, ?_, ?_⟩
                · have : Nonempty (K : Set V) := ⟨⟨r.1, hrK⟩⟩
                  have hto : ∀ t : (K : Set V), (G.induce (K : Set V)).Reachable ⟨r.1, hrK⟩ t := by
                    intro ⟨t, ht⟩
                    obtain ⟨htR, ⟨w⟩⟩ := (Finset.mem_filter.mp ht).2
                    have hlift : ∀ {a b : R} (q : (G.induce R).Walk a b)
                        (hra : (G.induce R).Reachable r a),
                        (G.induce (K : Set V)).Reachable
                          ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hra⟩⟩
                          ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, hra.trans ⟨q⟩⟩⟩ := by
                      intro a b q
                      induction q with
                      | nil => intro _; exact SimpleGraph.Reachable.refl _
                      | @cons a m b ham q ih =>
                          intro hra
                          have hadj' : (G.induce (K : Set V)).Adj
                              ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hra⟩⟩
                              ⟨m.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.2,
                                hra.trans (SimpleGraph.Adj.reachable ham)⟩⟩ := ham
                          exact (SimpleGraph.Adj.reachable hadj').trans
                            (ih (hra.trans (SimpleGraph.Adj.reachable ham)))
                    exact hlift w (SimpleGraph.Reachable.refl r)
                  exact ⟨fun a b => (hto a).symm.trans (hto b)⟩
                · intro a ha b hab
                  by_cases hbu : b = u
                  · exact Or.inr (Or.inl hbu)
                  · by_cases hbv : b = v
                    · exact Or.inr (Or.inr hbv)
                    · left
                      obtain ⟨haR, haReach⟩ := (Finset.mem_filter.mp ha).2
                      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hbu, hbv⟩,
                        haReach.trans (SimpleGraph.Adj.reachable hab)⟩
              -- pick C containing {x, y} \ {u, v} if nonempty, else p₀'s component
              by_cases hxR : x ∈ R
              · let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable ⟨x, hxR⟩ ⟨t, ht⟩
                have hC := hcomp_props ⟨x, hxR⟩
                have hq : ∃ q : R, ¬ (G.induce R).Reachable ⟨x, hxR⟩ q := by
                  by_cases h1 : (G.induce R).Reachable ⟨x, hxR⟩ p₀
                  · exact ⟨q₀, fun h2 => hpq (h1.symm.trans h2)⟩
                  · exact ⟨p₀, h1⟩
                obtain ⟨q, hqnot⟩ := hq
                let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q ⟨t, ht⟩
                have hD := hcomp_props q
                refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                · intro t ht
                  obtain ⟨htR, htReach⟩ := (Finset.mem_filter.mp ht).2
                  refine ⟨fun htx => ?_, fun hty => ?_⟩
                  · subst htx; exact hqnot htReach.symm
                  · subst hty
                    exact hqnot ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxR⟩ ⟨t, htR⟩ from hxy)).trans htReach.symm)
                · rw [Finset.disjoint_left]; intro t htD htC
                  obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                  obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                  exact hqnot (h2.trans h1.symm)
              · by_cases hyR : y ∈ R
                · let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable ⟨y, hyR⟩ ⟨t, ht⟩
                  have hC := hcomp_props ⟨y, hyR⟩
                  have hq : ∃ q : R, ¬ (G.induce R).Reachable ⟨y, hyR⟩ q := by
                    by_cases h1 : (G.induce R).Reachable ⟨y, hyR⟩ p₀
                    · exact ⟨q₀, fun h2 => hpq (h1.symm.trans h2)⟩
                    · exact ⟨p₀, h1⟩
                  obtain ⟨q, hqnot⟩ := hq
                  let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q ⟨t, ht⟩
                  have hD := hcomp_props q
                  refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                  · intro t ht
                    obtain ⟨htR, htReach⟩ := (Finset.mem_filter.mp ht).2
                    refine ⟨fun htx => hxR (htx ▸ htR), fun hty => ?_⟩
                    subst hty; exact hqnot htReach.symm
                  · rw [Finset.disjoint_left]; intro t htD htC
                    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                    exact hqnot (h2.trans h1.symm)
                · let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable p₀ ⟨t, ht⟩
                  let C := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable q₀ ⟨t, ht⟩
                  have hD := hcomp_props p₀; have hC := hcomp_props q₀
                  refine ⟨D, hD.1, hD.2.1, ?_, hD.2.2.1, hD.2.2.2, C, hC.1, ?_, hC.2.1, hC.2.2.1, hC.2.2.2⟩
                  · intro t ht
                    have htR := (Finset.mem_filter.mp ht).2.1
                    exact ⟨fun htx => hxR (htx ▸ htR), fun hty => hyR (hty ▸ htR)⟩
                  · rw [Finset.disjoint_left]; intro t htD htC
                    obtain ⟨_, h1⟩ := (Finset.mem_filter.mp htD).2
                    obtain ⟨_, h2⟩ := (Finset.mem_filter.mp htC).2
                    exact hpq (h1.trans h2.symm)
            obtain ⟨D, hDne, hDuv, hDxy, _, hDclosed, C, hCne, hDC, hCuv, hCconn, hCclosed⟩ := hR_exists
            have hu_nb_C : ∃ c₁ ∈ C, G.Adj u c₁ := by
              obtain ⟨c₀, hc₀⟩ := hCne
              obtain ⟨p⟩ := (h2 v).preconnected ⟨u, huv⟩ ⟨c₀, (hCuv c₀ hc₀).2⟩
              let SC : Set {t : V | t ≠ v} := {t | t.1 ∈ C}
              have hunot : (⟨u, huv⟩ : {t : V | t ≠ v}) ∉ SC := fun h => (hCuv u h).1 rfl
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SC p.reverse hc₀ hunot
              rcases hCclosed s.1 hs t.1 hst with h1 | h2' | h3'
              · exact absurd h1 ht
              · exact ⟨s.1, hs, h2' ▸ hst.symm⟩
              · exact absurd h3' t.2
            have hv_nb_C : ∃ c₂ ∈ C, G.Adj v c₂ := by
              obtain ⟨c₀, hc₀⟩ := hCne
              obtain ⟨p⟩ := (h2 u).preconnected ⟨v, huv.symm⟩ ⟨c₀, (hCuv c₀ hc₀).1⟩
              let SC : Set {t : V | t ≠ u} := {t | t.1 ∈ C}
              have hvnot : (⟨v, huv.symm⟩ : {t : V | t ≠ u}) ∉ SC := fun h => (hCuv v h).2 rfl
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set SC p.reverse hc₀ hvnot
              rcases hCclosed s.1 hs t.1 hst with h1 | h2' | h3'
              · exact absurd h1 ht
              · exact absurd h2' t.2
              · exact ⟨s.1, hs, h3' ▸ hst.symm⟩
            obtain ⟨c₁, hc₁, huc₁⟩ := hu_nb_C
            obtain ⟨c₂, hc₂, hvc₂⟩ := hv_nb_C
            let U : Finset V := insert u (insert v D)
            have huU : u ∈ U := Finset.mem_insert_self _ _
            have hvU : v ∈ U := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
            have hUCdisj : Disjoint (U : Set V) (C : Set V) := by
              rw [Set.disjoint_left]
              intro t htU htC
              have htU' : t ∈ U := htU
              simp only [U, Finset.mem_insert] at htU'
              rcases htU' with rfl | rfl | htD
              · exact (hCuv t htC).1 rfl
              · exact (hCuv t htC).2 rfl
              · exact Finset.disjoint_left.mp hDC htD htC
            have hUcard_ge : 3 ≤ U.card := by
              obtain ⟨d₀, hd₀⟩ := hDne
              have huD : u ∉ D := fun h => (hDuv u h).1 rfl
              have hvD : v ∉ D := fun h => (hDuv v h).2 rfl
              have hu_ins : u ∉ insert v D := fun h => by
                rcases Finset.mem_insert.mp h with h1 | h2'
                · exact huv h1
                · exact huD h2'
              rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hvD]
              have hposD : 0 < D.card := Finset.card_pos.mpr ⟨d₀, hd₀⟩
              omega
            have hUcard_lt : U.card < n := by
              obtain ⟨c₀, hc₀⟩ := hCne
              have hc₀notU : c₀ ∉ U := fun h => Set.disjoint_left.mp hUCdisj h hc₀
              have hsub : insert c₀ U ⊆ Finset.univ := Finset.subset_univ _
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem hc₀notU, Finset.card_univ, hVn] at hc
              omega
            let G' : SimpleGraph (U : Set V) := {
              Adj := fun a b => G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)
              symm := ⟨fun (a b : (U : Set V)) (h : G.Adj a.1 b.1 ∨ (a.1 = u ∧ b.1 = v) ∨ (a.1 = v ∧ b.1 = u)) => by
                rcases h with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · exact Or.inl h.symm
                · exact Or.inr (Or.inr ⟨h2', h1⟩)
                · exact Or.inr (Or.inl ⟨h2', h1⟩)⟩
              loopless := ⟨fun (a : (U : Set V)) (h : G.Adj a.1 a.1 ∨ (a.1 = u ∧ a.1 = v) ∨ (a.1 = v ∧ a.1 = u)) => by
                rcases h with h | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
                · exact G.loopless.irrefl a.1 h
                · exact huv (h1.symm.trans h2')
                · exact huv (h2'.symm.trans h1)⟩ }
            have hK4' : ¬ HasK4Minor G' := fun h => hK4
              (hasK4Minor_of_add_edge_via_comp (U : Set V) u v huU hvU huv (C : Set V) hUCdisj hCconn c₁ c₂ hc₁ hc₂ huc₁ hvc₂ h)
            have hcardU : Fintype.card (U : Set V) = U.card := by simp
            obtain ⟨z, hzu, hzv, hzdeg⟩ := ih U.card hUcard_lt (U : Set V) hcardU hUcard_ge G' hK4'
              ⟨u, huU⟩ ⟨v, hvU⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩))
            have hzD : z.1 ∈ D := by
              have hzU : z.1 ∈ U := z.2
              simp only [U, Finset.mem_insert] at hzU
              rcases hzU with h1 | h2' | h3'
              · exact absurd (Subtype.ext h1) hzu
              · exact absurd (Subtype.ext h2') hzv
              · exact h3'
            refine ⟨z.1, (hDxy z.1 hzD).1, (hDxy z.1 hzD).2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' G'.neighborSet z := by
              intro b hzb
              have hbU : b ∈ U := by
                rcases hDclosed z.1 hzD b hzb with h1 | rfl | rfl
                · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h1)
                · exact huU
                · exact hvU
              exact ⟨⟨b, hbU⟩, Or.inl hzb, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' G'.neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = (G'.neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
        · push Not at h2
          obtain ⟨c, hc_disc⟩ := h2
          let R : Set V := {t : V | t ≠ c}
          have hex_D : ∃ D : Finset V, D.Nonempty ∧ (∀ t ∈ D, t ≠ c ∧ t ≠ x ∧ t ≠ y) ∧
              (∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D ∨ b = c) ∧ D.card + 1 < n := by
            have hcomp : ∀ r : R,
                let K : Finset V := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r ⟨t, ht⟩
                K.Nonempty ∧ (∀ t ∈ K, t ≠ c) ∧ (∀ a ∈ K, ∀ b : V, G.Adj a b → b ∈ K ∨ b = c) := by
              intro r K
              refine ⟨⟨r.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2, SimpleGraph.Reachable.refl r⟩⟩,
                fun t ht => (Finset.mem_filter.mp ht).2.1, fun a ha b hab => ?_⟩
              by_cases hbc : b = c
              · exact Or.inr hbc
              · left; obtain ⟨_, hr⟩ := (Finset.mem_filter.mp ha).2
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc, hr.trans (SimpleGraph.Adj.reachable hab)⟩
            have hex_pq : ∃ p q : R, ¬ (G.induce R).Reachable p q := by
              by_contra hall; push Not at hall
              have : Nonempty R := by
                have hpos : 0 < (Finset.univ.erase c).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]; omega
                obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos; exact ⟨⟨t, (Finset.mem_erase.mp ht).1⟩⟩
              exact hc_disc ⟨hall⟩
            obtain ⟨p₀, q₀, hpq⟩ := hex_pq
            have hpick : ∃ r₀ : R, (∀ hx : x ≠ c, ¬ (G.induce R).Reachable r₀ ⟨x, hx⟩) ∧
                (∀ hy : y ≠ c, ¬ (G.induce R).Reachable r₀ ⟨y, hy⟩) ∧
                ∃ s₀ : R, ¬ (G.induce R).Reachable r₀ s₀ := by
              by_cases hxc : x = c
              · by_cases hyc : y = c
                · exact absurd (hxc.trans hyc.symm) (G.ne_of_adj hxy)
                · by_cases h1 : (G.induce R).Reachable ⟨y, hyc⟩ p₀
                  · exact ⟨q₀, fun h => absurd hxc h, fun _ h2 => hpq (h1.symm.trans h2.symm), ⟨y, hyc⟩, fun h2 => hpq (h1.symm.trans h2.symm)⟩
                  · exact ⟨p₀, fun h => absurd hxc h, fun _ h2 => h1 h2.symm, ⟨y, hyc⟩, fun h2 => h1 h2.symm⟩
              · by_cases h1 : (G.induce R).Reachable ⟨x, hxc⟩ p₀
                · refine ⟨q₀, fun _ h2 => hpq (h1.symm.trans h2.symm), fun hyc h2 => ?_, ⟨x, hxc⟩, fun h2 => hpq (h1.symm.trans h2.symm)⟩
                  exact hpq (h1.symm.trans ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy)).trans h2.symm))
                · refine ⟨p₀, fun _ h2 => h1 h2.symm, fun hyc h2 => ?_, ⟨x, hxc⟩, fun h2 => h1 h2.symm⟩
                  exact h1 ((SimpleGraph.Adj.reachable (show (G.induce R).Adj ⟨x, hxc⟩ ⟨y, hyc⟩ from hxy)).trans h2.symm)
            obtain ⟨r₀, hrx, hry, s₀, hrs⟩ := hpick
            let D := Finset.univ.filter fun t => ∃ ht : t ∈ R, (G.induce R).Reachable r₀ ⟨t, ht⟩
            have hD := hcomp r₀
            refine ⟨D, hD.1, ?_, hD.2.2, ?_⟩
            · intro t ht
              obtain ⟨htc, htr⟩ := (Finset.mem_filter.mp ht).2
              refine ⟨htc, fun htx => ?_, fun hty => ?_⟩
              · subst htx; exact hrx htc htr
              · subst hty; exact hry htc htr
            · have hsnot : s₀.1 ∉ D := fun h => hrs (Finset.mem_filter.mp h).2.2
              have hcnot : c ∉ D := fun h => hD.2.1 c h rfl
              have hsne : s₀.1 ≠ c := s₀.2
              have hsub : insert s₀.1 (insert c D) ⊆ Finset.univ := Finset.subset_univ _
              have hc := Finset.card_le_card hsub
              rw [Finset.card_insert_of_notMem (by simp [hsne, hsnot]),
                  Finset.card_insert_of_notMem hcnot, Finset.card_univ, hVn] at hc
              omega
          obtain ⟨D, hDne, hDcxy, hDclosed, hDlt⟩ := hex_D
          by_cases hD1 : D.card = 1
          · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hD1
            have hzD : z ∈ D := hz ▸ Finset.mem_singleton_self z
            refine ⟨z, (hDcxy z hzD).2.1, (hDcxy z hzD).2.2, ?_⟩
            have hsub : G.neighborSet z ⊆ {c} := by
              intro b hzb
              rcases hDclosed z hzD b hzb with hbD | hbc
              · rw [hz, Finset.mem_singleton] at hbD
                exact absurd hbD.symm (G.ne_of_adj hzb)
              · exact Set.mem_singleton_iff.mpr hbc
            calc (G.neighborSet z).ncard ≤ ({c} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
              _ = 1 := Set.ncard_singleton c
              _ ≤ 2 := by omega
          · have hD2 : 2 ≤ D.card := by have := hDne.card_pos; omega
            let U : Finset V := insert c D
            have hcnotD : c ∉ D := fun h => (hDcxy c h).1 rfl
            have hUcard : U.card = D.card + 1 := Finset.card_insert_of_notMem hcnotD
            obtain ⟨d₀, hd₀⟩ := hDne
            have hex_cd : ∃ d ∈ D, G.Adj c d := by
              obtain ⟨p⟩ := hconn.preconnected c d₀
              obtain ⟨s, hs, t, ht, hst⟩ := walk_crosses_set (D : Set V) p.reverse hd₀ hcnotD
              rcases hDclosed s hs t hst with h1 | rfl
              · exact absurd h1 ht
              · exact ⟨s, hs, hst.symm⟩
            obtain ⟨d, hdD, hcd⟩ := hex_cd
            have hK4U : ¬ HasK4Minor (G.induce (U : Set V)) := fun h => hK4 (hasK4Minor_of_induce h)
            obtain ⟨z, hzc, _, hzdeg⟩ := ih U.card (by omega) (U : Set V) (by simp) (by omega)
              (G.induce (U : Set V)) hK4U ⟨c, Finset.mem_insert_self _ _⟩
              ⟨d, Finset.mem_insert_of_mem hdD⟩ hcd
            have hzD : z.1 ∈ D := by
              rcases Finset.mem_insert.mp z.2 with h1 | h2'
              · exact absurd (Subtype.ext h1) hzc
              · exact h2'
            refine ⟨z.1, (hDcxy z.1 hzD).2.1, (hDcxy z.1 hzD).2.2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' (G.induce (U : Set V)).neighborSet z := by
              intro b hzb
              have hbU : b ∈ U := by
                rcases hDclosed z.1 hzD b hzb with h1 | rfl
                · exact Finset.mem_insert_of_mem h1
                · exact Finset.mem_insert_self _ _
              exact ⟨⟨b, hbU⟩, hzb, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' (G.induce (U : Set V)).neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = ((G.induce (U : Set V)).neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
      · -- G is disconnected
        let Cx := Finset.univ.filter fun t : V => G.Reachable x t
        have hex_w : ∃ w : V, w ∉ Cx := by
          by_contra hall; push Not at hall
          have : Nonempty V := ⟨x⟩
          apply hconn
          refine ⟨fun a b => ?_⟩
          have ha : G.Reachable x a := (Finset.mem_filter.mp (hall a)).2
          have hb : G.Reachable x b := (Finset.mem_filter.mp (hall b)).2
          exact ha.symm.trans hb
        obtain ⟨w, hw⟩ := hex_w
        let D := Finset.univ.filter fun t : V => G.Reachable w t
        have hwD : w ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl w⟩
        have hDxy : ∀ t ∈ D, t ≠ x ∧ t ≠ y := by
          intro t ht
          have hwt : G.Reachable w t := (Finset.mem_filter.mp ht).2
          refine ⟨fun htx => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htx ▸ hwt.symm⟩),
            fun hty => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (SimpleGraph.Adj.reachable hxy).trans (hty ▸ hwt.symm)⟩)⟩
        have hDclosed : ∀ a ∈ D, ∀ b : V, G.Adj a b → b ∈ D := fun a ha b hab =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hab.reachable⟩
        by_cases hD2 : D.card ≤ 2
        · refine ⟨w, (hDxy w hwD).1, (hDxy w hwD).2, ?_⟩
          have hsub : G.neighborSet w ⊆ (D : Set V) := fun b hb => hDclosed w hwD b hb
          calc (G.neighborSet w).ncard ≤ (D : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = D.card := Set.ncard_coe_finset D
            _ ≤ 2 := hD2
        · have hD3 : 3 ≤ D.card := by omega
          have hDlt : D.card < n := by
            have hxnotD : x ∉ D := fun h => (hDxy x h).1 rfl
            have hsub : insert x D ⊆ Finset.univ := Finset.subset_univ _
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hxnotD, Finset.card_univ, hVn] at hc; omega
          by_cases hE : ∃ a ∈ D, ∃ b ∈ D, G.Adj a b
          · obtain ⟨a, haD, b, hbD, hab⟩ := hE
            have hK4D : ¬ HasK4Minor (G.induce (D : Set V)) := fun h => hK4 (hasK4Minor_of_induce h)
            obtain ⟨z, _, _, hzdeg⟩ := ih D.card hDlt (D : Set V) (by simp) hD3
              (G.induce (D : Set V)) hK4D ⟨a, haD⟩ ⟨b, hbD⟩ hab
            refine ⟨z.1, (hDxy z.1 z.2).1, (hDxy z.1 z.2).2, ?_⟩
            have hmap : G.neighborSet z.1 ⊆ Subtype.val '' (G.induce (D : Set V)).neighborSet z :=
              fun u hu => ⟨⟨u, hDclosed z.1 z.2 u hu⟩, hu, rfl⟩
            calc (G.neighborSet z.1).ncard
                ≤ (Subtype.val '' (G.induce (D : Set V)).neighborSet z).ncard := Set.ncard_le_ncard hmap (Set.toFinite _)
              _ = ((G.induce (D : Set V)).neighborSet z).ncard := Set.ncard_image_of_injective _ Subtype.val_injective
              _ ≤ 2 := hzdeg
          · push Not at hE
            refine ⟨w, (hDxy w hwD).1, (hDxy w hwD).2, ?_⟩
            have hemp : G.neighborSet w = ∅ := by
              ext b; simp only [Set.mem_empty_iff_false, iff_false]
              intro hwb; exact hE w hwD b (hDclosed w hwD b hwb) hwb
            simp [hemp]

theorem dirac_min_deg_le_two {V : Type} [Fintype V]
    (hV : 3 ≤ Fintype.card V) (G : SimpleGraph V) (hK4 : ¬ HasK4Minor G) :
    ∃ v : V, (G.neighborSet v).ncard ≤ 2 := by
  by_cases hE : ∃ x y : V, G.Adj x y
  · obtain ⟨x, y, hxy⟩ := hE
    obtain ⟨z, _, _, hz⟩ := dirac_aux (Fintype.card V) V rfl hV G hK4 x y hxy
    exact ⟨z, hz⟩
  · push Not at hE
    have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨v⟩ := hne
    refine ⟨v, ?_⟩
    have hemp : G.neighborSet v = ∅ := by ext b; simp [SimpleGraph.mem_neighborSet, hE v b]
    simp [hemp]



end PartialTwoTree

/-- **Leaf case.** Connected graphs with a vertex of degree one, both without a `K₄` minor. No
vertex is degree-forced, i.e. for every `v` some neighbour `u` and some non-neighbour `w` satisfy
`deg w + 1 = deg u`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (∀ v : V, ∃ u w : V, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
        (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 1) →
      Nonempty (G ≃g H)

/-- **2-connected case.** Both graphs have no cut vertex and no `K₄` minor, and minimum degree
exactly two. No vertex is degree-forced. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → ¬ HasK4Minor H → SameDeck G H →
      G.Connected → H.Connected →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) →
      (∀ c : V, (H.induce {u : V | u ≠ c}).Connected) →
      (∀ v : V, ∃ u w : V, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
        (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard) →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ v : V, (G.neighborSet v).ncard = 2) →
      Nonempty (G ≃g H)

/-- **Recognition.** A 2-connected graph without a `K₄` minor never shares its deck with a graph
`H` that has a `K₄` minor. All cards of such an `H` are free of `K₄` minors, `H` is 2-connected,
and its minimum degree is exactly two. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → HasK4Minor H →
      (∀ c : V, ¬ HasK4Minor (H.induce {u : V | u ≠ c})) →
      G.Connected → H.Connected →
      (∀ c : V, (G.induce {u : V | u ≠ c}).Connected) →
      (∀ c : V, (H.induce {u : V | u ≠ c}).Connected) →
      (∀ v : V, ∃ u w : V, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
        (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard) →
      (∀ v : V, 2 ≤ (H.neighborSet v).ncard) →
      (∃ v : V, (H.neighborSet v).ncard = 2) →
      ¬ SameDeck G H

/-- **Separable case (Bondy 1969).** Connected graphs with a cut vertex and minimum degree at least
two. This is a classical theorem; a Lean proof without any minor hypothesis is already in this
repository as `Bondy1969.bondy_separable_reconstructible`, in proofs/mse-23945.R1.H2.R1.H3.lean. -/
def H4 : Prop :=
  ∀ (V : Type) [Fintype V], 5 ≤ Fintype.card V →
    ∀ G H : SimpleGraph V,
      ¬ HasK4Minor G → SameDeck G H →
      G.Connected → H.Connected →
      (∀ v : V, 2 ≤ (G.neighborSet v).ncard) →
      (∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected) →
      Nonempty (G ≃g H)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mse_23945_c2.main := by
  intro h1 h2 h3 h4 V _ hV G H hG hD
  by_cases hGc : G.Connected
  swap
  · exact disconnected_case hV hD hGc
  obtain ⟨σ, hσ⟩ := hD
  have hσ' : ∀ v, Nonempty ((H.induce {u : V | u ≠ v}) ≃g (G.induce {u : V | u ≠ σ.symm v})) := by
    intro v
    have e := hσ (σ.symm v)
    rw [σ.apply_symm_apply] at e
    exact ⟨e.some.symm⟩
  have hHc : H.Connected := conn_of_conn hV σ.symm hσ' hGc
  have hdeg := deg_eq hV σ hσ
  by_cases hdf : ∃ v : V, ∀ u : V, G.Adj v u → ∀ w : V, w ≠ v → ¬ G.Adj v w →
      (G.neighborSet w).ncard + 1 ≠ (G.neighborSet u).ncard
  · exact PartialTwoTree.theory_degree_forced_iso G H σ hσ hdeg hdf
  by_cases hsmall : Fintype.card V ≤ 4
  · exact PartialTwoTree.small_order_iso hV hsmall G H hGc hHc σ hdeg hdf
  have hV5 : 5 ≤ Fintype.card V := by omega
  have hdf' : ∀ v : V, ∃ u w : V, G.Adj v u ∧ w ≠ v ∧ ¬ G.Adj v w ∧
      (G.neighborSet w).ncard + 1 = (G.neighborSet u).ncard := by
    intro v
    by_contra hno
    exact hdf ⟨v, fun u hu w hw hvw e => hno ⟨u, w, hu, hw, hvw, e⟩⟩
  have hpos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := by
    intro v
    obtain ⟨u, _, hu, _⟩ := hdf' v
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hu⟩
  by_cases hleaf : ∃ v : V, (G.neighborSet v).ncard = 1
  · obtain ⟨v, hv⟩ := hleaf
    have hw := (hdeg v).symm.trans hv
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hw
    have hHK : ¬ HasK4Minor H := by
      refine b1_recognise hG σ hσ (σ v) fun x y hx hy => ?_
      have hx' : x ∈ H.neighborSet (σ v) := hx
      have hy' : y ∈ H.neighborSet (σ v) := hy
      rw [ha] at hx' hy'
      exact (Set.mem_singleton_iff.mp hx').trans (Set.mem_singleton_iff.mp hy').symm
    exact h1 V hV5 G H hG hHK ⟨σ, hσ⟩ hGc hHc hdf' ⟨v, hv⟩
  have hge2 : ∀ v : V, 2 ≤ (G.neighborSet v).ncard := by
    intro v
    have a := hpos v
    have b : (G.neighborSet v).ncard ≠ 1 := fun e => hleaf ⟨v, e⟩
    omega
  by_cases hcut : ∃ c : V, ¬ (G.induce {u : V | u ≠ c}).Connected
  · exact h4 V hV5 G H hG ⟨σ, hσ⟩ hGc hHc hge2 hcut
  have hcG : ∀ c : V, (G.induce {u : V | u ≠ c}).Connected := by
    intro c
    by_contra hc
    exact hcut ⟨c, hc⟩
  have hcH : ∀ c : V, (H.induce {u : V | u ≠ c}).Connected := fun c =>
    (hσ' c).some.connected_iff.mpr (hcG _)
  obtain ⟨v, hv⟩ := PartialTwoTree.dirac_min_deg_le_two hV G hG
  have hv2 : (G.neighborSet v).ncard = 2 := le_antisymm hv (hge2 v)
  by_cases hHK : HasK4Minor H
  · refine absurd ⟨σ, hσ⟩ (h3 V hV5 G H hG hHK (fun c hc => ?_) hGc hHc hcG hcH hdf' (fun x => ?_)
      ⟨σ v, (hdeg v).symm.trans hv2⟩)
    · exact hG (b1_minor_of_embedding (SimpleGraph.Embedding.induce _)
        (b1_minor_of_embedding (hσ' c).some.toEmbedding hc))
    · have e := hdeg (σ.symm x)
      rw [σ.apply_symm_apply] at e
      rw [← e]
      exact hge2 _
  · exact h2 V hV5 G H hG hHK ⟨σ, hσ⟩ hGc hHc hcG hcH hdf' hge2 ⟨v, hv2⟩

/-- the four statements lose nothing: together they are equivalent to the problem -/
theorem exact_equivalence : (H1 ∧ H2 ∧ H3 ∧ H4) ↔ type_of% @OMA.S_mse_23945_c2.main := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact main h1 h2 h3 h4
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro V _ hV G H hG _ hD _ _ _ _
      exact h V (by omega) G H hG hD
    · intro V _ hV G H hG _ hD _ _ _ _ _ _ _
      exact h V (by omega) G H hG hD
    · intro V _ hV G H hG hH _ _ _ _ _ _ _ _ hD
      obtain ⟨e⟩ := h V (by omega) G H hG hD
      exact hG (b1_minor_of_embedding e.symm.toEmbedding hH)
    · intro V _ hV G H hG hD _ _ _ _
      exact h V (by omega) G H hG hD

end OMA.R_mse_23945_c2_R1
