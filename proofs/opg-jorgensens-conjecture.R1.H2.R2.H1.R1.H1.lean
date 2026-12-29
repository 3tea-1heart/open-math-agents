import OMAReductions.R_opg_jorgensens_conjecture_R1_H2_R2_H1_R1

namespace OpgJorgensenSmall

open OMA.S_opg_jorgensens_conjecture SimpleGraph

private lemma adj_symm {W : Type*} {H : SimpleGraph W} {x y : W} (h : H.Adj x y) : H.Adj y x :=
  H.symm.symm _ _ h

private lemma adj_irrefl {W : Type*} (H : SimpleGraph W) (x : W) : ¬ H.Adj x x :=
  H.loopless.irrefl x

private lemma card_filter_split {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  have hdisj : Disjoint (s.filter p) (s.filter (fun x => ¬ p x)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x => ¬ p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]


private def deg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (x : W) : ℕ :=
  (Finset.univ.filter (fun y => H.Adj x y)).card

private def sumDeg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : ℕ :=
  ∑ x : W, deg H x

private def commonDeg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u v : W) : ℕ :=
  (Finset.univ.filter (fun z => H.Adj u z ∧ H.Adj v z)).card

private def unionDeg {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u v : W) : ℕ :=
  (Finset.univ.filter (fun z => H.Adj u z ∨ H.Adj v z)).card

private lemma unionDeg_add_commonDeg {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u v : W) :
    unionDeg H u v + commonDeg H u v = deg H u + deg H v := by
  unfold unionDeg commonDeg deg
  have hu : Finset.univ.filter (fun z => H.Adj u z ∨ H.Adj v z) =
      Finset.univ.filter (fun z => H.Adj u z) ∪ Finset.univ.filter (fun z => H.Adj v z) := by
    ext z; simp
  have hi : Finset.univ.filter (fun z => H.Adj u z ∧ H.Adj v z) =
      Finset.univ.filter (fun z => H.Adj u z) ∩ Finset.univ.filter (fun z => H.Adj v z) := by
    ext z; simp
  rw [hu, hi]
  exact Finset.card_union_add_card_inter _ _

private lemma sum_filter_adj_comm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S T : Finset W) :
    ∑ x ∈ S, (T.filter (fun y => H.Adj x y)).card =
    ∑ y ∈ T, (S.filter (fun x => H.Adj y x)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  exact if_congr ⟨adj_symm, adj_symm⟩ rfl rfl

private lemma even_sum_deg_subset {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) :
    Even (∑ x ∈ S, (S.filter (fun y => H.Adj x y)).card) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsplit : ∑ x ∈ insert a s, ((insert a s).filter (fun y => H.Adj x y)).card =
        (∑ x ∈ s, (s.filter (fun y => H.Adj x y)).card) +
        2 * (s.filter (fun y => H.Adj a y)).card := by
      rw [Finset.sum_insert ha]
      have ha_filt : (insert a s).filter (fun y => H.Adj a y) = s.filter (fun y => H.Adj a y) := by
        ext y; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hy, h⟩ => ⟨hy.resolve_left (fun heq => by exact adj_irrefl H a (heq ▸ h)), h⟩,
               fun ⟨hy, h⟩ => ⟨Or.inr hy, h⟩⟩
      rw [ha_filt]
      have hs_sum : ∑ x ∈ s, ((insert a s).filter (fun y => H.Adj x y)).card =
          (∑ x ∈ s, (s.filter (fun y => H.Adj x y)).card) +
          (∑ x ∈ s, if H.Adj x a then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hdisj : Disjoint (s.filter (fun y => H.Adj x y)) (if H.Adj x a then {a} else ∅) := by
          split_ifs <;> simp [ha]
        have heq : (insert a s).filter (fun y => H.Adj x y) =
            s.filter (fun y => H.Adj x y) ∪ (if H.Adj x a then {a} else ∅) := by
          ext y
          split_ifs with hxa
          · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
              Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | hy, h⟩
              · exact Or.inr rfl
              · exact Or.inl ⟨hy, h⟩
            · rintro (⟨hy, h⟩ | rfl)
              · exact ⟨Or.inr hy, h⟩
              · exact ⟨Or.inl rfl, hxa⟩
          · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Finset.union_empty]
            constructor
            · rintro ⟨rfl | hy, h⟩
              · exact absurd h hxa
              · exact ⟨hy, h⟩
            · rintro ⟨hy, h⟩
              · exact ⟨Or.inr hy, h⟩
        rw [heq, Finset.card_union_of_disjoint hdisj]
        split_ifs <;> simp
      rw [hs_sum]
      have hsym : (∑ x ∈ s, if H.Adj x a then 1 else 0) = (s.filter (fun y => H.Adj a y)).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => if_congr ⟨adj_symm, adj_symm⟩ rfl rfl
      omega
    rw [hsplit]
    rcases ih with ⟨k, hk⟩
    exact ⟨k + (s.filter (fun y => H.Adj a y)).card, by omega⟩

private lemma two_mul_deg_le_sumDeg {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) :
    2 * deg H u ≤ sumDeg H := by
  let A := Finset.univ.filter (fun y => H.Adj u y)
  have huA : u ∉ A := by simp [A, adj_irrefl]
  have hsub : insert u A ⊆ Finset.univ := Finset.subset_univ _
  have h1 : deg H u + ∑ a ∈ A, deg H a ≤ sumDeg H := by
    unfold sumDeg
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := deg H) hsub (fun _ _ _ => Nat.zero_le _)
    rwa [Finset.sum_insert huA] at this
  have h2 : deg H u ≤ ∑ a ∈ A, deg H a := by
    have hcard : deg H u = ∑ _a ∈ A, (1 : ℕ) := by simp [deg, A]
    rw [hcard]
    refine Finset.sum_le_sum fun a ha => ?_
    have hua : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩⟩
  omega

private lemma exists_nonneighbor {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u : W) (h : deg H u + 1 < Fintype.card W) :
    ∃ v : W, u ≠ v ∧ ¬ H.Adj u v := by
  let S := insert u (Finset.univ.filter (fun y => H.Adj u y))
  have hcard : S.card ≤ deg H u + 1 := by
    have := Finset.card_insert_le u (Finset.univ.filter (fun y => H.Adj u y))
    exact this
  have hlt : S.card < (Finset.univ : Finset W).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨v, _, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨v, fun heq => hvS (by simp [S, heq]), fun hadj => hvS ?_⟩
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)

private lemma deg_le_unionDeg {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (u v : W) :
    deg H u ≤ unionDeg H u v := by
  refine Finset.card_le_card fun z hz => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact Or.inl hz

private lemma card_subtype_ne {W : Type*} [Fintype W] [DecidableEq W] (u : W) :
    Fintype.card {x : W // x ≠ u} = Fintype.card W - 1 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun x : W => x ≠ u) = Finset.univ.erase u := by
    ext x; simp [and_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-! ### Minor states and single-edge contraction -/

private structure MinorState {V : Type*} (G : SimpleGraph V)
    (W : Type*) [Fintype W] [DecidableEq W] where
  H : SimpleGraph W
  decH : DecidableRel H.Adj
  B : W → Set V
  hNe : ∀ x, (B x).Nonempty
  hDisj : ∀ x y, x ≠ y → Disjoint (B x) (B y)
  hConn : ∀ x, (G.induce (B x)).Connected
  hAdj : ∀ x y, x ≠ y → ¬ H.Adj x y → ∃ a ∈ B x, ∃ b ∈ B y, G.Adj a b

private lemma connected_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce ({v} : Set V)).Connected := by
  haveI : Nonempty {x : V // x ∈ ({v} : Set V)} := ⟨⟨v, Set.mem_singleton v⟩⟩
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
  simp only [Set.mem_singleton_iff] at ha hb
  subst ha; subst hb
  exact SimpleGraph.Reachable.refl _

private lemma connected_union_of_adj {V : Type*} (G : SimpleGraph V) {A B : Set V}
    (hA : (G.induce A).Connected) (hB : (G.induce B).Connected)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : G.Adj a b) :
    (G.induce (A ∪ B)).Connected := by
  haveI : Nonempty {x : V // x ∈ A ∪ B} := ⟨⟨a, Or.inl ha⟩⟩
  let inclA : G.induce A →g G.induce (A ∪ B) := ⟨fun x => ⟨x.1, Or.inl x.2⟩, fun h => h⟩
  let inclB : G.induce B →g G.induce (A ∪ B) := ⟨fun x => ⟨x.1, Or.inr x.2⟩, fun h => h⟩
  let a' : {x : V // x ∈ A ∪ B} := ⟨a, Or.inl ha⟩
  let b' : {x : V // x ∈ A ∪ B} := ⟨b, Or.inr hb⟩
  have hab' : (G.induce (A ∪ B)).Reachable a' b' := SimpleGraph.Adj.reachable hab
  have htoA : ∀ x : {z : V // z ∈ A ∪ B}, (G.induce (A ∪ B)).Reachable x a' := by
    rintro ⟨z, hz | hz⟩
    · exact (hA.preconnected ⟨z, hz⟩ ⟨a, ha⟩).map inclA
    · exact ((hB.preconnected ⟨z, hz⟩ ⟨b, hb⟩).map inclB).trans hab'.symm
  exact ⟨fun x y => (htoA x).trans (htoA y).symm⟩

private lemma hasK6Minor_of_card6_empty {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (st : MinorState G W)
    (hcard : Fintype.card W = 6) (hempty : ∀ x y, ¬ st.H.Adj x y) :
    HasK6Minor G := by
  let e : Fin 6 ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i => st.B (e i), fun i => st.hNe (e i), ?_, fun i => st.hConn (e i), ?_⟩
  · intro i j hij
    exact st.hDisj (e i) (e j) (fun h => hij (e.injective h))
  · intro i j hij
    exact st.hAdj (e i) (e j) (fun h => hij (e.injective h)) (hempty (e i) (e j))

private def contractGraph {W : Type*} [DecidableEq W]
    (H : SimpleGraph W) (u v : W) : SimpleGraph {x : W // x ≠ u} where
  Adj x y :=
    if x.1 = v then (y.1 ≠ v ∧ H.Adj u y.1 ∧ H.Adj v y.1)
    else if y.1 = v then (H.Adj u x.1 ∧ H.Adj v x.1)
    else H.Adj x.1 y.1
  symm := ⟨fun x y h => by
    by_cases hx : x.1 = v
    · simp only [hx, ↓reduceIte] at h
      obtain ⟨hyv, huy, hvy⟩ := h
      simp only [if_neg hyv, if_pos hx]
      exact ⟨huy, hvy⟩
    · by_cases hy : y.1 = v
      · simp only [if_neg hx, if_pos hy] at h
        simp only [if_pos hy]
        exact ⟨hx, h.1, h.2⟩
      · simp only [if_neg hx, if_neg hy] at h ⊢
        exact adj_symm h⟩
  loopless := ⟨fun x h => by
    by_cases hx : x.1 = v
    · simp only [if_pos hx] at h
      exact h.1 hx
    · simp only [if_neg hx] at h
      exact adj_irrefl H x.1 h⟩

private def contractState {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (st : MinorState G W)
    (u v : W) (huv : u ≠ v) (hnadj : ¬ st.H.Adj u v) :
    MinorState G {x : W // x ≠ u} where
  H := contractGraph st.H u v
  decH x y := by
    letI := st.decH
    dsimp only [contractGraph]
    infer_instance
  B x := if x.1 = v then st.B u ∪ st.B v else st.B x.1
  hNe x := by
    by_cases hx : x.1 = v
    · simp only [if_pos hx]
      exact (st.hNe u).mono Set.subset_union_left
    · simp only [if_neg hx]
      exact st.hNe x.1
  hDisj x y hxy := by
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    by_cases hx : x.1 = v
    · have hy : y.1 ≠ v := fun h => hxy' (hx.trans h.symm)
      simp only [if_pos hx, if_neg hy]
      exact Set.disjoint_union_left.mpr ⟨st.hDisj u y.1 y.2.symm, st.hDisj v y.1 hy.symm⟩
    · by_cases hy : y.1 = v
      · simp only [if_neg hx, if_pos hy]
        exact Set.disjoint_union_right.mpr ⟨st.hDisj x.1 u x.2, st.hDisj x.1 v hx⟩
      · simp only [if_neg hx, if_neg hy]
        exact st.hDisj x.1 y.1 hxy'
  hConn x := by
    by_cases hx : x.1 = v
    · have hB : (if x.1 = v then st.B u ∪ st.B v else st.B x.1) = st.B u ∪ st.B v := if_pos hx
      rw [hB]
      obtain ⟨a, ha, b, hb, hab⟩ := st.hAdj u v huv hnadj
      exact connected_union_of_adj G (st.hConn u) (st.hConn v) ha hb hab
    · have hB : (if x.1 = v then st.B u ∪ st.B v else st.B x.1) = st.B x.1 := if_neg hx
      rw [hB]
      exact st.hConn x.1
  hAdj x y hxy hnadj' := by
    have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    by_cases hx : x.1 = v
    · have hy : y.1 ≠ v := fun h => hxy' (hx.trans h.symm)
      simp only [if_pos hx, if_neg hy]
      simp only [contractGraph, if_pos hx] at hnadj'
      by_cases huy : st.H.Adj u y.1
      · have hvy : ¬ st.H.Adj v y.1 := fun h => hnadj' ⟨hy, huy, h⟩
        obtain ⟨a, ha, b, hb, hab⟩ := st.hAdj v y.1 hy.symm hvy
        exact ⟨a, Or.inr ha, b, hb, hab⟩
      · obtain ⟨a, ha, b, hb, hab⟩ := st.hAdj u y.1 y.2.symm huy
        exact ⟨a, Or.inl ha, b, hb, hab⟩
    · by_cases hy : y.1 = v
      · simp only [if_neg hx, if_pos hy]
        simp only [contractGraph, if_neg hx, if_pos hy] at hnadj'
        by_cases hux : st.H.Adj u x.1
        · have hvx : ¬ st.H.Adj v x.1 := fun h => hnadj' ⟨hux, h⟩
          obtain ⟨a, ha, b, hb, hab⟩ := st.hAdj x.1 v hx (fun h => hvx (adj_symm h))
          exact ⟨a, ha, b, Or.inr hb, hab⟩
        · obtain ⟨a, ha, b, hb, hab⟩ := st.hAdj x.1 u x.2 (fun h => hux (adj_symm h))
          exact ⟨a, ha, b, Or.inl hb, hab⟩
      · simp only [if_neg hx, if_neg hy]
        simp only [contractGraph, if_neg hx, if_neg hy] at hnadj'
        exact st.hAdj x.1 y.1 hxy' hnadj'

/-! ### Degree and degree-sum identities for `contractGraph` -/

private lemma deg_contract_v {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (u v : W) (huv : u ≠ v)
    [DecidableRel (contractGraph H u v).Adj] :
    deg (contractGraph H u v) ⟨v, huv.symm⟩ = commonDeg H u v := by
  unfold deg commonDeg
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractGraph, ↓reduceIte] at hy ⊢
    exact ⟨hy.2.1, hy.2.2⟩
  · intro y₁ _ y₂ _ h; exact Subtype.ext h
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hzu : z ≠ u := fun h => by subst h; exact adj_irrefl H z hz.1
    have hzv : z ≠ v := fun h => by subst h; exact adj_irrefl H z hz.2
    refine ⟨⟨z, hzu⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, contractGraph, ↓reduceIte]
    exact ⟨hzv, hz.1, hz.2⟩

private lemma deg_contract_ne {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (u v : W) (huv : u ≠ v)
    [DecidableRel (contractGraph H u v).Adj]
    (x : {w : W // w ≠ u}) (hxv : x.1 ≠ v) :
    deg (contractGraph H u v) x + (if H.Adj u x.1 ∨ H.Adj v x.1 then 1 else 0) = deg H x.1 := by
  unfold deg
  let N' := Finset.univ.filter (fun y : {w : W // w ≠ u} => (contractGraph H u v).Adj x y)
  let N'_ne := N'.filter (fun y : {w : W // w ≠ u} => y.1 ≠ v)
  let N'_eq := N'.filter (fun y : {w : W // w ≠ u} => y.1 = v)
  have hN'_split : N'.card = N'_ne.card + N'_eq.card := by
    have h1 := card_filter_split N' (fun y : {w : W // w ≠ u} => y.1 = v)
    change N'_eq.card + N'_ne.card = N'.card at h1
    omega
  let N := Finset.univ.filter (fun z : W => H.Adj x.1 z)
  let N_out := N.filter (fun z : W => z ≠ u ∧ z ≠ v)
  let N_in := N.filter (fun z : W => z = u ∨ z = v)
  have hN_split : N.card = N_out.card + N_in.card := by
    have h1 : N_out = N.filter (fun z : W => ¬ (z = u ∨ z = v)) := by
      ext z; simp [N_out, not_or]
    have h2 := card_filter_split N (fun z : W => z = u ∨ z = v)
    change N_in.card + (N.filter (fun z : W => ¬ (z = u ∨ z = v))).card = N.card at h2
    rw [← h1] at h2
    omega
  have hbij : N'_ne.card = N_out.card := by
    refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
    · intro y hy
      simp only [N'_ne, N', N_out, N, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨hadj, hyv⟩ := hy
      simp only [contractGraph, hxv, hyv, ↓reduceIte] at hadj
      exact ⟨hadj, y.2, hyv⟩
    · intro y₁ _ y₂ _ h; exact Subtype.ext h
    · intro z hz
      simp only [N_out, N, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      obtain ⟨hadj, hzu, hzv⟩ := hz
      refine ⟨⟨z, hzu⟩, ?_, rfl⟩
      simp only [N'_ne, N', Finset.mem_filter, Finset.mem_univ, true_and, contractGraph, hxv, hzv, ↓reduceIte]
      exact ⟨hadj, hzv⟩
  have hEq : N'_eq.card = if H.Adj u x.1 ∧ H.Adj v x.1 then 1 else 0 := by
    split_ifs with hboth
    · have : N'_eq = {⟨v, huv.symm⟩} := by
        ext y
        simp only [N'_eq, N', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hyv⟩; exact Subtype.ext hyv
        · rintro rfl; simp only [contractGraph, if_neg hxv, if_pos rfl]; exact ⟨hboth, trivial⟩
      rw [this, Finset.card_singleton]
    · have : N'_eq = ∅ := by
        ext y
        simp only [N'_eq, N', Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hadj, hyv⟩
        simp only [contractGraph, hxv, hyv, ↓reduceIte] at hadj
        exact hboth hadj
      rw [this, Finset.card_empty]
  have hIn : N_in.card = (if H.Adj u x.1 then 1 else 0) + (if H.Adj v x.1 then 1 else 0) := by
    have hdisj : Disjoint (N.filter (fun z => z = u)) (N.filter (fun z => z = v)) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact huv (h1.2.symm.trans h2.2)
    have hunion : N_in = N.filter (fun z => z = u) ∪ N.filter (fun z => z = v) := by
      ext z; simp only [N_in, Finset.mem_filter, Finset.mem_union]; tauto
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcu : (N.filter (fun z => z = u)).card = if H.Adj u x.1 then 1 else 0 := by
      split_ifs with hu
      · have : N.filter (fun z => z = u) = {u} := by
          ext z; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst z; exact ⟨adj_symm hu, rfl⟩⟩
        rw [this, Finset.card_singleton]
      · have : N.filter (fun z => z = u) = ∅ := by
          ext z; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨hadj, hzu⟩; subst z; exact hu (adj_symm hadj)
        rw [this, Finset.card_empty]
    have hcv : (N.filter (fun z => z = v)).card = if H.Adj v x.1 then 1 else 0 := by
      split_ifs with hv
      · have : N.filter (fun z => z = v) = {v} := by
          ext z; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => by subst z; exact ⟨adj_symm hv, rfl⟩⟩
        rw [this, Finset.card_singleton]
      · have : N.filter (fun z => z = v) = ∅ := by
          ext z; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨hadj, hzv⟩; subst z; exact hv (adj_symm hadj)
        rw [this, Finset.card_empty]
    rw [hcu, hcv]
  have harith : (if H.Adj u x.1 ∧ H.Adj v x.1 then 1 else 0) +
      (if H.Adj u x.1 ∨ H.Adj v x.1 then 1 else 0) =
      (if H.Adj u x.1 then 1 else 0) + (if H.Adj v x.1 then 1 else 0) := by
    by_cases h1 : H.Adj u x.1 <;> by_cases h2 : H.Adj v x.1 <;> simp [h1, h2]
  change N'.card + (if H.Adj u x.1 ∨ H.Adj v x.1 then 1 else 0) = N.card
  omega

private lemma sumDeg_contract {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (u v : W) (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    [DecidableRel (contractGraph H u v).Adj] :
    sumDeg (contractGraph H u v) + 2 * unionDeg H u v = sumDeg H := by
  let v' : {w : W // w ≠ u} := ⟨v, huv.symm⟩
  have hsum' : sumDeg (contractGraph H u v) =
      deg (contractGraph H u v) v' +
      ∑ x ∈ Finset.univ.erase v', deg (contractGraph H u v) x := by
    unfold sumDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v')]
  have hdegv' : deg (contractGraph H u v) v' = commonDeg H u v :=
    deg_contract_v H u v huv
  have hsum_ne : (∑ x ∈ Finset.univ.erase v', deg (contractGraph H u v) x) +
      (∑ x ∈ Finset.univ.erase v', if H.Adj u x.1 ∨ H.Adj v x.1 then 1 else 0) =
      ∑ x ∈ Finset.univ.erase v', deg H x.1 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxv : x.1 ≠ v := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    exact deg_contract_ne H u v huv x hxv
  have hunion : (∑ x ∈ Finset.univ.erase v', if H.Adj u x.1 ∨ H.Adj v x.1 then 1 else 0) =
      unionDeg H u v := by
    unfold unionDeg
    rw [← Finset.card_filter]
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    · intro x₁ _ x₂ _ h; exact Subtype.ext h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hzu : z ≠ u := by
        intro h; subst z
        rcases hz with h1 | h1
        · exact adj_irrefl H u h1
        · exact hnadj (adj_symm h1)
      have hzv : z ≠ v := by
        intro h; subst z
        rcases hz with h1 | h1
        · exact hnadj h1
        · exact adj_irrefl H v h1
      refine ⟨⟨z, hzu⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hzv (congrArg Subtype.val h), hz⟩
  have hsum_orig : (∑ x ∈ Finset.univ.erase v', deg H x.1) + deg H u + deg H v = sumDeg H := by
    unfold sumDeg
    have hbij : ∑ x ∈ Finset.univ.erase v', deg H x.1 =
        ∑ z ∈ (Finset.univ.erase u).erase v, deg H z := by
      refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
      · intro x hx
        have hxv : x.1 ≠ v := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
        exact Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      · intro x₁ _ x₂ _ h; exact Subtype.ext h
      · intro z hz
        have ⟨hzv, hz1⟩ := Finset.mem_erase.mp hz
        have ⟨hzu, _⟩ := Finset.mem_erase.mp hz1
        refine ⟨⟨z, hzu⟩, ?_, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h => hzv (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro _ _; rfl
    rw [hbij]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have h1 := Finset.add_sum_erase (Finset.univ.erase u) (deg H) hv_mem
    have h2 := Finset.add_sum_erase Finset.univ (deg H) (Finset.mem_univ u)
    omega
  have huc := unionDeg_add_commonDeg H u v
  omega

/-! ### Four elementary contraction steps: 7 → 6, 8 → 7, 9 → 8, 10 → 9 -/

private lemma step_7_to_6 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 7) (hsum : sumDeg H ≤ 4) :
    ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ sumDeg H ≤ 2 * unionDeg H u v := by
  have heven : Even (sumDeg H) := by
    have := even_sum_deg_subset H Finset.univ
    simpa [sumDeg, deg] using this
  rcases heven with ⟨k, hk⟩
  by_cases h0 : k = 0
  · have hu : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hu
    have hdu : deg H u = 0 := by
      have := two_mul_deg_le_sumDeg H u; omega
    obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
    exact ⟨u, v, huv, hnadj, by omega⟩
  · by_cases h1 : k = 1
    · have hex : ∃ u : W, 1 ≤ deg H u := by
        by_contra hall; push_neg at hall
        have : sumDeg H = 0 := Finset.sum_eq_zero fun x _ => by have := hall x; omega
        omega
      obtain ⟨u, hu⟩ := hex
      have hdu_le : deg H u ≤ 1 := by have := two_mul_deg_le_sumDeg H u; omega
      obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
      have := deg_le_unionDeg H u v
      exact ⟨u, v, huv, hnadj, by omega⟩
    · have hk2 : k = 2 := by omega
      by_cases hex2 : ∃ u : W, 2 ≤ deg H u
      · obtain ⟨u, hu⟩ := hex2
        have hdu_le : deg H u ≤ 2 := by have := two_mul_deg_le_sumDeg H u; omega
        obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
        have := deg_le_unionDeg H u v
        exact ⟨u, v, huv, hnadj, by omega⟩
      · push_neg at hex2
        have hex1 : ∃ u : W, deg H u = 1 := by
          by_contra hall; push_neg at hall
          have : sumDeg H = 0 := Finset.sum_eq_zero fun x _ => by
            have := hex2 x; have := hall x; omega
          omega
        obtain ⟨u, hdu⟩ := hex1
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < deg H u by omega)
        have hua : H.Adj u a := (Finset.mem_filter.mp ha).2
        have hda : deg H a = 1 := by
          have hle : deg H a ≤ 1 := by have := hex2 a; omega
          have hge : 1 ≤ deg H a := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hua⟩⟩
          omega
        have hexv : ∃ v : W, v ≠ u ∧ v ≠ a ∧ deg H v = 1 := by
          by_contra hall; push_neg at hall
          have hsum_le : sumDeg H ≤ deg H u + deg H a := by
            unfold sumDeg
            have hsub : ∑ x ∈ (Finset.univ : Finset W), deg H x =
                ∑ x ∈ ({u, a} : Finset W), deg H x := by
              refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
              have h1 := hex2 x; have h2 := hall x hx.1 hx.2; omega
            rw [hsub, Finset.sum_pair (fun h => by subst h; exact adj_irrefl H u hua)]
          omega
        obtain ⟨v, hvu, hva, hdv⟩ := hexv
        have hnadj : ¬ H.Adj u v := by
          intro huv_adj
          have h2 : 2 ≤ deg H u := by
            have hsub : ({a, v} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj u y) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_adj⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hva.symm] at hc; exact hc
          omega
        have hcom : commonDeg H u v = 0 := by
          rw [commonDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z _ ⟨huz, hvz⟩
          have hza : z = a := by
            by_contra hne
            have hsub : ({a, z} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj u y) := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at hc; unfold deg at hdu; omega
          subst hza
          have hsub : ({u, v} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj z y) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hua⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hvz⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_pair hvu.symm] at hc; unfold deg at hda; omega
        have huc := unionDeg_add_commonDeg H u v
        exact ⟨u, v, hvu.symm, hnadj, by omega⟩

private lemma step_8_to_7 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 8) (hsum : sumDeg H ≤ 10) :
    ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ sumDeg H ≤ 2 * unionDeg H u v + 4 := by
  have heven : Even (sumDeg H) := by
    have := even_sum_deg_subset H Finset.univ
    simpa [sumDeg, deg] using this
  rcases heven with ⟨k, hk⟩
  by_cases hle2 : k ≤ 2
  · have hu : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hu
    have hdu : deg H u ≤ 2 := by have := two_mul_deg_le_sumDeg H u; omega
    obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
    exact ⟨u, v, huv, hnadj, by omega⟩
  · by_cases hk3 : k = 3
    · have hex : ∃ u : W, 1 ≤ deg H u := by
        by_contra hall; push_neg at hall
        have : sumDeg H = 0 := Finset.sum_eq_zero fun x _ => by have := hall x; omega
        omega
      obtain ⟨u, hu⟩ := hex
      have hdu_le : deg H u ≤ 3 := by have := two_mul_deg_le_sumDeg H u; omega
      obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
      have := deg_le_unionDeg H u v
      exact ⟨u, v, huv, hnadj, by omega⟩
    · by_cases hk4 : k = 4
      · by_cases hex2 : ∃ u : W, 2 ≤ deg H u
        · obtain ⟨u, hu⟩ := hex2
          have hdu_le : deg H u ≤ 4 := by have := two_mul_deg_le_sumDeg H u; omega
          obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
          have := deg_le_unionDeg H u v
          exact ⟨u, v, huv, hnadj, by omega⟩
        · push_neg at hex2
          have hex1 : ∃ u : W, deg H u = 1 := by
            by_contra hall; push_neg at hall
            have : sumDeg H = 0 := Finset.sum_eq_zero fun x _ => by
              have := hex2 x; have := hall x; omega
            omega
          obtain ⟨u, hdu⟩ := hex1
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < deg H u by omega)
          have hua : H.Adj u a := (Finset.mem_filter.mp ha).2
          have hda : deg H a = 1 := by
            have hle : deg H a ≤ 1 := by have := hex2 a; omega
            have hge : 1 ≤ deg H a := Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hua⟩⟩
            omega
          have hexv : ∃ v : W, v ≠ u ∧ v ≠ a ∧ deg H v = 1 := by
            by_contra hall; push_neg at hall
            have hsum_le : sumDeg H ≤ deg H u + deg H a := by
              unfold sumDeg
              have hsub : ∑ x ∈ (Finset.univ : Finset W), deg H x =
                  ∑ x ∈ ({u, a} : Finset W), deg H x := by
                refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                have h1 := hex2 x; have h2 := hall x hx.1 hx.2; omega
              rw [hsub, Finset.sum_pair (fun h => by subst h; exact adj_irrefl H u hua)]
            omega
          obtain ⟨v, hvu, hva, hdv⟩ := hexv
          have hnadj : ¬ H.Adj u v := by
            intro huv_adj
            have hsub : ({a, v} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj u y) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_adj⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hva.symm] at hc; unfold deg at hdu; omega
          have hcom : commonDeg H u v = 0 := by
            rw [commonDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro z _ ⟨huz, hvz⟩
            have hza : z = a := by
              by_contra hne
              have hsub : ({a, z} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj u y) := by
                intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
              have hc := Finset.card_le_card hsub
              rw [Finset.card_pair (Ne.symm hne)] at hc; unfold deg at hdu; omega
            subst hza
            have hsub : ({u, v} : Finset W) ⊆ Finset.univ.filter (fun y => H.Adj z y) := by
              intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
              rcases hy with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hua⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_symm hvz⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair hvu.symm] at hc; unfold deg at hda; omega
          have huc := unionDeg_add_commonDeg H u v
          exact ⟨u, v, hvu.symm, hnadj, by omega⟩
      · have hk5 : k = 5 := by omega
        by_cases hex3 : ∃ u : W, 3 ≤ deg H u
        · obtain ⟨u, hu⟩ := hex3
          have hdu_le : deg H u ≤ 5 := by have := two_mul_deg_le_sumDeg H u; omega
          obtain ⟨v, huv, hnadj⟩ := exists_nonneighbor H u (by omega)
          have := deg_le_unionDeg H u v
          exact ⟨u, v, huv, hnadj, by omega⟩
        · push_neg at hex3
          have hex2 : ∃ u : W, deg H u = 2 := by
            by_contra hall; push_neg at hall
            have hsum_le : sumDeg H ≤ ∑ _x : W, (1 : ℕ) :=
              Finset.sum_le_sum fun x _ => by have := hex3 x; have := hall x; omega
            simp [hcard] at hsum_le; omega
          obtain ⟨u, hdu⟩ := hex2
          let A := Finset.univ.filter (fun y => H.Adj u y)
          let B := Finset.univ.filter (fun y => y ≠ u ∧ ¬ H.Adj u y)
          by_cases hexv : ∃ v ∈ B, ∃ z : W, H.Adj v z ∧ z ∉ A
          · obtain ⟨v, hvB, z, hvz, hzA⟩ := hexv
            have ⟨hvu, hnadj⟩ := (Finset.mem_filter.mp hvB).2
            have hsub : insert z A ⊆ Finset.univ.filter (fun y => H.Adj u y ∨ H.Adj v y) := by
              intro y hy
              simp only [Finset.mem_insert] at hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hy with rfl | hyA
              · exact Or.inr hvz
              · exact Or.inl (Finset.mem_filter.mp hyA).2
            have hc := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem hzA] at hc
            have hA : A.card = 2 := hdu; exact ⟨u, v, hvu.symm, hnadj, by unfold unionDeg; omega⟩
          · push_neg at hexv
            have hpart : sumDeg H = deg H u + (∑ a ∈ A, deg H a) + (∑ v ∈ B, deg H v) := by
              unfold sumDeg
              have hdisjAB : Disjoint A B := by
                rw [Finset.disjoint_left]
                intro x hxA hxB
                exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2
              have huAB : u ∉ A ∪ B := by simp [A, B, adj_irrefl]
              have huniv : Finset.univ = insert u (A ∪ B) := by
                ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
                  Finset.mem_filter, true_and, true_iff]
                by_cases hxu : x = u
                · exact Or.inl hxu
                · by_cases hadj : H.Adj u x
                  · exact Or.inr (Or.inl hadj)
                  · exact Or.inr (Or.inr ⟨hxu, hadj⟩)
              rw [huniv, Finset.sum_insert huAB, Finset.sum_union hdisjAB]; omega
            have hB_eq : ∑ v ∈ B, deg H v = ∑ v ∈ B, (A.filter (fun a => H.Adj v a)).card := by
              refine Finset.sum_congr rfl fun v hv => ?_
              unfold deg
              congr 1; ext z
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun h => ⟨hexv v hv z h, h⟩, fun h => h.2⟩
            have hB_le : ∑ v ∈ B, deg H v ≤ 2 := by
              rw [hB_eq, sum_filter_adj_comm H B A]
              have hstep : ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card ≤ ∑ _a ∈ A, (1 : ℕ) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hua : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
                have huB : u ∉ B := by simp [B]
                have hsub : insert u (B.filter (fun v => H.Adj a v)) ⊆
                    Finset.univ.filter (fun y => H.Adj a y) := by
                  intro y hy; simp only [Finset.mem_insert, Finset.mem_filter] at hy
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rcases hy with rfl | ⟨_, hay⟩
                  · exact hua
                  · exact hay
                have hc := Finset.card_le_card hsub
                rw [Finset.card_insert_of_notMem (fun h => huB (Finset.mem_filter.mp h).1)] at hc
                have hda : deg H a ≤ 2 := by have := hex3 a; omega
                exact by unfold deg at hda; omega
              calc ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card
                  ≤ ∑ _a ∈ A, (1 : ℕ) := hstep
                _ = A.card := by simp
                _ = 2 := hdu
            have hA_le : ∑ a ∈ A, deg H a ≤ 4 := by
              calc ∑ a ∈ A, deg H a ≤ ∑ _a ∈ A, (2 : ℕ) :=
                    Finset.sum_le_sum fun a _ => by have := hex3 a; omega
                _ = 2 * A.card := by simp [mul_comm]
                _ = 4 := by have hA : A.card = 2 := hdu; omega
            omega

private lemma step_9_to_8_e18 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hsum : sumDeg H = 18)
    (hmax : ∀ x, deg H x ≤ 3)
    (hsmall : (Finset.univ.filter (fun x => deg H x ≤ 1)).card ≤ 1) :
    ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ 4 ≤ unionDeg H u v := by
  by_cases hex3 : ∃ u : W, deg H u = 3
  · obtain ⟨u, hdu⟩ := hex3
    let A := Finset.univ.filter (fun y => H.Adj u y)
    let B := Finset.univ.filter (fun y => y ≠ u ∧ ¬ H.Adj u y)
    by_cases hexv : ∃ v ∈ B, ∃ z : W, H.Adj v z ∧ z ∉ A
    · obtain ⟨v, hvB, z, hvz, hzA⟩ := hexv
      have ⟨hvu, hnadj⟩ := (Finset.mem_filter.mp hvB).2
      have hsub : insert z A ⊆ Finset.univ.filter (fun y => H.Adj u y ∨ H.Adj v y) := by
        intro y hy; simp only [Finset.mem_insert] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hy with rfl | hyA
        · exact Or.inr hvz
        · exact Or.inl (Finset.mem_filter.mp hyA).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hzA] at hc
      have hA : A.card = 3 := hdu; exact ⟨u, v, hvu.symm, hnadj, by unfold unionDeg; omega⟩
    · push_neg at hexv
      have hB_card : B.card = 5 := by
        have hdisjAB : Disjoint A B := by
          rw [Finset.disjoint_left]; intro x hxA hxB
          exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2
        have huAB : u ∉ A ∪ B := by simp [A, B, adj_irrefl]
        have huniv : (Finset.univ : Finset W) = insert u (A ∪ B) := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
            Finset.mem_filter, true_and, true_iff]
          by_cases hxu : x = u
          · exact Or.inl hxu
          · by_cases hadj : H.Adj u x
            · exact Or.inr (Or.inl hadj)
            · exact Or.inr (Or.inr ⟨hxu, hadj⟩)
        have htot := congrArg Finset.card huniv
        rw [Finset.card_univ, Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisjAB] at htot
        have hA : A.card = 3 := hdu; omega
      have hB_ge : 8 ≤ ∑ v ∈ B, deg H v := by
        let B2 := B.filter (fun v => 2 ≤ deg H v)
        let B1 := B.filter (fun v => deg H v ≤ 1)
        have hB1_le : B1.card ≤ 1 := by
          refine le_trans (Finset.card_le_card fun x hx => ?_) hsmall
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
        have hsplit : B2.card + B1.card = B.card := by
          have : B1 = B.filter (fun v => ¬ (2 ≤ deg H v)) := by
            ext x; simp only [B1, Finset.mem_filter]; constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by omega⟩
          rw [this]
          exact card_filter_split (s := B) (p := fun v => 2 ≤ deg H v)
        have hge : 2 * B2.card ≤ ∑ v ∈ B, deg H v := by
          calc 2 * B2.card = ∑ _v ∈ B2, (2 : ℕ) := by simp [mul_comm]
            _ ≤ ∑ v ∈ B2, deg H v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
            _ ≤ ∑ v ∈ B, deg H v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
        omega
      have hB_eq : ∑ v ∈ B, deg H v = ∑ v ∈ B, (A.filter (fun a => H.Adj v a)).card := by
        refine Finset.sum_congr rfl fun v hv => ?_
        unfold deg; congr 1; ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => ⟨hexv v hv z h, h⟩, fun h => h.2⟩
      have hB_le : ∑ v ∈ B, deg H v ≤ 6 := by
        rw [hB_eq, sum_filter_adj_comm H B A]
        have hstep : ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card ≤ ∑ _a ∈ A, (2 : ℕ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hua : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
          have huB : u ∉ B := by simp [B]
          have hsub : insert u (B.filter (fun v => H.Adj a v)) ⊆
              Finset.univ.filter (fun y => H.Adj a y) := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_filter] at hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hy with rfl | ⟨_, hay⟩
            · exact hua
            · exact hay
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (fun h => huB (Finset.mem_filter.mp h).1)] at hc
          have hda := hmax a
          exact by unfold deg at hda; omega
        calc ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card
            ≤ ∑ _a ∈ A, (2 : ℕ) := hstep
          _ = 2 * A.card := by simp [mul_comm]
          _ = 6 := by have hA : A.card = 3 := hdu; omega
      omega
  · push_neg at hex3
    have hall2 : ∀ x : W, deg H x = 2 := by
      intro x
      by_contra hne
      have hxle : deg H x ≤ 1 := by have := hmax x; have := hex3 x; omega
      have hsum_le : sumDeg H ≤ deg H x + ∑ y ∈ Finset.univ.erase x, (2 : ℕ) := by
        unfold sumDeg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        exact Nat.add_le_add_left (Finset.sum_le_sum fun y _ => by
          have := hmax y; have := hex3 y; omega) _
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hcard, smul_eq_mul] at hsum_le
      omega
    have hu : Nonempty W := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨u⟩ := hu
    let A := Finset.univ.filter (fun y => H.Adj u y)
    let B := Finset.univ.filter (fun y => y ≠ u ∧ ¬ H.Adj u y)
    have hB_card : B.card = 6 := by
      have hdisjAB : Disjoint A B := by
        rw [Finset.disjoint_left]; intro x hxA hxB
        exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2
      have huAB : u ∉ A ∪ B := by simp [A, B, adj_irrefl]
      have huniv : (Finset.univ : Finset W) = insert u (A ∪ B) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
          Finset.mem_filter, true_and, true_iff]
        by_cases hxu : x = u
        · exact Or.inl hxu
        · by_cases hadj : H.Adj u x
          · exact Or.inr (Or.inl hadj)
          · exact Or.inr (Or.inr ⟨hxu, hadj⟩)
      have htot := congrArg Finset.card huniv
      rw [Finset.card_univ, Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisjAB] at htot
      have hA : A.card = 2 := hall2 u
      omega
    have hsum_com : ∑ v ∈ B, commonDeg H u v ≤ 2 := by
      have hrew : ∑ v ∈ B, commonDeg H u v = ∑ v ∈ B, (A.filter (fun a => H.Adj v a)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        unfold commonDeg; congr 1; ext z
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrew, sum_filter_adj_comm H B A]
      have hstep : ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card ≤ ∑ _a ∈ A, (1 : ℕ) := by
        refine Finset.sum_le_sum fun a ha => ?_
        have hua : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
        have huB : u ∉ B := by simp [B]
        have hsub : insert u (B.filter (fun v => H.Adj a v)) ⊆
            Finset.univ.filter (fun y => H.Adj a y) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_filter] at hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hy with rfl | ⟨_, hay⟩
          · exact hua
          · exact hay
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (fun h => huB (Finset.mem_filter.mp h).1)] at hc
        have hda := hall2 a
        exact by unfold deg at hda; omega
      have hA : A.card = 2 := hall2 u
      calc ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card
          ≤ ∑ _a ∈ A, (1 : ℕ) := hstep
        _ = A.card := by simp
        _ = 2 := hA
    have hexv : ∃ v ∈ B, commonDeg H u v = 0 := by
      by_contra hall; push_neg at hall
      have hge : B.card ≤ ∑ v ∈ B, commonDeg H u v := by
        calc B.card = ∑ _v ∈ B, (1 : ℕ) := by simp
          _ ≤ ∑ v ∈ B, commonDeg H u v := Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (hall v hv)
      omega
    obtain ⟨v, hvB, hcom⟩ := hexv
    have ⟨hvu, hnadj⟩ := (Finset.mem_filter.mp hvB).2
    have huc := unionDeg_add_commonDeg H u v
    have hdu := hall2 u
    have hdv := hall2 v
    exact ⟨u, v, hvu.symm, hnadj, by omega⟩

private lemma step_9_to_8_e20 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 9) (hsum : sumDeg H = 20)
    (hmax : ∀ x, deg H x ≤ 3)
    (w : W) (hdw : deg H w = 1) (hge2 : ∀ x, x ≠ w → 2 ≤ deg H x) :
    ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ 5 ≤ unionDeg H u v := by
  by_contra hno
  push_neg at hno
  have hdeg3_prop : ∀ u : W, deg H u = 3 →
      (∀ a₁ a₂ : W, H.Adj u a₁ → H.Adj u a₂ → ¬ H.Adj a₁ a₂) ∧
      (∀ x : W, x ≠ u → deg H x = 3 → H.Adj u x) := by
    intro u hdu
    let A := Finset.univ.filter (fun y => H.Adj u y)
    let B := Finset.univ.filter (fun y => y ≠ u ∧ ¬ H.Adj u y)
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2
    have huAB : u ∉ A ∪ B := by simp [A, B, adj_irrefl]
    have huniv : (Finset.univ : Finset W) = insert u (A ∪ B) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
        Finset.mem_filter, true_and, true_iff]
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hadj : H.Adj u x
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr ⟨hxu, hadj⟩)
    have hB_card : B.card = 5 := by
      have htot := congrArg Finset.card huniv
      rw [Finset.card_univ, Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisjAB] at htot
      have hA : A.card = 3 := hdu; omega
    have hdegB_le1 : ∀ v ∈ B, (B.filter (fun z => H.Adj v z)).card ≤ 1 := by
      intro v hvB
      have ⟨hvu, hnadj⟩ := (Finset.mem_filter.mp hvB).2
      have hlt5 := hno u v hvu.symm hnadj
      have hdisj : Disjoint A (B.filter (fun z => H.Adj v z)) :=
        Disjoint.mono_right (Finset.filter_subset _ _) hdisjAB
      have hsub : A ∪ B.filter (fun z => H.Adj v z) ⊆
          Finset.univ.filter (fun z => H.Adj u z ∨ H.Adj v z) := by
        intro z hz
        simp only [Finset.mem_union, A, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj] at hc
      have hA : A.card = 3 := hdu; exact by unfold unionDeg at hlt5; omega
    let SB := ∑ v ∈ B, (B.filter (fun z => H.Adj v z)).card
    let SA := ∑ a ∈ A, (A.filter (fun z => H.Adj a z)).card
    let EAB := ∑ v ∈ B, (A.filter (fun z => H.Adj v z)).card
    have hSB_le : SB ≤ 4 := by
      have hev := even_sum_deg_subset H B
      have hle5 : SB ≤ 5 := by
        calc SB ≤ ∑ _v ∈ B, (1 : ℕ) := Finset.sum_le_sum fun v hv => hdegB_le1 v hv
          _ = B.card := by simp
          _ = 5 := hB_card
      rcases hev with ⟨m, hm⟩
      omega
    have hsumB : ∑ v ∈ B, deg H v = EAB + SB := by
      change ∑ v ∈ B, deg H v =
        (∑ v ∈ B, (A.filter (fun z => H.Adj v z)).card) +
        (∑ v ∈ B, (B.filter (fun z => H.Adj v z)).card)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvB => ?_
      have hnadj : ¬ H.Adj v u := fun h => (Finset.mem_filter.mp hvB).2.2 (adj_symm h)
      have heq : Finset.univ.filter (fun z => H.Adj v z) =
          A.filter (fun z => H.Adj v z) ∪ B.filter (fun z => H.Adj v z) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hvz
          have hzu : z ≠ u := fun h => hnadj (h ▸ hvz)
          by_cases huz : H.Adj u z
          · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, hvz⟩
          · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, huz⟩, hvz⟩
        · rintro (⟨_, hvz⟩ | ⟨_, hvz⟩) <;> exact hvz
      unfold deg
      rw [heq, Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB)]
    have hsumA : ∑ a ∈ A, deg H a = 3 + SA + EAB := by
      have hEAB_sym : EAB = ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card :=
        sum_filter_adj_comm H B A
      rw [hEAB_sym]
      change ∑ a ∈ A, deg H a = 3 + (∑ a ∈ A, (A.filter (fun z => H.Adj a z)).card) +
        (∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card)
      have hA : A.card = 3 := hdu
      have h3 : (3 : ℕ) = ∑ _a ∈ A, (1 : ℕ) := by rw [Finset.sum_const, smul_eq_mul, mul_one, hA]
      rw [h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hau : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
      have huA : u ∉ A := by simp [A, adj_irrefl]
      have huB : u ∉ B := by simp [B]
      have heq : Finset.univ.filter (fun z => H.Adj a z) =
          insert u (A.filter (fun z => H.Adj a z) ∪ B.filter (fun z => H.Adj a z)) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
        constructor
        · intro haz
          by_cases hzu : z = u
          · exact Or.inl hzu
          · by_cases huz : H.Adj u z
            · exact Or.inr (Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, haz⟩)
            · exact Or.inr (Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, huz⟩, haz⟩)
        · rintro (rfl | ⟨_, haz⟩ | ⟨_, haz⟩)
          · exact hau
          · exact haz
          · exact haz
      unfold deg
      have hu_nmem : u ∉ A.filter (fun z => H.Adj a z) ∪ B.filter (fun z => H.Adj a z) := by
        simp only [Finset.mem_union, Finset.mem_filter, not_or, not_and]
        exact ⟨fun h => absurd h huA, fun h => absurd h huB⟩
      rw [heq, Finset.card_insert_of_notMem hu_nmem,
        Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisjAB)]
      omega
    have hpart : sumDeg H = deg H u + (∑ a ∈ A, deg H a) + (∑ v ∈ B, deg H v) := by
      unfold sumDeg
      rw [huniv, Finset.sum_insert huAB, Finset.sum_union hdisjAB]; omega
    have hkey : 2 * (∑ v ∈ B, deg H v) + SA ≤ 18 := by omega
    have hwB : w ∈ B := by
      by_contra hnotB
      have hge10 : 10 ≤ ∑ v ∈ B, deg H v := by
        calc 10 = 2 * B.card := by omega
          _ = ∑ _v ∈ B, (2 : ℕ) := by simp [mul_comm]
          _ ≤ ∑ v ∈ B, deg H v := Finset.sum_le_sum fun v hv => hge2 v (fun h => hnotB (h ▸ hv))
      omega
    have hB_erase_card : (B.erase w).card = 4 := by
      rw [Finset.card_erase_of_mem hwB, hB_card]
    have hB_lower : ∑ v ∈ B, deg H v =
        9 + ((B.erase w).filter (fun v => deg H v = 3)).card := by
      rw [← Finset.add_sum_erase _ _ hwB, hdw]
      have hsum_er : ∑ v ∈ B.erase w, deg H v =
          ∑ v ∈ B.erase w, (2 + if deg H v = 3 then 1 else 0) := by
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvw : v ≠ w := (Finset.mem_erase.mp hv).1
        have h2 := hge2 v hvw
        have h3 := hmax v
        split_ifs <;> omega
      rw [hsum_er, Finset.sum_add_distrib, Finset.sum_const, hB_erase_card, smul_eq_mul,
        ← Finset.card_filter]
      omega
    have hSA0 : SA = 0 := by omega
    have hB3_zero : ((B.erase w).filter (fun v => deg H v = 3)).card = 0 := by omega
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ ha₁ ha₂ ha₁₂
      have ha₁A : a₁ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₁⟩
      have ha₂A : a₂ ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₂⟩
      have hpos : 0 < (A.filter (fun z => H.Adj a₁ z)).card :=
        Finset.card_pos.mpr ⟨a₂, Finset.mem_filter.mpr ⟨ha₂A, ha₁₂⟩⟩
      have hle : (A.filter (fun z => H.Adj a₁ z)).card ≤ SA :=
        Finset.single_le_sum (f := fun a => (A.filter (fun z => H.Adj a z)).card) (fun _ _ => Nat.zero_le _) ha₁A
      omega
    · intro x hxu hdx
      by_contra hnadj
      have hxB : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hnadj⟩
      have hxw : x ≠ w := fun h => by subst h; omega
      have hmem : x ∈ (B.erase w).filter (fun v => deg H v = 3) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxw, hxB⟩, hdx⟩
      have hpos : 0 < ((B.erase w).filter (fun v => deg H v = 3)).card :=
        Finset.card_pos.mpr ⟨x, hmem⟩
      omega
  -- Count vertices of degree 3: exactly 3 of them!
  let D3 := Finset.univ.filter (fun x : W => deg H x = 3)
  have hD3_card : D3.card = 3 := by
    have hsum_er : sumDeg H = deg H w + ∑ x ∈ Finset.univ.erase w, deg H x := by
      unfold sumDeg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w)]
    have her_eq : ∑ x ∈ Finset.univ.erase w, deg H x =
        ∑ x ∈ Finset.univ.erase w, (2 + if deg H x = 3 then 1 else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxw : x ≠ w := (Finset.mem_erase.mp hx).1
      have h2 := hge2 x hxw
      have h3 := hmax x
      split_ifs <;> omega
    have hD3_er : D3 = (Finset.univ.erase w).filter (fun x => deg H x = 3) := by
      ext x; simp only [D3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun h => ⟨fun hxw => by subst hxw; omega, h⟩, fun h => h.2⟩
    rw [her_eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ w),
      Finset.card_univ, hcard, smul_eq_mul, ← Finset.card_filter, ← hD3_er] at hsum_er
    omega
  obtain ⟨u₀, u₁, u₂, h01, h02, h12, hD3_eq⟩ := Finset.card_eq_three.mp hD3_card
  have hu₀ : deg H u₀ = 3 := (Finset.mem_filter.mp (show u₀ ∈ D3 by rw [hD3_eq]; simp)).2
  have hu₁ : deg H u₁ = 3 := (Finset.mem_filter.mp (show u₁ ∈ D3 by rw [hD3_eq]; simp)).2
  have hu₂ : deg H u₂ = 3 := (Finset.mem_filter.mp (show u₂ ∈ D3 by rw [hD3_eq]; simp)).2
  have ⟨hno_tri, hadj0⟩ := hdeg3_prop u₀ hu₀
  have ⟨_, hadj1⟩ := hdeg3_prop u₁ hu₁
  exact hno_tri u₁ u₂ (hadj0 u₁ h01.symm hu₁) (hadj0 u₂ h02.symm hu₂) (hadj1 u₂ h12.symm hu₂)

private lemma step_10_to_9 {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hcard : Fintype.card W = 10) (hreg : ∀ x, deg H x = 3) :
    ∃ u v : W, u ≠ v ∧ ¬ H.Adj u v ∧ commonDeg H u v ≤ 1 := by
  have hu : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hu
  let A := Finset.univ.filter (fun y => H.Adj u y)
  let B := Finset.univ.filter (fun y => y ≠ u ∧ ¬ H.Adj u y)
  have hB_card : B.card = 6 := by
    have hdisjAB : Disjoint A B := by
      rw [Finset.disjoint_left]; intro x hxA hxB
      exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxA).2
    have huAB : u ∉ A ∪ B := by simp [A, B, adj_irrefl]
    have huniv : (Finset.univ : Finset W) = insert u (A ∪ B) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, A, B,
        Finset.mem_filter, true_and, true_iff]
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hadj : H.Adj u x
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr ⟨hxu, hadj⟩)
    have htot := congrArg Finset.card huniv
    rw [Finset.card_univ, Finset.card_insert_of_notMem huAB, Finset.card_union_of_disjoint hdisjAB] at htot
    have hA : A.card = 3 := hreg u
    omega
  have hsum_com : ∑ v ∈ B, commonDeg H u v ≤ 6 := by
    have hrew : ∑ v ∈ B, commonDeg H u v = ∑ v ∈ B, (A.filter (fun a => H.Adj v a)).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold commonDeg; congr 1; ext z
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hrew, sum_filter_adj_comm H B A]
    have hstep : ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card ≤ ∑ _a ∈ A, (2 : ℕ) := by
      refine Finset.sum_le_sum fun a ha => ?_
      have hua : H.Adj a u := adj_symm (Finset.mem_filter.mp ha).2
      have huB : u ∉ B := by simp [B]
      have hsub : insert u (B.filter (fun v => H.Adj a v)) ⊆
          Finset.univ.filter (fun y => H.Adj a y) := by
        intro y hy; simp only [Finset.mem_insert, Finset.mem_filter] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hy with rfl | ⟨_, hay⟩
        · exact hua
        · exact hay
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (fun h => huB (Finset.mem_filter.mp h).1)] at hc
      have hda := hreg a
      exact by unfold deg at hda; omega
    have hA : A.card = 3 := hreg u
    calc ∑ a ∈ A, (B.filter (fun v => H.Adj a v)).card
        ≤ ∑ _a ∈ A, (2 : ℕ) := hstep
      _ = 2 * A.card := by simp [mul_comm]
      _ = 6 := by omega
  have hexv : ∃ v ∈ B, commonDeg H u v ≤ 1 := by
    by_contra hall; push_neg at hall
    have hge : 2 * B.card ≤ ∑ v ∈ B, commonDeg H u v := by
      calc 2 * B.card = ∑ _v ∈ B, (2 : ℕ) := by simp [mul_comm]
        _ ≤ ∑ v ∈ B, commonDeg H u v := Finset.sum_le_sum fun v hv => hall v hv
    omega
  obtain ⟨v, hvB, hcom⟩ := hexv
  have ⟨hvu, hnadj⟩ := (Finset.mem_filter.mp hvB).2
  exact ⟨u, v, hvu.symm, hnadj, hcom⟩

/-! ### Chaining the steps to build `HasK6Minor G` -/

private lemma hasK6_of_card7 {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (st : MinorState G W)
    (hcard : Fintype.card W = 7)
    (hsum : @sumDeg W _ st.H st.decH ≤ 4) :
    HasK6Minor G := by
  letI : DecidableRel st.H.Adj := st.decH
  obtain ⟨u, v, huv, hnadj, hdrop⟩ := step_7_to_6 st.H hcard hsum
  let st' := contractState st u v huv hnadj
  letI : DecidableRel st'.H.Adj := st'.decH
  have hcard' : Fintype.card {x : W // x ≠ u} = 6 := by
    rw [card_subtype_ne u, hcard]
  have hsc := @sumDeg_contract _ _ _ st.H st.decH u v huv hnadj st'.decH
  have hsum' : sumDeg st'.H = 0 := by
    change @sumDeg _ _ (contractGraph st.H u v) st'.decH = 0; omega
  have hempty : ∀ x y, ¬ st'.H.Adj x y := by
    intro x y hxy
    have hpos : 0 < deg st'.H x :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩
    have hle : deg st'.H x ≤ sumDeg st'.H :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    omega
  exact hasK6Minor_of_card6_empty st' hcard' hempty

private lemma hasK6_of_card8 {V W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} (st : MinorState G W)
    (hcard : Fintype.card W = 8)
    (hsum : @sumDeg W _ st.H st.decH ≤ 10) :
    HasK6Minor G := by
  letI : DecidableRel st.H.Adj := st.decH
  obtain ⟨u, v, huv, hnadj, hdrop⟩ := step_8_to_7 st.H hcard hsum
  let st' := contractState st u v huv hnadj
  letI : DecidableRel (contractGraph st.H u v).Adj := st'.decH
  have hcard' : Fintype.card {x : W // x ≠ u} = 7 := by
    rw [card_subtype_ne u, hcard]
  have hsc := sumDeg_contract st.H u v huv hnadj
  have hsum' : @sumDeg _ _ st'.H st'.decH ≤ 4 := by
    change sumDeg (contractGraph st.H u v) ≤ 4; omega
  exact hasK6_of_card7 st' hcard' hsum'

private lemma hasK6_of_6regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hle : Fintype.card V ≤ 10) (hge : 9 ≤ Fintype.card V)
    (hdeg : ∀ v : V, (G.neighborFinset v).card = 6) :
    HasK6Minor G := by
  let H : SimpleGraph V := {
    Adj := fun x y => x ≠ y ∧ ¬ G.Adj x y
    symm := ⟨fun _ _ ⟨hne, hn⟩ => ⟨hne.symm, fun h => hn (adj_symm h)⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  haveI : DecidableRel H.Adj := fun x y => by dsimp only [H]; infer_instance
  let st0 : MinorState G V := {
    H := H
    decH := inferInstance
    B := fun v => {v}
    hNe := fun v => Set.singleton_nonempty v
    hDisj := fun x y hxy => Set.disjoint_singleton.mpr hxy
    hConn := fun v => connected_singleton G v
    hAdj := fun x y hxy hn => by
      by_contra h
      exact hn ⟨hxy, fun hadj => h ⟨x, Set.mem_singleton x, y, Set.mem_singleton y, hadj⟩⟩
  }
  have hdegH : ∀ v : V, deg H v = Fintype.card V - 7 := by
    intro v
    have hdisj : Disjoint (G.neighborFinset v) (Finset.univ.filter (fun y => H.Adj v y)) := by
      rw [Finset.disjoint_left]
      intro y hyG hyH
      exact (Finset.mem_filter.mp hyH).2.2 ((SimpleGraph.mem_neighborFinset G v y).mp hyG)
    have hunion : G.neighborFinset v ∪ Finset.univ.filter (fun y => H.Adj v y) = Finset.univ.erase v := by
      ext y
      simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase, and_true, H]
      constructor
      · rintro (h | ⟨hne, _⟩)
        · exact (G.ne_of_adj h).symm
        · exact hne.symm
      · intro hne
        by_cases h : G.Adj v y
        · exact Or.inl h
        · exact Or.inr ⟨hne.symm, h⟩
    have hc := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hdeg v] at hc
    unfold deg; omega
  have h9or10 : Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
  rcases h9or10 with h9 | h10
  · have hdeg2 : ∀ v : V, deg H v = 2 := fun v => by rw [hdegH v, h9]
    have hsum18 : sumDeg H = 18 := by
      unfold sumDeg
      calc ∑ v : V, deg H v = ∑ _v : V, (2 : ℕ) := Finset.sum_congr rfl fun v _ => hdeg2 v
        _ = 2 * Fintype.card V := by simp [mul_comm]
        _ = 18 := by omega
    have hsmall : (Finset.univ.filter (fun x : V => deg H x ≤ 1)).card ≤ 1 := by
      have : Finset.univ.filter (fun x : V => deg H x ≤ 1) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        have := hdeg2 x; omega
      rw [this, Finset.card_empty]; omega
    obtain ⟨u, v, huv, hnadj, hdrop⟩ := step_9_to_8_e18 H h9 hsum18 (fun x => by rw [hdeg2 x]; omega) hsmall
    let st1 := contractState st0 u v huv hnadj
    letI : DecidableRel (contractGraph H u v).Adj := st1.decH
    have hcard1 : Fintype.card {x : V // x ≠ u} = 8 := by rw [card_subtype_ne u, h9]
    have hsc := sumDeg_contract H u v huv hnadj
    have hsum1 : @sumDeg _ _ st1.H st1.decH ≤ 10 := by
      change sumDeg (contractGraph H u v) ≤ 10; omega
    exact hasK6_of_card8 st1 hcard1 hsum1
  · have hdeg3 : ∀ v : V, deg H v = 3 := fun v => by rw [hdegH v, h10]
    have hsum30 : sumDeg H = 30 := by
      unfold sumDeg
      calc ∑ v : V, deg H v = ∑ _v : V, (3 : ℕ) := Finset.sum_congr rfl fun v _ => hdeg3 v
        _ = 3 * Fintype.card V := by simp [mul_comm]
        _ = 30 := by omega
    obtain ⟨u, v, huv, hnadj, hcom⟩ := step_10_to_9 H h10 hdeg3
    let st1 := contractState st0 u v huv hnadj
    letI : DecidableRel st1.H.Adj := st1.decH
    let w : {x : V // x ≠ u} := ⟨v, huv.symm⟩
    have hcard1 : Fintype.card {x : V // x ≠ u} = 9 := by rw [card_subtype_ne u, h10]
    have hdw : deg st1.H w = commonDeg H u v := @deg_contract_v _ _ _ H _ u v huv st1.decH
    have hne_bounds : ∀ x : {x : V // x ≠ u}, x ≠ w → 2 ≤ deg st1.H x ∧ deg st1.H x ≤ 3 := by
      intro x hxw
      have hxv : x.1 ≠ v := fun h => hxw (Subtype.ext h)
      have heq := @deg_contract_ne _ _ _ H _ u v huv st1.decH x hxv
      have hx3 := hdeg3 x.1
      change deg st1.H x + _ = deg H x.1 at heq
      split_ifs at heq <;> exact ⟨by omega, by omega⟩
    have hmax1 : ∀ x : {x : V // x ≠ u}, deg st1.H x ≤ 3 := by
      intro x
      by_cases hxw : x = w
      · subst hxw; omega
      · exact (hne_bounds x hxw).2
    have huc := unionDeg_add_commonDeg H u v
    have hdu := hdeg3 u; have hdv := hdeg3 v
    have hsc := @sumDeg_contract _ _ _ H _ u v huv hnadj st1.decH
    have hcom01 : commonDeg H u v = 0 ∨ commonDeg H u v = 1 := by omega
    rcases hcom01 with hcom0 | hcom1
    · have hsum18 : sumDeg st1.H = 18 := by
        change @sumDeg _ _ (contractGraph H u v) st1.decH = 18; omega
      have hsmall : (Finset.univ.filter (fun x : {x : V // x ≠ u} => deg st1.H x ≤ 1)).card ≤ 1 := by
        have hsub : Finset.univ.filter (fun x : {x : V // x ≠ u} => deg st1.H x ≤ 1) ⊆ {w} := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          simp only [Finset.mem_singleton]
          by_contra hxw
          have := (hne_bounds x hxw).1; omega
        exact le_trans (Finset.card_le_card hsub) (by simp)
      obtain ⟨u', v', huv', hnadj', hdrop'⟩ := step_9_to_8_e18 st1.H hcard1 hsum18 hmax1 hsmall
      let st2 := contractState st1 u' v' huv' hnadj'
      letI : DecidableRel st2.H.Adj := st2.decH
      have hcard2 : Fintype.card {x : {x : V // x ≠ u} // x ≠ u'} = 8 := by
        rw [card_subtype_ne u', hcard1]
      have hsc2 := @sumDeg_contract _ _ _ st1.H st1.decH u' v' huv' hnadj' st2.decH
      have hsum2 : @sumDeg _ _ st2.H st2.decH ≤ 10 := by
        change @sumDeg _ _ (contractGraph st1.H u' v') st2.decH ≤ 10; omega
      exact hasK6_of_card8 st2 hcard2 hsum2
    · have hsum20 : sumDeg st1.H = 20 := by
        change @sumDeg _ _ (contractGraph H u v) st1.decH = 20; omega
      have hdw1 : deg st1.H w = 1 := by omega
      obtain ⟨u', v', huv', hnadj', hdrop'⟩ :=
        step_9_to_8_e20 st1.H hcard1 hsum20 hmax1 w hdw1 (fun x hxw => (hne_bounds x hxw).1)
      let st2 := contractState st1 u' v' huv' hnadj'
      letI : DecidableRel st2.H.Adj := st2.decH
      have hcard2 : Fintype.card {x : {x : V // x ≠ u} // x ≠ u'} = 8 := by
        rw [card_subtype_ne u', hcard1]
      have hsc2 := @sumDeg_contract _ _ _ st1.H st1.decH u' v' huv' hnadj' st2.decH
      have hsum2 : @sumDeg _ _ st2.H st2.decH ≤ 10 := by
        change @sumDeg _ _ (contractGraph st1.H u' v') st2.decH ≤ 10; omega
      exact hasK6_of_card8 st2 hcard2 hsum2

end OpgJorgensenSmall

theorem OMA.solution : OMA.R_opg_jorgensens_conjecture_R1_H2_R2_H1_R1.H1 := by
  intro V _ G _ hle hge _ hnoK6 hdeg
  haveI : DecidableEq V := Classical.decEq V
  exact absurd (OpgJorgensenSmall.hasK6_of_6regular G hle hge hdeg) hnoK6
