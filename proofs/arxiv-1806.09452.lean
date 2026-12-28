import OMAStatements.S_arxiv_1806_09452
import Mathlib

open SimpleGraph Finset


namespace PC2

variable {V : Type*} {G : SimpleGraph V}

/-- A walk is proper for a Bool edge colouring if consecutive edges get different colours. -/
def Proper (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) : Prop :=
  p.edges.IsChain (fun e₁ e₂ => c e₁ ≠ c e₂)

/-- start colour (none for the empty walk) -/
def stC (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) : Option Bool := p.edges.head?.map c
/-- end colour -/
def enC (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) : Option Bool := p.edges.getLast?.map c

/-- every step of the walk changes side -/
def Crossing (side : V → Bool) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ d ∈ p.darts, side d.toProd.1 ≠ side d.toProd.2

/-- all vertices of the walk lie in `W` -/
def Inside (W : Set V) {u v : V} (p : G.Walk u v) : Prop := ∀ w ∈ p.support, w ∈ W

section basic
variable (c : Sym2 V → Bool)

theorem proper_nil {u : V} : Proper c (Walk.nil : G.Walk u u) := by
  simp [Proper]

theorem proper_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    Proper c (Walk.cons h p) ↔ Proper c p ∧ ∀ e ∈ p.edges.head?, c s(u, v) ≠ c e := by
  unfold Proper
  simp only [Walk.edges_cons]
  cases hp : p.edges with
  | nil => simp
  | cons e es => simp [List.isChain_cons_cons, and_comm]

theorem proper_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    Proper c (p.append q) ↔ Proper c p ∧ Proper c q ∧
      ∀ e₁ ∈ p.edges.getLast?, ∀ e₂ ∈ q.edges.head?, c e₁ ≠ c e₂ := by
  unfold Proper
  rw [Walk.edges_append]
  exact List.isChain_append

theorem proper_reverse {u v : V} (p : G.Walk u v) : Proper c p → Proper c p.reverse := by
  unfold Proper
  rw [Walk.edges_reverse]
  intro h
  rw [List.isChain_reverse]
  exact List.IsChain.imp (fun a b hab => fun h' => hab h'.symm) h

theorem stC_reverse {u v : V} (p : G.Walk u v) : stC c p.reverse = enC c p := by
  simp [stC, enC, Walk.edges_reverse, List.head?_reverse]

theorem enC_reverse {u v : V} (p : G.Walk u v) : enC c p.reverse = stC c p := by
  simp [stC, enC, Walk.edges_reverse, List.getLast?_reverse]

end basic

/-! Parity: on a crossing proper walk the colours alternate, and the end colour is determined
by the start colour and the sides of the endpoints. -/
theorem enC_eq_of_crossing (c : Sym2 V → Bool) (side : V → Bool) :
    ∀ {u v : V} (p : G.Walk u v), Proper c p → Crossing side p → ¬ p.Nil →
      ∃ s, stC c p = some s ∧ enC c p = some (xor s (side u == side v))
  | _, _, Walk.nil, _, _, hn => absurd Walk.Nil.nil hn
  | u, _, Walk.cons (v := v') h (Walk.nil), _, hx, _ => by
      refine ⟨c s(u, v'), by simp [stC], ?_⟩
      have : side u ≠ side v' := by
        simpa [Crossing] using hx
      cases hu : side u <;> cases hv : side v' <;> simp_all [enC]
  | u, v, Walk.cons (v := v') h (Walk.cons (v := v'') h' p), hp, hx, _ => by
      have hp' := (proper_cons c h _).mp hp
      have hx' : Crossing side (Walk.cons h' p) := by
        intro d hd; exact hx d (by simp [Walk.darts_cons] at hd ⊢; tauto)
      obtain ⟨s', hs', he'⟩ := enC_eq_of_crossing c side (Walk.cons h' p) hp'.1 hx' (by simp)
      have huv : side u ≠ side v' := by
        have := hx ⟨(u, v'), h⟩ (by simp); simpa using this
      have hne : c s(u, v') ≠ s' := by
        have := hp'.2 s(v', v'') (by simp)
        simpa [stC] using (show c s(u,v') ≠ c s(v',v'') from this) |> fun h0 => by
          simp [stC] at hs'; rw [← hs']; exact h0
      refine ⟨c s(u, v'), by simp [stC], ?_⟩
      have hend : enC c (Walk.cons h (Walk.cons h' p)) = enC c (Walk.cons h' p) := by
        simp [enC, Walk.edges_cons, List.getLast?_cons_cons]
      rw [hend, he']
      congr 1
      cases hs : s' <;> cases hc : c s(u, v') <;> cases hu : side u <;> cases hv' : side v' <;>
        cases hv : side v <;> simp_all


section defs
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

/-- edges of `G` with exactly one endpoint in `S` -/
def bd (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x ∈ S, ∃ y ∈ (univ \ S), e = s(x, y))

/-- crossing (side-changing) edges of `G` between `S` and `W \ S` -/
def crossIn (side : V → Bool) (W S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x ∈ S, ∃ y ∈ W \ S, e = s(x, y) ∧ side x ≠ side y)

/-- 2-edge-connectivity of the crossing subgraph inside `W` -/
def CutCond (side : V → Bool) (W : Finset V) : Prop :=
  ∀ S ⊆ W, S.Nonempty → S ≠ W → 2 ≤ (crossIn G side W S).card

/-- connectivity of the crossing subgraph inside `W` -/
def ConnIn (side : V → Bool) (W : Finset V) : Prop :=
  ∀ S ⊆ W, S.Nonempty → S ≠ W → 1 ≤ (crossIn G side W S).card

/-- start-flexibility of a colouring on `W`, with crossing paths inside `W` -/
def Flex (side : V → Bool) (c : Sym2 V → Bool) (W : Finset V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, u ≠ v → ∀ σ : Bool, ∃ p : G.Walk u v, p.IsPath ∧ Inside (W : Set V) p ∧
    Crossing side p ∧ Proper c p ∧ stC c p = some σ

/-- far side of `W` relative to the root `r` -/
def FarSide (side : V → Bool) (W : Finset V) (r : V) (T : Finset V) : Prop :=
  T ⊆ W ∧ T.Nonempty ∧ r ∉ T ∧ (crossIn G side W T).card = 1

/-- the conclusion of the leg lemma -/
structure LegOK (side : V → Bool) (c : Sym2 V → Bool) (W : Finset V) (r x : V) (γ : Bool) :
    Prop where
  pc : ∀ u ∈ W, ∀ v ∈ W, ∃ p : G.Walk u v, p.IsPath ∧ Inside (W : Set V) p ∧ Proper c p
  root : ∀ z ∈ W, z ≠ r → ∃ p : G.Walk z r, p.IsPath ∧ Inside (W : Set V) p ∧ Proper c p ∧
    enC c p ≠ some γ
  pt : ∀ z ∈ W, z ≠ x → ∃ p : G.Walk z x, p.IsPath ∧ Inside (W : Set V) p ∧ Proper c p ∧
    enC c p ≠ some (xor γ (xor (side r) (side x)))

/-- the size bound of the statement -/
def Bnd (n δ : ℕ) : ℕ :=
  Nat.choose (n - (if δ = 3 then 1 else 0) - (3 - (if δ = 3 then 1 else 0)) * (δ + 1)) 2 +
    (3 - (if δ = 3 then 1 else 0)) * Nat.choose (δ + 1) 2 + 4

end defs

/-! ## Module Ears: a strongly connected orientation gives a flexible colouring

An edge colouring `c` orients each crossing edge `s(x,y)` as `x → y` iff `c s(x,y) = side x`.
Forward walks are proper with start colour `side u`; reversed forward walks are proper with
start colour `!side u`.  Strong connectivity is built by ear induction (Robbins). -/

/-- every dart `d` of the walk has colour `side d.fst` -/
def Fwd (side : V → Bool) (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) : Prop :=
  ∀ d ∈ p.darts, c d.edge = side d.fst

variable (G) in
/-- reachability by forward crossing walks inside `T` -/
def Rch (side : V → Bool) (c : Sym2 V → Bool) (T : Set V) (u v : V) : Prop :=
  ∃ p : G.Walk u v, Crossing side p ∧ Inside T p ∧ Fwd side c p

section ears
variable {side : V → Bool}

theorem rch_trans {c : Sym2 V → Bool} {T : Set V} {u v w : V} :
    Rch G side c T u v → Rch G side c T v w → Rch G side c T u w := by
  rintro ⟨p, hp1, hp2, hp3⟩ ⟨q, hq1, hq2, hq3⟩
  refine ⟨p.append q, ?_, ?_, ?_⟩
  · intro d hd; rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd; exacts [hp1 d hd, hq1 d hd]
  · intro x hx; rw [Walk.support_append, List.mem_append] at hx
    rcases hx with hx | hx; exacts [hp2 x hx, hq2 x (List.mem_of_mem_tail hx)]
  · intro d hd; rw [Walk.darts_append, List.mem_append] at hd
    rcases hd with hd | hd; exacts [hp3 d hd, hq3 d hd]

theorem fwd_proper (c : Sym2 V → Bool) :
    ∀ {u v : V} (p : G.Walk u v), Crossing side p → Fwd side c p → Proper c p
  | _, _, .nil, _, _ => proper_nil c
  | u, _, .cons (v := v) h p, hx, hf => by
    rw [proper_cons]
    have hx' : Crossing side p := fun d hd => hx d (by simp [hd])
    have hf' : Fwd side c p := fun d hd => hf d (by simp [hd])
    refine ⟨fwd_proper c p hx' hf', ?_⟩
    intro e he
    have h1 := hf ⟨(u, v), h⟩ (by simp)
    have h3 := hx ⟨(u, v), h⟩ (by simp)
    match p, hf', he with
    | .cons h' q, hf', he =>
      simp at he; subst he
      have h2 := hf' ⟨(v, _), h'⟩ (by simp)
      simp at h1 h2 h3
      rw [h1, h2]; exact h3

theorem stC_fwd (c : Sym2 V → Bool) {u v : V} (p : G.Walk u v) (hf : Fwd side c p)
    (hn : ¬ p.Nil) : stC c p = some (side u) := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hn
  | cons h q =>
    have := hf ⟨(u, _), h⟩ (by simp)
    simpa [stC] using this

theorem rch_mono {c c' : Sym2 V → Bool} {T T' : Set V} (hTT : T ⊆ T')
    (hcc : ∀ x ∈ T, ∀ y ∈ T, c' s(x, y) = c s(x, y)) {u v : V} :
    Rch G side c T u v → Rch G side c' T' u v := by
  rintro ⟨p, hx, hi, hf⟩
  refine ⟨p, hx, fun x hx => hTT (hi x hx), fun d hd => ?_⟩
  have h1 := hi _ (p.dart_fst_mem_support_of_mem_darts hd)
  have h2 := hi _ (p.dart_snd_mem_support_of_mem_darts hd)
  rw [← hf d hd]; exact hcc _ h1 _ h2

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem flex_of_rch {c : Sym2 V → Bool} {W : Finset V}
    (hR : ∀ u ∈ W, ∀ v ∈ W, Rch G side c (W : Set V) u v) : Flex G side c W := by
  intro u hu v hv huv σ
  have key : ∀ {x y : V} (p : G.Walk x y), Crossing side p → Inside (W : Set V) p →
      Fwd side c p → Crossing side p.bypass ∧ Inside (W : Set V) p.bypass ∧
        Fwd side c p.bypass := fun p hx hi hf =>
    ⟨fun d hd => hx d (p.darts_bypass_subset_darts hd),
     fun z hz => hi z (p.support_bypass_subset_support hz),
     fun d hd => hf d (p.darts_bypass_subset_darts hd)⟩
  by_cases hσ : σ = side u
  · obtain ⟨p, hx, hi, hf⟩ := hR u hu v hv
    obtain ⟨hx', hi', hf'⟩ := key p hx hi hf
    refine ⟨p.bypass, p.bypass_isPath, hi', hx', fwd_proper c _ hx' hf', ?_⟩
    rw [hσ]; exact stC_fwd c _ hf' (fun h => huv h.eq)
  · obtain ⟨p, hx, hi, hf⟩ := hR v hv u hu
    obtain ⟨hx', hi', hf'⟩ := key p hx hi hf
    have hn : ¬ p.bypass.Nil := fun h => huv h.eq.symm
    obtain ⟨s, hs, he⟩ := enC_eq_of_crossing c side p.bypass (fwd_proper c _ hx' hf') hx' hn
    rw [stC_fwd c _ hf' hn] at hs
    cases hs
    refine ⟨p.bypass.reverse, p.bypass_isPath.reverse, ?_, ?_,
      proper_reverse c _ (fwd_proper c _ hx' hf'), ?_⟩
    · intro x hx; rw [Walk.support_reverse, List.mem_reverse] at hx; exact hi' x hx
    · intro d hd
      rw [Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      simpa using (hx' d' hd').symm
    · rw [stC_reverse, he]
      cases σ <;> cases hu' : side u <;> cases hv' : side v <;> simp_all

omit [Fintype V] [DecidableRel G.Adj] in
/-- the ear step: adding an ear `a → P → b` to a strongly connected set `T` -/
theorem ear_step {c : Sym2 V → Bool} {T : Finset V} {a b w1 x : V}
    (hc : ∀ u ∈ T, ∀ v ∈ T, Rch G side c (T : Set V) u v) (ha : a ∈ T) (hb : b ∈ T)
    (haw : G.Adj a w1) (hxb : G.Adj x b) (sa : side a ≠ side w1) (sb : side x ≠ side b)
    (hne : s(a, w1) ≠ s(x, b)) (P : G.Walk w1 x) (hP : P.IsPath) (hPx : Crossing side P)
    (hPT : ∀ y ∈ P.support, y ∉ T) :
    ∃ c' : Sym2 V → Bool, ∀ u ∈ T ∪ P.support.toFinset, ∀ v ∈ T ∪ P.support.toFinset,
      Rch G side c' ((T ∪ P.support.toFinset : Finset V) : Set V) u v := by
  classical
  set Q : G.Walk a b := Walk.cons haw (P.append (Walk.cons hxb Walk.nil)) with hQ
  have hQd : Q.darts = ⟨(a, w1), haw⟩ :: (P.darts ++ [⟨(x, b), hxb⟩]) := by
    simp [hQ, Walk.darts_append]
  have hQe : Q.edges.Nodup := by
    rw [hQ]
    simp only [Walk.edges_cons, Walk.edges_append, Walk.edges_nil, List.nodup_cons,
      List.mem_append, List.mem_singleton, not_or]
    refine ⟨⟨fun h => hPT a (P.fst_mem_support_of_mem_edges h) ha, hne⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hP.isTrail.edges_nodup, by simp, ?_⟩
    intro e he e' he'
    simp at he'; subst he'; rintro rfl
    exact hPT b (P.snd_mem_support_of_mem_edges he) hb
  let c' : Sym2 V → Bool := fun e =>
    if h : ∃ d ∈ Q.darts, d.edge = e then side h.choose.fst else c e
  have hc'Q : ∀ d ∈ Q.darts, c' d.edge = side d.fst := by
    intro d hd
    have h : ∃ d' ∈ Q.darts, d'.edge = d.edge := ⟨d, hd, rfl⟩
    simp only [c', dif_pos h]
    rw [List.inj_on_of_nodup_map (hQe : (Q.darts.map Dart.edge).Nodup)
      h.choose_spec.1 hd h.choose_spec.2]
  have hQend : ∀ d ∈ Q.darts, d.fst ∈ P.support ∨ d.snd ∈ P.support := by
    rw [hQd]; intro d hd
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hd | rfl
    · right; exact P.start_mem_support
    · left; exact P.dart_fst_mem_support_of_mem_darts hd
    · left; exact P.end_mem_support
  have hc'T : ∀ y ∈ (T : Set V), ∀ z ∈ (T : Set V), c' s(y, z) = c s(y, z) := by
    intro y hy z hz
    have : ¬ ∃ d ∈ Q.darts, d.edge = s(y, z) := by
      rintro ⟨d, hd, he⟩
      have hyz : d.fst ∈ T ∧ d.snd ∈ T := by
        rcases dart_edge_eq_mk'_iff'.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
          first | exact ⟨hy, hz⟩ | exact ⟨hz, hy⟩
      rcases hQend d hd with h | h
      · exact hPT _ h hyz.1
      · exact hPT _ h hyz.2
    simp only [c', dif_neg this]
  set T' := T ∪ P.support.toFinset with hT'
  have hQsupp : ∀ y ∈ Q.support, y ∈ (T' : Set V) := by
    intro y hy
    simp only [hQ, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    simp only [hT', Finset.coe_union, Set.mem_union, Finset.mem_coe, List.mem_toFinset]
    rcases hy with rfl | hy | rfl
    · exact Or.inl ha
    · exact Or.inr hy
    · exact Or.inl hb
  have hQx : Crossing side Q := by
    intro d hd; rw [hQd] at hd
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | hd | rfl
    · exact sa
    · exact hPx d hd
    · exact sb
  have sub : ∀ {y} (hy : y ∈ Q.support), Rch G side c' T' a y ∧ Rch G side c' T' y b := by
    intro y hy
    exact ⟨⟨Q.takeUntil y hy, fun d hd => hQx d (Q.darts_takeUntil_subset_darts hy hd),
        fun z hz => hQsupp z (Q.support_takeUntil_subset_support hy hz),
        fun d hd => hc'Q d (Q.darts_takeUntil_subset_darts hy hd)⟩,
      ⟨Q.dropUntil y hy, fun d hd => hQx d (Q.darts_dropUntil_subset_darts hy hd),
        fun z hz => hQsupp z (Q.support_dropUntil_subset_support hy hz),
        fun d hd => hc'Q d (Q.darts_dropUntil_subset_darts hy hd)⟩⟩
  have lift : ∀ {u v}, u ∈ T → v ∈ T → Rch G side c' T' u v := fun hu hv =>
    rch_mono (by simp [hT']) hc'T (hc _ hu _ hv)
  have hA : ∀ y ∈ T', Rch G side c' T' a y ∧ Rch G side c' T' y a := by
    intro y hy
    rw [hT', Finset.mem_union, List.mem_toFinset] at hy
    rcases hy with hy | hy
    · exact ⟨lift ha hy, lift hy ha⟩
    · have hyQ : y ∈ Q.support := by simp [hQ, Walk.support_append, hy]
      exact ⟨(sub hyQ).1, rch_trans (sub hyQ).2 (lift hb ha)⟩
  exact ⟨c', fun u hu v hv => rch_trans (hA u hu).2 (hA v hv).1⟩

theorem rch_grow {W : Finset V} (hW : CutCond G side W) :
    ∀ n, ∀ T ⊆ W, T.Nonempty → (W \ T).card = n → ∀ c : Sym2 V → Bool,
      (∀ u ∈ T, ∀ v ∈ T, Rch G side c (T : Set V) u v) →
        ∃ c' : Sym2 V → Bool, ∀ u ∈ W, ∀ v ∈ W, Rch G side c' (W : Set V) u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hTW hT hn c hc
  by_cases hTe : T = W
  · subst hTe; exact ⟨c, hc⟩
  classical
  obtain ⟨e, he⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos (hW T hTW hT hTe))
  simp only [crossIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
  obtain ⟨he1, a, ha, w1, hw1, rfl, sa⟩ := he
  have haw : G.Adj a w1 := he1
  rw [Finset.mem_sdiff] at hw1
  set U := (W \ T).filter (fun y => ∃ p : G.Walk w1 y, Crossing side p ∧
    Inside ((W \ T : Finset V) : Set V) p) with hU
  have hUW : U ⊆ W := fun y hy => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).1
  have hw1U : w1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr hw1, Walk.nil,
    by simp [Crossing], by simp [Inside, hw1.1, hw1.2]⟩
  have hUne : U ≠ W := by
    intro h
    have : a ∈ U := h ▸ hTW ha
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp this).1).2 ha
  have h2 := hW U hUW ⟨w1, hw1U⟩ hUne
  obtain ⟨e', he', hne⟩ := Finset.exists_mem_ne (lt_of_lt_of_le one_lt_two h2) s(a, w1)
  simp only [crossIn, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he'
  obtain ⟨he1', x, hx, b, hb, rfl, sb⟩ := he'
  have hxb : G.Adj x b := he1'
  obtain ⟨-, p, hpx, hpi⟩ := Finset.mem_filter.mp hx
  have hbT : b ∈ T := by
    by_contra hbT
    rw [Finset.mem_sdiff] at hb
    apply hb.2
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb.1, hbT⟩, p.concat hxb, ?_, ?_⟩
    · intro d hd
      rw [Walk.darts_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact hpx d hd
      · exact sb
    · intro z hz
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact hpi z hz
      · exact Finset.mem_sdiff.mpr ⟨hb.1, hbT⟩
  have hPx : Crossing side p.bypass := fun d hd => hpx d (p.darts_bypass_subset_darts hd)
  have hPT : ∀ y ∈ p.bypass.support, y ∉ T := fun y hy =>
    (Finset.mem_sdiff.mp (hpi y (p.support_bypass_subset_support hy))).2
  have hPW : ∀ y ∈ p.bypass.support, y ∈ W := fun y hy =>
    (Finset.mem_sdiff.mp (hpi y (p.support_bypass_subset_support hy))).1
  obtain ⟨c', hc'⟩ := ear_step hc ha hbT haw hxb sa sb (Ne.symm hne) p.bypass
    p.bypass_isPath hPx hPT
  have hT'W : T ∪ p.bypass.support.toFinset ⊆ W :=
    Finset.union_subset hTW (fun y hy => hPW y (List.mem_toFinset.mp hy))
  have hlt : (W \ (T ∪ p.bypass.support.toFinset)).card < n := by
    rw [← hn]; apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff subset_rfl
      Finset.subset_union_left)]
    exact ⟨w1, Finset.mem_sdiff.mpr hw1, fun h => (Finset.mem_sdiff.mp h).2
      (Finset.mem_union_right _ (List.mem_toFinset.mpr p.bypass.start_mem_support))⟩
  exact ih _ hlt _ hT'W (hT.mono Finset.subset_union_left) rfl c' hc'

end ears

theorem flex_of_cutCond [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (W : Finset V) (hW : CutCond G side W) :
    ∃ c : Sym2 V → Bool, Flex G side c W := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
  · exact ⟨fun _ => false, fun u hu => by simp at hu⟩
  obtain ⟨c, hc⟩ := rch_grow hW _ {v0} (by simpa) (by simp) rfl (fun _ => false) (by
    intro u hu v hv
    simp only [Finset.mem_singleton] at hu hv
    subst hu; subst hv
    exact ⟨Walk.nil, by simp [Crossing], by simp [Inside], by simp [Fwd]⟩)
  exact ⟨c, flex_of_rch hc⟩


/-! ## Counting lemmas -/
section count
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

/-- edges of `G` with both endpoints in `S` -/
def inE (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x : V, x ∈ e → x ∈ S)

theorem card_inE_le (S : Finset V) : (inE G S).card ≤ S.card.choose 2 := by
  rw [← Sym2.card_image_offDiag]
  apply card_le_card
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    simp only [inE, mem_filter, mem_edgeFinset, mem_edgeSet] at he
    simp only [mem_image, mem_offDiag]
    exact ⟨(x, y), ⟨he.2 x (Sym2.mem_mk_left _ _), he.2 y (Sym2.mem_mk_right _ _),
      G.ne_of_adj he.1⟩, rfl⟩

theorem mem_bd {S : Finset V} {a b : V} :
    s(a, b) ∈ bd G S ↔ G.Adj a b ∧ ((a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S)) := by
  simp only [bd, mem_filter, mem_edgeFinset, mem_edgeSet, mem_sdiff, mem_univ, true_and]
  constructor
  · rintro ⟨h, x, hx, y, hy, he⟩
    refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hy⟩
  · rintro ⟨h, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩
    · exact ⟨h, a, ha, b, hb, rfl⟩
    · exact ⟨h, b, hb, a, ha, Sym2.eq_swap⟩

theorem edge_decomp {k : ℕ} (P : Fin k → Finset V) :
    G.edgeFinset ⊆ inE G (univ \ univ.biUnion P) ∪
      (univ.biUnion (fun i => inE G (P i)) ∪ univ.biUnion (fun i => bd G (P i))) := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    have hadj : G.Adj x y := by simpa using he
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    by_cases hx : ∃ i, x ∈ P i
    · obtain ⟨i, hi⟩ := hx
      by_cases hy : y ∈ P i
      · right; left
        refine ⟨i, mem_filter.mpr ⟨he, ?_⟩⟩
        intro z hz
        rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption
      · right; right
        exact ⟨i, (mem_bd G).mpr ⟨hadj, Or.inl ⟨hi, hy⟩⟩⟩
    · by_cases hy : ∃ i, y ∈ P i
      · obtain ⟨i, hi⟩ := hy
        right; right
        exact ⟨i, (mem_bd G).mpr ⟨hadj, Or.inr ⟨hi, fun h => hx ⟨i, h⟩⟩⟩⟩
      · left
        refine mem_filter.mpr ⟨he, ?_⟩
        intro z hz
        simp only [mem_sdiff, mem_univ, mem_biUnion, true_and, not_exists]
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact fun i h => hx ⟨i, h⟩
        · exact fun i h => hy ⟨i, h⟩

theorem card_edge_le {k : ℕ} (P : Fin k → Finset V) :
    G.edgeFinset.card ≤ (univ \ univ.biUnion P).card.choose 2 + ∑ i, (P i).card.choose 2 +
      ∑ i, (bd G (P i)).card := by
  calc G.edgeFinset.card ≤ _ := card_le_card (edge_decomp G P)
    _ ≤ (inE G (univ \ univ.biUnion P)).card +
          (∑ i, (inE G (P i)).card + ∑ i, (bd G (P i)).card) :=
        (card_union_le _ _).trans (add_le_add le_rfl ((card_union_le _ _).trans
          (add_le_add card_biUnion_le card_biUnion_le)))
    _ ≤ _ := by
        rw [← add_assoc]
        gcongr with i
        · exact card_inE_le G _
        · exact card_inE_le G _

theorem card_compl_add {k : ℕ} (P : Fin k → Finset V)
    (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j)) :
    (univ \ univ.biUnion P).card + ∑ i, (P i).card = Fintype.card V := by
  rw [← card_biUnion (fun i _ j _ h => hd i j h), card_sdiff_add_card_eq_card (subset_univ _),
    card_univ]

theorem bd_compl_sub {k : ℕ} (P : Fin k → Finset V) :
    bd G (univ \ univ.biUnion P) ⊆ univ.biUnion (fun i => bd G (P i)) := by
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    rw [mem_bd] at he
    simp only [mem_biUnion, mem_univ, true_and]
    obtain ⟨hadj, h⟩ := he
    simp only [mem_sdiff, mem_univ, true_and, mem_biUnion, not_exists] at h
    rcases h with ⟨hx, hy'⟩ | ⟨hy, hx'⟩
    · obtain ⟨i, hy⟩ := not_forall.mp hy'
      exact ⟨i, (mem_bd G).mpr ⟨hadj, Or.inr ⟨not_not.mp hy, hx i⟩⟩⟩
    · obtain ⟨i, hx⟩ := not_forall.mp hx'
      exact ⟨i, (mem_bd G).mpr ⟨hadj, Or.inl ⟨not_not.mp hx, hy i⟩⟩⟩

theorem thin_gen (S : Finset V) : S.card * (G.minDegree + 1 - S.card) ≤ (bd G S).card := by
  have key : ∀ v ∈ S, G.minDegree + 1 - S.card ≤ ((G.neighborFinset v) \ S).card := by
    intro v hv
    have h1 := G.minDegree_le_degree v
    have h2 : ((G.neighborFinset v) \ S).card + ((G.neighborFinset v) ∩ S).card = G.degree v := by
      rw [card_sdiff_add_card_inter, card_neighborFinset_eq_degree]
    have h3 : ((G.neighborFinset v) ∩ S).card ≤ S.card - 1 := by
      have : (G.neighborFinset v) ∩ S ⊆ S.erase v := by
        intro w hw
        simp only [mem_inter, mem_neighborFinset] at hw
        exact mem_erase.mpr ⟨(G.ne_of_adj hw.1).symm, hw.2⟩
      simpa [card_erase_of_mem hv] using card_le_card this
    have h4 : 1 ≤ S.card := card_pos.mpr ⟨v, hv⟩
    omega
  calc S.card * (G.minDegree + 1 - S.card) = ∑ v ∈ S, (G.minDegree + 1 - S.card) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ S, ((G.neighborFinset v) \ S).card := sum_le_sum key
    _ = (S.biUnion (fun v => ((G.neighborFinset v) \ S).image (fun w => s(v, w)))).card := by
        rw [card_biUnion]
        · apply sum_congr rfl
          intro v _
          rw [card_image_of_injective _ (fun a b h => Sym2.congr_right.mp h)]
        · intro v hv v' hv' hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro e he he'
          simp only [mem_image, mem_sdiff] at he he'
          obtain ⟨w, hw, rfl⟩ := he
          obtain ⟨w', hw', heq⟩ := he'
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne h1.symm
          · exact hw.2 (h1 ▸ hv')
    _ ≤ _ := by
        apply card_le_card
        intro e he
        simp only [mem_biUnion, mem_image, mem_sdiff, mem_neighborFinset] at he
        obtain ⟨v, hv, w, ⟨hw, hw'⟩, rfl⟩ := he
        exact (mem_bd G).mpr ⟨hw, Or.inl ⟨hv, hw'⟩⟩

theorem arith_thin {s d b : ℕ} (hd : 3 ≤ d) (hs : 1 ≤ s) (hsd : s ≤ d)
    (h : s * (d + 1 - s) ≤ b) : d ≤ b := by
  obtain ⟨t, ht⟩ : ∃ t, d + 1 = s + t := ⟨d + 1 - s, by omega⟩
  have : d + 1 - s = t := by omega
  rw [this] at h
  have ht1 : 1 ≤ t := by omega
  nlinarith [Nat.mul_le_mul (Nat.sub_le_sub_right hs 1) (Nat.sub_le_sub_right ht1 1)]

theorem thin_card' (hδ : 3 ≤ G.minDegree) {S : Finset V} (hS : S.Nonempty)
    (hb : (bd G S).card ≤ 2) : G.minDegree + 1 ≤ S.card := by
  by_contra hc
  have h := thin_gen G S
  have := arith_thin hδ (card_pos.mpr hS) (by omega) h
  omega

theorem choose_succ2 (k : ℕ) : (k + 1).choose 2 = k + k.choose 2 := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

theorem two_choose (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ k ih => rw [choose_succ2]; nlinarith

theorem choose_convex {l x y : ℕ} (hx : l ≤ x) (hy : l ≤ y) :
    x.choose 2 + y.choose 2 ≤ l.choose 2 + (x + y - l).choose 2 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hy
  have e : l + i + (l + j) - l = l + i + j := by omega
  rw [e]
  have h1 := two_choose (l + i)
  have h2 := two_choose (l + j)
  have h3 := two_choose l
  have h4 := two_choose (l + i + j)
  nlinarith [Nat.zero_le (i * j)]

/-- three parts of size ≥ a merged -/
theorem choose_merge3 {a x y z : ℕ} (hx : a ≤ x) (hy : a ≤ y) (hz : a ≤ z) :
    x.choose 2 + y.choose 2 + z.choose 2 ≤ 2 * a.choose 2 + (x + y + z - 2 * a).choose 2 := by
  have h1 := choose_convex hx hy
  have h2 := choose_convex (show a ≤ x + y - a by omega) hz
  have e : x + y - a + z - a = x + y + z - 2 * a := by omega
  rw [e] at h2
  omega

end count

/-! ## Interface theorems -/
section iface
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

/-- edges crossing the cut -/
def cut (side : V → Bool) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x y : V, e = s(x, y) ∧ side x ≠ side y)

theorem mem_cut {side : V → Bool} {a b : V} :
    s(a, b) ∈ cut G side ↔ G.Adj a b ∧ side a ≠ side b := by
  simp only [cut, mem_filter, mem_edgeFinset, mem_edgeSet]
  constructor
  · rintro ⟨h, x, y, he, hne⟩
    refine ⟨h, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact fun h' => hne h'.symm
  · rintro ⟨h, hne⟩
    exact ⟨h, a, b, rfl, hne⟩

theorem exists_maxcut : ∃ side : V → Bool, ∀ S : Finset V,
    (bd G S).card ≤ 2 * (crossIn G side univ S).card := by
  obtain ⟨side, -, hmax⟩ := exists_max_image (univ : Finset (V → Bool))
    (fun side => (cut G side).card) univ_nonempty
  refine ⟨side, fun S => ?_⟩
  by_contra hlt
  push_neg at hlt
  let side' : V → Bool := fun v => if v ∈ S then !side v else side v
  have hsub : bd G S ∩ cut G side ⊆ crossIn G side univ S := by
    intro e he
    rw [mem_inter] at he
    obtain ⟨hb, hc⟩ := he
    have hb' := hb
    simp only [bd, mem_filter] at hb'
    obtain ⟨he, x, hx, y, hy, rfl⟩ := hb'
    rw [mem_cut] at hc
    simp only [crossIn, mem_filter]
    exact ⟨he, x, hx, y, by simpa using hy, rfl, hc.2⟩
  have heq : cut G side' = (cut G side \ bd G S) ∪ (bd G S \ cut G side) := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      simp only [mem_union, mem_sdiff, mem_cut, mem_bd, side']
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> cases h1 : side a <;>
        cases h2 : side b <;> simp [ha, hb, h1, h2]
  have h1 := card_sdiff_add_card_inter (cut G side) (bd G S)
  have h2 := card_sdiff_add_card_inter (bd G S) (cut G side)
  have h3 : (cut G side').card = (cut G side \ bd G S).card + (bd G S \ cut G side).card := by
    rw [heq, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h4 := card_le_card hsub
  have h5 := hmax side' (mem_univ _)
  rw [inter_comm] at h1
  omega

theorem thin_card (hδ : 3 ≤ G.minDegree) {S : Finset V} (hS : S.Nonempty) (hS' : S ≠ univ)
    (hb : (bd G S).card ≤ 2) : G.minDegree + 1 ≤ S.card :=
  thin_card' G hδ hS hb

theorem count_K4 (hδ : 3 ≤ G.minDegree)
    (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    (P : Fin 4 → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hne : ∀ i, (P i).Nonempty) (hb : ∀ i, (bd G (P i)).card ≤ 2)
    (hr : ∃ v, ∀ i, v ∉ P i) : False := by
  have hcard := card_compl_add P hd
  have hedge := card_edge_le G P
  set C := univ \ univ.biUnion P with hC
  have hc1 : 1 ≤ C.card := by
    obtain ⟨v, hv⟩ := hr
    exact card_pos.mpr ⟨v, by simp [hC, hv]⟩
  have hp : ∀ i, G.minDegree + 1 ≤ (P i).card := fun i => thin_card' G hδ (hne i) (hb i)
  simp only [Fin.sum_univ_four] at hcard hedge
  have hb' := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3
  have hq0 := hp 0; have hq1 := hp 1; have hq2 := hp 2; have hq3 := hp 3
  set n := Fintype.card V
  set δ := G.minDegree
  set a := δ + 1 with ha
  set c := C.card
  set p0 := (P 0).card; set p1 := (P 1).card; set p2 := (P 2).card; set p3 := (P 3).card
  have hm3 := choose_merge3 hq0 hq1 hq2
  have hm := choose_convex (show a ≤ p0 + p1 + p2 - 2 * a by omega) hq3
  -- merge with C
  have hmc := choose_convex (show 1 ≤ c by omega)
    (show 1 ≤ p0 + p1 + p2 - 2 * a + p3 - a by omega)
  have e1 : c + (p0 + p1 + p2 - 2 * a + p3 - a) - 1 = n - 3 * a - 1 := by omega
  rw [e1] at hmc
  simp only [Nat.choose, zero_add] at hmc
  -- now: edges ≤ C(n-3a-1,2) + 3 C(a,2) + 8
  have hup : G.edgeFinset.card ≤ (n - 3 * a - 1).choose 2 + 3 * a.choose 2 + 8 := by omega
  by_cases h3 : δ = 3
  · have hB : Bnd n δ = (n - 9).choose 2 + 16 := by
      simp only [Bnd, h3, if_true]
      norm_num [Nat.choose] <;> (congr 1 <;> omega)
    rw [hB] at hE
    have ha4 : a = 4 := by omega
    rw [ha4] at hup
    have hn : 17 ≤ n := by omega
    obtain ⟨m, hm⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    rw [hm] at hE hup
    have e2 : m + 17 - 9 = m + 4 + 3 + 1 := by omega
    have e3 : m + 17 - 3 * 4 - 1 = m + 4 := by omega
    rw [e2] at hE; rw [e3] at hup
    simp only [choose_succ2] at hE
    norm_num [Nat.choose] at hup
    omega
  · have hB : Bnd n δ = (n - 3 * a).choose 2 + 3 * a.choose 2 + 4 := by
      simp only [Bnd, h3, if_false]
      simp [ha]
    rw [hB] at hE
    have h4 : 4 ≤ δ := by omega
    obtain ⟨k, hk⟩ : ∃ k, n - 3 * a = k + 1 ∧ a ≤ k := ⟨n - 3 * a - 1, by omega, by omega⟩
    rw [hk.1, choose_succ2] at hE
    have e4 : n - 3 * a - 1 = k := by omega
    rw [e4] at hup
    omega

theorem count_K3 (hδ : 3 ≤ G.minDegree)
    (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    (S : Fin 3 → Finset V) (hd : ∀ i j, i ≠ j → Disjoint (S i) (S j))
    (hne : ∀ i, (S i).Nonempty) (hb : ∀ i, (bd G (S i)).card ≤ 1)
    (hr : ∃ v, ∀ i, v ∉ S i) : False := by
  have hcard := card_compl_add S hd
  have hedge := card_edge_le G S
  have hbdC := card_le_card (bd_compl_sub G S)
  have hbdC' := hbdC.trans card_biUnion_le
  have hthinC := thin_gen G (univ \ univ.biUnion S)
  set C := univ \ univ.biUnion S with hC
  have hc1 : 1 ≤ C.card := by
    obtain ⟨v, hv⟩ := hr
    exact card_pos.mpr ⟨v, by simp [hC, hv]⟩
  have hp : ∀ i, G.minDegree + 1 ≤ (S i).card :=
    fun i => thin_card' G hδ (hne i) ((hb i).trans (by norm_num))
  simp only [Fin.sum_univ_three] at hcard hedge hbdC'
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
  have hq0 := hp 0; have hq1 := hp 1; have hq2 := hp 2
  set n := Fintype.card V
  set δ := G.minDegree
  set a := δ + 1 with ha
  set c := C.card
  set p0 := (S 0).card; set p1 := (S 1).card; set p2 := (S 2).card
  have hm3 := choose_merge3 hq0 hq1 hq2
  -- hup0 : E ≤ C(c,2) + 2C(a,2) + C(n-c-2a,2) + 3
  have e0 : p0 + p1 + p2 - 2 * a = n - c - 2 * a := by omega
  rw [e0] at hm3
  have hup0 : G.edgeFinset.card ≤ c.choose 2 + 2 * a.choose 2 + (n - c - 2 * a).choose 2 + 3 := by
    omega
  have hbC : (bd G C).card ≤ 3 := by omega
  by_cases hca : a ≤ c
  · have hmc := choose_convex hca (show a ≤ n - c - 2 * a by omega)
    have e1 : c + (n - c - 2 * a) - a = n - 3 * a := by omega
    rw [e1] at hmc
    have hup : G.edgeFinset.card ≤ (n - 3 * a).choose 2 + 3 * a.choose 2 + 3 := by omega
    by_cases h3 : δ = 3
    · have hB : Bnd n δ = (n - 9).choose 2 + 16 := by
        simp only [Bnd, h3, if_true]
        norm_num [Nat.choose] <;> (congr 1 <;> omega)
      rw [hB] at hE
      have ha4 : a = 4 := by omega
      rw [ha4] at hup
      obtain ⟨m, hm⟩ : ∃ m, n = m + 16 := ⟨n - 16, by omega⟩
      rw [hm] at hE hup
      have e2 : m + 16 - 9 = m + 4 + 2 + 1 := by omega
      have e3 : m + 16 - 3 * 4 = m + 4 := by omega
      rw [e2] at hE; rw [e3] at hup
      simp only [choose_succ2] at hE
      norm_num [Nat.choose] at hup
      omega
    · have hB : Bnd n δ = (n - 3 * a).choose 2 + 3 * a.choose 2 + 4 := by
        simp only [Bnd, h3, if_false]
        simp [ha]
      omega
  · have hcd : c ≤ δ := by omega
    have hδ3 : δ = 3 := by
      have := arith_thin hδ hc1 hcd (hthinC.trans hbC)
      omega
    have hB : Bnd n δ = (n - 9).choose 2 + 16 := by
      simp only [Bnd, hδ3, if_true]
      norm_num [Nat.choose] <;> (congr 1 <;> omega)
    rw [hB] at hE
    have ha4 : a = 4 := by omega
    rw [ha4] at hup0
    rw [ha4] at hthinC
    have hc13 : c = 1 ∨ c = 3 := by
      rcases (show c = 1 ∨ c = 2 ∨ c = 3 by omega) with h | h | h
      · exact Or.inl h
      · rw [h] at hthinC; omega
      · exact Or.inr h
    rcases hc13 with h | h
    · rw [h] at hup0
      have e : n - 1 - 2 * 4 = n - 9 := by omega
      rw [e] at hup0
      norm_num [Nat.choose] at hup0
      omega
    · rw [h] at hup0
      obtain ⟨m, hm⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
      rw [hm] at hE hup0
      have e2 : m + 15 - 9 = m + 4 + 1 + 1 := by omega
      have e3 : m + 15 - 3 - 2 * 4 = m + 4 := by omega
      rw [e2] at hE; rw [e3] at hup0
      simp only [choose_succ2] at hE
      norm_num [Nat.choose] at hup0
      omega

end iface



/-! ## Path toolkit -/
section toolkit

theorem isPath_append_of {u v w : V} {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ x ∈ p.support, x ∈ q.support → x = v) : (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
  refine ⟨hp.support_nodup, (List.nodup_cons.mp (by
    have := hq.support_nodup; rwa [Walk.support_eq_cons] at this)).2, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hyq : x ∈ q.support := List.mem_of_mem_tail hy
  have := h x hx hyq
  subst this
  have hnd := hq.support_nodup
  rw [Walk.support_eq_cons] at hnd
  exact (List.nodup_cons.mp hnd).1 hy

theorem inside_append {W : Set V} {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (hp : Inside W p) (hq : Inside W q) : Inside W (p.append q) := by
  intro x hx
  rw [Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · exact hp x hx
  · exact hq x hx

theorem inside_reverse {W : Set V} {u v : V} {p : G.Walk u v} (hp : Inside W p) :
    Inside W p.reverse := by
  intro x hx; rw [Walk.support_reverse, List.mem_reverse] at hx; exact hp x hx

theorem inside_mono {W W' : Set V} (h : W ⊆ W') {u v : V} {p : G.Walk u v} (hp : Inside W p) :
    Inside W' p := fun x hx => h (hp x hx)

theorem inside_nil {W : Set V} {u : V} (hu : u ∈ W) : Inside W (Walk.nil : G.Walk u u) := by
  intro x hx; simp at hx; subst hx; exact hu

/-- colours agreeing on all edges of a walk give the same properness / end colours -/
theorem proper_congr {c c' : Sym2 V → Bool} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.edges, c e = c' e) : Proper c p ↔ Proper c' p := by
  unfold Proper
  constructor <;> intro hc
  · exact List.IsChain.imp_of_mem_imp (fun a b ha hb hab => by
      rw [← h a ha, ← h b hb]; exact hab) hc
  · exact List.IsChain.imp_of_mem_imp (fun a b ha hb hab => by
      rw [h a ha, h b hb]; exact hab) hc

theorem enC_congr {c c' : Sym2 V → Bool} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.edges, c e = c' e) : enC c p = enC c' p := by
  unfold enC
  cases hl : p.edges.getLast? with
  | none => simp
  | some e => simp [h e (List.mem_of_getLast? hl)]

theorem stC_congr {c c' : Sym2 V → Bool} {u v : V} (p : G.Walk u v)
    (h : ∀ e ∈ p.edges, c e = c' e) : stC c p = stC c' p := by
  unfold stC
  cases hl : p.edges.head? with
  | none => simp
  | some e => simp [h e (List.mem_of_head? hl)]

/-- every edge of a walk inside `W` has both ends in `W` -/
theorem edge_inside {W : Set V} {u v : V} {p : G.Walk u v} (hp : Inside W p) :
    ∀ e ∈ p.edges, ∀ a ∈ e, a ∈ W := by
  intro e he a ha
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp ha
  exact hp a (Walk.fst_mem_support_of_mem_edges p he)

end toolkit


/-! ## Transit through a flexible region -/
section transit
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

theorem flex_end {side : V → Bool} {c : Sym2 V → Bool} {W : Finset V} (hF : Flex G side c W)
    {z q : V} (hz : z ∈ W) (hq : q ∈ W) (hzq : z ≠ q) (β : Bool) :
    ∃ p : G.Walk z q, p.IsPath ∧ Inside (W : Set V) p ∧ Proper c p ∧ enC c p ≠ some β := by
  obtain ⟨p, hp, hin, hx, hpr, hst⟩ := hF z hz q hq hzq (xor (!β) (side z == side q))
  refine ⟨p, hp, hin, hpr, ?_⟩
  have hn : ¬ p.Nil := fun h => hzq (h.eq)
  obtain ⟨s, hs, he⟩ := enC_eq_of_crossing c side p hpr hx hn
  rw [hst] at hs; cases hs
  rw [he]; intro h
  cases hb : β <;> cases h1 : side z <;> cases h2 : side q <;> simp_all

theorem flex_start {side : V → Bool} {c : Sym2 V → Bool} {W : Finset V} (hF : Flex G side c W)
    {q z : V} (hq : q ∈ W) (hz : z ∈ W) (hzq : q ≠ z) (α : Bool) :
    ∃ p : G.Walk q z, p.IsPath ∧ Inside (W : Set V) p ∧ Proper c p ∧ stC c p ≠ some α := by
  obtain ⟨p, hp, hin, _, hpr, hst⟩ := hF q hq z hz hzq (!α)
  exact ⟨p, hp, hin, hpr, by rw [hst]; cases α <;> simp⟩

theorem transit {side : V → Bool} {c : Sym2 V → Bool} {W : Finset V} (hF : Flex G side c W)
    {p q : V} (hp : p ∈ W) (hq : q ∈ W) {α β : Bool} (h : xor α (side p) ≠ xor β (side q)) :
    (p = q ∧ α ≠ β) ∨ ∃ w : G.Walk p q, w.IsPath ∧ Inside (W : Set V) w ∧ Proper c w ∧
      stC c w ≠ some α ∧ enC c w ≠ some β := by
  by_cases hpq : p = q
  · subst hpq; left; refine ⟨rfl, ?_⟩; intro hab; subst hab; exact h rfl
  right
  obtain ⟨w, hw, hin, hx, hpr, hst⟩ := hF p hp q hq hpq (!α)
  have hn : ¬ w.Nil := fun h => hpq (h.eq)
  obtain ⟨s, hs, he⟩ := enC_eq_of_crossing c side w hpr hx hn
  rw [hst] at hs; cases hs
  refine ⟨w, hw, hin, hpr, by rw [hst]; cases α <;> simp, ?_⟩
  rw [he]; intro h'
  cases ha : α <;> cases hb : β <;> cases h1 : side p <;> cases h2 : side q <;> simp_all

theorem crossIn_compl (side : V → Bool) {W S : Finset V} (hS : S ⊆ W) :
    crossIn G side W (W \ S) = crossIn G side W S := by
  ext e
  simp only [crossIn, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨he, x, ⟨hxW, hxS⟩, y, ⟨hyW, hyS⟩, rfl, hs⟩
    have hy : y ∈ S := by by_contra hy; exact hyS ⟨hyW, hy⟩
    exact ⟨he, y, hy, x, ⟨hxW, hxS⟩, Sym2.eq_swap, fun h => hs h.symm⟩
  · rintro ⟨he, x, hx, y, ⟨hyW, hyS⟩, rfl, hs⟩
    exact ⟨he, y, ⟨hyW, hyS⟩, x, ⟨hS hx, fun h => h.2 hx⟩, Sym2.eq_swap, fun h => hs h.symm⟩

end transit


/-! ## Gluing along an edge -/
section glue

theorem enC_append_cons {c : Sym2 V → Bool} {z q p w : V} (P1 : G.Walk z q) (hadj : G.Adj q p)
    (P3 : G.Walk p w) :
    enC c (P1.append (Walk.cons hadj P3)) = if P3.Nil then some (c s(q, p)) else enC c P3 := by
  unfold enC
  rw [Walk.edges_append, Walk.edges_cons]
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  cases P3 with
  | nil => simp
  | cons h P => simp [List.getLast?_cons_cons]

theorem glue {c : Sym2 V → Bool} {R B : Set V} {z q p w : V} (P1 : G.Walk z q) (hadj : G.Adj q p)
    (P3 : G.Walk p w) (h1 : P1.IsPath) (h3 : P3.IsPath) (hin1 : Inside R P1) (hin3 : Inside B P3)
    (hdisj : Disjoint R B) (hpr1 : Proper c P1) (hpr3 : Proper c P3)
    (he1 : enC c P1 ≠ some (c s(q, p))) (hs3 : stC c P3 ≠ some (c s(q, p))) :
    (P1.append (Walk.cons hadj P3)).IsPath ∧ Proper c (P1.append (Walk.cons hadj P3)) := by
  have hqR : q ∈ R := hin1 q (Walk.end_mem_support P1)
  have hpB : p ∈ B := hin3 p (Walk.start_mem_support P3)
  have hcons : (Walk.cons hadj P3).IsPath := by
    refine h3.cons ?_
    intro hq; exact Set.disjoint_left.mp hdisj hqR (hin3 q hq)
  refine ⟨isPath_append_of h1 hcons ?_, ?_⟩
  · intro y hy1 hy2
    rw [Walk.support_cons, List.mem_cons] at hy2
    rcases hy2 with h | h
    · exact h
    · exact absurd (hin3 y h) (Set.disjoint_left.mp hdisj (hin1 y hy1))
  · rw [proper_append, proper_cons]
    refine ⟨hpr1, ⟨hpr3, ?_⟩, ?_⟩
    · intro e he h'
      apply hs3; unfold stC; rw [he]; simp [h']
    · intro e₁ he₁ e₂ he₂ h'
      simp only [Walk.edges_cons, List.head?_cons, Option.mem_def, Option.some.injEq] at he₂
      subst he₂
      apply he1; unfold enC; rw [he₁]; simp [h']

end glue


/-! ## The leg lemma -/
section leg
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

theorem crossIn_restrict (side : V → Bool) {W A S : Finset V} (hA : A ⊆ W) (_hS : S ⊆ A)
    (h : ∀ x ∈ S, ∀ y ∈ W \ A, s(x, y) ∈ G.edgeFinset → side x ≠ side y → False) :
    crossIn G side W S = crossIn G side A S := by
  ext e
  simp only [crossIn, mem_filter, mem_sdiff]
  constructor
  · rintro ⟨he, x, hx, y, ⟨hyW, hyS⟩, rfl, hs⟩
    have hyA : y ∈ A := by
      by_contra hyA; exact h x hx y (mem_sdiff.mpr ⟨hyW, hyA⟩) he hs
    exact ⟨he, x, hx, y, ⟨hyA, hyS⟩, rfl, hs⟩
  · rintro ⟨he, x, hx, y, ⟨hyA, hyS⟩, rfl, hs⟩
    exact ⟨he, x, hx, y, ⟨hA hyA, hyS⟩, rfl, hs⟩

/-- unpack a single crossing edge -/
theorem crossIn_single {side : V → Bool} {W R : Finset V} {e : Sym2 V}
    (he : crossIn G side W R = {e}) :
    ∃ q ∈ R, ∃ p ∈ W \ R, e = s(q, p) ∧ G.Adj q p ∧ side q ≠ side p := by
  have : e ∈ crossIn G side W R := by rw [he]; exact mem_singleton_self e
  simp only [crossIn, mem_filter] at this
  obtain ⟨hE, q, hq, p, hp, rfl, hs⟩ := this
  exact ⟨q, hq, p, hp, rfl, by simpa using hE, hs⟩

theorem mem_single_edge {side : V → Bool} {W R : Finset V} {q p x y : V}
    (he : crossIn G side W R = {s(q, p)}) (hq : q ∈ R) (hx : x ∈ R) (hy : y ∈ W \ R)
    (hE : s(x, y) ∈ G.edgeFinset) (hs : side x ≠ side y) : x = q ∧ y = p := by
  have : s(x, y) ∈ crossIn G side W R := by
    simp only [crossIn, mem_filter]; exact ⟨hE, x, hx, y, hy, rfl, hs⟩
  rw [he, mem_singleton, Sym2.eq_iff] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exact absurd (h2 ▸ hq) (mem_sdiff.mp hy).2

theorem legOK_of_flex {side : V → Bool} {c : Sym2 V → Bool} {W : Finset V} {r x : V}
    (hF : Flex G side c W) (hr : r ∈ W) (hx : x ∈ W) (γ : Bool) : LegOK G side c W r x γ where
  pc := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv; exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hu, proper_nil c⟩
    · obtain ⟨p, hp, hin, _, hpr, _⟩ := hF u hu v hv huv true
      exact ⟨p, hp, hin, hpr⟩
  root := fun z hz hzr => flex_end G hF hz hr hzr γ
  pt := fun z hz hzx => flex_end G hF hz hx hzx _


theorem cutCond_of_noFar {side : V → Bool} {W : Finset V} {r : V} (hconn : ConnIn G side W)
    (hno : ∀ T, ¬ FarSide G side W r T) : CutCond G side W := by
  intro S hSW hSne hSW'
  by_contra hlt
  push_neg at hlt
  have h1 := hconn S hSW hSne hSW'
  have heq : (crossIn G side W S).card = 1 := by omega
  by_cases hr : r ∈ S
  · apply hno (W \ S)
    refine ⟨sdiff_subset, ?_, fun h => (mem_sdiff.mp h).2 hr, by rw [crossIn_compl G side hSW]; exact heq⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne
    exact hSW' (Subset.antisymm hSW hne)
  · exact hno S ⟨hSW, hSne, hr, heq⟩

theorem legLemma (side : V → Bool) : ∀ (n : ℕ) (W : Finset V), W.card ≤ n → ∀ r x : V,
    r ∈ W → x ∈ W → ConnIn G side W →
    (∀ T₁ T₂, FarSide G side W r T₁ → FarSide G side W r T₂ → ¬ Disjoint T₁ T₂) →
    (∀ T, FarSide G side W r T → x ∉ T) → ∀ γ : Bool, ∃ c, LegOK G side c W r x γ := by
  classical
  intro n
  induction n with
  | zero =>
    intro W hW r x hr; simp at hW; subst hW; simp at hr
  | succ n ih =>
  intro W hW r x hr hx hconn hchain hxT γ
  by_cases hfs : ∃ T, FarSide G side W r T
  swap
  · push_neg at hfs
    obtain ⟨c, hc⟩ := flex_of_cutCond G side W (cutCond_of_noFar G hconn hfs)
    exact ⟨c, legOK_of_flex G hc hr hx γ⟩
  -- a far side of maximal size
  have hne : (W.powerset.filter (FarSide G side W r)).Nonempty := by
    obtain ⟨T, hT⟩ := hfs
    exact ⟨T, mem_filter.mpr ⟨mem_powerset.mpr hT.1, hT⟩⟩
  obtain ⟨R, hRmem, hRmax⟩ := exists_max_image _ card hne
  have hR : FarSide G side W r R := (mem_filter.mp hRmem).2
  obtain ⟨hRW, hRne, hrR, hRc⟩ := hR
  obtain ⟨e, he⟩ := card_eq_one.mp hRc
  obtain ⟨q, hqR, p, hpWR, rfl, hadj, hsqp⟩ := crossIn_single G he
  have hpW : p ∈ W := (mem_sdiff.mp hpWR).1
  have hpR : p ∉ R := (mem_sdiff.mp hpWR).2
  set B := W \ R with hBdef
  have hrB : r ∈ B := mem_sdiff.mpr ⟨hr, hrR⟩
  have hxR : x ∉ R := hxT R ⟨hRW, hRne, hrR, hRc⟩
  have hxB : x ∈ B := mem_sdiff.mpr ⟨hx, hxR⟩
  have hpB : p ∈ B := hpWR
  have hWB : W \ B = R := by rw [hBdef, sdiff_sdiff_right_self, inf_eq_inter, inter_eq_right.mpr hRW]
  -- cut condition on B
  have hcutB' : ∀ S ⊆ B, S.Nonempty → S ≠ B → p ∉ S → 2 ≤ (crossIn G side B S).card := by
    intro S hSB hSne hSB' hpS
    have hres : crossIn G side W S = crossIn G side B S := by
      apply crossIn_restrict G side sdiff_subset hSB
      intro a ha b hb hE hs
      rw [hWB] at hb
      have := mem_single_edge G (W := W) (R := R) he hqR hb
        (mem_sdiff.mpr ⟨hRW hb |> fun _ => (sdiff_subset (hSB ha)), (mem_sdiff.mp (hSB ha)).2⟩)
        (by rw [Sym2.eq_swap] at hE ⊢; exact hE |> fun h => by rwa [Sym2.eq_swap]) (fun h => hs h.symm)
      exact hpS (this.2 ▸ ha)
    by_contra hlt
    push_neg at hlt
    have hSW : S ⊆ W := hSB.trans sdiff_subset
    have hSW' : S ≠ W := by
      intro h; obtain ⟨y, hy⟩ := hRne; have := hSB (h ▸ hRW hy); exact (mem_sdiff.mp this).2 hy
    have h1 := hconn S hSW hSne hSW'
    rw [hres] at h1
    have heq : (crossIn G side W S).card = 1 := by rw [hres]; omega
    by_cases hrS : r ∈ S
    · -- W \ S is a larger far side
      have hT : FarSide G side W r (W \ S) := by
        refine ⟨sdiff_subset, ?_, fun h => (mem_sdiff.mp h).2 hrS, by rw [crossIn_compl G side hSW]; exact heq⟩
        exact ⟨p, mem_sdiff.mpr ⟨hpW, hpS⟩⟩
      have hle := hRmax (W \ S) (mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hT⟩)
      have hsub : insert p R ⊆ W \ S := by
        intro y hy
        rw [mem_insert] at hy
        rcases hy with rfl | hy
        · exact mem_sdiff.mpr ⟨hpW, hpS⟩
        · exact mem_sdiff.mpr ⟨hRW hy, fun h => (mem_sdiff.mp (hSB h)).2 hy⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem hpR] at this
      omega
    · exact hchain S R ⟨hSW, hSne, hrS, heq⟩ ⟨hRW, hRne, hrR, hRc⟩
        (disjoint_left.mpr fun y hy hyR => (mem_sdiff.mp (hSB hy)).2 hyR)
  have hcutB : CutCond G side B := by
    intro S hSB hSne hSB'
    by_cases hpS : p ∈ S
    · rw [← crossIn_compl G side hSB]
      refine hcutB' (B \ S) sdiff_subset ?_ ?_ (fun h => (mem_sdiff.mp h).2 hpS)
      · by_contra hne'
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne'
        exact hSB' (Subset.antisymm hSB hne')
      · intro h; rw [Finset.sdiff_eq_self_iff_disjoint] at h
        exact disjoint_left.mp h.symm hSne.choose_spec (hSB hSne.choose_spec) |>.elim
    · exact hcutB' S hSB hSne hSB' hpS
  obtain ⟨cB, hcB⟩ := flex_of_cutCond G side B hcutB
  -- restriction to R
  have hresR : ∀ S ⊆ R, q ∉ S → crossIn G side W S = crossIn G side R S := by
    intro S hSR hqS
    apply crossIn_restrict G side hRW hSR
    intro a ha b hb hE hs
    have := mem_single_edge G he hqR (hSR ha) hb hE hs
    exact hqS (this.1 ▸ ha)
  have hconnR : ConnIn G side R := by
    intro S hSR hSne hSR'
    have key : ∀ S ⊆ R, S.Nonempty → S ≠ R → q ∉ S → 1 ≤ (crossIn G side R S).card := by
      intro S hSR hSne hSR' hqS
      rw [← hresR S hSR hqS]
      refine hconn S (hSR.trans hRW) hSne ?_
      intro h; exact hrR (hSR (h ▸ hr))
    by_cases hqS : q ∈ S
    · rw [← crossIn_compl G side hSR]
      refine key (R \ S) sdiff_subset ?_ ?_ (fun h => (mem_sdiff.mp h).2 hqS)
      · by_contra hne'
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hne'
        exact hSR' (Subset.antisymm hSR hne')
      · intro h; rw [Finset.sdiff_eq_self_iff_disjoint] at h
        exact disjoint_left.mp h.symm hSne.choose_spec (hSR hSne.choose_spec) |>.elim
    · exact key S hSR hSne hSR' hqS
  have hfarR : ∀ T, FarSide G side R q T → FarSide G side W r T := by
    rintro T ⟨hTR, hTne, hqT, hTc⟩
    exact ⟨hTR.trans hRW, hTne, fun h => hrR (hTR h), by rw [hresR T hTR hqT]; exact hTc⟩
  have hRlt : R.card ≤ n := by
    have : R.card < W.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hRW, fun h => hrR (h ▸ hr)⟩)
    omega
  set α : Bool := !(xor γ (xor (side r) (side p))) with hα
  obtain ⟨cR, hcR⟩ := ih R hRlt q q hqR hqR hconnR
    (fun T₁ T₂ h1 h2 => hchain T₁ T₂ (hfarR T₁ h1) (hfarR T₂ h2))
    (fun T hT => hT.2.2.1) α
  -- the combined colouring
  let c' : Sym2 V → Bool := fun e' =>
    if e' = s(q, p) then α else if (∀ a ∈ e', a ∈ R) then cR e' else cB e'
  have hagR : ∀ {u v : V} (P : G.Walk u v), Inside (R : Set V) P → ∀ e' ∈ P.edges, cR e' = c' e' := by
    intro u v P hP e' he'
    have hall := edge_inside hP e' he'
    have hne : e' ≠ s(q, p) := by
      intro h; subst h; exact hpR (hall p (Sym2.mem_mk_right q p))
    have hall' : ∀ a ∈ e', a ∈ R := fun a ha => hall a ha
    show cR e' = (if e' = s(q, p) then α else if (∀ a ∈ e', a ∈ R) then cR e' else cB e')
    rw [if_neg hne, if_pos hall']
  have hagB : ∀ {u v : V} (P : G.Walk u v), Inside (B : Set V) P → ∀ e' ∈ P.edges, cB e' = c' e' := by
    intro u v P hP e' he'
    have hall := edge_inside hP e' he'
    have hne : e' ≠ s(q, p) := by
      intro h; subst h; exact (mem_sdiff.mp (hall q (Sym2.mem_mk_left q p))).2 hqR
    have hnall : ¬ ∀ a ∈ e', a ∈ R := by
      intro h
      induction e' using Sym2.ind with
      | h a b => exact (mem_sdiff.mp (hall a (Sym2.mem_mk_left a b))).2 (h a (Sym2.mem_mk_left a b))
    show cB e' = (if e' = s(q, p) then α else if (∀ a ∈ e', a ∈ R) then cR e' else cB e')
    rw [if_neg hne, if_neg hnall]
  have hce : c' s(q, p) = α := by simp [c']
  have hFB : Flex G side c' B := by
    intro u hu v hv huv σ
    obtain ⟨P, hP, hin, hx, hpr, hst⟩ := hcB u hu v hv huv σ
    exact ⟨P, hP, hin, hx, (proper_congr P (hagB P hin)).mp hpr, by rw [← stC_congr P (hagB P hin)]; exact hst⟩
  have hR' : LegOK G side c' R q q α := by
    refine ⟨fun u hu v hv => ?_, fun z hz hzq => ?_, fun z hz hzq => ?_⟩
    · obtain ⟨P, hP, hin, hpr⟩ := hcR.pc u hu v hv
      exact ⟨P, hP, hin, (proper_congr P (hagR P hin)).mp hpr⟩
    · obtain ⟨P, hP, hin, hpr, hen⟩ := hcR.root z hz hzq
      exact ⟨P, hP, hin, (proper_congr P (hagR P hin)).mp hpr, by rw [← enC_congr P (hagR P hin)]; exact hen⟩
    · obtain ⟨P, hP, hin, hpr, hen⟩ := hcR.pt z hz hzq
      exact ⟨P, hP, hin, (proper_congr P (hagR P hin)).mp hpr, by rw [← enC_congr P (hagR P hin)]; exact hen⟩
  have hdisj : Disjoint (R : Set V) (B : Set V) := by
    rw [Set.disjoint_left]; intro a ha hb; exact (mem_sdiff.mp hb).2 ha
  have hRWs : (R : Set V) ⊆ (W : Set V) := by intro a ha; exact hRW ha
  have hBWs : (B : Set V) ⊆ (W : Set V) := by intro a ha; exact (mem_sdiff.mp ha).1
  -- first leg of a glued path: z ∈ R to q
  have leg1 : ∀ z ∈ R, ∃ P : G.Walk z q, P.IsPath ∧ Inside (R : Set V) P ∧ Proper c' P ∧
      enC c' P ≠ some α := by
    intro z hz
    by_cases hzq : z = q
    · subst hzq; exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hz, proper_nil c', by simp [enC]⟩
    · exact hR'.root z hz hzq
  -- glued paths from R into B
  have gl : ∀ z ∈ R, ∀ {w : V} (P3 : G.Walk p w), P3.IsPath → Inside (B : Set V) P3 →
      Proper c' P3 → stC c' P3 ≠ some α → ∃ P : G.Walk z w, P.IsPath ∧ Inside (W : Set V) P ∧
        Proper c' P ∧ enC c' P = (if P3.Nil then some α else enC c' P3) := by
    intro z hz w P3 h3 hin3 hpr3 hs3
    obtain ⟨P1, h1, hin1, hpr1, he1⟩ := leg1 z hz
    obtain ⟨hpath, hprop⟩ := glue P1 hadj P3 h1 h3 hin1 hin3 hdisj hpr1 hpr3
      (by rw [hce]; exact he1) (by rw [hce]; exact hs3)
    refine ⟨_, hpath, inside_append (inside_mono hRWs hin1) ?_, hprop, ?_⟩
    · intro a ha; rw [Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact hRW hqR
      · exact hBWs (hin3 a ha)
    · rw [enC_append_cons, hce]
  have hWRB : ∀ a ∈ W, a ∈ R ∨ a ∈ B := by
    intro a ha; by_cases h : a ∈ R
    · exact Or.inl h
    · exact Or.inr (mem_sdiff.mpr ⟨ha, h⟩)
  -- reaching a target t ∈ B
  have toT : ∀ t ∈ B, ∀ β : Bool, xor α (side p) ≠ xor β (side t) → ∀ z ∈ W, z ≠ t →
      ∃ P : G.Walk z t, P.IsPath ∧ Inside (W : Set V) P ∧ Proper c' P ∧ enC c' P ≠ some β := by
    intro t ht β hβ z hz hzt
    rcases hWRB z hz with hzR | hzB
    · rcases transit G hFB hpB ht hβ with ⟨rfl, hab⟩ | ⟨w, hw, hinw, hprw, hsw, hew⟩
      · obtain ⟨P, hP, hin, hpr, hen⟩ := gl z hzR (Walk.nil : G.Walk p p) Walk.IsPath.nil
          (inside_nil hpB) (proper_nil c') (by simp [stC])
        refine ⟨P, hP, hin, hpr, ?_⟩
        rw [hen]; simp; exact hab
      · obtain ⟨P, hP, hin, hpr, hen⟩ := gl z hzR w hw hinw hprw hsw
        refine ⟨P, hP, hin, hpr, ?_⟩
        rw [hen]
        split_ifs with hn
        · have := hn.eq; subst this
          simp; intro hab; subst hab; exact hβ rfl
        · exact hew
    · obtain ⟨P, hP, hin, hpr, hen⟩ := flex_end G hFB hzB ht hzt β
      exact ⟨P, hP, inside_mono hBWs hin, hpr, hen⟩
  refine ⟨c', ⟨fun u hu v hv => ?_, fun z hz hzr => ?_, fun z hz hzx => ?_⟩⟩
  · -- internal connectivity
    have cross : ∀ u ∈ R, ∀ v ∈ B, ∃ P : G.Walk u v, P.IsPath ∧ Inside (W : Set V) P ∧ Proper c' P := by
      intro u hu v hv
      by_cases hvp : v = p
      · subst hvp
        obtain ⟨P, hP, hin, hpr, _⟩ := gl u hu (Walk.nil : G.Walk v v) Walk.IsPath.nil
          (inside_nil hpB) (proper_nil c') (by simp [stC])
        exact ⟨P, hP, hin, hpr⟩
      · obtain ⟨w, hw, hinw, hprw, hsw⟩ := flex_start G hFB hpB hv (Ne.symm hvp) α
        obtain ⟨P, hP, hin, hpr, _⟩ := gl u hu w hw hinw hprw hsw
        exact ⟨P, hP, hin, hpr⟩
    rcases hWRB u hu with huR | huB <;> rcases hWRB v hv with hvR | hvB
    · obtain ⟨P, hP, hin, hpr⟩ := hR'.pc u huR v hvR
      exact ⟨P, hP, inside_mono hRWs hin, hpr⟩
    · exact cross u huR v hvB
    · obtain ⟨P, hP, hin, hpr⟩ := cross v hvR u huB
      exact ⟨P.reverse, hP.reverse, inside_reverse hin, proper_reverse c' P hpr⟩
    · by_cases huv : u = v
      · subst huv; exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hu, proper_nil c'⟩
      · obtain ⟨P, hP, hin, _, hpr, _⟩ := hFB u huB v hvB huv true
        exact ⟨P, hP, inside_mono hBWs hin, hpr⟩
  · exact toT r hrB γ (by rw [hα]; cases γ <;> cases side r <;> cases side p <;> simp) z hz hzr
  · exact toT x hxB _ (by rw [hα]; cases γ <;> cases side r <;> cases side p <;> cases side x <;> simp)
      z hz hzx

end leg


/-! ## Structure of the max-cut subgraph -/
section struct
variable [Fintype V] [DecidableEq V] (G) [DecidableRel G.Adj]

theorem bd_nonempty_of_conn (hG : G.Connected) {S : Finset V} (hS : S.Nonempty)
    (hS' : S ≠ univ) : (bd G S).Nonempty := by
  obtain ⟨u, hu⟩ := hS
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h; push_neg at h; exact hS' (eq_univ_of_forall h)
  obtain ⟨p⟩ := hG.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (S : Set V) (by simpa using hu) (by simpa using hv)
  refine ⟨d.edge, ?_⟩
  simp only [bd, mem_filter, mem_sdiff, mem_univ, true_and]
  refine ⟨by simpa using d.adj, d.toProd.1, by simpa using hd1, d.toProd.2, by simpa using hd2, ?_⟩
  rfl

/-- bridge-side of the crossing subgraph -/
def BSide (side : V → Bool) (S : Finset V) : Prop :=
  S.Nonempty ∧ S ≠ univ ∧ (crossIn G side univ S).card = 1

variable {G}

theorem connIn_univ {side : V → Bool} (hG : G.Connected)
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card) :
    ConnIn G side univ := by
  intro S _ hS hS'
  have := (bd_nonempty_of_conn G hG hS hS').card_pos
  have := hmc S
  omega

theorem thin_of_bside {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card) {S : Finset V}
    (h : BSide G side S) : (bd G S).card ≤ 2 := by
  have := hmc S; rw [h.2.2] at this; omega

theorem bside_compl {side : V → Bool} {S : Finset V} (h : BSide G side S) :
    BSide G side (univ \ S) := by
  obtain ⟨hne, hu, hc⟩ := h
  refine ⟨?_, ?_, by rw [crossIn_compl G side (subset_univ S)]; exact hc⟩
  · by_contra h'; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h'
    exact hu (eq_univ_of_forall fun x => h' (mem_univ x))
  · intro h'; rw [Finset.sdiff_eq_self_iff_disjoint] at h'
    obtain ⟨x, hx⟩ := hne; exact disjoint_left.mp h' (mem_univ x) hx


theorem eq_of_cross {side : V → Bool} {Y : Finset V} {f : Sym2 V}
    (hY : crossIn G side univ Y = {f}) {a b : V} (ha : a ∈ Y) (hb : b ∉ Y)
    (hE : G.Adj a b) (hs : side a ≠ side b) : s(a, b) = f := by
  have : s(a, b) ∈ crossIn G side univ Y := by
    simp only [crossIn, mem_filter, mem_sdiff, mem_univ, true_and, mem_edgeFinset, mem_edgeSet]
    exact ⟨hE, a, ha, b, hb, rfl, hs⟩
  rw [hY] at this; exact mem_singleton.mp this

theorem eq_of_cross' {side : V → Bool} {Y : Finset V} {f : Sym2 V}
    (hY : crossIn G side univ Y = {f}) {a b : V} (ha : a ∉ Y) (hb : b ∈ Y)
    (hE : G.Adj a b) (hs : side a ≠ side b) : s(a, b) = f := by
  rw [Sym2.eq_swap]; exact eq_of_cross hY hb ha hE.symm (Ne.symm hs)

theorem exists_leave {side : V → Bool} (hc : ConnIn G side univ) {Q : Finset V}
    (hQ : Q.Nonempty) (hQ' : Q ≠ univ) :
    ∃ a ∈ Q, ∃ b, b ∉ Q ∧ G.Adj a b ∧ side a ≠ side b := by
  have := hc Q (subset_univ Q) hQ hQ'
  obtain ⟨e, he⟩ := card_pos.mp (by omega : 0 < (crossIn G side univ Q).card)
  simp only [crossIn, mem_filter, mem_sdiff, mem_univ, true_and] at he
  obtain ⟨hE, a, ha, b, hb, rfl, hs⟩ := he
  exact ⟨a, ha, b, hb, by simpa using hE, hs⟩

theorem ne_univ_of_not_mem {Q : Finset V} {v : V} (hv : v ∉ Q) : Q ≠ univ := by
  rintro rfl; exact hv (mem_univ v)

theorem bside_edge {side : V → Bool} {S : Finset V} (h : BSide G side S) :
    ∃ q ∈ S, ∃ p, p ∉ S ∧ G.Adj q p ∧ side q ≠ side p ∧
      crossIn G side univ S = {s(q, p)} := by
  obtain ⟨e, he⟩ := card_eq_one.mp h.2.2
  obtain ⟨q, hq, p, hp, rfl, hadj, hs⟩ := crossIn_single G he
  exact ⟨q, hq, p, (mem_sdiff.mp hp).2, hadj, hs, he⟩

theorem bside_of_far {side : V → Bool} {r : V} {T : Finset V}
    (h : FarSide G side univ r T) : BSide G side T :=
  ⟨h.2.1, ne_univ_of_not_mem h.2.2.1, h.2.2.2⟩

/-- bridge-sides do not cross -/
theorem noncross {side : V → Bool} (hc : ConnIn G side univ) {X Y : Finset V}
    (hX : BSide G side X) (hY : BSide G side Y)
    (h11 : (X ∩ Y).Nonempty) (h10 : (X \ Y).Nonempty) (h01 : (Y \ X).Nonempty)
    (h00 : (univ \ (X ∪ Y)).Nonempty) : False := by
  obtain ⟨x1, hx1, x2, hx2, hxa, hxs, hX1⟩ := bside_edge hX
  obtain ⟨y1, hy1, y2, hy2, hya, hys, hY1⟩ := bside_edge hY
  have key : ∀ a b, G.Adj a b → side a ≠ side b → ((a ∈ X ↔ b ∉ X) ∨ (a ∈ Y ↔ b ∉ Y)) →
      s(a, b) = s(x1, x2) ∨ s(a, b) = s(y1, y2) := by
    intro a b hab hs h
    rcases h with h | h
    · left
      by_cases ha : a ∈ X
      · exact eq_of_cross hX1 ha (h.mp ha) hab hs
      · exact eq_of_cross' hX1 ha (by by_contra hb; exact ha (h.mpr hb)) hab hs
    · right
      by_cases ha : a ∈ Y
      · exact eq_of_cross hY1 ha (h.mp ha) hab hs
      · exact eq_of_cross' hY1 ha (by by_contra hb; exact ha (h.mpr hb)) hab hs
  have pt : ∀ Q : Finset V, Q.Nonempty → Q ≠ univ →
      (∀ a b, a ∈ Q → b ∉ Q → (a ∈ X ↔ b ∉ X) ∨ (a ∈ Y ↔ b ∉ Y)) →
      x1 ∈ Q ∨ x2 ∈ Q ∨ y1 ∈ Q ∨ y2 ∈ Q := by
    intro Q hQ hQ' hsep
    obtain ⟨a, ha, b, hb, hab, hs⟩ := exists_leave hc hQ hQ'
    rcases key a b hab hs (hsep a b ha hb) with h | h
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inl (h1 ▸ ha)
      · exact Or.inr (Or.inl (h1 ▸ ha))
    · rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact Or.inr (Or.inr (Or.inl (h1 ▸ ha)))
      · exact Or.inr (Or.inr (Or.inr (h1 ▸ ha)))
  obtain ⟨v00, hv00⟩ := h00
  obtain ⟨v11, hv11⟩ := h11
  have nX : v00 ∉ X := fun h => (mem_sdiff.mp hv00).2 (mem_union_left _ h)
  have nY : v00 ∉ Y := fun h => (mem_sdiff.mp hv00).2 (mem_union_right _ h)
  have xX : v11 ∈ X := (mem_inter.mp hv11).1
  have p11 := pt (X ∩ Y) ⟨v11, hv11⟩ (ne_univ_of_not_mem (v := v00)
    (fun h => nX (mem_inter.mp h).1)) (by
      intro a b ha hb; rw [mem_inter] at ha hb
      by_cases h : b ∈ X
      · exact Or.inr (iff_of_true ha.2 (fun h' => hb ⟨h, h'⟩))
      · exact Or.inl (iff_of_true ha.1 h))
  have p10 := pt (X \ Y) h10 (ne_univ_of_not_mem (v := v00)
    (fun h => nX (mem_sdiff.mp h).1)) (by
      intro a b ha hb; rw [mem_sdiff] at ha hb
      by_cases h : b ∈ X
      · exact Or.inr (iff_of_false ha.2 (fun h' => h' (by by_contra h''; exact hb ⟨h, h''⟩)))
      · exact Or.inl (iff_of_true ha.1 h))
  have p01 := pt (Y \ X) h01 (ne_univ_of_not_mem (v := v00)
    (fun h => nY (mem_sdiff.mp h).1)) (by
      intro a b ha hb; rw [mem_sdiff] at ha hb
      by_cases h : b ∈ Y
      · exact Or.inl (iff_of_false ha.2 (fun h' => h' (by by_contra h''; exact hb ⟨h, h''⟩)))
      · exact Or.inr (iff_of_true ha.1 h))
  have p00 := pt (univ \ (X ∪ Y)) ⟨v00, hv00⟩ (ne_univ_of_not_mem (v := v11)
    (fun h => (mem_sdiff.mp h).2 (mem_union_left _ xX))) (by
      intro a b ha hb
      have ha1 : a ∉ X := fun h => (mem_sdiff.mp ha).2 (mem_union_left _ h)
      have ha2 : a ∉ Y := fun h => (mem_sdiff.mp ha).2 (mem_union_right _ h)
      have hb' : b ∈ X ∨ b ∈ Y := by
        by_contra h; push_neg at h
        exact hb (mem_sdiff.mpr ⟨mem_univ _, fun h' => (mem_union.mp h').elim h.1 h.2⟩)
      rcases hb' with h | h
      · exact Or.inl (iff_of_false ha1 (fun h' => h' h))
      · exact Or.inr (iff_of_false ha2 (fun h' => h' h)))
  have c1 : x1 = y1 → x2 = y2 → False := by
    intro e1 e2
    rcases p10 with h | h | h | h
    · exact (mem_sdiff.mp h).2 (e1 ▸ hy1)
    · exact hx2 (mem_sdiff.mp h).1
    · exact (mem_sdiff.mp h).2 hy1
    · exact hx2 (e2 ▸ (mem_sdiff.mp h).1)
  have c2 : x1 = y2 → x2 = y1 → False := by
    intro e1 e2
    rcases p11 with h | h | h | h
    · exact hy2 (e1 ▸ (mem_inter.mp h).2)
    · exact hx2 (mem_inter.mp h).1
    · exact hx2 (e2 ▸ (mem_inter.mp h).1)
    · exact hy2 (mem_inter.mp h).2
  have hA : (x1 ∈ Y ↔ x2 ∈ Y) := by
    by_contra hne
    have h : s(x1, x2) = s(y1, y2) := by
      by_cases h1 : x1 ∈ Y
      · exact eq_of_cross hY1 h1 (fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩) hxa hxs
      · exact eq_of_cross' hY1 h1
          (by by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩) hxa hxs
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact c1 h1 h2
    · exact c2 h1 h2
  have hB : (y1 ∈ X ↔ y2 ∈ X) := by
    by_contra hne
    have h : s(y1, y2) = s(x1, x2) := by
      by_cases h1 : y1 ∈ X
      · exact eq_of_cross hX1 h1 (fun h2 => hne ⟨fun _ => h2, fun _ => h1⟩) hya hys
      · exact eq_of_cross' hX1 h1
          (by by_contra h2; exact hne ⟨fun h => absurd h h1, fun h => absurd h h2⟩) hya hys
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact c1 h1.symm h2.symm
    · exact c2 h2.symm h1.symm
  by_cases a : x1 ∈ Y <;> by_cases b : y1 ∈ X
  · rcases p00 with h | h | h | h
    · exact (mem_sdiff.mp h).2 (mem_union_left _ hx1)
    · exact (mem_sdiff.mp h).2 (mem_union_right _ (hA.mp a))
    · exact (mem_sdiff.mp h).2 (mem_union_right _ hy1)
    · exact (mem_sdiff.mp h).2 (mem_union_left _ (hB.mp b))
  · rcases p10 with h | h | h | h
    · exact (mem_sdiff.mp h).2 a
    · exact hx2 (mem_sdiff.mp h).1
    · exact (mem_sdiff.mp h).2 hy1
    · exact b (hB.mpr (mem_sdiff.mp h).1)
  · rcases p01 with h | h | h | h
    · exact (mem_sdiff.mp h).2 hx1
    · exact a (hA.mpr (mem_sdiff.mp h).1)
    · exact (mem_sdiff.mp h).2 b
    · exact hy2 (mem_sdiff.mp h).1
  · rcases p11 with h | h | h | h
    · exact a (mem_inter.mp h).2
    · exact hx2 (mem_inter.mp h).1
    · exact b (mem_inter.mp h).1
    · exact hy2 (mem_inter.mp h).2

/-- three pairwise disjoint bridge-sides never cover everything -/
theorem not_cover {side : V → Bool} {S1 S2 S3 : Finset V} (h1 : BSide G side S1)
    (h2 : BSide G side S2) (h3 : BSide G side S3) (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3)
    (d23 : Disjoint S2 S3) : ∃ v, v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3 := by
  by_contra hcov
  push_neg at hcov
  obtain ⟨q1, hq1, p1, hp1, ha1, hs1, he1⟩ := bside_edge h1
  obtain ⟨q2, hq2, p2, hp2, ha2, hs2, he2⟩ := bside_edge h2
  obtain ⟨q3, hq3, p3, hp3, ha3, hs3, he3⟩ := bside_edge h3
  have n12 := disjoint_left.mp d12
  have n13 := disjoint_left.mp d13
  have n23 := disjoint_left.mp d23
  have n21 := disjoint_right.mp d12
  have n31 := disjoint_right.mp d13
  have n32 := disjoint_right.mp d23
  have c1 : p1 ∈ S2 ∨ p1 ∈ S3 := by
    by_contra h; push_neg at h; exact h.2 (hcov p1 hp1 h.1)
  have c2 : p2 ∈ S1 ∨ p2 ∈ S3 := by
    by_contra h; push_neg at h; exact h.2 (hcov p2 h.1 hp2)
  have c3 : p3 ∈ S1 ∨ p3 ∈ S2 := by
    by_contra h; push_neg at h; exact hp3 (hcov p3 h.1 h.2)
  -- every bridge leads into another bridge-side, and edges are identified
  rcases c1 with c1 | c1
  · have e12 : s(q1, p1) = s(q2, p2) := eq_of_cross' he2 (n12 hq1) c1 ha1 hs1
    rcases c3 with c3 | c3
    · have e := eq_of_cross' he1 (n31 hq3) c3 ha3 hs3
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact n13 (h ▸ hq1) hq3
      · exact n23 (h ▸ c1) hq3
    · have e := eq_of_cross' he2 (n32 hq3) c3 ha3 hs3
      rw [← e12] at e
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact n13 (h ▸ hq1) hq3
      · exact n23 (h ▸ c1) hq3
  · have e13 : s(q1, p1) = s(q3, p3) := eq_of_cross' he3 (n13 hq1) c1 ha1 hs1
    rcases c2 with c2 | c2
    · have e := eq_of_cross' he1 (n21 hq2) c2 ha2 hs2
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact n12 (h ▸ hq1) hq2
      · exact n32 (h ▸ c1) hq2
    · have e := eq_of_cross' he3 (n23 hq2) c2 ha2 hs2
      rw [← e13] at e
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨h, -⟩
      · exact n12 (h ▸ hq1) hq2
      · exact n32 (h ▸ c1) hq2

/-- if every root has two disjoint far sides, three disjoint bridge-sides exist -/
theorem three_disjoint {side : V → Bool} (hc : ConnIn G side univ) (v0 : V)
    (hall : ∀ r, ∃ T1 T2, FarSide G side univ r T1 ∧ FarSide G side univ r T2 ∧ Disjoint T1 T2) :
    ∃ S1 S2 S3, BSide G side S1 ∧ BSide G side S2 ∧ BSide G side S3 ∧ Disjoint S1 S2 ∧
      Disjoint S1 S3 ∧ Disjoint S2 S3 := by
  classical
  obtain ⟨A0, -, hA0, -, -⟩ := hall v0
  have hne : ((univ : Finset (Finset V)).filter (BSide G side)).Nonempty :=
    ⟨A0, mem_filter.mpr ⟨mem_univ _, bside_of_far hA0⟩⟩
  obtain ⟨S, hSmem, hSmin⟩ := exists_min_image _ card hne
  have hS : BSide G side S := (mem_filter.mp hSmem).2
  obtain ⟨r, hr⟩ := hS.1
  obtain ⟨T1, T2, hT1, hT2, hd⟩ := hall r
  have small : ∀ T, FarSide G side univ r T → T ⊆ S → False := by
    intro T hT hsub
    have hlt : T.card < S.card := card_lt_card ⟨hsub, fun h => hT.2.2.1 (h hr)⟩
    have := hSmin T (mem_filter.mpr ⟨mem_univ _, bside_of_far hT⟩)
    omega
  have aux : ∀ A B, FarSide G side univ r A → FarSide G side univ r B → Disjoint A B →
      Disjoint A S := by
    intro A B hA hB hAB
    by_contra hns
    rw [not_disjoint_iff_nonempty_inter] at hns
    by_cases h1 : (A \ S).Nonempty
    · by_cases h2 : (univ \ (A ∪ S)).Nonempty
      · exact noncross hc (bside_of_far hA) hS hns h1 ⟨r, mem_sdiff.mpr ⟨hr, hA.2.2.1⟩⟩ h2
      · rw [not_nonempty_iff_eq_empty] at h2
        apply small B hB
        intro x hx
        have hxA : x ∉ A := disjoint_right.mp hAB hx
        by_contra hxS
        have : x ∈ univ \ (A ∪ S) := by simp [hxA, hxS]
        rw [h2] at this; simp at this
    · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h1
      exact small A hA h1
  exact ⟨T1, T2, S, bside_of_far hT1, bside_of_far hT2, hS, hd, aux T1 T2 hT1 hT2 hd,
    aux T2 T1 hT2 hT1 hd.symm⟩

end struct

/-! ## Routing through three legs -/
section route
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- a properly coloured path from `u` to `v` -/
def GP (c : Sym2 V → Bool) (u v : V) : Prop := ∃ p : G.Walk u v, p.IsPath ∧ Proper c p

theorem gp_symm {c : Sym2 V → Bool} {u v : V} (h : GP (G := G) c u v) : GP (G := G) c v u := by
  obtain ⟨p, hp, hpr⟩ := h
  exact ⟨p.reverse, hp.reverse, proper_reverse c p hpr⟩

theorem stC_append_cons (c : Sym2 V → Bool) {z q p w : V} (P1 : G.Walk z q) (hadj : G.Adj q p)
    (P3 : G.Walk p w) :
    stC c (P1.append (Walk.cons hadj P3)) = if P1.Nil then some (c s(q, p)) else stC c P1 := by
  cases P1 with
  | nil => simp [stC]
  | cons h P => simp [stC, Walk.cons_append]

/-- join two paths in disjoint regions through an edge -/
theorem door {c : Sym2 V → Bool} {A B : Finset V} (hd : Disjoint A B) {z a b v : V}
    (P1 : G.Walk z a) (h : G.Adj a b) (P3 : G.Walk b v) (h1 : P1.IsPath) (h3 : P3.IsPath)
    (i1 : Inside (A : Set V) P1) (i3 : Inside (B : Set V) P3) (pr1 : Proper c P1)
    (pr3 : Proper c P3) (e1 : enC c P1 ≠ some (c s(a, b))) (s3 : stC c P3 ≠ some (c s(a, b))) :
    ∃ p : G.Walk z v, p.IsPath ∧ Inside ((A ∪ B : Finset V) : Set V) p ∧ Proper c p ∧
      stC c p = (if P1.Nil then some (c s(a, b)) else stC c P1) := by
  obtain ⟨hp, hpr⟩ := glue P1 h P3 h1 h3 i1 i3 (by simpa using hd) pr1 pr3 e1 s3
  refine ⟨_, hp, ?_, hpr, stC_append_cons c P1 h P3⟩
  intro x hx
  rw [Walk.mem_support_append_iff] at hx
  rcases hx with hx | hx
  · simp only [coe_union, Set.mem_union]; exact Or.inl (i1 x hx)
  · rw [Walk.support_cons, List.mem_cons] at hx
    simp only [coe_union, Set.mem_union]
    rcases hx with hx | hx
    · rw [hx]; exact Or.inl (i1 _ (Walk.end_mem_support P1))
    · exact Or.inr (i3 x hx)

theorem transit' {side : V → Bool} {c : Sym2 V → Bool} {W : Finset V} (hF : Flex G side c W)
    {b b' : V} (hb : b ∈ W) (hb' : b' ∈ W) {α β : Bool}
    (h : xor α (side b) ≠ xor β (side b')) :
    ∃ w : G.Walk b b', w.IsPath ∧ Inside (W : Set V) w ∧ Proper c w ∧ enC c w ≠ some β ∧
      (if w.Nil then some β else stC c w) ≠ some α := by
  rcases transit G hF hb hb' h with ⟨rfl, hab⟩ | ⟨w, hw, hin, hpr, hst, hen⟩
  · refine ⟨Walk.nil, Walk.IsPath.nil, inside_nil hb, proper_nil c, by simp [enC], ?_⟩
    simp only [Walk.nil_nil, if_true]
    intro h'; exact hab (Option.some.inj h').symm
  · refine ⟨w, hw, hin, hpr, hen, ?_⟩
    split_ifs with hn
    · have := hn.eq; subst this
      intro h'; apply h; rw [Option.some.inj h']
    · exact hst

theorem leg_to_C {side : V → Bool} {c : Sym2 V → Bool} {S C : Finset V} (hd : Disjoint S C)
    (hF : Flex G side c C) {q p : V} (hp : p ∈ C) (hadj : G.Adj q p)
    (hR : ∀ z ∈ S, ∃ P : G.Walk z q, P.IsPath ∧ Inside (S : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q, p))) :
    ∀ u ∈ S, ∀ v ∈ C, GP (G := G) c u v := by
  intro u hu v hv
  obtain ⟨P1, h1, i1, pr1, e1⟩ := hR u hu
  have : ∃ P3 : G.Walk p v, P3.IsPath ∧ Inside (C : Set V) P3 ∧ Proper c P3 ∧
      stC c P3 ≠ some (c s(q, p)) := by
    by_cases hpv : p = v
    · subst hpv
      exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hp, proper_nil c, by simp [stC]⟩
    · exact flex_start G hF hp hv hpv _
  obtain ⟨P3, h3, i3, pr3, s3⟩ := this
  obtain ⟨w, hw, -, hwp, -⟩ := door hd P1 hadj P3 h1 h3 i1 i3 pr1 pr3 e1 s3
  exact ⟨w, hw, hwp⟩

theorem rev_path {c : Sym2 V → Bool} {S : Finset V} {a v : V} {β : Bool}
    (h : ∃ P : G.Walk v a, P.IsPath ∧ Inside (S : Set V) P ∧ Proper c P ∧ enC c P ≠ some β) :
    ∃ P : G.Walk a v, P.IsPath ∧ Inside (S : Set V) P ∧ Proper c P ∧ stC c P ≠ some β := by
  obtain ⟨P, hP, hin, hpr, he⟩ := h
  exact ⟨P.reverse, hP.reverse, inside_reverse hin, proper_reverse c P hpr,
    by rw [stC_reverse]; exact he⟩

theorem via_C {side : V → Bool} {c : Sym2 V → Bool} {A B C : Finset V} (hAC : Disjoint A C)
    (hAB : Disjoint A B) (hCB : Disjoint C B) (hF : Flex G side c C)
    {a b b' a' : V} (hab : G.Adj a b) (hb : b ∈ C) (hb' : b' ∈ C) (ha'b' : G.Adj a' b')
    (hψ : xor (c s(a, b)) (side b) ≠ xor (c s(a', b')) (side b'))
    (hP1 : ∀ z ∈ A, ∃ P : G.Walk z a, P.IsPath ∧ Inside (A : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(a, b)))
    (hP3 : ∀ v ∈ B, ∃ P : G.Walk v a', P.IsPath ∧ Inside (B : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(a', b'))) :
    ∀ u ∈ A, ∀ v ∈ B, GP (G := G) c u v := by
  intro u hu v hv
  obtain ⟨P1, h1, i1, pr1, e1⟩ := hP1 u hu
  obtain ⟨P3, h3, i3, pr3, s3⟩ := rev_path (hP3 v hv)
  obtain ⟨w, hw, iw, prw, ew, sw⟩ := transit' hF hb hb' hψ
  have hsw : s(b', a') = s(a', b') := Sym2.eq_swap
  obtain ⟨Q, hQ, iQ, prQ, sQ⟩ := door hCB w ha'b'.symm P3 hw h3 iw i3 prw pr3
    (by rw [hsw]; exact ew) (by rw [hsw]; exact s3)
  have hd2 : Disjoint A (C ∪ B) := disjoint_union_right.mpr ⟨hAC, hAB⟩
  obtain ⟨p, hp, -, hpr, -⟩ := door hd2 P1 hab Q h1 hQ i1 iQ pr1 prQ e1
    (by rw [sQ, hsw]; exact sw)
  exact ⟨p, hp, hpr⟩

theorem direct {c : Sym2 V → Bool} {A B : Finset V} (hAB : Disjoint A B) {a b : V}
    (hab : G.Adj a b)
    (hP1 : ∀ z ∈ A, ∃ P : G.Walk z a, P.IsPath ∧ Inside (A : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(a, b)))
    (hP3 : ∀ v ∈ B, ∃ P : G.Walk v b, P.IsPath ∧ Inside (B : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(a, b))) :
    ∀ u ∈ A, ∀ v ∈ B, GP (G := G) c u v := by
  intro u hu v hv
  obtain ⟨P1, h1, i1, pr1, e1⟩ := hP1 u hu
  obtain ⟨P3, h3, i3, pr3, s3⟩ := rev_path (hP3 v hv)
  obtain ⟨p, hp, -, hpr, -⟩ := door hAB P1 hab P3 h1 h3 i1 i3 pr1 pr3 e1 s3
  exact ⟨p, hp, hpr⟩

theorem in_C {side : V → Bool} {c : Sym2 V → Bool} {C : Finset V} (hF : Flex G side c C) :
    ∀ u ∈ C, ∀ v ∈ C, GP (G := G) c u v := by
  intro u hu v hv
  by_cases h : u = v
  · subst h; exact ⟨Walk.nil, Walk.IsPath.nil, proper_nil c⟩
  · obtain ⟨p, hp, -, -, hpr, -⟩ := hF u hu v hv h true
    exact ⟨p, hp, hpr⟩

/-- assembling all pairs from the per-region facts -/
theorem assemble_all {c : Sym2 V → Bool} {C S1 S2 S3 : Finset V}
    (cover : ∀ v, v ∈ C ∨ v ∈ S1 ∨ v ∈ S2 ∨ v ∈ S3)
    (hCC : ∀ u ∈ C, ∀ v ∈ C, GP (G := G) c u v)
    (h11 : ∀ u ∈ S1, ∀ v ∈ S1, GP (G := G) c u v)
    (h22 : ∀ u ∈ S2, ∀ v ∈ S2, GP (G := G) c u v)
    (h33 : ∀ u ∈ S3, ∀ v ∈ S3, GP (G := G) c u v)
    (h1C : ∀ u ∈ S1, ∀ v ∈ C, GP (G := G) c u v)
    (h2C : ∀ u ∈ S2, ∀ v ∈ C, GP (G := G) c u v)
    (h3C : ∀ u ∈ S3, ∀ v ∈ C, GP (G := G) c u v)
    (h12 : ∀ u ∈ S1, ∀ v ∈ S2, GP (G := G) c u v)
    (h13 : ∀ u ∈ S1, ∀ v ∈ S3, GP (G := G) c u v)
    (h23 : ∀ u ∈ S2, ∀ v ∈ S3, GP (G := G) c u v) :
    ∀ u v, GP (G := G) c u v := by
  intro u v
  rcases cover u with hu | hu | hu | hu <;> rcases cover v with hv | hv | hv | hv
  · exact hCC u hu v hv
  · exact gp_symm (h1C v hv u hu)
  · exact gp_symm (h2C v hv u hu)
  · exact gp_symm (h3C v hv u hu)
  · exact h1C u hu v hv
  · exact h11 u hu v hv
  · exact h12 u hu v hv
  · exact h13 u hu v hv
  · exact h2C u hu v hv
  · exact gp_symm (h12 v hv u hu)
  · exact h22 u hu v hv
  · exact h23 u hu v hv
  · exact h3C u hu v hv
  · exact gp_symm (h13 v hv u hu)
  · exact gp_symm (h23 v hv u hu)
  · exact h33 u hu v hv

theorem route_fC {side : V → Bool} {c : Sym2 V → Bool} {C S1 S2 S3 : Finset V}
    (cover : ∀ v, v ∈ C ∨ v ∈ S1 ∨ v ∈ S2 ∨ v ∈ S3)
    (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (d1C : Disjoint S1 C) (d2C : Disjoint S2 C) (d3C : Disjoint S3 C)
    (hF : Flex G side c C) {q1 p1 q2 p2 q3 p3 x y : V}
    (hp1 : p1 ∈ C) (hp2 : p2 ∈ C) (hp3 : p3 ∈ C)
    (a1 : G.Adj q1 p1) (a2 : G.Adj q2 p2) (a3 : G.Adj q3 p3) (hy : y ∈ C) (af : G.Adj x y)
    (R1 : ∀ z ∈ S1, ∃ P : G.Walk z q1, P.IsPath ∧ Inside (S1 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q1, p1)))
    (R2 : ∀ z ∈ S2, ∃ P : G.Walk z q2, P.IsPath ∧ Inside (S2 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q2, p2)))
    (R3 : ∀ z ∈ S3, ∃ P : G.Walk z q3, P.IsPath ∧ Inside (S3 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q3, p3)))
    (X1 : ∀ z ∈ S1, ∃ P : G.Walk z x, P.IsPath ∧ Inside (S1 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(x, y)))
    (pc1 : ∀ u ∈ S1, ∀ v ∈ S1, GP (G := G) c u v)
    (pc2 : ∀ u ∈ S2, ∀ v ∈ S2, GP (G := G) c u v)
    (pc3 : ∀ u ∈ S3, ∀ v ∈ S3, GP (G := G) c u v)
    (ψ23 : xor (c s(q2, p2)) (side p2) ≠ xor (c s(q3, p3)) (side p3))
    (ψ12 : xor (c s(q1, p1)) (side p1) ≠ xor (c s(q2, p2)) (side p2) ∨
      xor (c s(x, y)) (side y) ≠ xor (c s(q2, p2)) (side p2))
    (ψ13 : xor (c s(q1, p1)) (side p1) ≠ xor (c s(q3, p3)) (side p3) ∨
      xor (c s(x, y)) (side y) ≠ xor (c s(q3, p3)) (side p3)) :
    ∀ u v, GP (G := G) c u v := by
  refine assemble_all cover (in_C hF) pc1 pc2 pc3 (leg_to_C d1C hF hp1 a1 R1)
    (leg_to_C d2C hF hp2 a2 R2) (leg_to_C d3C hF hp3 a3 R3) ?_ ?_
    (via_C d2C d23 d3C.symm hF a2 hp2 hp3 a3 ψ23 R2 R3)
  · rcases ψ12 with h | h
    · exact via_C d1C d12 d2C.symm hF a1 hp1 hp2 a2 h R1 R2
    · exact via_C d1C d12 d2C.symm hF af hy hp2 a2 h X1 R2
  · rcases ψ13 with h | h
    · exact via_C d1C d13 d3C.symm hF a1 hp1 hp3 a3 h R1 R3
    · exact via_C d1C d13 d3C.symm hF af hy hp3 a3 h X1 R3

theorem route_fS {side : V → Bool} {c : Sym2 V → Bool} {C S1 S2 S3 : Finset V}
    (cover : ∀ v, v ∈ C ∨ v ∈ S1 ∨ v ∈ S2 ∨ v ∈ S3)
    (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (d1C : Disjoint S1 C) (d2C : Disjoint S2 C) (d3C : Disjoint S3 C)
    (hF : Flex G side c C) {q1 p1 q2 p2 q3 p3 x y : V}
    (hp1 : p1 ∈ C) (hp2 : p2 ∈ C) (hp3 : p3 ∈ C)
    (a1 : G.Adj q1 p1) (a2 : G.Adj q2 p2) (a3 : G.Adj q3 p3) (af : G.Adj x y)
    (R1 : ∀ z ∈ S1, ∃ P : G.Walk z q1, P.IsPath ∧ Inside (S1 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q1, p1)))
    (R2 : ∀ z ∈ S2, ∃ P : G.Walk z q2, P.IsPath ∧ Inside (S2 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q2, p2)))
    (R3 : ∀ z ∈ S3, ∃ P : G.Walk z q3, P.IsPath ∧ Inside (S3 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(q3, p3)))
    (X1 : ∀ z ∈ S1, ∃ P : G.Walk z x, P.IsPath ∧ Inside (S1 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(x, y)))
    (Y2 : ∀ z ∈ S2, ∃ P : G.Walk z y, P.IsPath ∧ Inside (S2 : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (c s(x, y)))
    (pc1 : ∀ u ∈ S1, ∀ v ∈ S1, GP (G := G) c u v)
    (pc2 : ∀ u ∈ S2, ∀ v ∈ S2, GP (G := G) c u v)
    (pc3 : ∀ u ∈ S3, ∀ v ∈ S3, GP (G := G) c u v)
    (ψ13 : xor (c s(q1, p1)) (side p1) ≠ xor (c s(q3, p3)) (side p3))
    (ψ23 : xor (c s(q2, p2)) (side p2) ≠ xor (c s(q3, p3)) (side p3)) :
    ∀ u v, GP (G := G) c u v :=
  assemble_all cover (in_C hF) pc1 pc2 pc3 (leg_to_C d1C hF hp1 a1 R1)
    (leg_to_C d2C hF hp2 a2 R2) (leg_to_C d3C hF hp3 a3 R3) (direct d12 af X1 Y2)
    (via_C d1C d13 d3C.symm hF a1 hp1 hp3 a3 ψ13 R1 R3)
    (via_C d2C d23 d3C.symm hF a2 hp2 hp3 a3 ψ23 R2 R3)

end route

/-! ## The combined colouring -/
section colour
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- the edge has both ends in `S` -/
def InS (S : Finset V) (e : Sym2 V) : Prop := ∀ a ∈ e, a ∈ S

theorem inS_mk {S : Finset V} {a b : V} : InS S s(a, b) ↔ a ∈ S ∧ b ∈ S := by
  simp [InS]

theorem not_inS {S T : Finset V} {e : Sym2 V} (h : InS S e) (hd : Disjoint S T) :
    ¬ InS T e := by
  induction e using Sym2.ind with
  | h a b =>
    rw [inS_mk] at h ⊢
    intro h'; exact disjoint_left.mp hd h.1 h'.1

open Classical in
/-- glue colourings of the regions and of the connecting edges -/
noncomputable def comb (S1 S2 S3 C : Finset V) (c1 c2 c3 cC : Sym2 V → Bool)
    (e1 e2 e3 : Sym2 V) (g1 g2 g3 φ : Bool) (e : Sym2 V) : Bool :=
  if InS S1 e then c1 e else if InS S2 e then c2 e else if InS S3 e then c3 e else
  if InS C e then cC e else if e = e1 then g1 else if e = e2 then g2 else if e = e3 then g3
  else φ

theorem legOK_transfer {side : V → Bool} {c ci : Sym2 V → Bool} {S : Finset V} {r x : V}
    {γ : Bool} (hag : ∀ e, InS S e → c e = ci e) (hr : r ∈ S) (hL : LegOK G side ci S r x γ) :
    (∀ u ∈ S, ∀ v ∈ S, GP (G := G) c u v) ∧
    (∀ z ∈ S, ∃ P : G.Walk z r, P.IsPath ∧ Inside (S : Set V) P ∧ Proper c P ∧
      enC c P ≠ some γ) ∧
    (∀ z ∈ S, x ∈ S → ∃ P : G.Walk z x, P.IsPath ∧ Inside (S : Set V) P ∧ Proper c P ∧
      enC c P ≠ some (xor γ (xor (side r) (side x)))) := by
  have tr : ∀ {u v : V} (P : G.Walk u v), Inside (S : Set V) P →
      (Proper c P ↔ Proper ci P) ∧ enC c P = enC ci P := by
    intro u v P hin
    have h : ∀ e ∈ P.edges, c e = ci e := fun e he =>
      hag e (fun a ha => by simpa using edge_inside hin e he a ha)
    exact ⟨proper_congr P h, enC_congr P h⟩
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv
    obtain ⟨P, hP, hin, hpr⟩ := hL.pc u hu v hv
    exact ⟨P, hP, (tr P hin).1.mpr hpr⟩
  · intro z hz
    by_cases hzr : z = r
    · subst hzr; exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hz, proper_nil c, by simp [enC]⟩
    · obtain ⟨P, hP, hin, hpr, he⟩ := hL.root z hz hzr
      exact ⟨P, hP, hin, (tr P hin).1.mpr hpr, by rw [(tr P hin).2]; exact he⟩
  · intro z hz hx
    by_cases hzx : z = x
    · subst hzx; exact ⟨Walk.nil, Walk.IsPath.nil, inside_nil hz, proper_nil c, by simp [enC]⟩
    · obtain ⟨P, hP, hin, hpr, he⟩ := hL.pt z hz hzx
      exact ⟨P, hP, hin, (tr P hin).1.mpr hpr, by rw [(tr P hin).2]; exact he⟩

theorem flex_transfer {side : V → Bool} {c cC : Sym2 V → Bool} {C : Finset V}
    (hag : ∀ e, InS C e → c e = cC e) (hF : Flex G side cC C) : Flex G side c C := by
  intro u hu v hv huv σ
  obtain ⟨P, hP, hin, hx, hpr, hst⟩ := hF u hu v hv huv σ
  have h : ∀ e ∈ P.edges, c e = cC e := fun e he =>
    hag e (fun a ha => by simpa using edge_inside hin e he a ha)
  exact ⟨P, hP, hin, hx, (proper_congr P h).mpr hpr, by rw [stC_congr P h]; exact hst⟩

theorem sym2_ne_of_side {side : V → Bool} {x y q p : V} (hxy : side x = side y)
    (hqp : side q ≠ side p) : s(x, y) ≠ s(q, p) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hxy; exact hqp hxy
  · rw [h1, h2] at hxy; exact hqp hxy.symm

theorem sym2_ne_of_mem {S T U : Finset V} {a b c d : V} (ha : a ∈ S) (hc : c ∈ T)
    (hd : d ∈ U) (hST : Disjoint S T) (hSU : Disjoint S U) : s(a, b) ≠ s(c, d) := by
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1] at ha; exact disjoint_left.mp hST ha hc
  · rw [h1] at ha; exact disjoint_left.mp hSU ha hd

/-- colouring for the leg configuration -/
theorem caseB_colour {side : V → Bool} {C S1 S2 S3 : Finset V}
    (cover : ∀ v, v ∈ C ∨ v ∈ S1 ∨ v ∈ S2 ∨ v ∈ S3)
    (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (d1C : Disjoint S1 C) (d2C : Disjoint S2 C) (d3C : Disjoint S3 C)
    {q1 p1 q2 p2 q3 p3 x y x2 : V}
    (hq1 : q1 ∈ S1) (hq2 : q2 ∈ S2) (hq3 : q3 ∈ S3)
    (hp1 : p1 ∈ C) (hp2 : p2 ∈ C) (hp3 : p3 ∈ C)
    (a1 : G.Adj q1 p1) (a2 : G.Adj q2 p2) (a3 : G.Adj q3 p3)
    (s1 : side q1 ≠ side p1) (s2 : side q2 ≠ side p2) (s3 : side q3 ≠ side p3)
    (hx : x ∈ S1) (af : G.Adj x y) (sf : side x = side y)
    (hFC : ∃ c, Flex G side c C)
    (hL1 : ∀ γ, ∃ c, LegOK G side c S1 q1 x γ)
    (hL2 : ∀ γ, ∃ c, LegOK G side c S2 q2 x2 γ)
    (hL3 : ∀ γ, ∃ c, LegOK G side c S3 q3 q3 γ)
    (hy : y ∈ C ∨ (y ∈ S2 ∧ x2 = y)) :
    ∃ c : Sym2 V → Bool, ∀ u v, GP (G := G) c u v := by
  classical
  obtain ⟨cC, hcC⟩ := hFC
  have n1C := disjoint_left.mp d1C
  have n2C := disjoint_left.mp d2C
  have n3C := disjoint_left.mp d3C
  have n12 := disjoint_left.mp d12
  have n13 := disjoint_left.mp d13
  have n23 := disjoint_left.mp d23
  -- generic evaluation of the combined colouring
  have key : ∀ (c1 c2 c3 : Sym2 V → Bool) (g1 g2 g3 φ : Bool),
      let c := comb S1 S2 S3 C c1 c2 c3 cC s(q1, p1) s(q2, p2) s(q3, p3) g1 g2 g3 φ
      (∀ e, InS S1 e → c e = c1 e) ∧ (∀ e, InS S2 e → c e = c2 e) ∧
      (∀ e, InS S3 e → c e = c3 e) ∧ (∀ e, InS C e → c e = cC e) ∧
      c s(q1, p1) = g1 ∧ c s(q2, p2) = g2 ∧ c s(q3, p3) = g3 ∧
      ((¬ InS S1 s(x, y) ∧ ¬ InS S2 s(x, y)) → c s(x, y) = φ) := by
    intro c1 c2 c3 g1 g2 g3 φ c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e h; simp only [c, comb, if_pos h]
    · intro e h; simp only [c, comb, if_neg (not_inS h d12.symm), if_pos h]
    · intro e h
      simp only [c, comb, if_neg (not_inS h d13.symm), if_neg (not_inS h d23.symm), if_pos h]
    · intro e h
      simp only [c, comb, if_neg (not_inS h d1C.symm), if_neg (not_inS h d2C.symm),
        if_neg (not_inS h d3C.symm), if_pos h]
    · have h1 : ¬ InS S1 s(q1, p1) := fun h => n1C (inS_mk.mp h).2 hp1
      have h2 : ¬ InS S2 s(q1, p1) := fun h => n12 hq1 (inS_mk.mp h).1
      have h3 : ¬ InS S3 s(q1, p1) := fun h => n13 hq1 (inS_mk.mp h).1
      have h4 : ¬ InS C s(q1, p1) := fun h => n1C hq1 (inS_mk.mp h).1
      simp only [c, comb, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_true]
    · have h1 : ¬ InS S1 s(q2, p2) := fun h => n12 (inS_mk.mp h).1 hq2
      have h2 : ¬ InS S2 s(q2, p2) := fun h => n2C (inS_mk.mp h).2 hp2
      have h3 : ¬ InS S3 s(q2, p2) := fun h => n23 hq2 (inS_mk.mp h).1
      have h4 : ¬ InS C s(q2, p2) := fun h => n2C hq2 (inS_mk.mp h).1
      have h5 : s(q2, p2) ≠ s(q1, p1) := sym2_ne_of_mem hq2 hq1 hp1 d12.symm d2C
      simp only [c, comb, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_true]
    · have h1 : ¬ InS S1 s(q3, p3) := fun h => n13 (inS_mk.mp h).1 hq3
      have h2 : ¬ InS S2 s(q3, p3) := fun h => n23 (inS_mk.mp h).1 hq3
      have h3 : ¬ InS S3 s(q3, p3) := fun h => n3C (inS_mk.mp h).2 hp3
      have h4 : ¬ InS C s(q3, p3) := fun h => n3C hq3 (inS_mk.mp h).1
      have h5 : s(q3, p3) ≠ s(q1, p1) := sym2_ne_of_mem hq3 hq1 hp1 d13.symm d3C
      have h6 : s(q3, p3) ≠ s(q2, p2) := sym2_ne_of_mem hq3 hq2 hp2 d23.symm d3C
      simp only [c, comb, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6,
        if_true]
    · rintro ⟨h1, h2⟩
      have h3 : ¬ InS S3 s(x, y) := fun h => n13 hx (inS_mk.mp h).1
      have h4 : ¬ InS C s(x, y) := fun h => n1C hx (inS_mk.mp h).1
      simp only [c, comb, if_neg h1, if_neg h2, if_neg h3, if_neg h4,
        if_neg (sym2_ne_of_side sf s1), if_neg (sym2_ne_of_side sf s2),
        if_neg (sym2_ne_of_side sf s3)]
  have hxS2 : ¬ InS S2 s(x, y) := fun h => n12 hx (inS_mk.mp h).1
  rcases hy with hyC | ⟨hyS, hx2⟩
  · -- the extra edge ends in the core
    have hxS1 : ¬ InS S1 s(x, y) := fun h => n1C (inS_mk.mp h).2 hyC
    obtain ⟨c1, hc1⟩ := hL1 false
    obtain ⟨c2, hc2⟩ := hL2 false
    obtain ⟨c3, hc3⟩ := hL3 (xor (!(xor false (side p2))) (side p3))
    obtain ⟨k1, k2, k3, kC, v1, v2, v3, vf⟩ := key c1 c2 c3 false false
      (xor (!(xor false (side p2))) (side p3)) (xor false (xor (side q1) (side x)))
    have vf' := vf ⟨hxS1, hxS2⟩
    obtain ⟨pc1, R1, X1⟩ := legOK_transfer k1 hq1 hc1
    obtain ⟨pc2, R2, -⟩ := legOK_transfer k2 hq2 hc2
    obtain ⟨pc3, R3, -⟩ := legOK_transfer k3 hq3 hc3
    refine ⟨_, route_fC cover d12 d13 d23 d1C d2C d3C (flex_transfer kC hcC) hp1 hp2 hp3
      a1 a2 a3 hyC af (by rw [v1]; exact R1) (by rw [v2]; exact R2) (by rw [v3]; exact R3)
      (fun z hz => by rw [vf']; exact X1 z hz hx) pc1 pc2 pc3 ?_ ?_ ?_⟩
    · rw [v2, v3]; cases side p2 <;> cases side p3 <;> decide
    · rw [v1, v2, vf']
      revert s1 sf
      cases side q1 <;> cases side p1 <;> cases side x <;> cases side y <;> cases side p2 <;>
        decide
    · rw [v1, v3, vf']
      revert s1 sf
      cases side q1 <;> cases side p1 <;> cases side x <;> cases side y <;> cases side p2 <;>
        cases side p3 <;> decide
  · -- the extra edge joins two legs
    have hxS1 : ¬ InS S1 s(x, y) := fun h => n12 (inS_mk.mp h).2 hyS
    obtain ⟨c1, hc1⟩ := hL1 false
    obtain ⟨c2, hc2⟩ := hL2 (xor (xor false (xor (side q1) (side x))) (xor (side q2) (side y)))
    rw [hx2] at hc2
    obtain ⟨c3, hc3⟩ := hL3 (xor (!(xor false (side p1))) (side p3))
    obtain ⟨k1, k2, k3, kC, v1, v2, v3, vf⟩ := key c1 c2 c3 false
      (xor (xor false (xor (side q1) (side x))) (xor (side q2) (side y)))
      (xor (!(xor false (side p1))) (side p3)) (xor false (xor (side q1) (side x)))
    have vf' := vf ⟨hxS1, hxS2⟩
    obtain ⟨pc1, R1, X1⟩ := legOK_transfer k1 hq1 hc1
    obtain ⟨pc2, R2, Y2⟩ := legOK_transfer k2 hq2 hc2
    obtain ⟨pc3, R3, -⟩ := legOK_transfer k3 hq3 hc3
    refine ⟨_, route_fS cover d12 d13 d23 d1C d2C d3C (flex_transfer kC hcC) hp1 hp2 hp3
      a1 a2 a3 af (by rw [v1]; exact R1) (by rw [v2]; exact R2) (by rw [v3]; exact R3)
      (fun z hz => by rw [vf']; exact X1 z hz hx)
      (fun z hz => by
        rw [vf']
        have := Y2 z hz hyS
        have e : xor (xor (xor false (xor (side q1) (side x))) (xor (side q2) (side y)))
            (xor (side q2) (side y)) = xor false (xor (side q1) (side x)) := by
          cases side q1 <;> cases side x <;> cases side q2 <;> cases side y <;> decide
        rw [e] at this; exact this) pc1 pc2 pc3 ?_ ?_⟩
    · rw [v1, v3]; cases side p1 <;> cases side p3 <;> decide
    · rw [v2, v3]
      revert s1 s2 sf
      cases side q1 <;> cases side p1 <;> cases side x <;> cases side y <;> cases side q2 <;>
        cases side p2 <;> cases side p3 <;> decide

end colour

/-! ## Structure of the three-leg case -/
section legs
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem K4' (hδ : 3 ≤ G.minDegree)
    (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {A B D E : Finset V} (dAB : Disjoint A B) (dAD : Disjoint A D) (dAE : Disjoint A E)
    (dBD : Disjoint B D) (dBE : Disjoint B E) (dDE : Disjoint D E)
    (nA : A.Nonempty) (nB : B.Nonempty) (nD : D.Nonempty) (nE : E.Nonempty)
    (bA : (bd G A).card ≤ 2) (bB : (bd G B).card ≤ 2) (bD : (bd G D).card ≤ 2)
    (bE : (bd G E).card ≤ 2) {w : V} (wA : w ∉ A) (wB : w ∉ B) (wD : w ∉ D) (wE : w ∉ E) :
    False := by
  have dBA := dAB.symm; have dDA := dAD.symm; have dEA := dAE.symm
  have dDB := dBD.symm; have dEB := dBE.symm; have dED := dDE.symm
  refine count_K4 G hδ hE ![A, B, D, E] ?_ ?_ ?_ ⟨w, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> assumption
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa

theorem K3' (hδ : 3 ≤ G.minDegree)
    (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {A B D : Finset V} (dAB : Disjoint A B) (dAD : Disjoint A D) (dBD : Disjoint B D)
    (nA : A.Nonempty) (nB : B.Nonempty) (nD : D.Nonempty)
    (bA : (bd G A).card ≤ 1) (bB : (bd G B).card ≤ 1) (bD : (bd G D).card ≤ 1)
    {w : V} (wA : w ∉ A) (wB : w ∉ B) (wD : w ∉ D) : False := by
  have dBA := dAB.symm; have dDA := dAD.symm; have dDB := dBD.symm
  refine count_K3 G hδ hE ![A, B, D] ?_ ?_ ?_ ⟨w, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> assumption
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa
  · intro i; fin_cases i <;> simpa

theorem leg_restrict {side : V → Bool} {S T : Finset V} {q p : V} (hp : p ∉ S)
    (he : crossIn G side univ S = {s(q, p)}) (hT : T ⊆ S) (hqT : q ∉ T) :
    crossIn G side univ T = crossIn G side S T :=
  crossIn_restrict G side (subset_univ S) hT (fun x hx y hy hE hs => by
    have := eq_of_cross he (hT hx) (mem_sdiff.mp hy).2 (by simpa using hE) hs
    rcases Sym2.eq_iff.mp this with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hqT (h1 ▸ hx)
    · exact hp (h1 ▸ hT hx))

theorem leg_conn {side : V → Bool} (hc : ConnIn G side univ) {S : Finset V} {q p w : V}
    (hq : q ∈ S) (hp : p ∉ S) (he : crossIn G side univ S = {s(q, p)}) (hw : w ∉ S) :
    ConnIn G side S := by
  intro S' hS'S hS'ne hS'S'
  by_contra hlt
  push_neg at hlt
  by_cases hqS' : q ∈ S'
  · have hT : (S \ S').Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
      exact hS'S' (Subset.antisymm hS'S h)
    have := hc (S \ S') (subset_univ _) hT
      (ne_univ_of_not_mem (v := w) (fun h => hw (mem_sdiff.mp h).1))
    rw [leg_restrict hp he sdiff_subset (fun h => (mem_sdiff.mp h).2 hqS'),
      crossIn_compl G side hS'S] at this
    omega
  · have := hc S' (subset_univ _) hS'ne (ne_univ_of_not_mem (v := w) (fun h => hw (hS'S h)))
    rw [leg_restrict hp he hS'S hqS'] at this
    omega

theorem far_thin {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    {S T : Finset V} {q p : V} (hp : p ∉ S) (he : crossIn G side univ S = {s(q, p)})
    (hT : FarSide G side S q T) : (bd G T).card ≤ 2 := by
  have h1 := leg_restrict hp he hT.1 hT.2.2.1
  have := hmc T
  rw [h1, hT.2.2.2] at this
  omega

theorem leg_noFar2 {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {S B D : Finset V} {q p w : V} (hp : p ∉ S) (he : crossIn G side univ S = {s(q, p)})
    (dSB : Disjoint S B) (dSD : Disjoint S D) (dBD : Disjoint B D)
    (nB : B.Nonempty) (nD : D.Nonempty) (bB : (bd G B).card ≤ 2) (bD : (bd G D).card ≤ 2)
    (wS : w ∉ S) (wB : w ∉ B) (wD : w ∉ D) :
    ∀ T₁ T₂, FarSide G side S q T₁ → FarSide G side S q T₂ → ¬ Disjoint T₁ T₂ := by
  intro T1 T2 h1 h2 hd
  exact K4' hδ hE hd (disjoint_of_subset_left h1.1 dSB) (disjoint_of_subset_left h1.1 dSD)
    (disjoint_of_subset_left h2.1 dSB) (disjoint_of_subset_left h2.1 dSD) dBD h1.2.1 h2.2.1
    nB nD (far_thin hmc hp he h1) (far_thin hmc hp he h2) bB bD
    (fun h => wS (h1.1 h)) (fun h => wS (h2.1 h)) wB wD

theorem leg_x {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {S B D : Finset V} {q p x y w : V} (hq : q ∈ S) (hp : p ∉ S) (hqp : G.Adj q p)
    (he : crossIn G side univ S = {s(q, p)}) (hbS : (bd G S).card ≤ 2)
    (hx : x ∈ S) (hy : y ∉ S) (af : G.Adj x y) (hne : s(x, y) ≠ s(q, p))
    (dSB : Disjoint S B) (dSD : Disjoint S D) (dBD : Disjoint B D)
    (nB : B.Nonempty) (nD : D.Nonempty) (bB : (bd G B).card ≤ 2) (bD : (bd G D).card ≤ 2)
    (wS : w ∉ S) (wB : w ∉ B) (wD : w ∉ D) :
    ∀ T, FarSide G side S q T → x ∉ T := by
  intro T hT hxT
  have bT := far_thin hmc hp he hT
  have fT : s(x, y) ∈ bd G T := (mem_bd G).mpr ⟨af, Or.inl ⟨hxT, fun h => hy (hT.1 h)⟩⟩
  have eS : s(q, p) ∈ bd G S := (mem_bd G).mpr ⟨hqp, Or.inl ⟨hq, hp⟩⟩
  have fS : s(x, y) ∈ bd G S := (mem_bd G).mpr ⟨af, Or.inl ⟨hx, hy⟩⟩
  have bdS : ({s(q, p), s(x, y)} : Finset (Sym2 V)) = bd G S := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro e he'; rw [mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl
      · exact eS
      · exact fS
    · rw [card_pair hne.symm]; exact hbS
  have notf : ∀ a b, a ∈ S → a ∉ T → s(a, b) ≠ s(x, y) := by
    intro a b ha haT h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact haT (h1 ▸ hxT)
    · exact hy (h1 ▸ ha)
  have one : ∀ a b, G.Adj a b → a ∈ S → a ∉ T → b ∉ S \ T →
      s(a, b) ∈ insert (s(q, p)) ((bd G T).erase (s(x, y))) := by
    intro a b hab ha haT hb
    by_cases hbS : b ∈ S
    · have hbT : b ∈ T := by
        by_contra h; exact hb (mem_sdiff.mpr ⟨hbS, h⟩)
      refine mem_insert_of_mem (mem_erase.mpr ⟨notf a b ha haT, ?_⟩)
      exact (mem_bd G).mpr ⟨hab, Or.inr ⟨hbT, haT⟩⟩
    · have : s(a, b) ∈ bd G S := (mem_bd G).mpr ⟨hab, Or.inl ⟨ha, hbS⟩⟩
      rw [← bdS, mem_insert, mem_singleton] at this
      rcases this with h | h
      · rw [h]; exact mem_insert_self _ _
      · exact absurd h (notf a b ha haT)
  have sub : bd G (S \ T) ⊆ insert (s(q, p)) ((bd G T).erase (s(x, y))) := by
    intro e he'
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_bd] at he'
      obtain ⟨hab, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩ := he'
      · exact one a b hab (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2 hb
      · rw [Sym2.eq_swap (a := a)]; exact one b a hab.symm (mem_sdiff.mp hb).1 (mem_sdiff.mp hb).2 ha
  have bST : (bd G (S \ T)).card ≤ 2 := by
    have h1 := card_le_card sub
    have h2 := card_insert_le (s(q, p)) ((bd G T).erase (s(x, y)))
    have h3 := card_erase_of_mem fT
    have h4 := card_pos.mpr ⟨_, fT⟩
    omega
  exact K4' hδ hE disjoint_sdiff (disjoint_of_subset_left hT.1 dSB)
    (disjoint_of_subset_left hT.1 dSD) (disjoint_of_subset_left sdiff_subset dSB)
    (disjoint_of_subset_left sdiff_subset dSD) dBD hT.2.1
    ⟨q, mem_sdiff.mpr ⟨hq, hT.2.2.1⟩⟩ nB nD bT bST bB bD
    (fun h => wS (hT.1 h)) (fun h => wS (mem_sdiff.mp h).1) wB wD

/-- two legs are never joined directly by the bridge of one of them -/
theorem no_link {side : V → Bool} (hc : ConnIn G side univ) {S T : Finset V} {q p q' p' w : V}
    (hS : crossIn G side univ S = {s(q, p)}) (hT : crossIn G side univ T = {s(q', p')})
    (hq : q ∈ S) (hdST : Disjoint S T) (hp : p ∈ T) (hqp : G.Adj q p) (sqp : side q ≠ side p)
    (hwS : w ∉ S) (hwT : w ∉ T) : False := by
  have hU : (S ∪ T).Nonempty := ⟨q, mem_union_left _ hq⟩
  obtain ⟨a, ha, b, hb, hab, hs⟩ :=
    exists_leave hc hU (ne_univ_of_not_mem (v := w) (by simp [hwS, hwT]))
  have hqT : q ∉ T := disjoint_left.mp hdST hq
  have e2 : s(p, q) = s(q', p') := eq_of_cross hT hp hqT hqp.symm (Ne.symm sqp)
  have hbn : b ∉ S ∧ b ∉ T := by simpa using hb
  rcases mem_union.mp ha with ha | ha
  · have := eq_of_cross hS ha hbn.1 hab hs
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨-, h⟩
    · exact hbn.2 (h ▸ hp)
    · exact hbn.1 (h ▸ hq)
  · have := eq_of_cross hT ha hbn.2 hab hs
    rw [← e2] at this
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨-, h⟩
    · exact hbn.1 (h ▸ hq)
    · exact hbn.2 (h ▸ hp)

end legs

/-! ## The core of the three-leg case and the main theorem -/
section final
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

theorem core_aux {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {S1 S2 S3 Z : Finset V} (h1 : BSide G side S1) (h2 : BSide G side S2)
    (h3 : BSide G side S3) (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (hmax : ∀ A B D, BSide G side A → BSide G side B → BSide G side D → Disjoint A B →
      Disjoint A D → Disjoint B D → A.card + B.card + D.card ≤ S1.card + S2.card + S3.card)
    (hZ : BSide G side Z) (o1 : S1 ⊆ Z ∨ Disjoint Z S1) (o2 : S2 ⊆ Z ∨ Disjoint Z S2)
    (o3 : S3 ⊆ Z ∨ Disjoint Z S3) {z1 z2 : V} (z1Z : z1 ∈ Z)
    (z1o : z1 ∉ S1 ∧ z1 ∉ S2 ∧ z1 ∉ S3) (z2Z : z2 ∉ Z) (z2o : z2 ∉ S1 ∧ z2 ∉ S2 ∧ z2 ∉ S3)
    (am : ¬ (S1 ⊆ Z ∧ S2 ⊆ Z) ∧ ¬ (S1 ⊆ Z ∧ S3 ⊆ Z) ∧ ¬ (S2 ⊆ Z ∧ S3 ⊆ Z)) : False := by
  have bZ := thin_of_bside hmc hZ
  have lt : ∀ {S : Finset V}, S ⊆ Z → z1 ∉ S → S.card < Z.card :=
    fun hs hz => card_lt_card ⟨hs, fun h => hz (h z1Z)⟩
  by_cases a1 : S1 ⊆ Z
  · have dZ2 : Disjoint Z S2 := o2.resolve_left (fun a2 => am.1 ⟨a1, a2⟩)
    have dZ3 : Disjoint Z S3 := o3.resolve_left (fun a3 => am.2.1 ⟨a1, a3⟩)
    have := hmax Z S2 S3 hZ h2 h3 dZ2 dZ3 d23
    have := lt a1 z1o.1
    omega
  · have dZ1 : Disjoint Z S1 := o1.resolve_left a1
    by_cases a2 : S2 ⊆ Z
    · have dZ3 : Disjoint Z S3 := o3.resolve_left (fun a3 => am.2.2 ⟨a2, a3⟩)
      have := hmax S1 Z S3 h1 hZ h3 dZ1.symm d13 dZ3
      have := lt a2 z1o.2.1
      omega
    · have dZ2 : Disjoint Z S2 := o2.resolve_left a2
      by_cases a3 : S3 ⊆ Z
      · have := hmax S1 S2 Z h1 h2 hZ d12 dZ1.symm dZ2.symm
        have := lt a3 z1o.2.2
        omega
      · have dZ3 : Disjoint Z S3 := o3.resolve_left a3
        exact K4' hδ hE dZ1 dZ2 dZ3 d12 d13 d23 hZ.1 h1.1 h2.1 h3.1 bZ
          (thin_of_bside hmc h1) (thin_of_bside hmc h2) (thin_of_bside hmc h3)
          z2Z z2o.1 z2o.2.1 z2o.2.2

theorem core_cut {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hc : ConnIn G side univ)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {S1 S2 S3 C : Finset V} (h1 : BSide G side S1) (h2 : BSide G side S2)
    (h3 : BSide G side S3) (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (hmax : ∀ A B D, BSide G side A → BSide G side B → BSide G side D → Disjoint A B →
      Disjoint A D → Disjoint B D → A.card + B.card + D.card ≤ S1.card + S2.card + S3.card)
    (memC : ∀ v, v ∈ C ↔ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3)
    {q1 p1 q2 p2 q3 p3 : V} (hq1 : q1 ∈ S1) (hq2 : q2 ∈ S2) (hq3 : q3 ∈ S3)
    (e1 : crossIn G side univ S1 = {s(q1, p1)}) (e2 : crossIn G side univ S2 = {s(q2, p2)})
    (e3 : crossIn G side univ S3 = {s(q3, p3)}) (hp1 : p1 ∈ C) (hp2 : p2 ∈ C) (hp3 : p3 ∈ C) :
    CutCond G side C := by
  classical
  intro S hSC hSne hSC'
  by_contra hlt
  push_neg at hlt
  obtain ⟨z, hzC, hzS⟩ : ∃ z ∈ C, z ∉ S := not_subset.mp (fun h => hSC' (Subset.antisymm hSC h))
  obtain ⟨s0, hs0⟩ := hSne
  have hs0C := (memC s0).mp (hSC hs0)
  have hzC' := (memC z).mp hzC
  let X := S ∪ S1.filter (fun _ => p1 ∈ S) ∪ S2.filter (fun _ => p2 ∈ S) ∪
    S3.filter (fun _ => p3 ∈ S)
  have memX : ∀ a, a ∈ X ↔ a ∈ S ∨ (a ∈ S1 ∧ p1 ∈ S) ∨ (a ∈ S2 ∧ p2 ∈ S) ∨
      (a ∈ S3 ∧ p3 ∈ S) := by
    intro a; simp only [X, mem_union, mem_filter, or_assoc]
  have hzX : z ∉ X := by
    rw [memX]; rintro (h | h | h | h)
    · exact hzS h
    · exact hzC'.1 h.1
    · exact hzC'.2.1 h.1
    · exact hzC'.2.2 h.1
  have inC : ∀ a, a ∈ S → a ∉ S1 ∧ a ∉ S2 ∧ a ∉ S3 := fun a ha => (memC a).mp (hSC ha)
  have notS : ∀ {Si : Finset V} {qi pi : V}, crossIn G side univ Si = {s(qi, pi)} → qi ∈ Si →
      (∀ v, v ∈ Si → pi ∈ S → v ∈ X) → ∀ a b, a ∈ S → a ∉ Si → G.Adj a b →
      side a ≠ side b → b ∉ X → b ∉ Si := by
    intro Si qi pi ei hqi hX a b haS haSi hab hs hbX hbSi
    have := eq_of_cross' ei haSi hbSi hab hs
    rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, h'⟩
    · exact haSi (h ▸ hqi)
    · exact hbX (hX b hbSi (h ▸ haS))
  have legc : ∀ {Si : Finset V} {qi pi : V}, crossIn G side univ Si = {s(qi, pi)} →
      pi ∉ Si → (∀ v, v ∈ Si → pi ∈ S → v ∈ X) → ∀ a b, a ∈ Si → pi ∈ S → G.Adj a b →
      side a ≠ side b → b ∉ X → False := by
    intro Si qi pi ei hpi hX a b ha hpS hab hs hbX
    have hbSi : b ∉ Si := fun h => hbX (hX b h hpS)
    have := eq_of_cross ei ha hbSi hab hs
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h, -⟩
    · exact hbX ((memX b).mpr (Or.inl (h ▸ hpS)))
    · exact hpi (h ▸ ha)
  have in1 : p1 ∈ S → S1 ⊆ X := fun hp v hv => (memX v).mpr (Or.inr (Or.inl ⟨hv, hp⟩))
  have in2 : p2 ∈ S → S2 ⊆ X := fun hp v hv => (memX v).mpr (Or.inr (Or.inr (Or.inl ⟨hv, hp⟩)))
  have in3 : p3 ∈ S → S3 ⊆ X := fun hp v hv =>
    (memX v).mpr (Or.inr (Or.inr (Or.inr ⟨hv, hp⟩)))
  have sub : crossIn G side univ X ⊆ crossIn G side C S := by
    intro e he
    simp only [crossIn, mem_filter, mem_sdiff, mem_univ, true_and] at he ⊢
    obtain ⟨hE, a, ha, b, hb, rfl, hs⟩ := he
    have hab : G.Adj a b := by simpa using hE
    rcases (memX a).mp ha with haS | ⟨ha1, hpS⟩ | ⟨ha2, hpS⟩ | ⟨ha3, hpS⟩
    · refine ⟨hE, a, haS, b, ⟨(memC b).mpr ⟨?_, ?_, ?_⟩, fun h => hb ((memX b).mpr (Or.inl h))⟩,
        rfl, hs⟩
      · exact notS e1 hq1 (fun v hv hp => in1 hp hv) a b haS (inC a haS).1 hab hs hb
      · exact notS e2 hq2 (fun v hv hp => in2 hp hv) a b haS (inC a haS).2.1 hab hs hb
      · exact notS e3 hq3 (fun v hv hp => in3 hp hv) a b haS (inC a haS).2.2 hab hs hb
    · exact (legc e1 ((memC p1).mp hp1).1 (fun v hv hp => in1 hp hv) a b ha1 hpS hab hs hb).elim
    · exact (legc e2 ((memC p2).mp hp2).2.1 (fun v hv hp => in2 hp hv) a b ha2 hpS hab hs
        hb).elim
    · exact (legc e3 ((memC p3).mp hp3).2.2 (fun v hv hp => in3 hp hv) a b ha3 hpS hab hs
        hb).elim
  have hs0X : s0 ∈ X := (memX s0).mpr (Or.inl hs0)
  have hXb : BSide G side X := by
    refine ⟨⟨s0, hs0X⟩, ne_univ_of_not_mem hzX, ?_⟩
    have := card_le_card sub
    have := hc X (subset_univ _) ⟨s0, hs0X⟩ (ne_univ_of_not_mem hzX)
    omega
  have hYb := bside_compl hXb
  have sub1 : S1 ⊆ X → p1 ∈ S := fun h => by
    rcases (memX q1).mp (h hq1) with h' | h' | h' | h'
    · exact absurd hq1 (inC q1 h').1
    · exact h'.2
    · exact absurd h'.1 (disjoint_left.mp d12 hq1)
    · exact absurd h'.1 (disjoint_left.mp d13 hq1)
  have sub2 : S2 ⊆ X → p2 ∈ S := fun h => by
    rcases (memX q2).mp (h hq2) with h' | h' | h' | h'
    · exact absurd hq2 (inC q2 h').2.1
    · exact absurd h'.1 (disjoint_right.mp d12 hq2)
    · exact h'.2
    · exact absurd h'.1 (disjoint_left.mp d23 hq2)
  have sub3 : S3 ⊆ X → p3 ∈ S := fun h => by
    rcases (memX q3).mp (h hq3) with h' | h' | h' | h'
    · exact absurd hq3 (inC q3 h').2.2
    · exact absurd h'.1 (disjoint_right.mp d13 hq3)
    · exact absurd h'.1 (disjoint_right.mp d23 hq3)
    · exact h'.2
  have dis1 : p1 ∉ S → Disjoint X S1 := fun hp => disjoint_left.mpr fun v hvX hv => by
    rcases (memX v).mp hvX with h | h | h | h
    · exact (inC v h).1 hv
    · exact hp h.2
    · exact disjoint_left.mp d12 hv h.1
    · exact disjoint_left.mp d13 hv h.1
  have dis2 : p2 ∉ S → Disjoint X S2 := fun hp => disjoint_left.mpr fun v hvX hv => by
    rcases (memX v).mp hvX with h | h | h | h
    · exact (inC v h).2.1 hv
    · exact disjoint_left.mp d12 h.1 hv
    · exact hp h.2
    · exact disjoint_left.mp d23 hv h.1
  have dis3 : p3 ∉ S → Disjoint X S3 := fun hp => disjoint_left.mpr fun v hvX hv => by
    rcases (memX v).mp hvX with h | h | h | h
    · exact (inC v h).2.2 hv
    · exact disjoint_left.mp d13 h.1 hv
    · exact disjoint_left.mp d23 h.1 hv
    · exact hp h.2
  have memY : ∀ v, v ∈ univ \ X ↔ v ∉ X := fun v => by simp
  by_cases hX2 : (p1 ∈ S ∧ p2 ∈ S) ∨ (p1 ∈ S ∧ p3 ∈ S) ∨ (p2 ∈ S ∧ p3 ∈ S)
  · have oY : ∀ {Si : Finset V} {pi : V}, (pi ∈ S → Si ⊆ X) → (pi ∉ S → Disjoint X Si) →
        Si ⊆ univ \ X ∨ Disjoint (univ \ X) Si := by
      intro Si pi hin hdis
      by_cases hp : pi ∈ S
      · exact Or.inr (disjoint_left.mpr fun v hv hvS => (memY v).mp hv (hin hp hvS))
      · exact Or.inl (fun v hv => (memY v).mpr (disjoint_right.mp (hdis hp) hv))
    have subY : ∀ {Si : Finset V} {qi pi : V}, qi ∈ Si → (pi ∈ S → Si ⊆ X) →
        Si ⊆ univ \ X → pi ∉ S := by
      intro Si qi pi hqi hin h hp
      exact (memY qi).mp (h hqi) (hin hp hqi)
    have y1 := subY hq1 in1
    have y2 := subY hq2 in2
    have y3 := subY hq3 in3
    exact core_aux hmc hδ hE h1 h2 h3 d12 d13 d23 hmax hYb (oY in1 dis1) (oY in2 dis2)
      (oY in3 dis3) ((memY z).mpr hzX) hzC' (fun h => (memY s0).mp h hs0X) hs0C
      ⟨fun h => by
        rcases hX2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact y1 h.1 a
        · exact y1 h.1 a
        · exact y2 h.2 a,
       fun h => by
        rcases hX2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact y1 h.1 a
        · exact y1 h.1 a
        · exact y3 h.2 b,
       fun h => by
        rcases hX2 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
        · exact y2 h.1 b
        · exact y3 h.2 b
        · exact y2 h.1 a⟩
  · have oX : ∀ {Si : Finset V} {pi : V}, (pi ∈ S → Si ⊆ X) → (pi ∉ S → Disjoint X Si) →
        Si ⊆ X ∨ Disjoint X Si := by
      intro Si pi hin hdis
      by_cases hp : pi ∈ S
      · exact Or.inl (hin hp)
      · exact Or.inr (hdis hp)
    exact core_aux hmc hδ hE h1 h2 h3 d12 d13 d23 hmax hXb (oX in1 dis1) (oX in2 dis2)
      (oX in3 dis3) hs0X hs0C hzX hzC'
      ⟨fun h => hX2 (Or.inl ⟨sub1 h.1, sub2 h.2⟩),
       fun h => hX2 (Or.inr (Or.inl ⟨sub1 h.1, sub3 h.2⟩)),
       fun h => hX2 (Or.inr (Or.inr ⟨sub2 h.1, sub3 h.2⟩))⟩

theorem extra_edge {side : V → Bool} {S : Finset V} {q p : V}
    (he : crossIn G side univ S = {s(q, p)}) (hb : ¬ (bd G S).card ≤ 1) :
    ∃ x y, x ∈ S ∧ y ∉ S ∧ G.Adj x y ∧ side x = side y ∧ s(x, y) ≠ s(q, p) := by
  obtain ⟨f, hf, hne⟩ := exists_mem_ne (by omega : 1 < (bd G S).card) (s(q, p))
  induction f using Sym2.ind with
  | h a b =>
    rw [mem_bd] at hf
    obtain ⟨hab, (⟨ha, hb⟩ | ⟨hb, ha⟩)⟩ := hf
    · refine ⟨a, b, ha, hb, hab, ?_, hne⟩
      by_contra hs; exact hne (eq_of_cross he ha hb hab hs)
    · refine ⟨b, a, hb, ha, hab.symm, ?_, by rw [Sym2.eq_swap]; exact hne⟩
      by_contra hs
      exact hne (by rw [Sym2.eq_swap]; exact eq_of_cross he hb ha hab.symm hs)

theorem caseB_at {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hc : ConnIn G side univ)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {A B D C : Finset V} (hA : BSide G side A) (hB : BSide G side B) (hD : BSide G side D)
    (dAB : Disjoint A B) (dAD : Disjoint A D) (dBD : Disjoint B D)
    (memC : ∀ v, v ∈ C ↔ v ∉ A ∧ v ∉ B ∧ v ∉ D)
    {qA pA qB pB qD pD : V} (hqA : qA ∈ A) (hqB : qB ∈ B) (hqD : qD ∈ D)
    (eA : crossIn G side univ A = {s(qA, pA)}) (eB : crossIn G side univ B = {s(qB, pB)})
    (eD : crossIn G side univ D = {s(qD, pD)})
    (aA : G.Adj qA pA) (aB : G.Adj qB pB) (aD : G.Adj qD pD)
    (sA : side qA ≠ side pA) (sB : side qB ≠ side pB) (sD : side qD ≠ side pD)
    (hpA : pA ∈ C) (hpB : pB ∈ C) (hpD : pD ∈ C) (hFC : ∃ c, Flex G side c C)
    {x y : V} (hx : x ∈ A) (hy : y ∉ A) (af : G.Adj x y) (sf : side x = side y) :
    ∃ c : Sym2 V → Bool, ∀ u v, GP (G := G) c u v := by
  have cover : ∀ v, v ∈ C ∨ v ∈ A ∨ v ∈ B ∨ v ∈ D := by
    intro v
    by_cases h1 : v ∈ A
    · exact Or.inr (Or.inl h1)
    by_cases h2 : v ∈ B
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : v ∈ D
    · exact Or.inr (Or.inr (Or.inr h3))
    exact Or.inl ((memC v).mpr ⟨h1, h2, h3⟩)
  have dAC : Disjoint A C := disjoint_left.mpr fun v hv hC => ((memC v).mp hC).1 hv
  have dBC : Disjoint B C := disjoint_left.mpr fun v hv hC => ((memC v).mp hC).2.1 hv
  have dDC : Disjoint D C := disjoint_left.mpr fun v hv hC => ((memC v).mp hC).2.2 hv
  have wA := ((memC pA).mp hpA)
  have bA := thin_of_bside hmc hA
  have bB := thin_of_bside hmc hB
  have bD := thin_of_bside hmc hD
  have pA' : pA ∉ A := wA.1
  have pB' : pB ∉ B := ((memC pB).mp hpB).2.1
  have pD' : pD ∉ D := ((memC pD).mp hpD).2.2
  have connA := leg_conn hc hqA pA' eA wA.1
  have connB := leg_conn hc hqB pB' eB wA.2.1
  have connD := leg_conn hc hqD pD' eD wA.2.2
  have farA := leg_noFar2 hmc hδ hE pA' eA dAB dAD dBD hB.1 hD.1 bB bD wA.1 wA.2.1 wA.2.2
  have farB := leg_noFar2 hmc hδ hE pB' eB dAB.symm dBD dAD hA.1 hD.1 bA bD wA.2.1 wA.1 wA.2.2
  have farD := leg_noFar2 hmc hδ hE pD' eD dAD.symm dBD.symm dAB hA.1 hB.1 bA bB wA.2.2 wA.1
    wA.2.1
  have legA : ∀ γ, ∃ c, LegOK G side c A qA x γ :=
    legLemma G side _ A le_rfl qA x hqA hx connA farA
      (leg_x hmc hδ hE hqA pA' aA eA bA hx hy af (sym2_ne_of_side sf sA) dAB dAD dBD hB.1 hD.1
        bB bD wA.1 wA.2.1 wA.2.2)
  have legB : ∀ γ, ∃ c, LegOK G side c B qB qB γ :=
    legLemma G side _ B le_rfl qB qB hqB hqB connB farB (fun T hT => hT.2.2.1)
  have legD : ∀ γ, ∃ c, LegOK G side c D qD qD γ :=
    legLemma G side _ D le_rfl qD qD hqD hqD connD farD (fun T hT => hT.2.2.1)
  have hxB : x ∉ B := disjoint_left.mp dAB hx
  have hxD : x ∉ D := disjoint_left.mp dAD hx
  rcases cover y with hyC | hyA | hyB | hyD
  · exact caseB_colour cover dAB dAD dBD dAC dBC dDC hqA hqB hqD hpA hpB hpD aA aB aD sA sB sD
      hx af sf hFC legA legB legD (Or.inl hyC)
  · exact absurd hyA hy
  · have legB' : ∀ γ, ∃ c, LegOK G side c B qB y γ :=
      legLemma G side _ B le_rfl qB y hqB hyB connB farB
        (leg_x hmc hδ hE hqB pB' aB eB bB hyB hxB af.symm (sym2_ne_of_side sf.symm sB)
          dAB.symm dBD dAD hA.1 hD.1 bA bD wA.2.1 wA.1 wA.2.2)
    exact caseB_colour cover dAB dAD dBD dAC dBC dDC hqA hqB hqD hpA hpB hpD aA aB aD sA sB sD
      hx af sf hFC legA legB' legD (Or.inr ⟨hyB, rfl⟩)
  · have legD' : ∀ γ, ∃ c, LegOK G side c D qD y γ :=
      legLemma G side _ D le_rfl qD y hqD hyD connD farD
        (leg_x hmc hδ hE hqD pD' aD eD bD hyD hxD af.symm (sym2_ne_of_side sf.symm sD)
          dAD.symm dBD.symm dAB hA.1 hB.1 bA bB wA.2.2 wA.1 wA.2.1)
    have cover' : ∀ v, v ∈ C ∨ v ∈ A ∨ v ∈ D ∨ v ∈ B := by
      intro v; rcases cover v with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
    exact caseB_colour cover' dAD dAB dBD.symm dAC dDC dBC hqA hqD hqB hpA hpD hpB aA aD aB sA sD
      sB hx af sf hFC legA legD' legB (Or.inr ⟨hyD, rfl⟩)

theorem caseB {side : V → Bool}
    (hmc : ∀ S : Finset V, (bd G S).card ≤ 2 * (crossIn G side univ S).card)
    (hc : ConnIn G side univ)
    (hδ : 3 ≤ G.minDegree) (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card)
    {S1 S2 S3 : Finset V} (h1 : BSide G side S1) (h2 : BSide G side S2)
    (h3 : BSide G side S3) (d12 : Disjoint S1 S2) (d13 : Disjoint S1 S3) (d23 : Disjoint S2 S3)
    (hmax : ∀ A B D, BSide G side A → BSide G side B → BSide G side D → Disjoint A B →
      Disjoint A D → Disjoint B D → A.card + B.card + D.card ≤ S1.card + S2.card + S3.card) :
    ∃ c : Sym2 V → Bool, ∀ u v, GP (G := G) c u v := by
  obtain ⟨w, w1, w2, w3⟩ := not_cover h1 h2 h3 d12 d13 d23
  obtain ⟨q1, hq1, p1, hp1, a1, s1, e1⟩ := bside_edge h1
  obtain ⟨q2, hq2, p2, hp2, a2, s2, e2⟩ := bside_edge h2
  obtain ⟨q3, hq3, p3, hp3, a3, s3, e3⟩ := bside_edge h3
  let C := univ \ (S1 ∪ S2 ∪ S3)
  have memC : ∀ v, v ∈ C ↔ v ∉ S1 ∧ v ∉ S2 ∧ v ∉ S3 := by
    intro v; simp only [C, mem_sdiff, mem_univ, true_and, mem_union, not_or, and_assoc]
  have hp1C : p1 ∈ C := (memC p1).mpr ⟨hp1, fun h => no_link hc e1 e2 hq1 d12 h a1 s1 w1 w2,
    fun h => no_link hc e1 e3 hq1 d13 h a1 s1 w1 w3⟩
  have hp2C : p2 ∈ C := (memC p2).mpr ⟨fun h => no_link hc e2 e1 hq2 d12.symm h a2 s2 w2 w1, hp2,
    fun h => no_link hc e2 e3 hq2 d23 h a2 s2 w2 w3⟩
  have hp3C : p3 ∈ C := (memC p3).mpr ⟨fun h => no_link hc e3 e1 hq3 d13.symm h a3 s3 w3 w1,
    fun h => no_link hc e3 e2 hq3 d23.symm h a3 s3 w3 w2, hp3⟩
  have hFC : ∃ c, Flex G side c C := flex_of_cutCond G side C
    (core_cut hmc hc hδ hE h1 h2 h3 d12 d13 d23 hmax memC hq1 hq2 hq3 e1 e2 e3 hp1C hp2C hp3C)
  by_cases b1 : (bd G S1).card ≤ 1
  · by_cases b2 : (bd G S2).card ≤ 1
    · by_cases b3 : (bd G S3).card ≤ 1
      · exact (K3' hδ hE d12 d13 d23 h1.1 h2.1 h3.1 b1 b2 b3 w1 w2 w3).elim
      · obtain ⟨x, y, hx, hy, af, sf, -⟩ := extra_edge e3 b3
        exact caseB_at hmc hc hδ hE h3 h1 h2 d13.symm d23.symm d12
          (fun v => by rw [memC]; tauto) hq3 hq1 hq2 e3 e1 e2 a3 a1 a2 s3 s1 s2 hp3C hp1C hp2C
          hFC hx hy af sf
    · obtain ⟨x, y, hx, hy, af, sf, -⟩ := extra_edge e2 b2
      exact caseB_at hmc hc hδ hE h2 h1 h3 d12.symm d23 d13
        (fun v => by rw [memC]; tauto) hq2 hq1 hq3 e2 e1 e3 a2 a1 a3 s2 s1 s3 hp2C hp1C hp3C
        hFC hx hy af sf
  · obtain ⟨x, y, hx, hy, af, sf, -⟩ := extra_edge e1 b1
    exact caseB_at hmc hc hδ hE h1 h2 h3 d12 d13 d23 memC hq1 hq2 hq3 e1 e2 e3 a1 a2 a3 s1 s2 s3
      hp1C hp2C hp3C hFC hx hy af sf

theorem main_gen (hG : G.Connected) (hδ : 3 ≤ G.minDegree)
    (hE : Bnd (Fintype.card V) G.minDegree ≤ G.edgeFinset.card) :
    ∃ c : Sym2 V → Bool, ∀ u v, GP (G := G) c u v := by
  classical
  obtain ⟨side, hmc⟩ := exists_maxcut G
  have hc := connIn_univ hG hmc
  by_cases hA : ∃ r, ∀ T₁ T₂, FarSide G side univ r T₁ → FarSide G side univ r T₂ →
      ¬ Disjoint T₁ T₂
  · obtain ⟨r, hr⟩ := hA
    obtain ⟨c, hcL⟩ := legLemma G side _ univ le_rfl r r (mem_univ _) (mem_univ _) hc hr
      (fun T hT => hT.2.2.1) false
    refine ⟨c, fun u v => ?_⟩
    obtain ⟨p, hp, -, hpr⟩ := hcL.pc u (mem_univ _) v (mem_univ _)
    exact ⟨p, hp, hpr⟩
  · push_neg at hA
    obtain ⟨v0⟩ := hG.nonempty
    obtain ⟨S1, S2, S3, h1, h2, h3, d12, d13, d23⟩ := three_disjoint hc v0 hA
    let P : Finset V × Finset V × Finset V → Prop := fun t =>
      BSide G side t.1 ∧ BSide G side t.2.1 ∧ BSide G side t.2.2 ∧ Disjoint t.1 t.2.1 ∧
        Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2
    have hne : ((univ : Finset (Finset V × Finset V × Finset V)).filter P).Nonempty :=
      ⟨(S1, S2, S3), mem_filter.mpr ⟨mem_univ _, h1, h2, h3, d12, d13, d23⟩⟩
    obtain ⟨⟨A, B, D⟩, hmem, hmax⟩ :=
      exists_max_image _ (fun t : Finset V × Finset V × Finset V =>
        t.1.card + t.2.1.card + t.2.2.card) hne
    obtain ⟨-, hA', hB', hD', dAB, dAD, dBD⟩ := mem_filter.mp hmem
    exact caseB hmc hc hδ hE hA' hB' hD' dAB dAD dBD (fun X Y Z hX hY hZ dXY dXZ dYZ =>
      hmax (X, Y, Z) (mem_filter.mpr ⟨mem_univ _, hX, hY, hZ, dXY, dXZ, dYZ⟩))

end final

end PC2

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_09452.main := by
  intro n G _ hG hδ hE
  obtain ⟨c, hc⟩ := PC2.main_gen hG hδ (by simpa [PC2.Bnd] using hE)
  refine ⟨fun e => if c e then 1 else 0, fun u v => ?_⟩
  obtain ⟨p, hp, hpr⟩ := hc u v
  refine ⟨p, hp, ?_⟩
  unfold PC2.Proper at hpr
  refine List.IsChain.imp (fun a b hab => ?_) hpr
  cases ha : c a <;> cases hb : c b <;> simp_all
