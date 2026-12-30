import OMAReductions.R_arxiv_2007_06066_R3

/-!
# Proof of arxiv-2007.06066.R3.H1

Lifting a 2-linear coloring from the triangle contraction `K` back to `G`
when edge `xy` has `2` or `3` common neighbors `A`.
-/

namespace OMA.P_arxiv_2007_06066_R3_H1

open OMA.S_arxiv_2007_06066 OMA.R_arxiv_2007_06066_R3
open Finset SimpleGraph

variable {n : ℕ}

private noncomputable abbrev d (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (G.neighborSet v).ncard

private lemma paint_adj {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {i : Fin 2} {u v : Fin n} :
    (colorClass G c i).Adj u v ↔ G.Adj u v ∧ c s(u, v) = i := by
  rw [colorClass, fromEdgeSet_adj]
  exact ⟨And.left, fun h => ⟨h, h.1.ne⟩⟩

private lemma colorClass_le (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (i : Fin 2) :
    colorClass G c i ≤ G := fun _ _ h => (paint_adj.mp h).1

private lemma d_mono {G H : SimpleGraph (Fin n)} (sub : G ≤ H) (v : Fin n) :
    d G v ≤ d H v :=
  Set.ncard_le_ncard (show G.neighborSet v ⊆ H.neighborSet v from fun _ h => sub h)

private lemma d_pos {G : SimpleGraph (Fin n)} {u v : Fin n}
    (ne : u ≠ v) (r : G.Reachable u v) : 0 < d G u :=
  (Set.ncard_pos (Set.toFinite _)).mpr (r.nonempty_neighborSet_left ne)

private lemma not_adj_of_d_zero {G : SimpleGraph (Fin n)} {u : Fin n}
    (h0 : d G u = 0) (v : Fin n) : ¬ G.Adj u v := fun huv =>
  (d_pos huv.ne huv.reachable).ne' h0

private lemma not_reachable_of_d_zero {G : SimpleGraph (Fin n)} {u v : Fin n}
    (ne : u ≠ v) (h0 : d G u = 0) : ¬ G.Reachable u v := fun r =>
  (d_pos ne r).ne' h0

private lemma d_zero_of_no_adj {G : SimpleGraph (Fin n)} {u : Fin n}
    (h : ∀ v, ¬ G.Adj u v) : d G u = 0 := by
  have he : G.neighborSet u = ∅ := by
    ext v
    simp [h v]
  simp [d, he]

private lemma split_d (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2) (v : Fin n) :
    d (colorClass G c 0) v + d (colorClass G c 1) v = d G v := by
  let A := (colorClass G c 0).neighborSet v
  let B := (colorClass G c 1).neighborSet v
  have dj : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro w hw hw'
    exact (by decide : (0 : Fin 2) ≠ 1) ((paint_adj.mp hw).2.symm.trans (paint_adj.mp hw').2)
  have un : A ∪ B = G.neighborSet v := by
    ext w
    change (colorClass G c 0).Adj v w ∨ (colorClass G c 1).Adj v w ↔ G.Adj v w
    rw [paint_adj, paint_adj, ← and_or_left]
    exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
  exact (Set.ncard_union_eq dj).symm.trans (congrArg Set.ncard un)

private lemma split_d_ij (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    {i j : Fin 2} (hij : i ≠ j) (v : Fin n) :
    d (colorClass G c i) v + d (colorClass G c j) v = d G v := by
  have h := split_d G c v
  fin_cases i <;> fin_cases j <;> simp_all [add_comm]

private lemma off_edge (G : SimpleGraph (Fin n)) {u v w : Fin n}
    (wu : w ≠ u) (wv : w ≠ v) : d (G ⊔ edge u v) w = d G w := by
  unfold d
  congr 1
  ext z
  simp [edge_adj, wu, wv]

private lemma d_one (G : SimpleGraph (Fin n)) {u v : Fin n}
    (ne : u ≠ v) (fresh : ¬ G.Adj u v) : d (G ⊔ edge u v) u = d G u + 1 := by
  have h : (G ⊔ edge u v).neighborSet u = insert v (G.neighborSet u) := by
    ext w
    simp [edge_adj, or_comm]
    grind
  unfold d
  rw [h, Set.ncard_insert_of_notMem (show v ∉ G.neighborSet u from fresh)]

private lemma d_two (G : SimpleGraph (Fin n)) {u v : Fin n}
    (ne : u ≠ v) (fresh : ¬ G.Adj u v) : d (G ⊔ edge u v) v = d G v + 1 := by
  rw [edge_comm]
  exact d_one G ne.symm (fun h => fresh h.symm)

private lemma paint_update (G : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Fin 2)
    {u v : Fin n} (fresh : ¬ G.Adj u v) (j i : Fin 2) :
    colorClass (G ⊔ edge u v) (Function.update c s(u, v) j) i =
      if i = j then colorClass G c i ⊔ edge u v else colorClass G c i := by
  ext p q
  have h : (edge u v).Adj p q ↔ s(p, q) = s(u, v) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p, q) = s(u, v)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : i = j
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e, Ne.symm e]
  · by_cases e : i = j <;> simp [paint_adj, h, pair, e, Function.update_of_ne]

private lemma extend {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring G c) {u v : Fin n} (fresh : ¬ G.Adj u v) {i : Fin 2}
    (capu : d (colorClass G c i) u < 2) (capv : d (colorClass G c i) v < 2)
    (sep : ¬ (colorClass G c i).Reachable u v) :
    IsLinearColoring (G ⊔ edge u v) (Function.update c s(u, v) i) := by
  have ne : u ≠ v := by rintro rfl; exact sep .rfl
  have no : ¬ (colorClass G c i).Adj u v := fun h => fresh (paint_adj.mp h).1
  intro k
  rw [paint_update G c fresh]
  split_ifs with h
  · subst k
    refine ⟨(hc i).1.sup_edge_of_not_reachable sep, fun w => ?_⟩
    change d _ w ≤ 2
    by_cases wu : w = u
    · rw [wu, d_one _ ne no]; omega
    by_cases wv : w = v
    · rw [wv, d_two _ ne no]; omega
    rw [off_edge _ wu wv]
    exact (hc i).2 w
  · exact hc k

private lemma restrict {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (le : G ≤ H) (hc : IsLinearColoring H c) : IsLinearColoring G c := by
  intro i
  have sub : colorClass G c i ≤ colorClass H c i := fun _ _ h =>
    paint_adj.mpr ⟨le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  exact ⟨(hc i).1.anti sub, fun v => (d_mono sub v).trans ((hc i).2 v)⟩

private lemma colorClass_sup_edge {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {u v : Fin n} (fresh : ¬ G.Adj u v) (i : Fin 2) :
    colorClass (G ⊔ edge u v) c i =
      if c s(u, v) = i then colorClass G c i ⊔ edge u v else colorClass G c i := by
  ext p q
  have h : (edge u v).Adj p q ↔ s(p, q) = s(u, v) ∧ p ≠ q := by
    rw [edge_adj, Sym2.eq_iff]
  by_cases pair : s(p, q) = s(u, v)
  · have old : ¬ G.Adj p q := fun a =>
      fresh ((mem_edgeSet G).mp (pair ▸ (mem_edgeSet G).mpr a))
    by_cases e : c s(u, v) = i
    · simp [paint_adj, h, pair, old, e]
    · simp [paint_adj, h, pair, old, e]
  · by_cases e : c s(u, v) = i <;> simp [paint_adj, h, pair, e]

private lemma reachable_sup_edge {G : SimpleGraph (Fin n)} {a b u v : Fin n}
    (h : (G ⊔ edge a b).Reachable u v) :
    G.Reachable u v ∨ (G.Reachable u a ∧ G.Reachable b v) ∨ (G.Reachable u b ∧ G.Reachable a v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Or.inl .rfl
  | @cons u w v e _ ih =>
    rcases (sup_adj ..).mp e with hG | hE
    · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (hG.reachable.trans h1)
      · exact Or.inr (Or.inl ⟨hG.reachable.trans h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hG.reachable.trans h1, h2⟩)
    · rcases ((edge_adj ..).mp hE).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inl ⟨.rfl, h1⟩)
        · exact Or.inr (Or.inl ⟨.rfl, h2⟩)
        · exact Or.inl h2
      · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
        · exact Or.inr (Or.inr ⟨.rfl, h1⟩)
        · exact Or.inl h2
        · exact Or.inr (Or.inr ⟨.rfl, h2⟩)

private lemma not_reachable_sup_edge {G : SimpleGraph (Fin n)} {a b u v : Fin n}
    (huv : ¬ G.Reachable u v)
    (h1 : ¬ (G.Reachable u a ∧ G.Reachable b v))
    (h2 : ¬ (G.Reachable u b ∧ G.Reachable a v)) :
    ¬ (G ⊔ edge a b).Reachable u v := by
  intro r
  rcases reachable_sup_edge r with h | h | h
  · exact huv h
  · exact h1 h
  · exact h2 h

private lemma exists_closed_subtrail_of_not_nodup {G : SimpleGraph (Fin n)} :
    ∀ {u v : Fin n} (q : G.Walk u v), q.IsTrail → ¬ q.support.Nodup →
      ∃ (w : Fin n) (b : G.Walk w w), b.length ≤ q.length ∧ b.IsTrail ∧ b ≠ .nil := by
  classical
  intro u v q htr hnd
  induction q with
  | nil => simp at hnd
  | @cons u w v e r ih =>
    rw [Walk.support_cons, List.nodup_cons] at hnd
    push Not at hnd
    by_cases hu : u ∈ r.support
    · let b : G.Walk u u := Walk.cons e (r.takeUntil u hu)
      have hdecomp : Walk.cons e r = b.append (r.dropUntil u hu) := by
        simp [b, Walk.cons_append, Walk.take_spec]
      refine ⟨u, b, ?_, ?_, fun h => by have := congrArg Walk.length h; simp [b] at this⟩
      · have hlen := congrArg Walk.length hdecomp
        rw [Walk.length_append] at hlen
        omega
      · rw [hdecomp] at htr
        refine ⟨?_⟩
        have he := htr.edges_nodup
        rw [Walk.edges_append] at he
        exact he.of_append_left
    · have hrtr : r.IsTrail := by
        refine ⟨?_⟩
        have he := htr.edges_nodup
        rw [Walk.edges_cons] at he
        exact he.of_cons
      obtain ⟨z, b, hlen, hbtr, hbne⟩ := ih hrtr (hnd hu)
      exact ⟨z, b, by simp; omega, hbtr, hbne⟩

private lemma no_nonempty_closed_trail {G : SimpleGraph (Fin n)} (hA : G.IsAcyclic) :
    ∀ k : ℕ, ∀ {v : Fin n} (p : G.Walk v v), p.length = k → p.IsTrail → p ≠ .nil → False := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro v p hlen htr hne
    by_cases hnd : p.support.tail.Nodup
    · exact hA p ⟨⟨htr, hne⟩, hnd⟩
    · cases p with
      | nil => exact (hne rfl).elim
      | @cons _ u _ huv q =>
        simp only [Walk.support_cons, List.tail_cons] at hnd
        have hqtr : q.IsTrail := by
          refine ⟨?_⟩
          have he := htr.edges_nodup
          rw [Walk.edges_cons] at he
          exact he.of_cons
        obtain ⟨w, b, hblen, hbtr, hbne⟩ := exists_closed_subtrail_of_not_nodup q hqtr hnd
        have hlt : b.length < k := by
          rw [← hlen, Walk.length_cons]
          omega
        exact ih b.length hlt b rfl hbtr hbne

private lemma no_reach_one {H K : SimpleGraph (Fin n)} (sub : H ≤ K) (hA : K.IsAcyclic)
    {a b : Fin n} (hab : K.Adj a b) (hno : ¬ H.Adj a b) : ¬ H.Reachable a b := by
  rintro ⟨p⟩
  let p' := p.toPath
  have htr : p'.val.IsTrail := p'.property.isTrail
  let q : K.Walk b b := Walk.cons hab.symm (p'.val.map (Hom.ofLE sub))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  rw [Walk.edges_cons, List.nodup_cons]
  have hme : (p'.val.map (Hom.ofLE sub)).edges = p'.val.edges := by
    simp [Walk.edges_map, Hom.ofLE]
  rw [hme]
  refine ⟨fun hmem => ?_, htr.edges_nodup⟩
  have hadj := p'.val.adj_of_mem_edges hmem
  exact hno hadj.symm

private lemma no_reach_two {H K : SimpleGraph (Fin n)} (sub : H ≤ K) (hA : K.IsAcyclic)
    {a b c : Fin n} (hab : K.Adj a b) (hbc : K.Adj b c) (hac : a ≠ c)
    (hb0 : d H b = 0) : ¬ H.Reachable a c := by
  rintro ⟨p⟩
  let p' := p.toPath
  have htr : p'.val.IsTrail := p'.property.isTrail
  let q : K.Walk c c := Walk.cons hbc.symm (Walk.cons hab.symm (p'.val.map (Hom.ofLE sub)))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  rw [Walk.edges_cons, Walk.edges_cons, List.nodup_cons, List.nodup_cons]
  have hme : (p'.val.map (Hom.ofLE sub)).edges = p'.val.edges := by
    simp [Walk.edges_map, Hom.ofLE]
  rw [hme]
  refine ⟨?_, ?_, htr.edges_nodup⟩
  · intro hmem
    rcases List.mem_cons.mp hmem with hEq | hmem
    · rw [Sym2.eq_iff] at hEq
      rcases hEq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hbc.ne.symm h1
      · exact hac h1.symm
    · exact not_adj_of_d_zero hb0 c (p'.val.adj_of_mem_edges hmem).symm
  · intro hmem
    exact not_adj_of_d_zero hb0 a (p'.val.adj_of_mem_edges hmem)

private lemma not_triangle_of_isAcyclic {K : SimpleGraph (Fin n)} (hA : K.IsAcyclic)
    {a b c : Fin n} (hab : K.Adj a b) (hbc : K.Adj b c) (hca : K.Adj c a) : False := by
  let q : K.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca .nil))
  apply no_nonempty_closed_trail hA q.length q rfl _ (fun h => by have := congrArg Walk.length h; simp [q] at this)
  refine ⟨?_⟩
  simp only [q, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, Sym2.eq_iff]
  grind [hab.ne, hbc.ne, hca.ne]

private lemma triangle_nonmono {K : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    (hc : IsLinearColoring K c) {a b d' : Fin n}
    (hab : K.Adj a b) (hbd : K.Adj b d') (hda : K.Adj d' a) :
    ¬ (c s(a, b) = c s(b, d') ∧ c s(b, d') = c s(d', a)) := by
  rintro ⟨h1, h2⟩
  let i := c s(a, b)
  exact not_triangle_of_isAcyclic (hc i).1
    (paint_adj.mpr ⟨hab, rfl⟩)
    (paint_adj.mpr ⟨hbd, h1.symm⟩)
    (paint_adj.mpr ⟨hda, h2.symm.trans h1.symm⟩)

private lemma no_k4_of_isDegenerate {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hd : IsDegenerate G 2) {a b c e : Fin n}
    (hab : G.Adj a b) (hac : G.Adj a c) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbe : G.Adj b e) (hce : G.Adj c e) : False := by
  let s : Finset (Fin n) := {a, b, c, e}
  obtain ⟨v, hv, hle⟩ := hd s ⟨a, by simp [s]⟩
  have hgt : ∀ u ∈ s, 2 < (s.filter (G.Adj u)).card := by
    intro u hu
    simp only [s, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact two_lt_card.mpr ⟨b, mem_filter.mpr ⟨by simp [s], hab⟩,
        c, mem_filter.mpr ⟨by simp [s], hac⟩, e, mem_filter.mpr ⟨by simp [s], hae⟩,
        hbc.ne, hbe.ne, hce.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hab.symm⟩,
        c, mem_filter.mpr ⟨by simp [s], hbc⟩, e, mem_filter.mpr ⟨by simp [s], hbe⟩,
        hac.ne, hae.ne, hce.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hac.symm⟩,
        b, mem_filter.mpr ⟨by simp [s], hbc.symm⟩, e, mem_filter.mpr ⟨by simp [s], hce⟩,
        hab.ne, hae.ne, hbe.ne⟩
    · exact two_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp [s], hae.symm⟩,
        b, mem_filter.mpr ⟨by simp [s], hbe.symm⟩, c, mem_filter.mpr ⟨by simp [s], hce.symm⟩,
        hab.ne, hac.ne, hbc.ne⟩
  exact Nat.not_lt_of_ge hle (hgt v hv)

/-! ### Case 1: `A.card = 3` -/

private lemma case3_ordered {G H : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 2}
    {x y a b u : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hxu : x ≠ u)
    (hya : y ≠ a) (hyb : y ≠ b) (hyu : y ≠ u)
    (hab : a ≠ b) (hau : a ≠ u) (hbu : b ≠ u)
    (hH : IsLinearColoring H c)
    (hG : G = H ⊔ edge x a ⊔ edge x b ⊔ edge y b ⊔ edge y u ⊔ edge y a ⊔ edge x y ⊔ edge x u)
    (hx0 : ∀ v, ¬ H.Adj x v) (hy0 : ∀ v, ¬ H.Adj y v)
    (hdi_a : d (colorClass H c i) a ≤ 1) (hdi_b : d (colorClass H c i) b = 0)
    (hdi_u : d (colorClass H c i) u ≤ 1) (hri : ¬ (colorClass H c i).Reachable a u)
    (hdj_a : d (colorClass H c j) a ≤ 1) (hdj_u : d (colorClass H c j) u ≤ 1)
    (hrj : ¬ (colorClass H c j).Reachable a u) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  have hHi_x : d (colorClass H c i) x = 0 := d_zero_of_no_adj fun v hv => hx0 v (paint_adj.mp hv).1
  have hHi_y : d (colorClass H c i) y = 0 := d_zero_of_no_adj fun v hv => hy0 v (paint_adj.mp hv).1
  have hHj_x : d (colorClass H c j) x = 0 := d_zero_of_no_adj fun v hv => hx0 v (paint_adj.mp hv).1
  have hHj_y : d (colorClass H c j) y = 0 := d_zero_of_no_adj fun v hv => hy0 v (paint_adj.mp hv).1
  -- Step 1: add edge x a of color i
  let H1 := H ⊔ edge x a
  let c1 := Function.update c s(x, a) i
  have f1 : ¬ H.Adj x a := hx0 a
  have hc1 : IsLinearColoring H1 c1 :=
    extend hH f1 (by omega) (by omega) (not_reachable_of_d_zero hxa hHi_x)
  have h1i : colorClass H1 c1 i = colorClass H c i ⊔ edge x a := by
    simp [H1, c1, paint_update H c f1]
  have h1j : colorClass H1 c1 j = colorClass H c j := by
    simp [H1, c1, paint_update H c f1, hij.symm]
  -- Step 2: add edge x b of color i
  let H2 := H1 ⊔ edge x b
  let c2 := Function.update c1 s(x, b) i
  have f2 : ¬ H1.Adj x b := by
    simp only [H1, sup_adj, edge_adj]; grind [hx0 b]
  have hc2 : IsLinearColoring H2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, d_one _ hxa (fun h => f1 (paint_adj.mp h).1)]; omega
    · rw [h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hHi_x)
        (fun h => not_reachable_of_d_zero hab.symm hdi_b h.2.symm)
        (fun h => not_reachable_of_d_zero hxb.symm hdi_b h.2.symm)
  have h2i : colorClass H2 c2 i = colorClass H1 c1 i ⊔ edge x b := by
    simp [H2, c2, paint_update H1 c1 f2]
  have h2j : colorClass H2 c2 j = colorClass H c j := by
    simp [H2, c2, paint_update H1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge y b of color i
  let H3 := H2 ⊔ edge y b
  let c3 := Function.update c2 s(y, b) i
  have f3 : ¬ H2.Adj y b := by
    simp only [H2, H1, sup_adj, edge_adj]; grind [hy0 b]
  have hc3 : IsLinearColoring H3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, off_edge _ hxy.symm hyb, h1i, off_edge _ hxy.symm hya]; omega
    · rw [h2i, d_two _ hxb (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h2i]
      refine not_reachable_sup_edge ?_ ?_ ?_
      · rw [h1i]
        exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hHi_y)
          (fun h => not_reachable_of_d_zero hxy.symm hHi_y h.1)
          (fun h => not_reachable_of_d_zero hya hHi_y h.1)
      · exact fun h => (not_reachable_sup_edge (not_reachable_of_d_zero hxy.symm hHi_y)
          (fun h' => not_reachable_of_d_zero hxy.symm hHi_y h'.1)
          (fun h' => not_reachable_of_d_zero hya hHi_y h'.1)) (h1i ▸ h.1)
      · exact fun h => (not_reachable_sup_edge (not_reachable_of_d_zero hyb hHi_y)
          (fun h' => not_reachable_of_d_zero hxy.symm hHi_y h'.1)
          (fun h' => not_reachable_of_d_zero hya hHi_y h'.1)) (h1i ▸ h.1)
  have h3i : colorClass H3 c3 i = colorClass H2 c2 i ⊔ edge y b := by
    simp [H3, c3, paint_update H2 c2 f3]
  have h3j : colorClass H3 c3 j = colorClass H c j := by
    simp [H3, c3, paint_update H2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge y u of color i
  let H4 := H3 ⊔ edge y u
  let c4 := Function.update c3 s(y, u) i
  have f4 : ¬ H3.Adj y u := by
    simp only [H3, H2, H1, sup_adj, edge_adj]; grind [hy0 u]
  have h1i_not_bu : ¬ (colorClass H1 c1 i).Reachable b u := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hbu hdi_b)
      (fun h => not_reachable_of_d_zero hxb.symm hdi_b h.1)
      (fun h => not_reachable_of_d_zero hab.symm hdi_b h.1)
  have h1i_not_xu : ¬ (colorClass H1 c1 i).Reachable x u := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxu hHi_x)
      (fun h => hri h.2)
      (fun h => not_reachable_of_d_zero hxu hHi_x h.2)
  have h2i_not_bu : ¬ (colorClass H2 c2 i).Reachable b u := by
    rw [h2i]
    exact not_reachable_sup_edge h1i_not_bu
      (fun h => h1i_not_bu h.2)
      (fun h => h1i_not_xu h.2)
  have h2i_not_yu : ¬ (colorClass H2 c2 i).Reachable y u := by
    rw [h2i]
    have h1y : ∀ v, v ≠ y → ¬ (colorClass H1 c1 i).Reachable y v := fun v hv => by
      rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hv.symm hHi_y)
        (fun h => not_reachable_of_d_zero hxy.symm hHi_y h.1)
        (fun h => not_reachable_of_d_zero hya hHi_y h.1)
    exact not_reachable_sup_edge (h1y u hyu.symm)
      (fun h => h1y x hxy h.1) (fun h => h1y b hyb.symm h.1)
  have hc4 : IsLinearColoring H4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3i, d_one _ hyb (fun h => f3 (paint_adj.mp h).1),
          h2i, off_edge _ hxy.symm hyb, h1i, off_edge _ hxy.symm hya]; omega
    · rw [h3i, off_edge _ hyu.symm hbu.symm, h2i, off_edge _ hxu.symm hbu.symm,
          h1i, off_edge _ hxu.symm hau.symm]; omega
    · rw [h3i]
      exact not_reachable_sup_edge h2i_not_yu
        (fun h => h2i_not_bu h.2) (fun h => h2i_not_yu h.2)
  have h4j : colorClass H4 c4 j = colorClass H c j := by
    simp [H4, c4, paint_update H3 c3 f4, hij.symm, h3j]
  -- Step 5: add edge y a of color j
  let H5 := H4 ⊔ edge y a
  let c5 := Function.update c4 s(y, a) j
  have f5 : ¬ H4.Adj y a := by
    simp only [H4, H3, H2, H1, sup_adj, edge_adj]; grind [hy0 a]
  have hc5 : IsLinearColoring H5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j]; omega
    · rw [h4j]; omega
    · rw [h4j]; exact not_reachable_of_d_zero hya hHj_y
  have h5j : colorClass H5 c5 j = colorClass H c j ⊔ edge y a := by
    simp [H5, c5, paint_update H4 c4 f5, h4j]
  -- Step 6: add edge x y of color j
  let H6 := H5 ⊔ edge x y
  let c6 := Function.update c5 s(x, y) j
  have f6 : ¬ H5.Adj x y := by
    simp only [H5, H4, H3, H2, H1, sup_adj, edge_adj]; grind [hx0 y]
  have hc6 : IsLinearColoring H6 c6 := by
    refine extend hc5 f6 ?_ ?_ ?_
    · rw [h5j, off_edge _ hxy hxa]; omega
    · rw [h5j, d_one _ hya (fun h => hy0 a (paint_adj.mp h).1)]; omega
    · rw [h5j]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxy hHj_x)
        (fun h => not_reachable_of_d_zero hxy hHj_x h.1)
        (fun h => not_reachable_of_d_zero hxa hHj_x h.1)
  have h6j : colorClass H6 c6 j = colorClass H5 c5 j ⊔ edge x y := by
    simp [H6, c6, paint_update H5 c5 f6]
  -- Step 7: add edge x u of color j
  let H7 := H6 ⊔ edge x u
  let c7 := Function.update c6 s(x, u) j
  have f7 : ¬ H6.Adj x u := by
    simp only [H6, H5, H4, H3, H2, H1, sup_adj, edge_adj]; grind [hx0 u]
  have h5j_not_xu : ¬ (colorClass H5 c5 j).Reachable x u := by
    rw [h5j]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxu hHj_x)
      (fun h => not_reachable_of_d_zero hxy hHj_x h.1)
      (fun h => not_reachable_of_d_zero hxa hHj_x h.1)
  have h5j_not_yu : ¬ (colorClass H5 c5 j).Reachable y u := by
    rw [h5j]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hyu hHj_y)
      (fun h => hrj h.2)
      (fun h => not_reachable_of_d_zero hya hHj_y h.1)
  have hc7 : IsLinearColoring H7 c7 := by
    refine extend hc6 f7 ?_ ?_ ?_
    · rw [h6j, d_one _ hxy (fun h => f6 (paint_adj.mp h).1), h5j, off_edge _ hxy hxa]; omega
    · rw [h6j, off_edge _ hxu.symm hyu.symm, h5j, off_edge _ hyu.symm hau.symm]; omega
    · rw [h6j]
      exact not_reachable_sup_edge h5j_not_xu
        (fun h => h5j_not_yu h.2) (fun h => h5j_not_xu h.2)
  exact ⟨c7, hG.symm ▸ hc7⟩

private lemma case3 {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x y : Fin n} {A T : Finset (Fin n)}
    (hd : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (hA : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (hA3 : A.card = 3)
    (hT : T = A)
    (hK : ∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring K c) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  obtain ⟨a, b, u, hab, hau, hbu, hAeq⟩ := card_eq_three.mp hA3
  have hmem : ∀ z, z ∈ A ↔ z = a ∨ z = b ∨ z = u := by simp [hAeq]
  have hxa : G.Adj x a := ((hA a).mp ((hmem a).mpr (Or.inl rfl))).1
  have hya : G.Adj y a := ((hA a).mp ((hmem a).mpr (Or.inl rfl))).2
  have hxb : G.Adj x b := ((hA b).mp ((hmem b).mpr (Or.inr (Or.inl rfl)))).1
  have hyb : G.Adj y b := ((hA b).mp ((hmem b).mpr (Or.inr (Or.inl rfl)))).2
  have hxu : G.Adj x u := ((hA u).mp ((hmem u).mpr (Or.inr (Or.inr rfl)))).1
  have hyu : G.Adj y u := ((hA u).mp ((hmem u).mpr (Or.inr (Or.inr rfl)))).2
  have hxA : x ∉ A := fun hx => ((hA x).mp hx).1.ne rfl
  have hyA : y ∉ A := fun hy => ((hA y).mp hy).2.ne rfl
  have hnab : ¬ G.Adj a b := fun h => no_k4_of_isDegenerate hd hxy hxa hxb hya hyb h
  have hnau : ¬ G.Adj a u := fun h => no_k4_of_isDegenerate hd hxy hxa hxu hya hyu h
  have hnbu : ¬ G.Adj b u := fun h => no_k4_of_isDegenerate hd hxy hxb hxu hyb hyu h
  -- x and y have no neighbors outside {x, y, a, b, u}
  have hx_nbr : ∀ z, G.Adj x z → z = y ∨ z = a ∨ z = b ∨ z = u := by
    intro z hz
    have hsub : insert y A ⊆ G.neighborFinset x := by
      intro w hw
      rw [mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw'
      · exact hxy
      · exact ((hA w).mp hw').1
    have hcard : (insert y A).card = 4 := by rw [card_insert_of_notMem hyA, hA3]
    have hdeg : (G.neighborFinset x).card ≤ 4 := by
      rw [card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree x).trans hmax
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzin : z ∈ insert y A := heq.symm ▸ (mem_neighborFinset ..).mpr hz
    simpa [hAeq] using hzin
  have hy_nbr : ∀ z, G.Adj y z → z = x ∨ z = a ∨ z = b ∨ z = u := by
    intro z hz
    have hsub : insert x A ⊆ G.neighborFinset y := by
      intro w hw
      rw [mem_neighborFinset]
      rcases mem_insert.mp hw with rfl | hw'
      · exact hxy.symm
      · exact ((hA w).mp hw').2
    have hcard : (insert x A).card = 4 := by rw [card_insert_of_notMem hxA, hA3]
    have hdeg : (G.neighborFinset y).card ≤ 4 := by
      rw [card_neighborFinset_eq_degree]
      exact (G.degree_le_maxDegree y).trans hmax
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hzin : z ∈ insert x A := heq.symm ▸ (mem_neighborFinset ..).mpr hz
    simpa [hAeq] using hzin
  let H : SimpleGraph (Fin n) :=
    { Adj := fun p q => p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ G.Adj p q
      symm := ⟨fun _ _ h => ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2.2.2.2.ne rfl⟩ }
  have hH_le_K : H ≤ K := fun p q h =>
    (hK p q).mpr ⟨h.2.2.2.2.ne, h.2.1, h.2.2.2.1, Or.inl ⟨h.1, h.2.2.1, h.2.2.2.2⟩⟩
  have hKeq : K = H ⊔ edge a b ⊔ edge b u ⊔ edge a u := by
    ext p q
    simp only [sup_adj, edge_adj, hK, hT, hAeq, mem_insert, mem_singleton, H]
    constructor
    · rintro ⟨hpq, hpy, hqy, hcases⟩
      rcases hcases with ⟨hpx, hqx, hGpq⟩ | ⟨hpA, hqA⟩ | ⟨rfl, hxT, _⟩ | ⟨rfl, hxT, _⟩
      · exact Or.inl (Or.inl (Or.inl ⟨hpx, hpy, hqx, hqy, hGpq⟩))
      · grind
      · exact (hxA (by simpa [hAeq] using hxT)).elim
      · exact (hxA (by simpa [hAeq] using hxT)).elim
    · intro h
      rcases h with ((⟨hpx, hpy, hqx, hqy, hGpq⟩ | ⟨h1, hpq⟩) | ⟨h2, hpq⟩) | ⟨h3, hpq⟩
      · exact ⟨hGpq.ne, hpy, hqy, Or.inl ⟨hpx, hqx, hGpq⟩⟩
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hya.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩)⟩
        · exact ⟨hpq, hyb.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩)⟩
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hyb.ne.symm, hyu.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩)⟩
        · exact ⟨hpq, hyu.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩)⟩
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hpq, hya.ne.symm, hyu.ne.symm, Or.inr (Or.inl ⟨Or.inl rfl, Or.inr (Or.inr rfl)⟩)⟩
        · exact ⟨hpq, hyu.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩)⟩
  have hGeq : ∀ (a' b' u' : Fin n),
      ({a', b', u'} : Finset (Fin n)) = {a, b, u} →
      G = H ⊔ edge x a' ⊔ edge x b' ⊔ edge y b' ⊔ edge y u' ⊔ edge y a' ⊔ edge x y ⊔ edge x u' := by
    intro a' b' u' hset
    have hmem' : ∀ z, z = a' ∨ z = b' ∨ z = u' ↔ z = a ∨ z = b ∨ z = u := by
      intro z
      have := Finset.ext_iff.mp hset z
      simpa using this
    have hxa' : G.Adj x a' := ((hA a').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' a').mp (Or.inl rfl)))).1
    have hxb' : G.Adj x b' := ((hA b').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' b').mp (Or.inr (Or.inl rfl))))).1
    have hxu' : G.Adj x u' := ((hA u').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' u').mp (Or.inr (Or.inr rfl))))).1
    have hya' : G.Adj y a' := ((hA a').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' a').mp (Or.inl rfl)))).2
    have hyb' : G.Adj y b' := ((hA b').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' b').mp (Or.inr (Or.inl rfl))))).2
    have hyu' : G.Adj y u' := ((hA u').mp (hAeq.symm ▸ (by simpa [hAeq] using (hmem' u').mp (Or.inr (Or.inr rfl))))).2
    ext p q
    simp only [sup_adj, edge_adj, H]
    constructor
    · intro hGpq
      by_cases hpx : p = x
      · subst p
        rcases hx_nbr q hGpq with rfl | hq
        · exact Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxy.ne⟩)
        · rcases (hmem' q).mpr hq with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxa'.ne⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxb'.ne⟩)))))
          · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hxu'.ne⟩
      by_cases hqx : q = x
      · subst q
        rcases hx_nbr p hGpq.symm with rfl | hp
        · exact Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxy.ne.symm⟩)
        · rcases (hmem' p).mpr hp with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxa'.ne.symm⟩))))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxb'.ne.symm⟩)))))
          · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hxu'.ne.symm⟩
      by_cases hpy : p = y
      · subst p
        rcases hy_nbr q hGpq with rfl | hq
        · exact (hqx rfl).elim
        · rcases (hmem' q).mpr hq with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hya'.ne⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hyb'.ne⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hyu'.ne⟩)))
      by_cases hqy : q = y
      · subst q
        rcases hy_nbr p hGpq.symm with rfl | hp
        · exact (hpx rfl).elim
        · rcases (hmem' p).mpr hp with rfl | rfl | rfl
          · exact Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hya'.ne.symm⟩))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hyb'.ne.symm⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hyu'.ne.symm⟩)))
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hpx, hpy, hqx, hqy, hGpq⟩))))))
    · intro h
      rcases h with ((((((⟨_, _, _, _, hGpq⟩ | ⟨h1, _⟩) | ⟨h2, _⟩) | ⟨h3, _⟩) | ⟨h4, _⟩) | ⟨h5, _⟩) | ⟨h6, _⟩) | ⟨h7, _⟩
      · exact hGpq
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxa'; exact hxa'.symm
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb'; exact hxb'.symm
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyb'; exact hyb'.symm
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyu'; exact hyu'.symm
      · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hya'; exact hya'.symm
      · rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
      · rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxu'; exact hxu'.symm
  -- Helper to run case3_ordered for any ordering (a', b', u') of {a, b, u}
  have run : ∀ (a' b' u' : Fin n),
      ({a', b', u'} : Finset (Fin n)) = {a, b, u} →
      a' ≠ b' → a' ≠ u' → b' ≠ u' →
      c s(a', b') = c s(b', u') → c s(a', b') ≠ c s(a', u') →
      ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
    intro a' b' u' hset hab' hau' hbu' heq1 hne2
    let i := c s(a', b')
    let j := c s(a', u')
    have hij : i ≠ j := hne2
    have hmem' : ∀ z, z ∈ ({a', b', u'} : Finset (Fin n)) → z ∈ A := by
      intro z hz; rw [hAeq]; rwa [← hset]
    have hxa' : G.Adj x a' := ((hA a').mp (hmem' a' (by simp))).1
    have hya' : G.Adj y a' := ((hA a').mp (hmem' a' (by simp))).2
    have hxb' : G.Adj x b' := ((hA b').mp (hmem' b' (by simp))).1
    have hyb' : G.Adj y b' := ((hA b').mp (hmem' b' (by simp))).2
    have hxu' : G.Adj x u' := ((hA u').mp (hmem' u' (by simp))).1
    have hyu' : G.Adj y u' := ((hA u').mp (hmem' u' (by simp))).2
    have hnab' : ¬ G.Adj a' b' := fun h => no_k4_of_isDegenerate hd hxy hxa' hxb' hya' hyb' h
    have hnau' : ¬ G.Adj a' u' := fun h => no_k4_of_isDegenerate hd hxy hxa' hxu' hya' hyu' h
    have hnbu' : ¬ G.Adj b' u' := fun h => no_k4_of_isDegenerate hd hxy hxb' hxu' hyb' hyu' h
    have hKeq' : K = H ⊔ edge a' b' ⊔ edge b' u' ⊔ edge a' u' := by
      rw [hKeq]
      ext p q
      simp only [sup_adj, edge_adj]
      have htri : ∀ {p q : Fin n},
          ((p = a ∧ q = b ∨ p = b ∧ q = a) ∧ p ≠ q ∨
           (p = b ∧ q = u ∨ p = u ∧ q = b) ∧ p ≠ q ∨
           (p = a ∧ q = u ∨ p = u ∧ q = a) ∧ p ≠ q) ↔
          (p ∈ ({a, b, u} : Finset (Fin n)) ∧ q ∈ ({a, b, u} : Finset (Fin n)) ∧ p ≠ q) := by
        intro p q; simp; grind
      have htri' : ∀ {p q : Fin n},
          ((p = a' ∧ q = b' ∨ p = b' ∧ q = a') ∧ p ≠ q ∨
           (p = b' ∧ q = u' ∨ p = u' ∧ q = b') ∧ p ≠ q ∨
           (p = a' ∧ q = u' ∨ p = u' ∧ q = a') ∧ p ≠ q) ↔
          (p ∈ ({a', b', u'} : Finset (Fin n)) ∧ q ∈ ({a', b', u'} : Finset (Fin n)) ∧ p ≠ q) := by
        intro p q; simp; grind
      have hiff : ((p = a ∧ q = b ∨ p = b ∧ q = a) ∧ p ≠ q ∨
           (p = b ∧ q = u ∨ p = u ∧ q = b) ∧ p ≠ q ∨
           (p = a ∧ q = u ∨ p = u ∧ q = a) ∧ p ≠ q) ↔
          ((p = a' ∧ q = b' ∨ p = b' ∧ q = a') ∧ p ≠ q ∨
           (p = b' ∧ q = u' ∨ p = u' ∧ q = b') ∧ p ≠ q ∨
           (p = a' ∧ q = u' ∨ p = u' ∧ q = a') ∧ p ≠ q) := by
        rw [htri, htri', hset]
      simp only [or_assoc, hiff]
    have hf1 : ¬ H.Adj a' b' := fun h => hnab' h.2.2.2.2
    have hnbu_H : ¬ H.Adj b' u' := fun h => hnbu' h.2.2.2.2
    have hnau_H : ¬ H.Adj a' u' := fun h => hnau' h.2.2.2.2
    have hf2 : ¬ (H ⊔ edge a' b').Adj b' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hf3 : ¬ (H ⊔ edge a' b' ⊔ edge b' u').Adj a' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hKi : colorClass K c i = colorClass H c i ⊔ edge a' b' ⊔ edge b' u' := by
      rw [hKeq', colorClass_sup_edge hf3, if_neg hij.symm,
          colorClass_sup_edge hf2, if_pos heq1.symm,
          colorClass_sup_edge hf1, if_pos rfl]
    have hKj : colorClass K c j = colorClass H c j ⊔ edge a' u' := by
      rw [hKeq', colorClass_sup_edge hf3, if_pos rfl,
          colorClass_sup_edge hf2, if_neg (heq1 ▸ hij),
          colorClass_sup_edge hf1, if_neg hij]
    have hno1 : ¬ (colorClass H c i).Adj a' b' := fun h => hf1 (paint_adj.mp h).1
    have hno2_H : ¬ (colorClass H c i).Adj b' u' := fun h => hnbu_H (paint_adj.mp h).1
    have hno2 : ¬ (colorClass H c i ⊔ edge a' b').Adj b' u' := by
      simp only [sup_adj, edge_adj]; grind
    have hno3 : ¬ (colorClass H c j).Adj a' u' := fun h => hnau' (paint_adj.mp h).1.2.2.2.2
    have hdi_a' : d (colorClass H c i) a' ≤ 1 := by
      have h2 := (hc i).2 a'
      change d (colorClass K c i) a' ≤ 2 at h2
      rw [hKi, off_edge _ hab' hau', d_one _ hab' hno1] at h2
      omega
    have hdi_b' : d (colorClass H c i) b' = 0 := by
      have h2 := (hc i).2 b'
      change d (colorClass K c i) b' ≤ 2 at h2
      rw [hKi, d_one _ hbu' hno2, d_two _ hab' hno1] at h2
      omega
    have hdi_u' : d (colorClass H c i) u' ≤ 1 := by
      have h2 := (hc i).2 u'
      change d (colorClass K c i) u' ≤ 2 at h2
      rw [hKi, d_two _ hbu' hno2, off_edge _ hau'.symm hbu'.symm] at h2
      omega
    have hdj_a' : d (colorClass H c j) a' ≤ 1 := by
      have h2 := (hc j).2 a'
      change d (colorClass K c j) a' ≤ 2 at h2
      rw [hKj, d_one _ hau' hno3] at h2
      omega
    have hdj_u' : d (colorClass H c j) u' ≤ 1 := by
      have h2 := (hc j).2 u'
      change d (colorClass K c j) u' ≤ 2 at h2
      rw [hKj, d_two _ hau' hno3] at h2
      omega
    have hsubi : colorClass H c i ≤ colorClass K c i := fun _ _ h =>
      paint_adj.mpr ⟨hH_le_K (paint_adj.mp h).1, (paint_adj.mp h).2⟩
    have hsubj : colorClass H c j ≤ colorClass K c j := fun _ _ h =>
      paint_adj.mpr ⟨hH_le_K (paint_adj.mp h).1, (paint_adj.mp h).2⟩
    have hKab_i : (colorClass K c i).Adj a' b' := by
      rw [hKi]; simp [edge_adj, hab']
    have hKbu_i : (colorClass K c i).Adj b' u' := by
      rw [hKi]; simp [edge_adj, hbu']
    have hKau_j : (colorClass K c j).Adj a' u' := by
      rw [hKj]; simp [edge_adj, hau']
    have hri : ¬ (colorClass H c i).Reachable a' u' :=
      no_reach_two hsubi (hc i).1 hKab_i hKbu_i hau' hdi_b'
    have hrj : ¬ (colorClass H c j).Reachable a' u' :=
      no_reach_one hsubj (hc j).1 hKau_j hno3
    exact case3_ordered hij hxy.ne hxa'.ne hxb'.ne hxu'.ne hya'.ne hyb'.ne hyu'.ne
      hab' hau' hbu' (restrict hH_le_K hc) (hGeq a' b' u' hset)
      (fun _ h => h.1 rfl) (fun _ h => h.2.1 rfl)
      hdi_a' hdi_b' hdi_u' hri hdj_a' hdj_u' hrj
  have hKab : K.Adj a b := by rw [hKeq]; simp [edge_adj, hab]
  have hKbu : K.Adj b u := by rw [hKeq]; simp [edge_adj, hbu]
  have hKua : K.Adj u a := by rw [hKeq]; simp [edge_adj, hau.symm]
  have hnm := triangle_nonmono hc hKab hKbu hKua
  by_cases h1 : c s(a, b) = c s(b, u)
  · have h2 : c s(a, b) ≠ c s(a, u) := fun h =>
      hnm ⟨h1, h1.symm.trans (h.trans (congrArg c (Sym2.eq_swap)))⟩
    exact run a b u rfl hab hau hbu h1 h2
  by_cases h2 : c s(b, u) = c s(u, a)
  · have h3 : c s(b, u) ≠ c s(b, a) := fun h => h1 ((congrArg c Sym2.eq_swap).trans h.symm)
    exact run b u a (by ext z; simp only [mem_insert, mem_singleton]; grind) hbu hab.symm hau.symm h2 h3
  · have h3 : c s(u, a) = c s(a, b) := by
      have : ∀ x y z : Fin 2, x ≠ y → y ≠ z → z = x := by decide
      exact this _ _ _ h1 h2
    exact run u a b (by ext z; simp only [mem_insert, mem_singleton]; grind) hau.symm hbu.symm hab h3
      (fun h => h1 (h3.symm.trans (h.trans (congrArg c Sym2.eq_swap))))

/-! ### Case 2: `A.card = 2` -/

private lemma case2_sub1_oriented {G M : SimpleGraph (Fin n)} {c0 : Sym2 (Fin n) → Fin 2}
    {x y a b : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hM : IsLinearColoring M c0)
    (hG : G = M ⊔ edge y a ⊔ edge x a ⊔ edge x b ⊔ edge x y ⊔ edge y b)
    (hno_ya : ¬ M.Adj y a) (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b)
    (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (hdi_a : d (colorClass M c0 i) a = 0)
    (hdi_x : d (colorClass M c0 i) x = 0)
    (hdi_y : d (colorClass M c0 i) y ≤ 1)
    (hdi_b : d (colorClass M c0 i) b ≤ 1)
    (hri_yb : ¬ (colorClass M c0 i).Reachable y b)
    (hdj_x : d (colorClass M c0 j) x ≤ 1)
    (hdj_y : d (colorClass M c0 j) y = 0)
    (hdj_b : d (colorClass M c0 j) b ≤ 1)
    (hrj_xb : ¬ (colorClass M c0 j).Reachable x b) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  -- Step 1: add edge y a of color i
  let M1 := M ⊔ edge y a
  let c1 := Function.update c0 s(y, a) i
  have hc1 : IsLinearColoring M1 c1 :=
    extend hM hno_ya (by omega) (by omega)
      (fun r => not_reachable_of_d_zero hya.symm hdi_a r.symm)
  have h1i : colorClass M1 c1 i = colorClass M c0 i ⊔ edge y a := by
    simp [M1, c1, paint_update M c0 hno_ya]
  have h1j : colorClass M1 c1 j = colorClass M c0 j := by
    simp [M1, c1, paint_update M c0 hno_ya, hij.symm]
  -- Step 2: add edge x a of color i
  let M2 := M1 ⊔ edge x a
  let c2 := Function.update c1 s(x, a) i
  have f2 : ¬ M1.Adj x a := by
    simp only [M1, sup_adj, edge_adj]; grind
  have hc2 : IsLinearColoring M2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, off_edge _ hxy hxa]; omega
    · rw [h1i, d_two _ hya (fun h => hno_ya (paint_adj.mp h).1)]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxa hdi_x)
        (fun h => not_reachable_of_d_zero hxy hdi_x h.1)
        (fun h => not_reachable_of_d_zero hxa hdi_x h.1)
  have h2i : colorClass M2 c2 i = colorClass M1 c1 i ⊔ edge x a := by
    simp [M2, c2, paint_update M1 c1 f2]
  have h2j : colorClass M2 c2 j = colorClass M c0 j := by
    simp [M2, c2, paint_update M1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge x b of color i
  let M3 := M2 ⊔ edge x b
  let c3 := Function.update c2 s(x, b) i
  have f3 : ¬ M2.Adj x b := by
    simp only [M2, M1, sup_adj, edge_adj]; grind
  have h1i_not_xb : ¬ (colorClass M1 c1 i).Reachable x b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hdi_x)
      (fun h => not_reachable_of_d_zero hxy hdi_x h.1)
      (fun h => not_reachable_of_d_zero hxa hdi_x h.1)
  have h1i_not_ab : ¬ (colorClass M1 c1 i).Reachable a b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hab hdi_a)
      (fun h => not_reachable_of_d_zero hya.symm hdi_a h.1)
      (fun h => hri_yb h.2)
  have hc3 : IsLinearColoring M3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, d_one _ hxa (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxy hxa]; omega
    · rw [h2i, off_edge _ hxb.symm hab.symm, h1i, off_edge _ hyb.symm hab.symm]; omega
    · rw [h2i]
      exact not_reachable_sup_edge h1i_not_xb
        (fun h => h1i_not_ab h.2) (fun h => h1i_not_xb h.2)
  have h3j : colorClass M3 c3 j = colorClass M c0 j := by
    simp [M3, c3, paint_update M2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge x y of color j
  let M4 := M3 ⊔ edge x y
  let c4 := Function.update c3 s(x, y) j
  have f4 : ¬ M3.Adj x y := by
    simp only [M3, M2, M1, sup_adj, edge_adj]; grind
  have hc4 : IsLinearColoring M4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3j]; omega
    · rw [h3j]; omega
    · rw [h3j]; exact fun r => not_reachable_of_d_zero hxy.symm hdj_y r.symm
  have h4j : colorClass M4 c4 j = colorClass M c0 j ⊔ edge x y := by
    simp [M4, c4, paint_update M3 c3 f4, h3j]
  -- Step 5: add edge y b of color j
  let M5 := M4 ⊔ edge y b
  let c5 := Function.update c4 s(y, b) j
  have f5 : ¬ M4.Adj y b := by
    simp only [M4, M3, M2, M1, sup_adj, edge_adj]; grind
  have hc5 : IsLinearColoring M5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j, d_two _ hxy (fun h => hno_xy (paint_adj.mp h).1)]; omega
    · rw [h4j, off_edge _ hxb.symm hyb.symm]; omega
    · rw [h4j]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hdj_y)
        (fun h => not_reachable_of_d_zero hxy.symm hdj_y h.1)
        (fun h => hrj_xb h.2)
  exact ⟨c5, hG.symm ▸ hc5⟩

private lemma case2_sub2_oriented {G M : SimpleGraph (Fin n)} {c0 : Sym2 (Fin n) → Fin 2}
    {x y a b : Fin n} {i j : Fin 2} (hij : i ≠ j)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hM : IsLinearColoring M c0)
    (hG : G = M ⊔ edge x a ⊔ edge x y ⊔ edge y b ⊔ edge x b ⊔ edge y a)
    (hno_xa : ¬ M.Adj x a) (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (hno_xb : ¬ M.Adj x b) (hno_ya : ¬ M.Adj y a)
    (hdi_x : d (colorClass M c0 i) x = 0)
    (hdi_y : d (colorClass M c0 i) y = 0)
    (hdi_a : d (colorClass M c0 i) a ≤ 1)
    (hdi_b : d (colorClass M c0 i) b ≤ 1)
    (hri_ab : ¬ (colorClass M c0 i).Reachable a b)
    (hdj_x : d (colorClass M c0 j) x ≤ 1)
    (hdj_y : d (colorClass M c0 j) y ≤ 1)
    (hdj_a : d (colorClass M c0 j) a ≤ 1)
    (hdj_b : d (colorClass M c0 j) b ≤ 1)
    (hrj_xy : ¬ (colorClass M c0 j).Reachable x y)
    (hrj_xb : ¬ (colorClass M c0 j).Reachable x b)
    (hrj_yb : ¬ (colorClass M c0 j).Reachable y b)
    (hrj_ya : ¬ (colorClass M c0 j).Reachable y a) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  -- Step 1: add edge x a of color i
  let M1 := M ⊔ edge x a
  let c1 := Function.update c0 s(x, a) i
  have hc1 : IsLinearColoring M1 c1 :=
    extend hM hno_xa (by omega) (by omega) (not_reachable_of_d_zero hxa hdi_x)
  have h1i : colorClass M1 c1 i = colorClass M c0 i ⊔ edge x a := by
    simp [M1, c1, paint_update M c0 hno_xa]
  have h1j : colorClass M1 c1 j = colorClass M c0 j := by
    simp [M1, c1, paint_update M c0 hno_xa, hij.symm]
  -- Step 2: add edge x y of color i
  let M2 := M1 ⊔ edge x y
  let c2 := Function.update c1 s(x, y) i
  have f2 : ¬ M1.Adj x y := by
    simp only [M1, sup_adj, edge_adj]; grind
  have hc2 : IsLinearColoring M2 c2 := by
    refine extend hc1 f2 ?_ ?_ ?_
    · rw [h1i, d_one _ hxa (fun h => hno_xa (paint_adj.mp h).1)]; omega
    · rw [h1i, off_edge _ hxy.symm hya]; omega
    · rw [h1i]
      exact not_reachable_sup_edge (not_reachable_of_d_zero hxy hdi_x)
        (fun h => not_reachable_of_d_zero hya hdi_y h.2.symm)
        (fun h => not_reachable_of_d_zero hxy.symm hdi_y h.2.symm)
  have h2i : colorClass M2 c2 i = colorClass M1 c1 i ⊔ edge x y := by
    simp [M2, c2, paint_update M1 c1 f2]
  have h2j : colorClass M2 c2 j = colorClass M c0 j := by
    simp [M2, c2, paint_update M1 c1 f2, hij.symm, h1j]
  -- Step 3: add edge y b of color i
  let M3 := M2 ⊔ edge y b
  let c3 := Function.update c2 s(y, b) i
  have f3 : ¬ M2.Adj y b := by
    simp only [M2, M1, sup_adj, edge_adj]; grind
  have h1i_not_xb : ¬ (colorClass M1 c1 i).Reachable x b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hxb hdi_x)
      (fun h => hri_ab h.2)
      (fun h => not_reachable_of_d_zero hxb hdi_x h.2)
  have h1i_not_yb : ¬ (colorClass M1 c1 i).Reachable y b := by
    rw [h1i]
    exact not_reachable_sup_edge (not_reachable_of_d_zero hyb hdi_y)
      (fun h => not_reachable_of_d_zero hxy.symm hdi_y h.1)
      (fun h => not_reachable_of_d_zero hya hdi_y h.1)
  have hc3 : IsLinearColoring M3 c3 := by
    refine extend hc2 f3 ?_ ?_ ?_
    · rw [h2i, d_two _ hxy (fun h => f2 (paint_adj.mp h).1), h1i, off_edge _ hxy.symm hya]; omega
    · rw [h2i, off_edge _ hxb.symm hyb.symm, h1i, off_edge _ hxb.symm hab.symm]; omega
    · rw [h2i]
      exact not_reachable_sup_edge h1i_not_yb
        (fun h => h1i_not_yb h.2) (fun h => h1i_not_xb h.2)
  have h3j : colorClass M3 c3 j = colorClass M c0 j := by
    simp [M3, c3, paint_update M2 c2 f3, hij.symm, h2j]
  -- Step 4: add edge x b of color j
  let M4 := M3 ⊔ edge x b
  let c4 := Function.update c3 s(x, b) j
  have f4 : ¬ M3.Adj x b := by
    simp only [M3, M2, M1, sup_adj, edge_adj]; grind
  have hc4 : IsLinearColoring M4 c4 := by
    refine extend hc3 f4 ?_ ?_ ?_
    · rw [h3j]; omega
    · rw [h3j]; omega
    · rw [h3j]; exact hrj_xb
  have h4j : colorClass M4 c4 j = colorClass M c0 j ⊔ edge x b := by
    simp [M4, c4, paint_update M3 c3 f4, h3j]
  -- Step 5: add edge y a of color j
  let M5 := M4 ⊔ edge y a
  let c5 := Function.update c4 s(y, a) j
  have f5 : ¬ M4.Adj y a := by
    simp only [M4, M3, M2, M1, sup_adj, edge_adj]; grind
  have hc5 : IsLinearColoring M5 c5 := by
    refine extend hc4 f5 ?_ ?_ ?_
    · rw [h4j, off_edge _ hxy.symm hyb]; omega
    · rw [h4j, off_edge _ hxa.symm hab]; omega
    · rw [h4j]
      exact not_reachable_sup_edge hrj_ya
        (fun h => hrj_xy h.1.symm)
        (fun h => hrj_yb h.1)
  exact ⟨c5, hG.symm ▸ hc5⟩

private lemma case2_sub1 {G K K' M : SimpleGraph (Fin n)}
    {c c0 : Sym2 (Fin n) → Fin 2} {x y a b : Fin n}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : IsLinearColoring K c) (hK'_le : K' ≤ K)
    (hKeq : K = K' ⊔ edge x a ⊔ edge a b ⊔ edge x b)
    (hG_eq : G = M ⊔ edge y a ⊔ edge x a ⊔ edge x b ⊔ edge x y ⊔ edge y b)
    (hM_lc : IsLinearColoring M c0) (hM_dx : d M x ≤ 1) (hM_dy : d M y ≤ 1)
    (hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v)
    (hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x)
    (hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v)
    (hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v)
    (hf1 : ¬ K'.Adj x a) (hf_ab : ¬ K'.Adj a b) (hf_xb : ¬ K'.Adj x b)
    (hno_ya : ¬ M.Adj y a) (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b)
    (hno_xy : ¬ M.Adj x y) (hno_yb : ¬ M.Adj y b)
    (heq1 : c s(x, a) = c s(a, b)) (hne2 : c s(x, a) ≠ c s(x, b)) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  let i := c s(x, a)
  let j := c s(x, b)
  have hij : i ≠ j := hne2
  have hf2 : ¬ (K' ⊔ edge x a).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hf3 : ¬ (K' ⊔ edge x a ⊔ edge a b).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hKi : colorClass K c i = colorClass K' c i ⊔ edge x a ⊔ edge a b := by
    rw [hKeq, colorClass_sup_edge hf3, if_neg hij.symm,
        colorClass_sup_edge hf2, if_pos heq1.symm,
        colorClass_sup_edge hf1, if_pos rfl]
  have hKj : colorClass K c j = colorClass K' c j ⊔ edge x b := by
    rw [hKeq, colorClass_sup_edge hf3, if_pos rfl,
        colorClass_sup_edge hf2, if_neg (heq1 ▸ hij),
        colorClass_sup_edge hf1, if_neg hij]
  have hno1 : ¬ (colorClass K' c i).Adj x a := fun h => hf1 (paint_adj.mp h).1
  have hno_ab : ¬ (colorClass K' c i).Adj a b := fun h => hf_ab (paint_adj.mp h).1
  have hno2 : ¬ (colorClass K' c i ⊔ edge x a).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hno3 : ¬ (colorClass K' c j).Adj x b := fun h => hf_xb (paint_adj.mp h).1
  have hdK'i_x : d (colorClass K' c i) x ≤ 1 := by
    have h2 := (hc i).2 x; change d (colorClass K c i) x ≤ 2 at h2
    rw [hKi, off_edge _ hxa hxb, d_one _ hxa hno1] at h2; omega
  have hdK'i_a : d (colorClass K' c i) a = 0 := by
    have h2 := (hc i).2 a; change d (colorClass K c i) a ≤ 2 at h2
    rw [hKi, d_one _ hab hno2, d_two _ hxa hno1] at h2; omega
  have hdK'i_b : d (colorClass K' c i) b ≤ 1 := by
    have h2 := (hc i).2 b; change d (colorClass K c i) b ≤ 2 at h2
    rw [hKi, d_two _ hab hno2, off_edge _ hxb.symm hab.symm] at h2; omega
  have hdK'j_x : d (colorClass K' c j) x ≤ 1 := by
    have h2 := (hc j).2 x; change d (colorClass K c j) x ≤ 2 at h2
    rw [hKj, d_one _ hxb hno3] at h2; omega
  have hdK'j_b : d (colorClass K' c j) b ≤ 1 := by
    have h2 := (hc j).2 b; change d (colorClass K c j) b ≤ 2 at h2
    rw [hKj, d_two _ hxb hno3] at h2; omega
  have hsubi : colorClass K' c i ≤ colorClass K c i := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hsubj : colorClass K' c j ≤ colorClass K c j := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hnrK'i : ¬ (colorClass K' c i).Reachable x b :=
    no_reach_two hsubi (hc i).1 (by rw [hKi]; simp [edge_adj, hxa])
      (by rw [hKi]; simp [edge_adj, hab]) hxb hdK'i_a
  have hnrK'j : ¬ (colorClass K' c j).Reachable x b :=
    no_reach_one hsubj (hc j).1 (by rw [hKj]; simp [edge_adj, hxb]) hno3
  have hdi_a : d (colorClass M c0 i) a = 0 := by rw [hM_deg_other i a hxa.symm hya.symm, hdK'i_a]
  have hdi_b : d (colorClass M c0 i) b ≤ 1 := by rw [hM_deg_other i b hxb.symm hyb.symm]; exact hdK'i_b
  have hdj_b : d (colorClass M c0 j) b ≤ 1 := by rw [hM_deg_other j b hxb.symm hyb.symm]; exact hdK'j_b
  have hsum_i : d (colorClass M c0 i) x + d (colorClass M c0 i) y ≤ 1 := by rw [hM_deg_xy i]; exact hdK'i_x
  have hsum_j : d (colorClass M c0 j) x + d (colorClass M c0 j) y ≤ 1 := by rw [hM_deg_xy j]; exact hdK'j_x
  have hsum_x : d (colorClass M c0 i) x + d (colorClass M c0 j) x ≤ 1 := by
    rw [split_d_ij M c0 hij x]; exact hM_dx
  have hsum_y : d (colorClass M c0 i) y + d (colorClass M c0 j) y ≤ 1 := by
    rw [split_d_ij M c0 hij y]; exact hM_dy
  have hri_xb : ¬ (colorClass M c0 i).Reachable x b := fun r => hnrK'i (hM_reach_x i hyb.symm r)
  have hri_yb : ¬ (colorClass M c0 i).Reachable y b := fun r => hnrK'i (hM_reach_y i hyb.symm r)
  have hrj_xb : ¬ (colorClass M c0 j).Reachable x b := fun r => hnrK'j (hM_reach_x j hyb.symm r)
  have hrj_yb : ¬ (colorClass M c0 j).Reachable y b := fun r => hnrK'j (hM_reach_y j hyb.symm r)
  have hG2 : G = M ⊔ edge x a ⊔ edge y a ⊔ edge y b ⊔ edge y x ⊔ edge x b := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  have hcase : (d (colorClass M c0 i) x = 0 ∧ d (colorClass M c0 j) y = 0) ∨
      (d (colorClass M c0 i) y = 0 ∧ d (colorClass M c0 j) x = 0) := by omega
  rcases hcase with ⟨hix0, hjy0⟩ | ⟨hiy0, hjx0⟩
  · exact case2_sub1_oriented hij hxy hxa hxb hya hyb hab hM_lc hG_eq
      hno_ya hno_xa hno_xb hno_xy hno_yb
      hdi_a hix0 (by omega) hdi_b hri_yb (by omega) hjy0 hdj_b hrj_xb
  · exact case2_sub1_oriented hij hxy.symm hya hyb hxa hxb hab hM_lc hG2
      hno_xa hno_ya hno_yb (fun h => hno_xy h.symm) hno_xb
      hdi_a hiy0 (by omega) hdi_b hri_xb (by omega) hjx0 hdj_b hrj_yb

private lemma case2_sub2 {G K K' M : SimpleGraph (Fin n)}
    {c c0 : Sym2 (Fin n) → Fin 2} {x y a b : Fin n}
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : IsLinearColoring K c) (hK'_le : K' ≤ K)
    (hKeq : K = K' ⊔ edge x a ⊔ edge x b ⊔ edge a b)
    (hG_eq : G = M ⊔ edge x a ⊔ edge x b ⊔ edge y a ⊔ edge y b ⊔ edge x y)
    (hM_lc : IsLinearColoring M c0) (hM_dx : d M x ≤ 1) (hM_dy : d M y ≤ 1)
    (hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v)
    (hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x)
    (hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v)
    (hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v)
    (hM_reach_oo : ∀ (k : Fin 2) {u v : Fin n}, u ≠ y → v ≠ y →
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable u v)
    (hM_not_xy : ∀ k : Fin 2, ¬ (colorClass M c0 k).Reachable x y)
    (hf1 : ¬ K'.Adj x a) (hf_xb : ¬ K'.Adj x b) (hf_ab : ¬ K'.Adj a b)
    (hno_xa : ¬ M.Adj x a) (hno_xb : ¬ M.Adj x b) (hno_ya : ¬ M.Adj y a)
    (hno_yb : ¬ M.Adj y b) (hno_xy : ¬ M.Adj x y)
    (h1 : c s(x, a) ≠ c s(a, b)) (h2 : c s(x, b) ≠ c s(b, a)) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  let i := c s(x, a)
  let j := c s(a, b)
  have hij : i ≠ j := h1
  have hxb_eq : c s(x, b) = i := by
    have hxb_ne_j : c s(x, b) ≠ j := fun h => h2 (h.trans (congrArg c Sym2.eq_swap))
    have : ∀ p q r : Fin 2, p ≠ r → q ≠ r → q = p := by decide
    exact this i (c s(x, b)) j hij hxb_ne_j
  have hf2 : ¬ (K' ⊔ edge x a).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hf3 : ¬ (K' ⊔ edge x a ⊔ edge x b).Adj a b := by
    simp only [sup_adj, edge_adj]; grind
  have hKi : colorClass K c i = colorClass K' c i ⊔ edge x a ⊔ edge x b := by
    rw [hKeq, colorClass_sup_edge hf3, if_neg hij.symm,
        colorClass_sup_edge hf2, if_pos hxb_eq,
        colorClass_sup_edge hf1, if_pos rfl]
  have hKj : colorClass K c j = colorClass K' c j ⊔ edge a b := by
    rw [hKeq, colorClass_sup_edge hf3, if_pos rfl,
        colorClass_sup_edge hf2, if_neg (hxb_eq ▸ hij),
        colorClass_sup_edge hf1, if_neg hij]
  have hno1 : ¬ (colorClass K' c i).Adj x a := fun h => hf1 (paint_adj.mp h).1
  have hno_xb' : ¬ (colorClass K' c i).Adj x b := fun h => hf_xb (paint_adj.mp h).1
  have hno2 : ¬ (colorClass K' c i ⊔ edge x a).Adj x b := by
    simp only [sup_adj, edge_adj]; grind
  have hno3 : ¬ (colorClass K' c j).Adj a b := fun h => hf_ab (paint_adj.mp h).1
  have hdK'i_x : d (colorClass K' c i) x = 0 := by
    have h2' := (hc i).2 x; change d (colorClass K c i) x ≤ 2 at h2'
    rw [hKi, d_one _ hxb hno2, d_one _ hxa hno1] at h2'; omega
  have hdK'i_a : d (colorClass K' c i) a ≤ 1 := by
    have h2' := (hc i).2 a; change d (colorClass K c i) a ≤ 2 at h2'
    rw [hKi, off_edge _ hxa.symm hab, d_two _ hxa hno1] at h2'; omega
  have hdK'i_b : d (colorClass K' c i) b ≤ 1 := by
    have h2' := (hc i).2 b; change d (colorClass K c i) b ≤ 2 at h2'
    rw [hKi, d_two _ hxb hno2, off_edge _ hxb.symm hab.symm] at h2'; omega
  have hdK'j_a : d (colorClass K' c j) a ≤ 1 := by
    have h2' := (hc j).2 a; change d (colorClass K c j) a ≤ 2 at h2'
    rw [hKj, d_one _ hab hno3] at h2'; omega
  have hdK'j_b : d (colorClass K' c j) b ≤ 1 := by
    have h2' := (hc j).2 b; change d (colorClass K c j) b ≤ 2 at h2'
    rw [hKj, d_two _ hab hno3] at h2'; omega
  have hsubi : colorClass K' c i ≤ colorClass K c i := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hsubj : colorClass K' c j ≤ colorClass K c j := fun _ _ h =>
    paint_adj.mpr ⟨hK'_le (paint_adj.mp h).1, (paint_adj.mp h).2⟩
  have hnrK'i_ab : ¬ (colorClass K' c i).Reachable a b :=
    no_reach_two hsubi (hc i).1 (by rw [hKi]; simp [edge_adj, hxa.symm])
      (by rw [hKi]; simp [edge_adj, hxb]) hab hdK'i_x
  have hnrK'j_ab : ¬ (colorClass K' c j).Reachable a b :=
    no_reach_one hsubj (hc j).1 (by rw [hKj]; simp [edge_adj, hab]) hno3
  have hdi_x : d (colorClass M c0 i) x = 0 := by have := hM_deg_xy i; omega
  have hdi_y : d (colorClass M c0 i) y = 0 := by have := hM_deg_xy i; omega
  have hdi_a : d (colorClass M c0 i) a ≤ 1 := by rw [hM_deg_other i a hxa.symm hya.symm]; exact hdK'i_a
  have hdi_b : d (colorClass M c0 i) b ≤ 1 := by rw [hM_deg_other i b hxb.symm hyb.symm]; exact hdK'i_b
  have hdj_x : d (colorClass M c0 j) x ≤ 1 := (d_mono (colorClass_le M c0 j) x).trans hM_dx
  have hdj_y : d (colorClass M c0 j) y ≤ 1 := (d_mono (colorClass_le M c0 j) y).trans hM_dy
  have hdj_a : d (colorClass M c0 j) a ≤ 1 := by rw [hM_deg_other j a hxa.symm hya.symm]; exact hdK'j_a
  have hdj_b : d (colorClass M c0 j) b ≤ 1 := by rw [hM_deg_other j b hxb.symm hyb.symm]; exact hdK'j_b
  have hri_ab : ¬ (colorClass M c0 i).Reachable a b := fun r =>
    hnrK'i_ab (hM_reach_oo i hya.symm hyb.symm r)
  have hG_ab1 : G = M ⊔ edge x a ⊔ edge x y ⊔ edge y b ⊔ edge x b ⊔ edge y a := by
    rw [hG_eq]; ac_rfl
  have hG_ab2 : G = M ⊔ edge y a ⊔ edge y x ⊔ edge x b ⊔ edge y b ⊔ edge x a := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  have hG_ba1 : G = M ⊔ edge x b ⊔ edge x y ⊔ edge y a ⊔ edge x a ⊔ edge y b := by
    rw [hG_eq]; ac_rfl
  have hG_ba2 : G = M ⊔ edge y b ⊔ edge y x ⊔ edge x a ⊔ edge y a ⊔ edge x b := by
    rw [hG_eq, edge_comm y x]; ac_rfl
  by_cases hrb : (colorClass K' c j).Reachable x b
  · have hra : ¬ (colorClass K' c j).Reachable x a := fun h => hnrK'j_ab (h.symm.trans hrb)
    have hrj_xa : ¬ (colorClass M c0 j).Reachable x a := fun r => hra (hM_reach_x j hya.symm r)
    have hrj_ya : ¬ (colorClass M c0 j).Reachable y a := fun r => hra (hM_reach_y j hya.symm r)
    by_cases hyb_r : (colorClass M c0 j).Reachable y b
    · have hxb_nr : ¬ (colorClass M c0 j).Reachable x b := fun h => hM_not_xy j (h.trans hyb_r.symm)
      exact case2_sub2_oriented hij hxy.symm hyb hya hxb hxa hab.symm hM_lc hG_ba2
        hno_yb (fun h => hno_xy h.symm) hno_xa hno_ya hno_xb
        hdi_y hdi_x hdi_b hdi_a (fun r => hri_ab r.symm) hdj_y hdj_x hdj_b hdj_a
        (fun r => hM_not_xy j r.symm) hrj_ya hrj_xa hxb_nr
    · exact case2_sub2_oriented hij hxy hxb hxa hyb hya hab.symm hM_lc hG_ba1
        hno_xb hno_xy hno_ya hno_xa hno_yb
        hdi_x hdi_y hdi_b hdi_a (fun r => hri_ab r.symm) hdj_x hdj_y hdj_b hdj_a
        (hM_not_xy j) hrj_xa hrj_ya hyb_r
  · have hrj_xb : ¬ (colorClass M c0 j).Reachable x b := fun r => hrb (hM_reach_x j hyb.symm r)
    have hrj_yb : ¬ (colorClass M c0 j).Reachable y b := fun r => hrb (hM_reach_y j hyb.symm r)
    by_cases hya_r : (colorClass M c0 j).Reachable y a
    · have hxa_nr : ¬ (colorClass M c0 j).Reachable x a := fun h => hM_not_xy j (h.trans hya_r.symm)
      exact case2_sub2_oriented hij hxy.symm hya hyb hxa hxb hab hM_lc hG_ab2
        hno_ya (fun h => hno_xy h.symm) hno_xb hno_yb hno_xa
        hdi_y hdi_x hdi_a hdi_b hri_ab hdj_y hdj_x hdj_a hdj_b
        (fun r => hM_not_xy j r.symm) hrj_yb hrj_xb hxa_nr
    · exact case2_sub2_oriented hij hxy hxa hxb hya hyb hab hM_lc hG_ab1
        hno_xa hno_xy hno_yb hno_xb hno_ya
        hdi_x hdi_y hdi_a hdi_b hri_ab hdj_x hdj_y hdj_a hdj_b
        (hM_not_xy j) hrj_xb hrj_yb hya_r

private lemma case2 {G K : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {x y : Fin n} {A T : Finset (Fin n)}
    (hd : IsDegenerate G 2) (hmax : G.maxDegree ≤ 4) (hxy : G.Adj x y)
    (hA : ∀ z, z ∈ A ↔ G.Adj x z ∧ G.Adj y z) (hA2 : A.card = 2)
    (hT : T = insert x A)
    (hK : ∀ u v, K.Adj u v ↔ u ≠ v ∧ u ≠ y ∧ v ≠ y ∧
      ((u ≠ x ∧ v ≠ x ∧ G.Adj u v) ∨ (u ∈ T ∧ v ∈ T) ∨
       (u = x ∧ x ∈ T ∧ (G.Adj x v ∨ G.Adj y v)) ∨
       (v = x ∧ x ∈ T ∧ (G.Adj x u ∨ G.Adj y u))))
    {c : Sym2 (Fin n) → Fin 2} (hc : IsLinearColoring K c) :
    ∃ f : Sym2 (Fin n) → Fin 2, IsLinearColoring G f := by
  obtain ⟨a, b, hab, hAeq⟩ := card_eq_two.mp hA2
  have hxa : G.Adj x a := ((hA a).mp (by simp [hAeq])).1
  have hya : G.Adj y a := ((hA a).mp (by simp [hAeq])).2
  have hxb : G.Adj x b := ((hA b).mp (by simp [hAeq])).1
  have hyb : G.Adj y b := ((hA b).mp (by simp [hAeq])).2
  have hnab : ¬ G.Adj a b := fun h => no_k4_of_isDegenerate hd hxy hxa hxb hya hyb h
  have hTeq : T = {x, a, b} := by rw [hT, hAeq]
  have hxT : x ∈ T := by rw [hTeq]; simp
  let S : Finset (Fin n) := {x, y, a, b}
  let K' : SimpleGraph (Fin n) :=
    { Adj := fun u v => K.Adj u v ∧ ¬ (u ∈ T ∧ v ∈ T)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun ht => h.2 ⟨ht.2, ht.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let M : SimpleGraph (Fin n) :=
    { Adj := fun u v => G.Adj u v ∧ ¬ (u ∈ S ∧ v ∈ S)
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hs => h.2 ⟨hs.2, hs.1⟩⟩⟩
      loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hK'_le : K' ≤ K := fun _ _ h => h.1
  have hK'c : IsLinearColoring K' c := restrict hK'_le hc
  have hK'y : ∀ v, ¬ K'.Adj y v := fun v h => ((hK y v).mp h.1).2.1 rfl
  -- Projection π sends y to x and fixes all other vertices
  let π : Fin n → Fin n := fun v => if v = y then x else v
  let c0 : Sym2 (Fin n) → Fin 2 := fun e => c (Sym2.map π e)
  have hπ_map : ∀ u v, M.Adj u v → K'.Adj (π u) (π v) := by
    intro u v ⟨hGuv, hnotS⟩
    have hnot_both_xy : ¬ (u ∈ ({x, y} : Finset (Fin n)) ∧ v ∈ ({x, y} : Finset (Fin n))) := by
      rintro ⟨hu, hv⟩
      exact hnotS ⟨by simp only [S, mem_insert, mem_singleton] at hu ⊢; grind,
                   by simp only [S, mem_insert, mem_singleton] at hv ⊢; grind⟩
    by_cases huy : u = y
    · subst u
      have hvy : v ≠ y := hGuv.ne.symm
      have hvx : v ≠ x := fun h => hnot_both_xy ⟨by simp, by simp [h]⟩
      have hva : v ≠ a := fun h => hnotS ⟨by simp [S], by simp [S, h]⟩
      have hvb : v ≠ b := fun h => hnotS ⟨by simp [S], by simp [S, h]⟩
      have hvT : v ∉ T := by simp [hTeq, hvx, hva, hvb]
      simp only [π, ite_true, if_neg hvy]
      refine ⟨(hK x v).mpr ⟨hvx.symm, hxy.ne, hvy, Or.inr (Or.inr (Or.inl ⟨rfl, hxT, Or.inr hGuv⟩))⟩,
        fun ht => hvT ht.2⟩
    by_cases hvy : v = y
    · subst v
      have hux : u ≠ x := fun h => hnot_both_xy ⟨by simp [h], by simp⟩
      have hua : u ≠ a := fun h => hnotS ⟨by simp [S, h], by simp [S]⟩
      have hub : u ≠ b := fun h => hnotS ⟨by simp [S, h], by simp [S]⟩
      have huT : u ∉ T := by simp [hTeq, hux, hua, hub]
      simp only [π, if_neg huy, ite_true]
      refine ⟨(hK u x).mpr ⟨hux, huy, hxy.ne, Or.inr (Or.inr (Or.inr ⟨rfl, hxT, Or.inr hGuv.symm⟩))⟩,
        fun ht => huT ht.1⟩
    · simp only [π, if_neg huy, if_neg hvy]
      have hnotT : ¬ (u ∈ T ∧ v ∈ T) := by
        rintro ⟨hu, hv⟩
        exact hnotS ⟨by simp only [hTeq, S, mem_insert, mem_singleton] at hu ⊢; grind,
                     by simp only [hTeq, S, mem_insert, mem_singleton] at hv ⊢; grind⟩
      refine ⟨(hK u v).mpr ⟨hGuv.ne, huy, hvy, ?_⟩, hnotT⟩
      by_cases hux : u = x
      · subst u; exact Or.inr (Or.inr (Or.inl ⟨rfl, hxT, Or.inl hGuv⟩))
      by_cases hvx : v = x
      · subst v; exact Or.inr (Or.inr (Or.inr ⟨rfl, hxT, Or.inl hGuv.symm⟩))
      exact Or.inl ⟨hux, hvx, hGuv⟩
  have hπ_edge_inj : ∀ {u1 v1 u2 v2 : Fin n},
      M.Adj u1 v1 → M.Adj u2 v2 →
      Sym2.map π s(u1, v1) = Sym2.map π s(u2, v2) → s(u1, v1) = s(u2, v2) := by
    intro u1 v1 u2 v2 h1 h2 hEq
    have hnotA : ∀ w, M.Adj x w → ¬ M.Adj y w := by
      intro w hxw hyw
      have hwA : w ∈ A := (hA w).mpr ⟨hxw.1, hyw.1⟩
      rw [hAeq] at hwA
      exact hxw.2 ⟨by simp [S], by simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind⟩
    have hEq' : (π u1 = π u2 ∧ π v1 = π v2) ∨ (π u1 = π v2 ∧ π v1 = π u2) := by
      simpa [Sym2.eq_iff] using hEq
    have hfib : ∀ {p q : Fin n}, π p = π q → p = q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
      intro p q hpq
      simp only [π] at hpq
      split_ifs at hpq with hp hq hq
      · exact Or.inl (hp.trans hq.symm)
      · exact Or.inr (Or.inr ⟨hp, hpq.symm⟩)
      · exact Or.inr (Or.inl ⟨hpq, hq⟩)
      · exact Or.inl hpq
    have check_pair : ∀ {a1 b1 a2 b2 : Fin n}, M.Adj a1 b1 → M.Adj a2 b2 →
        π a1 = π a2 → π b1 = π b2 → a1 = a2 ∧ b1 = b2 := by
      intro a1 b1 a2 b2 ha1 ha2 ha hb
      rcases hfib ha with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩
        · exact (hnotA a1 ha1.symm ha2.symm).elim
        · exact (hnotA a1 ha2.symm ha1.symm).elim
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hnotA b1 ha1 ha2).elim
        · exact (ha1.1.ne rfl).elim
        · exact (ha1.2 ⟨by simp [S], by simp [S]⟩).elim
      · rcases hfib hb with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (hnotA b1 ha2 ha1).elim
        · exact (ha1.2 ⟨by simp [S], by simp [S]⟩).elim
        · exact (ha1.1.ne rfl).elim
    rcases hEq' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · obtain ⟨rfl, rfl⟩ := check_pair h1 h2 ha hb
      rfl
    · obtain ⟨rfl, rfl⟩ := check_pair h1 h2.symm ha hb
      exact Sym2.eq_swap
  let φ (k : Fin 2) : colorClass M c0 k →g colorClass K' c k :=
    { toFun := π
      map_rel' := fun {u v} h => by
        obtain ⟨hMuv, hc0⟩ := paint_adj.mp h
        exact paint_adj.mpr ⟨hπ_map u v hMuv, hc0⟩ }
  -- Map of a trail in colorClass M c0 k under φ k is a trail in colorClass K' c k
  have hmap_trail : ∀ (k : Fin 2) {u v : Fin n} (p : (colorClass M c0 k).Walk u v),
      p.IsTrail → (p.map (φ k)).IsTrail := by
    intro k u v p htr
    refine ⟨?_⟩
    rw [Walk.edges_map]
    refine List.Nodup.map_on ?_ htr.edges_nodup
    intro e1 he1 e2 he2 hmap
    induction e1 using Sym2.ind with
    | _ u1 v1 =>
      induction e2 using Sym2.ind with
      | _ u2 v2 =>
        exact hπ_edge_inj (paint_adj.mp (p.adj_of_mem_edges he1)).1
          (paint_adj.mp (p.adj_of_mem_edges he2)).1 hmap
  have hM_acyclic : ∀ k : Fin 2, (colorClass M c0 k).IsAcyclic := by
    intro k v p hp
    let q := p.map (φ k)
    have hqne : q ≠ .nil := by
      intro hnil
      have hlen := congrArg Walk.length hnil
      simp only [q, Walk.length_map, Walk.length_nil] at hlen
      cases p with
      | nil => exact hp.ne_nil rfl
      | cons _ _ => simp at hlen
    exact no_nonempty_closed_trail (hK'c k).1 q.length q rfl (hmap_trail k p hp.isTrail) hqne
  have hM_not_xy : ∀ k : Fin 2, ¬ (colorClass M c0 k).Reachable x y := by
    intro k ⟨p⟩
    let p' := p.toPath
    have hπx : π x = x := if_neg hxy.ne
    have hπy : π y = x := if_pos rfl
    let q0 : (colorClass K' c k).Walk (π x) (π y) := p'.val.map (φ k)
    let q : (colorClass K' c k).Walk x x := q0.copy hπx hπy
    have hqtr : q.IsTrail := by
      rw [Walk.isTrail_copy]
      exact hmap_trail k p'.val p'.property.isTrail
    have hqne : q ≠ .nil := by
      intro hnil
      have hlen := congrArg Walk.length hnil
      simp only [q, q0, Walk.length_copy, Walk.length_map, Walk.length_nil] at hlen
      have := Walk.eq_of_length_eq_zero hlen
      exact hxy.ne this
    exact no_nonempty_closed_trail (hK'c k).1 q.length q rfl hqtr hqne
  -- Degree relations between M and K'
  have hM_dx : d M x ≤ 1 := by
    let _ : DecidableRel M.Adj := Classical.decRel _
    unfold d
    rw [← degree_eq_ncard, ← card_neighborFinset_eq_degree]
    have hsub : M.neighborFinset x ⊆ G.neighborFinset x \ insert y A := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [mem_sdiff, mem_neighborFinset]
      refine ⟨hw.1, fun h => hw.2 ⟨by simp [S], ?_⟩⟩
      rcases mem_insert.mp h with rfl | hwA
      · simp [S]
      · rw [hAeq] at hwA; simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind
    exact (card_le_card hsub).trans (spare_edges hmax hxy hA (by omega)).2
  have hM_dy : d M y ≤ 1 := by
    let _ : DecidableRel M.Adj := Classical.decRel _
    unfold d
    rw [← degree_eq_ncard, ← card_neighborFinset_eq_degree]
    have hyx : ∀ z, z ∈ A ↔ G.Adj y z ∧ G.Adj x z := fun z => (hA z).trans and_comm
    have hsub : M.neighborFinset y ⊆ G.neighborFinset y \ insert x A := by
      intro w hw
      rw [mem_neighborFinset] at hw
      rw [mem_sdiff, mem_neighborFinset]
      refine ⟨hw.1, fun h => hw.2 ⟨by simp [S], ?_⟩⟩
      rcases mem_insert.mp h with rfl | hwA
      · simp [S]
      · rw [hAeq] at hwA; simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind
    exact (card_le_card hsub).trans (spare_edges hmax hxy.symm hyx (by omega)).2
  have hM_deg_other : ∀ (k : Fin 2) (v : Fin n), v ≠ x → v ≠ y →
      d (colorClass M c0 k) v = d (colorClass K' c k) v := by
    intro k v hvx hvy
    have hbij : Set.BijOn π ((colorClass M c0 k).neighborSet v) ((colorClass K' c k).neighborSet v) := by
      refine ⟨?_, ?_, ?_⟩
      · intro w hw
        have h := (φ k).map_rel hw
        simpa [φ, π, if_neg hvy] using h
      · intro w1 hw1 w2 hw2 hEq
        have h1 : M.Adj v w1 := (paint_adj.mp hw1).1
        have h2 : M.Adj v w2 := (paint_adj.mp hw2).1
        have hs : Sym2.map π s(v, w1) = Sym2.map π s(v, w2) := by
          simp [hEq]
        have heq := hπ_edge_inj h1 h2 hs
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨_, h2'⟩
        · exact h
        · exact (h1.1.ne h2'.symm).elim
      · intro w hw
        obtain ⟨⟨hKvw, hnotT⟩, hcK⟩ := paint_adj.mp hw
        obtain ⟨hvw, _, hwy, hcases⟩ := (hK v w).mp hKvw
        by_cases hwx : w = x
        · subst w
          have hvnotT : v ∉ T := fun hvT => hnotT ⟨hvT, hxT⟩
          have hva : v ≠ a := fun h => hvnotT (by rw [hTeq]; simp [h])
          have hvb : v ≠ b := fun h => hvnotT (by rw [hTeq]; simp [h])
          have hvS : v ∉ S := by simp [S, hvx, hvy, hva, hvb]
          have hor : G.Adj x v ∨ G.Adj y v := by
            rcases hcases with ⟨_, hxx, _⟩ | ⟨hvT, _⟩ | ⟨hvx', _⟩ | ⟨_, _, h⟩
            · exact (hxx rfl).elim
            · exact (hvnotT hvT).elim
            · exact (hvx hvx').elim
            · exact h
          rcases hor with hGxv | hGyv
          · refine ⟨x, ?_, if_neg hxy.ne⟩
            refine paint_adj.mpr ⟨⟨hGxv.symm, fun h => hvS h.1⟩, ?_⟩
            simpa [c0, π, if_neg hvy, if_neg hxy.ne] using hcK
          · refine ⟨y, ?_, if_pos rfl⟩
            refine paint_adj.mpr ⟨⟨hGyv.symm, fun h => hvS h.1⟩, ?_⟩
            simpa [c0, π, if_neg hvy] using hcK
        · have hGvw : G.Adj v w := by
            rcases hcases with ⟨_, _, h⟩ | ⟨hvT, hwT⟩ | ⟨hvx', _⟩ | ⟨hwx', _⟩
            · exact h
            · exact (hnotT ⟨hvT, hwT⟩).elim
            · exact (hvx hvx').elim
            · exact (hwx hwx').elim
          have hnotS : ¬ (v ∈ S ∧ w ∈ S) := by
            rintro ⟨hvS, hwS⟩
            have hvT : v ∈ T := by simp only [S, hTeq, mem_insert, mem_singleton] at hvS ⊢; grind
            have hwT : w ∈ T := by simp only [S, hTeq, mem_insert, mem_singleton] at hwS ⊢; grind
            exact hnotT ⟨hvT, hwT⟩
          refine ⟨w, ?_, if_neg hwy⟩
          refine paint_adj.mpr ⟨⟨hGvw, hnotS⟩, ?_⟩
          simpa [c0, π, if_neg hvy, if_neg hwy] using hcK
    exact Set.ncard_congr (fun w _ => π w) (fun w hw => hbij.mapsTo hw)
      (fun w1 w2 hw1 hw2 h => hbij.injOn hw1 hw2 h)
      (fun w hw => by obtain ⟨a, ha, rfl⟩ := hbij.surjOn hw; exact ⟨a, ha, rfl⟩)
  have hM_deg_xy : ∀ k : Fin 2,
      d (colorClass M c0 k) x + d (colorClass M c0 k) y = d (colorClass K' c k) x := by
    intro k
    let A1 := (colorClass M c0 k).neighborSet x
    let A2 := (colorClass M c0 k).neighborSet y
    have hdj : Disjoint A1 A2 := by
      apply Set.disjoint_left.mpr
      intro w hw1 hw2
      have h1 := (paint_adj.mp hw1).1
      have h2 := (paint_adj.mp hw2).1
      have hwA : w ∈ A := (hA w).mpr ⟨h1.1, h2.1⟩
      rw [hAeq] at hwA
      exact h1.2 ⟨by simp [S], by simp only [S, mem_insert, mem_singleton] at hwA ⊢; grind⟩
    have hun : A1 ∪ A2 = (colorClass K' c k).neighborSet x := by
      ext w
      constructor
      · rintro (hw | hw)
        · have h := (φ k).map_rel hw
          have hwy : w ≠ y := fun he => (paint_adj.mp hw).1.2 ⟨by simp [S], by simp [S, he]⟩
          simpa [φ, π, if_neg hxy.ne, if_neg hwy] using h
        · have h := (φ k).map_rel hw
          have hwy : w ≠ y := (paint_adj.mp hw).1.1.ne.symm
          simpa [φ, π, if_neg hwy] using h
      · intro hw
        obtain ⟨⟨hKxw, hnotT⟩, hcK⟩ := paint_adj.mp hw
        obtain ⟨hxw, _, hwy, hcases⟩ := (hK x w).mp hKxw
        have hwT : w ∉ T := fun h => hnotT ⟨hxT, h⟩
        have hwa : w ≠ a := fun h => hwT (by rw [hTeq]; simp [h])
        have hwb : w ≠ b := fun h => hwT (by rw [hTeq]; simp [h])
        have hwS : w ∉ S := by simp [S, hxw.symm, hwy, hwa, hwb]
        have hor : G.Adj x w ∨ G.Adj y w := by
          rcases hcases with ⟨hxx, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨hwx, _⟩
          · exact (hxx rfl).elim
          · exact (hwT h).elim
          · exact h
          · exact (hxw hwx.symm).elim
        rcases hor with hGxw | hGyw
        · left
          refine paint_adj.mpr ⟨⟨hGxw, fun h => hwS h.2⟩, ?_⟩
          simpa [c0, π, if_neg hxy.ne, if_neg hwy] using hcK
        · right
          refine paint_adj.mpr ⟨⟨hGyw, fun h => hwS h.2⟩, ?_⟩
          simpa [c0, π, if_neg hwy] using hcK
    exact (Set.ncard_union_eq hdj).symm.trans (congrArg Set.ncard hun)
  have hM_lc : IsLinearColoring M c0 := by
    intro k
    refine ⟨hM_acyclic k, fun v => ?_⟩
    change d (colorClass M c0 k) v ≤ 2
    by_cases hvx : v = x
    · subst v; exact (d_mono (colorClass_le M c0 k) x).trans (hM_dx.trans (by decide))
    by_cases hvy : v = y
    · subst v; exact (d_mono (colorClass_le M c0 k) y).trans (hM_dy.trans (by decide))
    rw [hM_deg_other k v hvx hvy]
    exact (hK'c k).2 v
  have hM_reach : ∀ (k : Fin 2) {u v : Fin n},
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable (π u) (π v) :=
    fun k _ _ r => r.map (φ k)
  -- Graph identities for K and G
  have hKeq : K = K' ⊔ edge x a ⊔ edge x b ⊔ edge a b := by
    ext p q
    simp only [sup_adj, edge_adj, K', hTeq, mem_insert, mem_singleton]
    constructor
    · intro hKpq
      by_cases hTpq : (p = x ∨ p = a ∨ p = b) ∧ (q = x ∨ q = a ∨ q = b)
      · grind [hKpq.ne]
      · exact Or.inl (Or.inl (Or.inl ⟨hKpq, hTpq⟩))
    · intro h
      rcases h with ((⟨hKpq, _⟩ | ⟨h1, hpq⟩) | ⟨h2, hpq⟩) | ⟨h3, hpq⟩
      · exact hKpq
      · rcases h1 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK x a).mpr ⟨hxa.ne, hxy.ne, hya.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK a x).mpr ⟨hxa.ne.symm, hya.ne.symm, hxy.ne, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
      · rcases h2 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK x b).mpr ⟨hxb.ne, hxy.ne, hyb.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK b x).mpr ⟨hxb.ne.symm, hyb.ne.symm, hxy.ne, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
      · rcases h3 with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]; exact (hK a b).mpr ⟨hab, hya.ne.symm, hyb.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
        · rw [hp, hq]; exact (hK b a).mpr ⟨hab.symm, hyb.ne.symm, hya.ne.symm, Or.inr (Or.inl ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩)⟩
  have hG_eq : G = M ⊔ edge x a ⊔ edge x b ⊔ edge y a ⊔ edge y b ⊔ edge x y := by
    ext p q
    simp only [sup_adj, edge_adj, M, S, mem_insert, mem_singleton]
    constructor
    · intro hGpq
      by_cases hSpq : (p = x ∨ p = y ∨ p = a ∨ p = b) ∧ (q = x ∨ q = y ∨ q = a ∨ q = b)
      · grind [hGpq.ne, hGpq.symm]
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hGpq, hSpq⟩))))
    · intro h
      rcases h with ((((⟨hGpq, _⟩ | ⟨h1, _⟩) | ⟨h2, _⟩) | ⟨h3, _⟩) | ⟨h4, _⟩) | ⟨h5, _⟩
      · exact hGpq
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxa; exact hxa.symm
      · rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxb; exact hxb.symm
      · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hya; exact hya.symm
      · rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hyb; exact hyb.symm
      · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hxy; exact hxy.symm
  -- Triangle edges in K are non-monochromatic
  have hKxa : K.Adj x a := by rw [hKeq]; simp [edge_adj, hxa.ne]
  have hKxb : K.Adj x b := by rw [hKeq]; simp [edge_adj, hxb.ne]
  have hKab : K.Adj a b := by rw [hKeq]; simp [edge_adj, hab]
  have hnm := triangle_nonmono hc hKxa hKab hKxb.symm
  have hM_reach_x : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable x v → (colorClass K' c k).Reachable x v := fun k v hvy r => by
    simpa [π, if_neg hxy.ne, if_neg hvy] using hM_reach k r
  have hM_reach_y : ∀ (k : Fin 2) {v : Fin n}, v ≠ y →
      (colorClass M c0 k).Reachable y v → (colorClass K' c k).Reachable x v := fun k v hvy r => by
    simpa [π, if_neg hvy] using hM_reach k r
  have hM_reach_oo : ∀ (k : Fin 2) {u v : Fin n}, u ≠ y → v ≠ y →
      (colorClass M c0 k).Reachable u v → (colorClass K' c k).Reachable u v := fun k u v huy hvy r => by
    simpa [π, if_neg huy, if_neg hvy] using hM_reach k r
  have hnoK'_xa : ¬ K'.Adj x a := fun h => h.2 ⟨hxT, by rw [hTeq]; simp⟩
  have hnoK'_xb : ¬ K'.Adj x b := fun h => h.2 ⟨hxT, by rw [hTeq]; simp⟩
  have hnoK'_ab : ¬ K'.Adj a b := fun h => h.2 ⟨by rw [hTeq]; simp, by rw [hTeq]; simp⟩
  have hnoM : ∀ u v, u ∈ S → v ∈ S → ¬ M.Adj u v := fun _ _ hu hv h => h.2 ⟨hu, hv⟩
  have hno_xa : ¬ M.Adj x a := hnoM x a (by simp [S]) (by simp [S])
  have hno_xb : ¬ M.Adj x b := hnoM x b (by simp [S]) (by simp [S])
  have hno_ya : ¬ M.Adj y a := hnoM y a (by simp [S]) (by simp [S])
  have hno_yb : ¬ M.Adj y b := hnoM y b (by simp [S]) (by simp [S])
  have hno_xy : ¬ M.Adj x y := hnoM x y (by simp [S]) (by simp [S])
  by_cases h1 : c s(x, a) = c s(a, b)
  · have h2 : c s(x, a) ≠ c s(x, b) := fun h =>
      hnm ⟨h1, h1.symm.trans (h.trans (congrArg c Sym2.eq_swap))⟩
    exact case2_sub1 hxy.ne hxa.ne hxb.ne hya.ne hyb.ne hab hc hK'_le
      (by rw [hKeq]; ac_rfl) (by rw [hG_eq]; ac_rfl)
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y
      hnoK'_xa hnoK'_ab hnoK'_xb hno_ya hno_xa hno_xb hno_xy hno_yb h1 h2
  by_cases h2 : c s(x, b) = c s(b, a)
  · have h3 : c s(x, b) ≠ c s(x, a) := fun h =>
      h1 (h.symm.trans (h2.trans (congrArg c Sym2.eq_swap)))
    exact case2_sub1 hxy.ne hxb.ne hxa.ne hyb.ne hya.ne hab.symm hc hK'_le
      (by rw [hKeq, edge_comm b a]; ac_rfl) (by rw [hG_eq]; ac_rfl)
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y
      hnoK'_xb (fun h => hnoK'_ab h.symm) hnoK'_xa hno_yb hno_xb hno_xa hno_xy hno_ya h2 h3
  · exact case2_sub2 hxy.ne hxa.ne hxb.ne hya.ne hyb.ne hab hc hK'_le hKeq hG_eq
      hM_lc hM_dx hM_dy hM_deg_other hM_deg_xy hM_reach_x hM_reach_y hM_reach_oo hM_not_xy
      hnoK'_xa hnoK'_xb hnoK'_ab hno_xa hno_xb hno_ya hno_yb hno_xy h1 h2

end OMA.P_arxiv_2007_06066_R3_H1

theorem OMA.solution : OMA.R_arxiv_2007_06066_R3.H1 := by
  intro n G _ x y A T K hd hmax hxy hA h2 h3 hT hK ⟨c, hc⟩
  rcases show A.card = 2 ∨ A.card = 3 by omega with hA2 | hA3
  · rw [if_pos hA2] at hT
    exact OMA.P_arxiv_2007_06066_R3_H1.case2 hd hmax hxy hA hA2 hT hK hc
  · rw [if_neg (by omega : A.card ≠ 2)] at hT
    exact OMA.P_arxiv_2007_06066_R3_H1.case3 hd hmax hxy hA hA3 hT hK hc
