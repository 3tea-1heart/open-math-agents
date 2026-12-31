import OMAStatements.S_wp_apex_graph

-- Reduction wp-apex-graph.R2: Jørgensen's conjecture (every 6-vertex-connected K₆-minor-free graph
-- is apex) via unconditional reduction to edge-maximal 6-connected K₆-minor-free graphs, minimum
-- degree >= 6, unconditional elimination of |V| in {7, 8} (including explicit matching-pair K₆
-- minor for |V| = 8), Mader's 4n - 10 extremal edge bound (H1), Wagner's 5-connected K₅-minor-free
-- planarity theorem (H2), and the purely combinatorial universal-vertex core for edge-maximal
-- 6-connected K₆-minor-free graphs on >= 10 vertices (H3).
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS COMPLETELY ORTHOGONAL TO R1 AND STRIPS ALL TOPOLOGY FROM THE OPEN CORE.
-- R1 reduces Jørgensen's conjecture via full Wagner's theorem (K₅ and K₃,₃), KNTW's ineffective
-- large-graph theorem, and a generic vertex-count induction step. By contrast, R2 exploits
-- edge-maximality to eliminate planarity, ℝ² arcs, IsApex, and K₃,₃ completely from the open core:
-- 1. Unconditional glue (proved below with zero sorry):
--    * Subgraph monotonicity of IsPlanar and IsApex; supergraph monotonicity of IsKVertexConnected.
--    * Every finite K₆-minor-free graph G extends to an EDGE-MAXIMAL K₆-minor-free supergraph G'
--      on the same vertex set (still 6-connected, and G' apex implies G apex).
--    * Every 6-connected graph has minimum degree >= 6 and at least 3|V| edges.
--    * Unconditional elimination of |V| = 7 (forces K₇) and |V| = 8 (forces Δ(Gᶜ) <= 1, giving an
--      explicit 6-branch-set K₆ minor from a 4-pair matching cover of the non-edges).
--    * Universal-vertex theorem: if G is 6-connected, K₆-minor-free, and has a universal vertex v
--      (adjacent to every other vertex), then G - v is 5-connected and K₅-minor-free.
--    * Combining H1 (Mader's bound |E| <= 4|V| - 10) with 3|V| <= |E| yields |V| >= 10 and a
--      vertex of degree 6 or 7 unconditionally.
-- 2. H1 (PROVED: Mader, Math. Ann. 178, 1968): every K₆-minor-free graph on n >= 6 vertices has at
--    most 4n - 10 edges.
-- 3. H2 (PROVED: Wagner 1937): every 5-vertex-connected K₅-minor-free graph is planar (strictly
--    weaker than full Kuratowski/Wagner: does not even mention K₃,₃, since every 4-connected
--    non-planar K₅-minor-free graph is the 3-regular Möbius ladder V₈).
-- 4. H3 (EXACT PURELY COMBINATORIAL OPEN CORE): every edge-maximal 6-connected K₆-minor-free
--    graph on >= 10 vertices (with |E| <= 4|V| - 10 and a vertex of degree 6 or 7) has a universal
--    vertex. (Notice H3 is equivalent to Jørgensen's conjecture: if an edge-maximal K₆-minor-free
--    graph has an apex vertex v, adding all missing edges incident to v preserves apexness and
--    hence K₆-minor-freeness, so v must already be universal.)

namespace OMA.R_wp_apex_graph_R2

open SimpleGraph OMA.S_wp_apex_graph

/- ### Part 1: Monotonicity and edge-maximal `K₆`-minor-free supergraphs -/

private lemma isPlanar_of_le {V : Type} {G G' : SimpleGraph V} (hle : G ≤ G')
    (hP : IsPlanar G') : IsPlanar G := by
  obtain ⟨pos, arc, hinj, harc_inj, hend, hint, hcross⟩ := hP
  have hsub : G.edgeSet ⊆ G'.edgeSet := SimpleGraph.edgeSet_mono hle
  refine ⟨pos, fun e => arc ⟨e.1, hsub e.2⟩, hinj, fun e => harc_inj ⟨e.1, hsub e.2⟩,
    fun e => hend ⟨e.1, hsub e.2⟩, fun e t ht v => hint ⟨e.1, hsub e.2⟩ t ht v,
    fun e f hef s t hs ht => ?_⟩
  apply hcross ⟨e.1, hsub e.2⟩ ⟨f.1, hsub f.2⟩ _ s t hs ht
  intro h
  apply hef
  exact Subtype.ext (congrArg (Subtype.val : G'.edgeSet → Sym2 V) h)

private lemma isApex_of_le {V : Type} {G G' : SimpleGraph V} (hle : G ≤ G')
    (hA : IsApex G') : IsApex G := by
  obtain ⟨v, hv⟩ := hA
  refine ⟨v, isPlanar_of_le ?_ hv⟩
  intro a b hab
  exact hle hab

private lemma isKVertexConnected_of_le {V : Type} [Fintype V] {G G' : SimpleGraph V} {k : ℕ}
    (hle : G ≤ G') (hC : IsKVertexConnected G k) : IsKVertexConnected G' k := by
  refine ⟨hC.1, fun X hX => ?_⟩
  let S : Set V := (X : Set V)ᶜ
  have hconn : (G.induce S).Connected := hC.2 X hX
  have hle_ind : G.induce S ≤ G'.induce S := fun a b hab => hle hab
  have : Nonempty S := hconn.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hconn u v
  exact ⟨p.mapLe hle_ind⟩

private lemma exists_maximal_no_K6_minor {V : Type} [Fintype V] (G : SimpleGraph V)
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G) :
    ∃ G' : SimpleGraph V, G ≤ G' ∧ ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' ∧
      ∀ u v : V, u ≠ v → ¬ G'.Adj u v → IsMinor (⊤ : SimpleGraph (Fin 6)) (G' ⊔ edge u v) := by
  classical
  suffices h : ∀ m : ℕ, ∀ H : SimpleGraph V,
      Fintype.card (Sym2 V) - H.edgeSet.ncard = m →
      ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) H →
      ∃ G' : SimpleGraph V, H ≤ G' ∧ ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G' ∧
        ∀ u v : V, u ≠ v → ¬ G'.Adj u v → IsMinor (⊤ : SimpleGraph (Fin 6)) (G' ⊔ edge u v) by
    exact h _ G rfl hno
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hm hHno
    by_cases hmax : ∀ u v : V, u ≠ v → ¬ H.Adj u v →
        IsMinor (⊤ : SimpleGraph (Fin 6)) (H ⊔ edge u v)
    · exact ⟨H, le_rfl, hHno, hmax⟩
    · push Not at hmax
      obtain ⟨u, v, huv, hnadj, hno'⟩ := hmax
      let H' : SimpleGraph V := H ⊔ edge u v
      have hle : H ≤ H' := le_sup_left
      have hssub : H.edgeSet ⊂ H'.edgeSet := by
        rw [Set.ssubset_iff_of_subset (SimpleGraph.edgeSet_mono hle)]
        refine ⟨s(u, v), ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeSet]
          exact Or.inr ⟨rfl, huv⟩
        · rw [SimpleGraph.mem_edgeSet]
          exact hnadj
      have hlt_card : H.edgeSet.ncard < H'.edgeSet.ncard :=
        Set.ncard_lt_ncard hssub (Set.toFinite _)
      have hle_univ : H'.edgeSet.ncard ≤ Fintype.card (Sym2 V) := by
        calc H'.edgeSet.ncard ≤ (Set.univ : Set (Sym2 V)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = Fintype.card (Sym2 V) := (Set.ncard_univ (Sym2 V)).trans Nat.card_eq_fintype_card
      have hm' : Fintype.card (Sym2 V) - H'.edgeSet.ncard < m := by omega
      obtain ⟨G', hH'G', hG'no, hG'max⟩ := ih _ hm' H' rfl hno'
      exact ⟨G', le_trans hle hH'G', hG'no, hG'max⟩

/- ### Part 2: Minimum degree `>= 6`, handshaking, and elimination of `|V| = 7, 8` -/

private lemma six_le_degree_of_six_connected {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsKVertexConnected G 6) (v : V) :
    6 ≤ G.degree v := by
  classical
  by_contra hlt
  have hX : (G.neighborFinset v).card < 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hlt
    omega
  have hconn := hC.2 (G.neighborFinset v) hX
  have hv_mem : v ∈ ((G.neighborFinset v : Set V)ᶜ) := by
    simp
  have hcard_ins : (insert v (G.neighborFinset v)).card ≤ 6 := by
    have := Finset.card_insert_le v (G.neighborFinset v)
    omega
  have hex_w : ∃ w : V, w ∉ insert v (G.neighborFinset v) := by
    by_contra hall
    push Not at hall
    have huniv : Finset.univ ⊆ insert v (G.neighborFinset v) := fun w _ => hall w
    have hle := Finset.card_le_card huniv
    rw [Finset.card_univ] at hle
    have := hC.1
    omega
  obtain ⟨w, hw⟩ := hex_w
  have hwv : w ≠ v := fun h => hw (by simp [h])
  have hw_mem : w ∈ ((G.neighborFinset v : Set V)ᶜ) := by
    intro hmem
    exact hw (Finset.mem_insert_of_mem hmem)
  obtain ⟨p⟩ := hconn ⟨v, hv_mem⟩ ⟨w, hw_mem⟩
  cases p with
  | nil => exact hwv rfl
  | @cons _ u _ hadj _ =>
    have hu_n : u.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v u.1).mpr hadj
    exact u.2 hu_n

private lemma three_mul_card_le_edgeFinset_card {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsKVertexConnected G 6) :
    3 * Fintype.card V ≤ G.edgeFinset.card := by
  have hsum : 6 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 6 * Fintype.card V = ∑ _v : V, 6 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => six_le_degree_of_six_connected G hC v)
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

private lemma isMinor_K6_of_clique6 {V : Type} {G : SimpleGraph V}
    (f : Fin 6 → V) (hinj : Function.Injective f) (hadj : ∀ i j : Fin 6, i ≠ j → G.Adj (f i) (f j)) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  refine ⟨fun i => {f i}, fun i => ⟨f i, rfl⟩, fun i j hij => ?_, fun i => ?_, fun i j hij => ?_⟩
  · rw [Set.disjoint_singleton]
    exact hinj.ne hij
  · refine ⟨fun a b => ?_⟩
    have ha : a.1 = f i := a.2
    have hb : b.1 = f i := b.2
    have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact ⟨SimpleGraph.Walk.nil⟩
  · exact ⟨f i, rfl, f j, rfl, hadj i j hij⟩

private lemma k6_minor_of_card_eq_seven {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC : IsKVertexConnected G 6) (h7 : Fintype.card V = 7) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  classical
  have htop : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    have hdeg := six_le_degree_of_six_connected G hC u
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
    have hsub : G.neighborFinset u ⊆ Finset.univ.erase u := by
      intro x hx
      rw [Finset.mem_erase]
      exact ⟨((G.mem_neighborFinset u x).mp hx).ne', Finset.mem_univ x⟩
    have hcard_er : (Finset.univ.erase u).card = 6 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, h7]
    have heq : G.neighborFinset u = Finset.univ.erase u :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv_mem : v ∈ G.neighborFinset u := by
      rw [heq, Finset.mem_erase]
      exact ⟨huv.symm, Finset.mem_univ v⟩
    exact (G.mem_neighborFinset u v).mp hv_mem
  let e : Fin 7 ≃ V := (Fintype.equivFinOfCardEq h7).symm
  refine isMinor_K6_of_clique6 (fun i : Fin 6 => e ⟨i.1, by omega⟩) ?_ ?_
  · intro i j hij
    have := e.injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro i j hij
    apply htop
    intro h
    apply hij
    have := e.injective h
    exact Fin.ext (by simpa using congrArg Fin.val this)

private lemma pair_cover_of_matching {V : Type} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (m : ℕ) (S : Finset V), S.card = 2 * m →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ G.Adj x y →
        ∀ z ∈ S, z ≠ x → z ≠ y → G.Adj x z ∧ G.Adj y z) →
      ∃ (a b : Fin m → V),
        (∀ i : Fin m, a i ∈ S ∧ b i ∈ S ∧ a i ≠ b i) ∧
        (∀ i j : Fin m, i ≠ j → a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ b j) ∧
        (∀ i j : Fin m, i ≠ j → G.Adj (a i) (a j) ∧ G.Adj (a i) (b j) ∧ G.Adj (b i) (b j)) := by
  intro m
  induction m with
  | zero =>
    intro S _ _
    exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    intro S hcard hmatch
    have hex_pair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ∀ z ∈ S, z ≠ x → z ≠ y → G.Adj x z ∧ G.Adj y z := by
      by_cases hne : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y
      · obtain ⟨x, hx, y, hy, hxy, hnadj⟩ := hne
        exact ⟨x, hx, y, hy, hxy, hmatch x hx y hy hxy hnadj⟩
      · push Not at hne
        have hpos : 0 < S.card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        have hpos2 : 0 < (S.erase x).card := by
          rw [Finset.card_erase_of_mem hx]; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos2
        rcases Finset.mem_erase.mp hy with ⟨hyx, hyS⟩
        refine ⟨x, hx, y, hyS, hyx.symm, fun z hz hzx hzy => ?_⟩
        exact ⟨hne x hx z hz hzx.symm, hne y hyS z hz hzy.symm⟩
    obtain ⟨x, hx, y, hy, hxy, hxy_adj⟩ := hex_pair
    let S' : Finset V := (S.erase x).erase y
    have hy_er : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    have hcard' : S'.card = 2 * m := by
      rw [Finset.card_erase_of_mem hy_er, Finset.card_erase_of_mem hx, hcard]
      omega
    have hsub : S' ⊆ S := fun z hz =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
    have hmatch' : ∀ u ∈ S', ∀ v ∈ S', u ≠ v → ¬ G.Adj u v →
        ∀ z ∈ S', z ≠ u → z ≠ v → G.Adj u z ∧ G.Adj v z :=
      fun u hu v hv huv hnadj z hz hzu hzv =>
        hmatch u (hsub hu) v (hsub hv) huv hnadj z (hsub hz) hzu hzv
    obtain ⟨a', b', hmem', hdisj', hadj'⟩ := ih S' hcard' hmatch'
    let a : Fin (m + 1) → V := Fin.cases x a'
    let b : Fin (m + 1) → V := Fin.cases y b'
    have hnot_xy : ∀ z ∈ S', z ≠ x ∧ z ≠ y := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hzy, hz1⟩
      rcases Finset.mem_erase.mp hz1 with ⟨hzx, _⟩
      exact ⟨hzx, hzy⟩
    refine ⟨a, b, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact ⟨hx, hy, hxy⟩
      · intro j
        obtain ⟨ha, hb, hab⟩ := hmem' j
        exact ⟨hsub ha, hsub hb, hab⟩
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact (hij rfl).elim
      · intro j' _
        obtain ⟨ha, hb, _⟩ := hmem' j'
        exact ⟨(hnot_xy _ ha).1.symm, (hnot_xy _ hb).1.symm, (hnot_xy _ hb).2.symm⟩
      · intro i' _
        obtain ⟨ha, hb, _⟩ := hmem' i'
        exact ⟨(hnot_xy _ ha).1, (hnot_xy _ ha).2, (hnot_xy _ hb).2⟩
      · intro i' j' hij
        exact hdisj' j' i' (fun h => hij (congrArg Fin.succ h))
    · intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact (hij rfl).elim
      · intro j' _
        obtain ⟨ha, hb, _⟩ := hmem' j'
        have ha_ne := hnot_xy _ ha
        have hb_ne := hnot_xy _ hb
        exact ⟨(hxy_adj _ (hsub ha) ha_ne.1 ha_ne.2).1,
          (hxy_adj _ (hsub hb) hb_ne.1 hb_ne.2).1,
          (hxy_adj _ (hsub hb) hb_ne.1 hb_ne.2).2⟩
      · intro i' _
        obtain ⟨ha, hb, _⟩ := hmem' i'
        have ha_ne := hnot_xy _ ha
        have hb_ne := hnot_xy _ hb
        exact ⟨(hxy_adj _ (hsub ha) ha_ne.1 ha_ne.2).1.symm,
          (hxy_adj _ (hsub ha) ha_ne.1 ha_ne.2).2.symm,
          (hxy_adj _ (hsub hb) hb_ne.1 hb_ne.2).2.symm⟩
      · intro i' j' hij
        exact hadj' j' i' (fun h => hij (congrArg Fin.succ h))

private lemma k6_minor_of_card_eq_eight {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC : IsKVertexConnected G 6) (h8 : Fintype.card V = 8) :
    IsMinor (⊤ : SimpleGraph (Fin 6)) G := by
  classical
  have hmatch : ∀ x ∈ (Finset.univ : Finset V), ∀ y ∈ (Finset.univ : Finset V),
      x ≠ y → ¬ G.Adj x y →
      ∀ z ∈ (Finset.univ : Finset V), z ≠ x → z ≠ y → G.Adj x z ∧ G.Adj y z := by
    have hone : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∀ z : V, z ≠ u → z ≠ v → G.Adj u z := by
      intro u v huv hnadj z hzu hzv
      have hdeg := six_le_degree_of_six_connected G hC u
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      let T : Finset V := (Finset.univ.erase u).erase v
      have hv_er : v ∈ (Finset.univ : Finset V).erase u :=
        Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      have hTcard : T.card = 6 := by
        rw [Finset.card_erase_of_mem hv_er, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, h8]
      have hsub : G.neighborFinset u ⊆ T := by
        intro w hw
        have hadj := (G.mem_neighborFinset u w).mp hw
        refine Finset.mem_erase.mpr ⟨fun hwv => hnadj (hwv ▸ hadj), ?_⟩
        exact Finset.mem_erase.mpr ⟨hadj.ne', Finset.mem_univ w⟩
      have heq : G.neighborFinset u = T := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hzT : z ∈ T :=
        Finset.mem_erase.mpr ⟨hzv, Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩⟩
      exact (G.mem_neighborFinset u z).mp (heq ▸ hzT)
    intro x _ y _ hxy hnadj z _ hzx hzy
    exact ⟨hone x y hxy hnadj z hzx hzy, hone y x hxy.symm (fun h => hnadj h.symm) z hzy hzx⟩
  obtain ⟨a, b, hmem, hdisj, hadj⟩ :=
    pair_cover_of_matching G 4 Finset.univ (by rw [Finset.card_univ, h8]) hmatch
  let B : Fin 6 → Set V := fun
    | ⟨0, _⟩ => {a 0, a 1}
    | ⟨1, _⟩ => {a 2, a 3}
    | ⟨2, _⟩ => {b 0}
    | ⟨3, _⟩ => {b 1}
    | ⟨4, _⟩ => {b 2}
    | ⟨5, _⟩ => {b 3}
  have hconn_pair : ∀ u v : V, G.Adj u v → (G.induce ({u, v} : Set V)).Connected := by
    intro u v huv
    have : Nonempty ({u, v} : Set V) := ⟨⟨u, Or.inl rfl⟩⟩
    refine ⟨fun x y => ?_⟩
    rcases x.2 with hx | hx <;> rcases y.2 with hy | hy
    · have : x = y := Subtype.ext (hx.trans hy.symm); subst this; exact ⟨SimpleGraph.Walk.nil⟩
    · refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
      change G.Adj x.1 y.1; rw [hx, hy]; exact huv
    · refine ⟨SimpleGraph.Walk.cons ?_ SimpleGraph.Walk.nil⟩
      change G.Adj x.1 y.1; rw [hx, hy]; exact huv.symm
    · have : x = y := Subtype.ext (hx.trans hy.symm); subst this; exact ⟨SimpleGraph.Walk.nil⟩
  have hconn_sing : ∀ u : V, (G.induce ({u} : Set V)).Connected := by
    intro u
    have : Nonempty ({u} : Set V) := ⟨⟨u, rfl⟩⟩
    refine ⟨fun x y => ?_⟩
    have : x = y := Subtype.ext (x.2.trans y.2.symm); subst this; exact ⟨SimpleGraph.Walk.nil⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro w; fin_cases w <;> simp [B]
  · intro w w' hww'
    fin_cases w <;> fin_cases w'
    all_goals try exact (hww' rfl).elim
    all_goals
      simp only [B, Set.disjoint_insert_right, Set.disjoint_singleton_right,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      repeat' constructor
      all_goals
        first
        | exact (hmem _).2.2
        | exact (hmem _).2.2.symm
        | exact (hdisj _ _ (by decide)).1
        | exact (hdisj _ _ (by decide)).2.1
        | exact (hdisj _ _ (by decide)).2.1.symm
        | exact (hdisj _ _ (by decide)).2.2
  · intro w
    fin_cases w
    · exact hconn_pair (a 0) (a 1) (hadj 0 1 (by decide)).1
    · exact hconn_pair (a 2) (a 3) (hadj 2 3 (by decide)).1
    · exact hconn_sing (b 0)
    · exact hconn_sing (b 1)
    · exact hconn_sing (b 2)
    · exact hconn_sing (b 3)
  · intro w w' hww'
    have hne : w ≠ w' := hww'
    fin_cases w <;> fin_cases w'
    all_goals try exact (hne rfl).elim
    · exact ⟨a 0, Or.inl rfl, a 2, Or.inl rfl, (hadj 0 2 (by decide)).1⟩
    · exact ⟨a 1, Or.inr rfl, b 0, rfl, (hadj 1 0 (by decide)).2.1⟩
    · exact ⟨a 0, Or.inl rfl, b 1, rfl, (hadj 0 1 (by decide)).2.1⟩
    · exact ⟨a 0, Or.inl rfl, b 2, rfl, (hadj 0 2 (by decide)).2.1⟩
    · exact ⟨a 0, Or.inl rfl, b 3, rfl, (hadj 0 3 (by decide)).2.1⟩
    · exact ⟨a 2, Or.inl rfl, a 0, Or.inl rfl, (hadj 2 0 (by decide)).1⟩
    · exact ⟨a 2, Or.inl rfl, b 0, rfl, (hadj 2 0 (by decide)).2.1⟩
    · exact ⟨a 2, Or.inl rfl, b 1, rfl, (hadj 2 1 (by decide)).2.1⟩
    · exact ⟨a 3, Or.inr rfl, b 2, rfl, (hadj 3 2 (by decide)).2.1⟩
    · exact ⟨a 2, Or.inl rfl, b 3, rfl, (hadj 2 3 (by decide)).2.1⟩
    · exact ⟨b 0, rfl, a 1, Or.inr rfl, (hadj 1 0 (by decide)).2.1.symm⟩
    · exact ⟨b 0, rfl, a 2, Or.inl rfl, (hadj 2 0 (by decide)).2.1.symm⟩
    · exact ⟨b 0, rfl, b 1, rfl, (hadj 0 1 (by decide)).2.2⟩
    · exact ⟨b 0, rfl, b 2, rfl, (hadj 0 2 (by decide)).2.2⟩
    · exact ⟨b 0, rfl, b 3, rfl, (hadj 0 3 (by decide)).2.2⟩
    · exact ⟨b 1, rfl, a 0, Or.inl rfl, (hadj 0 1 (by decide)).2.1.symm⟩
    · exact ⟨b 1, rfl, a 2, Or.inl rfl, (hadj 2 1 (by decide)).2.1.symm⟩
    · exact ⟨b 1, rfl, b 0, rfl, (hadj 1 0 (by decide)).2.2⟩
    · exact ⟨b 1, rfl, b 2, rfl, (hadj 1 2 (by decide)).2.2⟩
    · exact ⟨b 1, rfl, b 3, rfl, (hadj 1 3 (by decide)).2.2⟩
    · exact ⟨b 2, rfl, a 0, Or.inl rfl, (hadj 0 2 (by decide)).2.1.symm⟩
    · exact ⟨b 2, rfl, a 3, Or.inr rfl, (hadj 3 2 (by decide)).2.1.symm⟩
    · exact ⟨b 2, rfl, b 0, rfl, (hadj 2 0 (by decide)).2.2⟩
    · exact ⟨b 2, rfl, b 1, rfl, (hadj 2 1 (by decide)).2.2⟩
    · exact ⟨b 2, rfl, b 3, rfl, (hadj 2 3 (by decide)).2.2⟩
    · exact ⟨b 3, rfl, a 0, Or.inl rfl, (hadj 0 3 (by decide)).2.1.symm⟩
    · exact ⟨b 3, rfl, a 2, Or.inl rfl, (hadj 2 3 (by decide)).2.1.symm⟩
    · exact ⟨b 3, rfl, b 0, rfl, (hadj 3 0 (by decide)).2.2⟩
    · exact ⟨b 3, rfl, b 1, rfl, (hadj 3 1 (by decide)).2.2⟩
    · exact ⟨b 3, rfl, b 2, rfl, (hadj 3 2 (by decide)).2.2⟩

/- ### Part 3: Universal vertex implies `G - v` is 5-connected and `K₅`-minor-free -/

private lemma five_connected_delete_of_six_connected {V : Type} [Fintype V] (G : SimpleGraph V)
    (hC : IsKVertexConnected G 6) (v : V) [Fintype ({v}ᶜ : Set V)] :
    IsKVertexConnected (G.induce ({v}ᶜ : Set V)) 5 := by
  classical
  refine ⟨?_, ?_⟩
  · have hcard := Fintype.card_subtype_compl (fun x : V => x = v)
    have hv1 : Fintype.card {x : V // x = v} = 1 := Fintype.card_unique
    have h6 := hC.1
    have heq : Fintype.card ({v}ᶜ : Set V) = Fintype.card {x : V // ¬ x = v} :=
      Fintype.card_congr (Equiv.refl _)
    omega
  · intro X' hX'
    let X : Finset V := insert v (X'.image Subtype.val)
    have hXcard : X.card < 6 := by
      have h1 : X.card ≤ (X'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
      have h2 : (X'.image Subtype.val).card ≤ X'.card := Finset.card_image_le
      omega
    have hconn := hC.2 X hXcard
    let S' : Set ({v}ᶜ : Set V) := (X' : Set ({v}ᶜ : Set V))ᶜ
    let S : Set V := (X : Set V)ᶜ
    let e : S' ≃ S :=
      { toFun := fun u => ⟨u.1.1, by
          intro huX
          rcases Finset.mem_insert.mp huX with huv | huim
          · exact u.1.2 huv
          · rcases Finset.mem_image.mp huim with ⟨w, hw, hwu⟩
            exact u.2 (Subtype.ext hwu ▸ hw)⟩
        invFun := fun u => ⟨⟨u.1, fun huv => u.2 (Finset.mem_insert_self v _ |> fun h => huv ▸ h)⟩, by
          intro huX'
          exact u.2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨_, huX', rfl⟩))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let iso : ((G.induce ({v}ᶜ : Set V)).induce S') ≃g (G.induce S) :=
      { toEquiv := e
        map_rel_iff' := Iff.rfl }
    exact iso.connected_iff.mpr hconn

private lemma no_K5_minor_delete_of_universal {V : Type} {G : SimpleGraph V} {v : V}
    (hno : ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G)
    (huniv : ∀ u : V, u ≠ v → G.Adj v u) :
    ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G.induce ({v}ᶜ : Set V)) := by
  rintro ⟨B5, hne5, hdisj5, hconn5, hadj5⟩
  apply hno
  let B6 : Fin 6 → Set V := fun i =>
    if h : i.1 < 5 then Subtype.val '' B5 ⟨i.1, h⟩ else {v}
  refine ⟨B6, ?_, ?_, ?_, ?_⟩
  · intro i
    dsimp [B6]
    split_ifs with hi
    · exact (hne5 ⟨i.1, hi⟩).image Subtype.val
    · exact ⟨v, rfl⟩
  · intro i j hij
    by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5 <;> simp only [B6, hi, hj, ↓reduceDIte]
    · rw [Set.disjoint_image_iff Subtype.val_injective]
      apply hdisj5
      intro h
      apply hij
      exact Fin.ext (congrArg (Fin.val (n := 5)) h)
    · rw [Set.disjoint_singleton_right]
      rintro ⟨u, _, huv⟩
      exact u.2 huv
    · rw [Set.disjoint_singleton_left]
      rintro ⟨u, _, huv⟩
      exact u.2 huv
    · exfalso
      apply hij
      apply Fin.ext
      have := i.isLt; have := j.isLt; omega
  · intro i
    by_cases hi : i.1 < 5
    · have hB6 : B6 i = Subtype.val '' B5 ⟨i.1, hi⟩ := dif_pos hi
      rw [hB6]
      let e : B5 ⟨i.1, hi⟩ ≃ (Subtype.val '' B5 ⟨i.1, hi⟩ : Set V) :=
        Equiv.Set.image Subtype.val (B5 ⟨i.1, hi⟩) Subtype.val_injective
      let iso : ((G.induce ({v}ᶜ : Set V)).induce (B5 ⟨i.1, hi⟩)) ≃g
          (G.induce (Subtype.val '' B5 ⟨i.1, hi⟩)) :=
        { toEquiv := e
          map_rel_iff' := Iff.rfl }
      exact iso.connected_iff.mp (hconn5 ⟨i.1, hi⟩)
    · have hB6 : B6 i = {v} := dif_neg hi
      rw [hB6]
      have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
      refine ⟨fun x y => ?_⟩
      have : x = y := Subtype.ext (x.2.trans y.2.symm)
      subst this
      exact ⟨SimpleGraph.Walk.nil⟩
  · intro i j hij
    have hne : i ≠ j := hij
    by_cases hi : i.1 < 5 <;> by_cases hj : j.1 < 5 <;> simp only [B6, hi, hj, ↓reduceDIte]
    · have hne5 : (⟨i.1, hi⟩ : Fin 5) ≠ ⟨j.1, hj⟩ := fun h =>
        hne (Fin.ext (congrArg (Fin.val (n := 5)) h))
      obtain ⟨x, hx, y, hy, hxy⟩ := hadj5 ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne5
      exact ⟨x.1, ⟨x, hx, rfl⟩, y.1, ⟨y, hy, rfl⟩, hxy⟩
    · obtain ⟨x, hx⟩ := hne5 ⟨i.1, hi⟩
      exact ⟨x.1, ⟨x, hx, rfl⟩, v, rfl, (huniv x.1 x.2).symm⟩
    · obtain ⟨y, hy⟩ := hne5 ⟨j.1, hj⟩
      exact ⟨v, rfl, y.1, ⟨y, hy, rfl⟩, huniv y.1 y.2⟩
    · exfalso
      apply hne
      apply Fin.ext
      have := i.isLt; have := j.isLt; omega

private lemma exists_low_degree_of_mader {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hC : IsKVertexConnected G 6)
    (hmader : G.edgeFinset.card ≤ 4 * Fintype.card V - 10) :
    10 ≤ Fintype.card V ∧ ∃ v : V, 6 ≤ G.degree v ∧ G.degree v ≤ 7 := by
  have h3 := three_mul_card_le_edgeFinset_card G hC
  have h6 := hC.1
  have h10 : 10 ≤ Fintype.card V := by omega
  refine ⟨h10, ?_⟩
  by_contra hall
  push Not at hall
  have hge8 : ∀ v : V, 8 ≤ G.degree v := by
    intro v
    have h6 := six_le_degree_of_six_connected G hC v
    have h7 := hall v h6
    omega
  have hsum : 8 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 8 * Fintype.card V = ∑ _v : V, 8 := by simp [mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum (fun v _ => hge8 v)
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

/- ### Hypotheses H1, H2, and H3 -/

/-- **Mader's extremal edge-density bound for `K₆`-minor-free graphs (PROVED: Mader,
*Math. Ann.* 178, 1968).** Every finite `K₆`-minor-free graph on `n >= 6` vertices has at most
`4n - 10` edges. Combined unconditionally with `δ(G) >= 6` in the glue, this eliminates `|V| = 9`
and forces every 6-connected `K₆`-minor-free graph to satisfy `|V| >= 10` and possess a vertex of
degree `6` or `7`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    G.edgeFinset.card ≤ 4 * Fintype.card V - 10

/-- **Wagner's theorem for 5-connected `K₅`-minor-free graphs (PROVED: Wagner 1937).** Every
5-vertex-connected finite graph with no `K₅` minor is planar. (Strictly weaker than general
Wagner/Kuratowski: `K₃,₃` need not be excluded because every 4-connected non-planar `K₅`-minor-free
graph is the 3-regular Möbius ladder `V₈`.) Together with the glue's universal-vertex theorem, this
immediately shows that any 6-connected `K₆`-minor-free graph with a universal vertex is apex. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    IsKVertexConnected G 5 → ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G → IsPlanar G

/-- **Purely combinatorial universal-vertex core of Jørgensen's conjecture (EXACT OPEN CORE).**
Every edge-maximal 6-vertex-connected `K₆`-minor-free graph on `|V| >= 10` vertices (with
`|E| <= 4|V| - 10` and a vertex of degree `6` or `7`) has a universal vertex `v` adjacent to every
other vertex. No planarity, `ℝ²` arcs, or `K₃,₃` minors appear in this core; it is equivalent to
Jørgensen's conjecture because adding all edges incident to an apex vertex preserves
`K₆`-minor-freeness. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    10 ≤ Fintype.card V →
    IsKVertexConnected G 6 →
    ¬ IsMinor (⊤ : SimpleGraph (Fin 6)) G →
    (∀ u v : V, u ≠ v → ¬ G.Adj u v → IsMinor (⊤ : SimpleGraph (Fin 6)) (G ⊔ edge u v)) →
    G.edgeFinset.card ≤ 4 * Fintype.card V - 10 →
    (∃ v : V, 6 ≤ G.degree v ∧ G.degree v ≤ 7) →
    ∃ v : V, ∀ u : V, u ≠ v → G.Adj v u

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_apex_graph.main := by
  intro h1 h2 h3 V _ G hC hno
  classical
  by_cases h7 : Fintype.card V = 7
  · exact False.elim (hno (k6_minor_of_card_eq_seven G hC h7))
  by_cases h8 : Fintype.card V = 8
  · exact False.elim (hno (k6_minor_of_card_eq_eight G hC h8))
  obtain ⟨G', hle, hno', hmax'⟩ := exists_maximal_no_K6_minor G hno
  have hC' : IsKVertexConnected G' 6 := isKVertexConnected_of_le hle hC
  have hmader : G'.edgeFinset.card ≤ 4 * Fintype.card V - 10 :=
    h1 V G' (by have := hC'.1; omega) hno'
  obtain ⟨h10, hlow⟩ := exists_low_degree_of_mader G' hC' hmader
  obtain ⟨v, huniv⟩ := h3 V G' h10 hC' hno' hmax' hmader hlow
  have h5C : IsKVertexConnected (G'.induce ({v}ᶜ : Set V)) 5 :=
    five_connected_delete_of_six_connected G' hC' v
  have hno5 : ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) (G'.induce ({v}ᶜ : Set V)) :=
    no_K5_minor_delete_of_universal hno' huniv
  have hplanar : IsPlanar (G'.induce ({v}ᶜ : Set V)) :=
    h2 ({v}ᶜ : Set V) (G'.induce ({v}ᶜ : Set V)) h5C hno5
  exact isApex_of_le hle ⟨v, hplanar⟩

end OMA.R_wp_apex_graph_R2
