import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
import Mathlib


-- Credit: @bigdegenenergy
-- The first two helper proofs are from the ancestor reduction by @queelius.

namespace OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1
open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
omit [Fintype V] [DecidableEq V] in
private theorem singleton_isTree (v : V) :
    (G.induce (↑({v} : Finset V) : Set V)).IsTree := by
  have hmem : ∀ x : ↥(↑({v} : Finset V) : Set V), x.val = v :=
    fun x => Finset.mem_singleton.mp x.property
  let _ : Nonempty ↥(↑({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  let _ : Subsingleton ↥(↑({v} : Finset V) : Set V) :=
    ⟨fun x y => Subtype.ext ((hmem x).trans (hmem y).symm)⟩
  exact IsTree.of_subsingleton

omit [Fintype V] in
private theorem tree_add_unique_leaves (T S : Finset V)
    (hT : (G.induce (↑T : Set V)).IsTree)
    (hdis : Disjoint S T)
    (hi : G.IsIndepSet (S : Set V))
    (huniq : ∀ x ∈ S, ∃ v ∈ T, G.Adj x v ∧ ∀ y ∈ T, G.Adj x y → y = v) :
    (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  induction S using Finset.induction_on with
  | empty => rwa [Finset.union_empty]
  | @insert a S haS ih =>
    have hST : Disjoint S T := hdis.mono_left (subset_insert _ _)
    have hSi : G.IsIndepSet (S : Set V) :=
      hi.mono (by simpa only [coe_insert] using Set.subset_insert a (S : Set V))
    have htree := ih hST hSi (fun x hx => huniq x (mem_insert_of_mem hx))
    obtain ⟨v, hvT, hav, hvuniq⟩ := huniq a (mem_insert_self a S)
    have haT : a ∉ T := fun h => Finset.disjoint_left.mp hdis (mem_insert_self _ _) h
    have haU : a ∉ (T ∪ S) := by simp [haS, haT]
    have hvU : v ∈ T ∪ S := mem_union.mpr (Or.inl hvT)
    have hnew := htree.induce_insert_of_unique_adj haU hvU hav (by
      intro y hy hay
      rcases mem_union.mp hy with hyT | hyS
      · exact hvuniq y hyT hay
      · exact (hi (mem_insert_self a S) (mem_insert_of_mem hyS) hay.ne hay).elim)
    rwa [union_insert]

private theorem connectivity_le_neighbor_card [DecidableRel G.Adj] (v : V) :
    vertexConnectivity G ≤ (G.neighborFinset v).card := by
  classical
  let N := G.neighborFinset v
  let K := G.induce ((N : Set V)ᶜ)
  let x : ↥((N : Set V)ᶜ) := ⟨v, by simp [N]⟩
  unfold vertexConnectivity
  split_ifs
  · omega
  apply csInf_le'
  refine ⟨N, rfl, ?_⟩
  by_cases hK : K.Connected
  · right
    have hx (y : ↥((N : Set V)ᶜ)) : x = y := by
      have hreach := (K.reachable_iff_reflTransGen x y).mp (hK x y)
      induction hreach with
      | refl => rfl
      | tail _ he ih =>
        rename_i a b hab
        rw [← ih] at he
        have hadj : G.Adj v b.val := he
        exact (b.property ((G.mem_neighborFinset v b.val).mpr hadj)).elim
    have hset : insert v N = univ := by
      ext y
      simp only [mem_insert, mem_univ, iff_true]
      by_cases hy : y ∈ N
      · exact Or.inr hy
      · exact Or.inl (congrArg Subtype.val (hx ⟨y, hy⟩)).symm
    have hv : v ∉ N := by simp [N]
    have hcard := congrArg Finset.card hset
    rw [card_insert_of_notMem hv, card_univ] at hcard
    omega
  · exact Or.inl hK

set_option maxHeartbeats 1800000 in
private theorem extend_side [DecidableRel G.Adj] {k : ℕ} {x z w : V}
    {T : Finset V} (hz : z ∈ T) (ht : (G.induce (T : Set V)).IsTree)
    (hw : G.Adj x w) (hwz : G.Adj w z) (hxz : ¬ G.Adj x z) (hnez : x ≠ z)
    (hd : k ≤ (G.neighborFinset x).card) (hf : G.CliqueFree 3)
    (sep : ∀ a ∈ insert x (G.neighborFinset x), ∀ b ∈ T, b ≠ z →
      a ≠ b ∧ ¬ G.Adj a b) :
    ∃ S : Finset V, S ⊆ insert x (G.neighborFinset x) ∧ Disjoint T S ∧
      k + 2 ≤ 2 * S.card ∧ (G.induce (↑(T ∪ S) : Set V)).IsTree := by
  let N := G.neighborFinset x
  let A := N.filter (G.Adj z)
  let B := N \ A
  have hdN : k ≤ N.card := hd
  have hA : A ⊆ N := filter_subset _ _
  have hB : B ⊆ N := sdiff_subset
  have hsum : B.card + A.card = N.card := card_sdiff_add_card_eq_card hA
  have hN : G.IsIndepSet (N : Set V) := by
    simpa [N] using G.isIndepSet_neighborSet_of_triangleFree hf x
  have hmemN : ∀ u, u ∈ N ↔ G.Adj x u := G.mem_neighborFinset x
  have hzN : z ∉ N := fun h => hxz ((hmemN z).mp h)
  have hxN : x ∉ N := fun h => ((hmemN x).mp h).ne rfl
  have hwN := (hmemN w).mpr hw
  have hwA : w ∈ A := mem_filter.mpr ⟨hwN, hwz.symm⟩
  have test : Disjoint (insert x N) T := by
    refine Finset.disjoint_left.mpr fun a ha hT => ?_
    by_cases h : a = z
    · subst a
      simp [hnez.symm, hzN] at ha
    · exact (sep a ha a hT h).1 rfl
  have hxT : x ∉ T := fun h => Finset.disjoint_left.mp test (mem_insert_self _ _) h
  have hwT : w ∉ T :=
    fun h => Finset.disjoint_left.mp test (mem_insert_of_mem hwN) h
  by_cases h : k + 2 ≤ 2 * A.card
  · refine ⟨A, hA.trans (subset_insert _ _), (test.mono_left
      (hA.trans (subset_insert _ _))).symm, h, ?_⟩
    refine tree_add_unique_leaves T A ht (test.mono_left
      (hA.trans (subset_insert _ _))) (hN.mono (by exact_mod_cast hA)) ?_
    intro a ha
    exact ⟨z, hz, (mem_filter.mp ha).2.symm, fun b hb hab => by
      by_contra hn
      exact (sep a (mem_insert_of_mem (hA ha)) b hb hn).2 hab⟩
  · have hwTree := ht.induce_insert_of_unique_adj hwT hz hwz (by
      intro b hb hadj
      by_contra hn
      exact (sep w (mem_insert_of_mem hwN) b hb hn).2 hadj)
    have hxTw : x ∉ insert w T := by simp [hw.ne, hxT]
    have hxTree := hwTree.induce_insert_of_unique_adj hxTw (mem_insert_self w T) hw (by
      intro b hb hab
      rw [mem_insert] at hb
      rcases hb with rfl | hb
      · rfl
      · by_cases hn : b = z
        · exact (hxz (hn ▸ hab)).elim
        · exact ((sep x (mem_insert_self _ _) b hb hn).2 hab).elim)
    let S := insert x (insert w B)
    have hS : S ⊆ insert x N := by
      exact insert_subset (mem_insert_self _ _) (insert_subset
        (mem_insert_of_mem hwN) (hB.trans (subset_insert _ _)))
    have hwB : w ∉ B := fun hwB => (mem_sdiff.mp hwB).2 hwA
    have hxwB : x ∉ insert w B := by
      simp [hw.ne, show x ∉ B from fun hb => hxN (hB hb)]
    have hSc : S.card = B.card + 2 := by
      rw [show S = insert x (insert w B) from rfl, card_insert_of_notMem hxwB,
        card_insert_of_notMem hwB]
    refine ⟨S, hS, (test.mono_left hS).symm, by omega, ?_⟩
    have hdis : Disjoint B (insert x (insert w T)) := by
      refine Finset.disjoint_left.mpr fun a ha hb => ?_
      simp only [mem_insert] at hb
      rcases hb with rfl | rfl | hb
      · exact hxN (hB ha)
      · exact hwB ha
      · exact Finset.disjoint_left.mp test (mem_insert_of_mem (hB ha)) hb
    have hnew := tree_add_unique_leaves (insert x (insert w T)) B hxTree hdis
      (hN.mono (by exact_mod_cast hB)) (by
        intro a ha
        refine ⟨x, mem_insert_self _ _, ((hmemN a).mp (hB ha)).symm, ?_⟩
        intro b hb hab
        simp only [mem_insert] at hb
        rcases hb with rfl | hb | hb
        · rfl
        · subst b
          exact (hN (show a ∈ (N : Set V) by simpa using hB ha)
            (show w ∈ (N : Set V) by simpa using hwN) hab.ne hab).elim
        · by_cases hn : b = z
          · subst b
            exact ((mem_sdiff.mp ha).2 (mem_filter.mpr ⟨hB ha, hab.symm⟩)).elim
          · exact ((sep a (mem_insert_of_mem (hB ha)) b hb hn).2 hab).elim)
    have he : T ∪ S = insert x (insert w T) ∪ B := by
      ext u
      simp only [S, mem_union, mem_insert]
      tauto
    rw [he]
    exact hnew

private theorem closed_neighborhoods_separated [DecidableRel G.Adj]
    (hc : G.Connected) {x y : V} (hd : 4 ≤ G.dist x y)
    {a b : V} (ha : a ∈ insert x (G.neighborFinset x))
    (hb : b ∈ insert y (G.neighborFinset y)) :
    a ≠ b ∧ ¬ G.Adj a b := by
  have hdist {u t : V} (h : t ∈ insert u (G.neighborFinset u)) : G.dist u t ≤ 1 := by
    rcases mem_insert.mp h with rfl | h
    · simp
    · exact (dist_eq_one_iff_adj.mpr ((G.mem_neighborFinset u t).mp h)).le
  have hxa := hdist ha
  have hby : G.dist b y ≤ 1 := by rw [dist_comm]; exact hdist hb
  have h1 := hc.dist_triangle (u := x) (v := a) (w := y)
  have h2 := hc.dist_triangle (u := a) (v := b) (w := y)
  constructor
  · rintro rfl
    omega
  · intro h
    have hh := dist_eq_one_iff_adj.mpr h
    omega

theorem dist_le_three [DecidableRel G.Adj] {k : ℕ}
    (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ x, k ≤ (G.neighborFinset x).card)
    (ht : largestInducedTreeSize G ≤ k+2) (x y : V) : G.dist x y ≤ 3 := by
  by_contra! h
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  let a := p.getVert 1
  let z := p.getVert 2
  let b := p.getVert 3
  let y' := p.getVert 4
  have hxa : G.Adj x a := by simpa [a] using p.adj_getVert_succ (i := 0) (by omega)
  have haz : G.Adj a z := p.adj_getVert_succ (i := 1) (by omega)
  have hzb : G.Adj z b := p.adj_getVert_succ (i := 2) (by omega)
  have hby : G.Adj b y' := p.adj_getVert_succ (i := 3) (by omega)
  have hdist : 4 ≤ G.dist x y' := by
    have htail := G.dist_le (p.drop 4)
    have htri := hc.dist_triangle (u := x) (v := y') (w := y)
    simp only [Walk.drop_length] at htail
    change G.dist y' y ≤ p.length - 4 at htail
    omega
  have hxd : ¬ G.Adj x z := by
    intro e
    exact (closed_neighborhoods_separated hc hdist (a := z) (b := b)
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e))
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hby.symm))).2 hzb
  have hyd : ¬ G.Adj y' z := by
    intro e
    exact (closed_neighborhoods_separated hc hdist (a := a) (b := z)
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxa))
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr e))).2 haz
  have hxne : x ≠ z := by
    intro e
    exact (closed_neighborhoods_separated hc hdist (a := x) (b := b) (mem_insert_self _ _)
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hby.symm))).2 (by rw [e]; exact hzb)
  have hyne : y' ≠ z := by
    intro e
    exact (closed_neighborhoods_separated hc hdist (a := a) (b := y')
      (mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr hxa))
      (mem_insert_self _ _)).2 (by rw [e]; exact haz)
  obtain ⟨L, hL, hdisL, hLc, hLt⟩ := extend_side (mem_singleton_self z)
    (singleton_isTree z) hxa haz hxd hxne (hd x) hf (by
    intro u hu v hv hne
    exact (hne (mem_singleton.mp hv)).elim)
  obtain ⟨R, _, hdisR, hRc, hRt⟩ := extend_side
    (mem_union_left L (mem_singleton_self z)) hLt hby.symm hzb.symm hyd hyne
    (hd y') hf (by
      intro u hu v hv hne
      have hvL : v ∈ L := (mem_union.mp hv).resolve_left fun hh => hne (mem_singleton.mp hh)
      obtain ⟨hne', hna⟩ := closed_neighborhoods_separated hc hdist (hL hvL) hu
      exact ⟨hne'.symm, fun h => hna h.symm⟩)
  have hcard := card_le_largestInducedTreeSize hRt
  rw [card_union_of_disjoint hdisR, card_union_of_disjoint hdisL, card_singleton] at hcard
  omega


private def near (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (A : Finset V) :=
  (G.neighborFinset v).filter (· ∈ A)

private theorem near_mem [DecidableRel G.Adj] {v a : V} {A : Finset V} :
    a ∈ near G v A ↔ G.Adj v a ∧ a ∈ A := by
  simp [near]

omit [Fintype V] [DecidableEq V] in
private theorem no_triangle (hf : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c := by
  intro h
  exact G.isIndepSet_neighborSet_of_triangleFree hf a hab hac h.ne h

private theorem p2 (a b : V) (hab : G.Adj a b) :
    (G.induce (↑({a,b} : Finset V) : Set V)).IsTree := by
  refine (singleton_isTree b).induce_insert_of_unique_adj (by simp [hab.ne])
    (mem_singleton_self b) hab (by
      intro v hv _
      exact mem_singleton.mp hv)

private theorem p3 {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hn : ¬ G.Adj a c) (hac : a ≠ c) :
    (G.induce (↑({a,b,c} : Finset V) : Set V)).IsTree := by
  refine (p2 b c hbc).induce_insert_of_unique_adj (by simp [hab.ne, hac])
    (mem_insert_self _ _) hab ?_
  intro v hv hv'
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · rfl
  · exact (hn hv').elim

private theorem p4 {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hnac : ¬ G.Adj a c) (hnad : ¬ G.Adj a d) (hnbd : ¬ G.Adj b d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) :
    (G.induce (↑({a,b,c,d} : Finset V) : Set V)).IsTree := by
  refine (p3 hbc hcd hnbd hbd).induce_insert_of_unique_adj (by simp [hab.ne, hac, had])
    (mem_insert_self _ _) hab ?_
  intro v hv hv'
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · rfl
  · exact (hnac hv').elim
  · exact (hnad hv').elim

private theorem bound_two {T L R : Finset V} {n : ℕ}
    (ht : (G.induce (↑T : Set V)).IsTree)
    (hL : Disjoint L T) (hR : Disjoint R T) (hLR : Disjoint L R)
    (hLI : G.IsIndepSet (↑L : Set V)) (hRI : G.IsIndepSet (↑R : Set V))
    (hcross : ∀ l ∈ L, ∀ r ∈ R, ¬ G.Adj l r)
    (hLeafL : ∀ a ∈ L, ∃ v ∈ T, G.Adj a v ∧ ∀ y ∈ T, G.Adj a y → y = v)
    (hLeafR : ∀ a ∈ R, ∃ v ∈ T, G.Adj a v ∧ ∀ y ∈ T, G.Adj a y → y = v)
    (hmax : largestInducedTreeSize G ≤ n) :
    T.card + (L.card + R.card) ≤ n := by
  have hI : G.IsIndepSet (↑(L ∪ R) : Set V) := by
    intro u hu v hv hne hadj
    rcases mem_union.mp (show u ∈ L ∪ R from hu) with huL | huR <;>
      rcases mem_union.mp (show v ∈ L ∪ R from hv) with hvL | hvR
    · exact hLI (show u ∈ (L : Set V) from huL) (show v ∈ (L : Set V) from hvL) hne hadj
    · exact hcross u huL v hvR hadj
    · exact hcross v hvL u huR hadj.symm
    · exact hRI (show u ∈ (R : Set V) from huR) (show v ∈ (R : Set V) from hvR) hne hadj
  have htree := tree_add_unique_leaves T (L ∪ R) ht (disjoint_union_left.mpr ⟨hL,hR⟩) hI
    (fun a ha => (mem_union.mp ha).elim (hLeafL a) (hLeafR a))
  have hh := (card_le_largestInducedTreeSize htree).trans hmax
  rwa [card_union_of_disjoint (disjoint_union_right.mpr ⟨hL.symm,hR.symm⟩),
    card_union_of_disjoint hLR] at hh

private theorem near_indep [DecidableRel G.Adj] (hf : G.CliqueFree 3)
    (v : V) (A : Finset V) : G.IsIndepSet (↑(near G v A) : Set V) := by
  exact (G.isIndepSet_neighborSet_of_triangleFree hf v).mono fun _ h => (near_mem.mp h).1

private theorem deg_partition [DecidableRel G.Adj] {S A : Finset V}
    (hAS : Disjoint A S) {a : V}
    (hcov : ∀ b, G.Adj a b → b ∈ A ∨ b ∈ S) :
    (G.neighborFinset a).card = (near G a A).card + (near G a S).card := by
  have he : G.neighborFinset a = near G a A ∪ near G a S := by
    ext b
    simp only [mem_union, near_mem, G.mem_neighborFinset]
    exact ⟨fun h => (hcov b h).elim (fun ha => Or.inl ⟨h, ha⟩) (fun hs => Or.inr ⟨h, hs⟩),
      fun h => h.elim And.left And.left⟩
  rw [he, card_union_of_disjoint]
  exact hAS.mono (fun _ ha => (near_mem.mp ha).2) (fun _ hs => (near_mem.mp hs).2)

private theorem cut_degree_sum [DecidableRel G.Adj] {A B S : Finset V} {k : ℕ}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ k+2)
    {a s b : V} (ha : a ∈ A) (hs : s ∈ S) (hb : b ∈ B)
    (has : G.Adj a s) (hsb : G.Adj s b) :
    3 + ((near G a A).card + (near G b B).card) ≤ k+2 := by
  have hanb := sep a ha b hb
  have hab : a ≠ b := fun e => Finset.disjoint_left.mp hAB ha (e.symm ▸ hb)
  have htree := p3 has hsb hanb hab
  have hiL := near_indep (G := G) htf a A
  have hiR := near_indep (G := G) htf b B
  have hcross : ∀ u ∈ near G a A, ∀ v ∈ near G b B, ¬ G.Adj u v :=
    fun u hu v hv => sep u (near_mem.mp hu).2 v (near_mem.mp hv).2
  have hdisL : Disjoint (near G a A) ({a,s,b} : Finset V) := by
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    simp only [mem_insert, mem_singleton] at hv'
    obtain ⟨e, hvA⟩ := near_mem.mp hv
    rcases hv' with rfl | rfl | rfl
    · exact e.ne rfl
    · exact Finset.disjoint_left.mp hAS hvA hs
    · exact Finset.disjoint_left.mp hAB hvA hb
  have hdisR : Disjoint (near G b B) ({a,s,b} : Finset V) := by
    refine Finset.disjoint_left.mpr fun v hv hv' => ?_
    simp only [mem_insert, mem_singleton] at hv'
    obtain ⟨e, hvB⟩ := near_mem.mp hv
    rcases hv' with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp hAB ha hvB
    · exact Finset.disjoint_left.mp hBS hvB hs
    · exact e.ne rfl
  have hle := bound_two htree hdisL hdisR
    (hAB.mono (fun _ h => (near_mem.mp h).2) (fun _ h => (near_mem.mp h).2))
    hiL hiR hcross (by
      intro v hv
      obtain ⟨e, hvA⟩ := near_mem.mp hv
      refine ⟨a, mem_insert_self _ _, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · rfl
      · exact (no_triangle htf e has ew).elim
      · exact (sep v hvA b hb ew).elim) (by
      intro v hv
      obtain ⟨e, hvB⟩ := near_mem.mp hv
      refine ⟨b, by simp, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw <;> subst w
      · exact (sep a ha v hvB ew.symm).elim
      · exact (no_triangle htf e hsb.symm ew).elim
      · rfl) ht
  have hcnt : ({a,s,b} : Finset V).card = 3 := by
    simp [card_insert_of_notMem, has.ne, hsb.ne, hab]
  rw [hcnt] at hle
  omega


private theorem edge_bound [DecidableRel G.Adj] {A B S : Finset V} {k : ℕ}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (htf : G.CliqueFree 3) (ht : largestInducedTreeSize G ≤ k+2)
    {s y : V} (hs : s ∈ S) (hy : y ∈ B) (hsy : G.Adj s y) :
    (near G s A).card + (near G y B).card ≤ k := by
  have hh := bound_two (p2 s y hsy)
    (L := near G s A) (R := near G y B)
    (by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      have hvA := (near_mem.mp hv).2
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · exact Finset.disjoint_left.mp hAS hvA hs
      · exact Finset.disjoint_left.mp hAB hvA hy)
    (by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨e, hvB⟩ := near_mem.mp hv
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl
      · exact Finset.disjoint_left.mp hBS hvB hs
      · exact e.ne rfl)
    (hAB.mono (fun _ h => (near_mem.mp h).2) (fun _ h => (near_mem.mp h).2))
    (near_indep htf s A) (near_indep htf y B)
    (fun l hl r hr => sep l (near_mem.mp hl).2 r (near_mem.mp hr).2)
    (by
      intro v hv
      obtain ⟨e,hvA⟩ := near_mem.mp hv
      refine ⟨s, by simp, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw <;> subst w
      · rfl
      · exact (sep v hvA y hy ew).elim)
    (by
      intro v hv
      have e := (near_mem.mp hv).1
      refine ⟨y, by simp, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw <;> subst w
      · exact (no_triangle htf e hsy.symm ew).elim
      · rfl) ht
  have hcnt : ({s,y} : Finset V).card = 2 := by simp [hsy.ne]
  rw [hcnt] at hh
  omega

private theorem other_degree_small [DecidableRel G.Adj]
    {k : ℕ} {S A B : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (coverA : ∀ a ∈ A, ∀ v, G.Adj a v → v ∈ A ∨ v ∈ S)
    (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ v, k ≤ (G.neighborFinset v).card) (ht : largestInducedTreeSize G ≤ k+2)
    {x y : V} (hx : x ∈ A) (hy : y ∈ B) (hn : ∀ s ∈ S, ¬ G.Adj x s) :
    2 * (near G y B).card + 2 ≤ k := by
  have hxy : x ≠ y := fun e => Finset.disjoint_left.mp hAB hx (e.symm ▸ hy)
  have hxN : ∀ v, G.Adj x v → v ∈ A := by
    intro v hv
    exact (coverA x hx v hv).resolve_right fun hs => hn v hs hv
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have hd3 := dist_le_three hc hf hd ht x y
  have hpos : 0 < p.length := by
    by_contra! hn0
    exact hxy ((p.getVert_zero).symm.trans (p.getVert_of_length_le hn0))
  let a := p.getVert 1
  have hxa : G.Adj x a := by simpa [a] using p.adj_getVert_succ (i := 0) hpos
  have ha := hxN a hxa
  have hgt1 : 1 < p.length := by
    by_contra! h
    have he : a = y := p.getVert_of_length_le h
    rw [he] at ha
    exact Finset.disjoint_left.mp hAB ha hy
  let s := p.getVert 2
  have has : G.Adj a s := p.adj_getVert_succ hgt1
  have hgt2 : 2 < p.length := by
    by_contra! h
    have he : s = y := p.getVert_of_length_le h
    rw [he] at has
    exact sep a ha y hy has
  have hsy : G.Adj s y := by
    have he : p.getVert 3 = y := p.getVert_of_length_le (by omega)
    simpa only [he] using p.adj_getVert_succ (i := 2) hgt2
  have hs : s ∈ S :=
    (coverA a ha s has).resolve_left (fun hh => sep s hh y hy hsy)
  have hxs : x ≠ s := fun e => Finset.disjoint_left.mp hAS hx (e.symm ▸ hs)
  have hay : a ≠ y := fun e => Finset.disjoint_left.mp hAB ha (e.symm ▸ hy)
  have htree := p4 hxa has hsy (hn s hs) (sep x hx y hy) (sep a ha y hy) hxs hxy hay
  let L := (G.neighborFinset x).filter fun v => ¬ G.Adj s v
  have hLmem : ∀ v, v ∈ L ↔ G.Adj x v ∧ ¬ G.Adj s v := by intro v; simp [L]
  have hLA : L ⊆ A := fun v hv => hxN v ((hLmem v).mp hv).1
  have hjoin : G.neighborFinset x ⊆ L ∪ near G s A := by
    intro v hv
    have e := (G.mem_neighborFinset x v).mp hv
    by_cases eh : G.Adj s v
    · exact mem_union_right _ (near_mem.mpr ⟨eh, hxN v e⟩)
    · exact mem_union_left _ ((hLmem v).mpr ⟨e,eh⟩)
  have hcount := (hd x).trans ((card_le_card hjoin).trans (card_union_le L (near G s A)))
  have hh := bound_two htree (L := L) (R := near G y B)
    (by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨e, en⟩ := (hLmem v).mp hv
      have hvA := hLA hv
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact e.ne rfl
      · exact en has.symm
      · exact Finset.disjoint_left.mp hAS hvA hs
      · exact Finset.disjoint_left.mp hAB hvA hy)
    (by
      refine Finset.disjoint_left.mpr fun v hv hv' => ?_
      obtain ⟨e,hvB⟩ := near_mem.mp hv
      simp only [mem_insert, mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact Finset.disjoint_left.mp hAB hx hvB
      · exact Finset.disjoint_left.mp hAB ha hvB
      · exact Finset.disjoint_left.mp hBS hvB hs
      · exact e.ne rfl)
    (hAB.mono hLA (fun _ h => (near_mem.mp h).2))
    ((G.isIndepSet_neighborSet_of_triangleFree hf x).mono (fun v hv => ((hLmem v).mp hv).1))
    (near_indep hf y B)
    (fun l hl r hr => sep l (hLA hl) r (near_mem.mp hr).2)
    (by
      intro v hv
      obtain ⟨e,en⟩ := (hLmem v).mp hv
      have hvA := hLA hv
      refine ⟨x, by simp, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw | hw <;> subst w
      · rfl
      · exact (no_triangle hf e hxa ew).elim
      · exact (en ew.symm).elim
      · exact (sep v hvA y hy ew).elim)
    (by
      intro v hv
      obtain ⟨e,hvB⟩ := near_mem.mp hv
      refine ⟨y, by simp, e.symm, ?_⟩
      intro w hw ew
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with hw | hw | hw | hw <;> subst w
      · exact (sep x hx v hvB ew.symm).elim
      · exact (sep a ha v hvB ew.symm).elim
      · exact (no_triangle hf e hsy.symm ew).elim
      · rfl) ht
  have hcnt : ({x,a,s,y} : Finset V).card = 4 := by
    simp [card_insert_of_notMem, hxa.ne, hxs, hxy, has.ne, hay, hsy.ne]
  rw [hcnt] at hh
  have he := edge_bound hAB hAS hBS sep hf ht hs hy hsy
  omega


private theorem near_disjoint [DecidableRel G.Adj] (hf : G.CliqueFree 3)
    {a b : V} (hab : G.Adj a b) (S : Finset V) :
    Disjoint (near G a S) (near G b S) := by
  refine Finset.disjoint_left.mpr fun s hs hs' => ?_
  exact no_triangle hf (near_mem.mp hs).1.symm (near_mem.mp hs').1.symm hab

private theorem contradiction_from_min [DecidableRel G.Adj] {k : ℕ}
    {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (coverA : ∀ a ∈ A, ∀ v, G.Adj a v → v ∈ A ∨ v ∈ S)
    (coverB : ∀ b ∈ B, ∀ v, G.Adj b v → v ∈ B ∨ v ∈ S)
    (hSc : S.card = k) (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ v, k ≤ (G.neighborFinset v).card) (ht : largestInducedTreeSize G ≤ k+2)
    {a x y z : V} (ha : a ∈ A) (hx : x ∈ A) (hax : G.Adj a x)
    (hy : y ∈ B) (hz : z ∈ B) (hyz : G.Adj y z)
    (hmeet : ∀ s ∈ S, ∃ b ∈ B, G.Adj s b)
    (hmin : ∀ b ∈ B, (near G a A).card ≤ (near G b B).card) : False := by
  have hcut {u v : V} (e : G.Adj u v) : (near G u S).card + (near G v S).card ≤ k := by
    rw [← hSc, ← card_union_of_disjoint (near_disjoint hf e S)]
    exact card_le_card (union_subset (fun _ h => (near_mem.mp h).2) (fun _ h => (near_mem.mp h).2))
  have haD := deg_partition hAS (coverA a ha)
  have hxD := deg_partition hAS (coverA x hx)
  have haxC := hcut hax
  have had := hd a
  have hxd := hd x
  have hX : ∀ s ∈ S, ¬ G.Adj x s := by
    intro s hs hxs
    obtain ⟨b, hb, hsb⟩ := hmeet s hs
    have hbound := cut_degree_sum hAB hAS hBS sep hf ht hx hs hb hxs hsb
    have hr := hmin b hb
    omega
  have hyB := other_degree_small hAB hAS hBS sep coverA hc hf hd ht hx hy hX
  have hzB := other_degree_small hAB hAS hBS sep coverA hc hf hd ht hx hz hX
  have hyD := deg_partition hBS (coverB y hy)
  have hzD := deg_partition hBS (coverB z hz)
  have hyzC := hcut hyz
  have hyd := hd y
  have hzd := hd z
  omega

private theorem cut_both_impossible [DecidableRel G.Adj] {k : ℕ}
    {A B S : Finset V}
    (hAB : Disjoint A B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (coverA : ∀ a ∈ A, ∀ v, G.Adj a v → v ∈ A ∨ v ∈ S)
    (coverB : ∀ b ∈ B, ∀ v, G.Adj b v → v ∈ B ∨ v ∈ S)
    (hSc : S.card = k) (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ v, k ≤ (G.neighborFinset v).card) (ht : largestInducedTreeSize G ≤ k+2)
    (hmeetA : ∀ s ∈ S, ∃ b ∈ A, G.Adj s b)
    (hmeetB : ∀ s ∈ S, ∃ b ∈ B, G.Adj s b)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hAn : ∀ a ∈ A, ∃ b ∈ A, G.Adj a b) (hBn : ∀ a ∈ B, ∃ b ∈ B, G.Adj a b) : False := by
  obtain ⟨a, ha, ham⟩ := exists_min_image A (fun a => (near G a A).card) hA
  obtain ⟨b, hb, hbm⟩ := exists_min_image B (fun b => (near G b B).card) hB
  obtain ⟨x, hx, hax⟩ := hAn a ha
  obtain ⟨y, hy, hby⟩ := hBn b hb
  rcases le_total (near G a A).card (near G b B).card with h | h
  · exact contradiction_from_min hAB hAS hBS sep coverA coverB hSc hc hf hd ht
      ha hx hax hb hy hby hmeetB (fun v hv => h.trans (hbm v hv))
  · exact contradiction_from_min hAB.symm hBS hAS
      (fun v hv u hu h' => sep u hu v hv h'.symm) coverB coverA hSc hc hf hd ht
      hb hy hby ha hx hax hmeetA (fun v hv => h.trans (ham v hv))


private noncomputable def region (G : SimpleGraph V) (S : Finset V)
    (x : ↥((S : Set V)ᶜ)) : Finset V := by
  classical
  exact univ.filter fun v => ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).Reachable x ⟨v, hv⟩

private theorem region_mem {S : Finset V} {x : ↥((S : Set V)ᶜ)} {v : V} :
    v ∈ region G S x ↔ ∃ hv : v ∉ S, (G.induce ((S : Set V)ᶜ)).Reachable x ⟨v, hv⟩ := by
  classical
  simp [region]

private theorem region_root (S : Finset V) (x : ↥((S : Set V)ᶜ)) :
    x.val ∈ region G S x :=
  region_mem.mpr ⟨x.property, .rfl⟩

private theorem region_edge {S : Finset V} {x : ↥((S : Set V)ᶜ)}
    {u v : V} (hu : u ∈ region G S x) (h : G.Adj u v) (hv : v ∉ S) :
    v ∈ region G S x := by
  obtain ⟨_, hp⟩ := region_mem.mp hu
  exact region_mem.mpr ⟨hv, hp.trans (Adj.reachable h)⟩

private theorem small_cut_connected {S : Finset V} (hs : S.card = vertexConnectivity G)
    {s : V} (hsS : s ∈ S) : (G.induce ((S.erase s : Finset V) : Set V)ᶜ).Connected := by
  by_contra hn
  have hh : vertexConnectivity G ≤ (S.erase s).card := by
    unfold vertexConnectivity
    split_ifs
    · exact Nat.zero_le _
    · exact csInf_le' ⟨S.erase s, rfl, Or.inl hn⟩
  rw [card_erase_of_mem hsS] at hh
  have := card_pos.mpr ⟨s, hsS⟩
  omega

private theorem region_meets {S : Finset V} (hs : S.card = vertexConnectivity G)
    {x y : ↥((S : Set V)ᶜ)} (hp : ¬ (G.induce ((S : Set V)ᶜ)).Reachable x y)
    {s : V} (hsS : s ∈ S) : ∃ a ∈ region G S x, G.Adj s a := by
  by_contra! hn
  let T := S.erase s
  let K := G.induce ((T : Set V)ᶜ)
  let lift : ↥((S : Set V)ᶜ) → ↥((T : Set V)ᶜ) :=
    fun v => ⟨v.val, fun h => v.property (mem_erase.mp h).2⟩
  have hconn : K.Connected := small_cut_connected hs hsS
  have hreach := (K.reachable_iff_reflTransGen (lift x) (lift y)).mp (hconn (lift x) (lift y))
  have preserve (w : ↥((T : Set V)ᶜ))
      (hw : Relation.ReflTransGen K.Adj (lift x) w) : w.val ∈ region G S x := by
    induction hw with
    | refl => exact region_root (G := G) S x
    | tail _ he ih =>
      rename_i u v huv
      have e : G.Adj u.val v.val := he
      by_cases hv : v.val ∈ S
      · have heq : v.val = s := by
          by_contra hne
          exact v.property (mem_erase.mpr ⟨hne,hv⟩)
        rw [heq] at e
        exact (hn u.val ih e.symm).elim
      · exact region_edge ih e hv
  obtain ⟨_, hr⟩ := region_mem.mp (preserve (lift y) hreach)
  exact hp hr

private theorem region_has_neighbor [DecidableRel G.Adj] {S : Finset V}
    {x : ↥((S : Set V)ᶜ)} (hd : S.card ≤ (G.neighborFinset x.val).card)
    (hn : G.neighborFinset x.val ≠ S) :
    ∀ v ∈ region G S x, ∃ w ∈ region G S x, G.Adj v w := by
  have hroot : ∃ w ∈ region G S x, G.Adj x.val w := by
    have hout : ∃ w, G.Adj x.val w ∧ w ∉ S := by
      by_contra! hall
      exact hn (eq_of_subset_of_card_le (fun v hv => hall v ((G.mem_neighborFinset _ _).mp hv)) hd)
    obtain ⟨w, he, hw⟩ := hout
    exact ⟨w, region_edge (region_root S x) he hw, he⟩
  intro v hv
  obtain ⟨hvS, hr⟩ := region_mem.mp hv
  let K := G.induce ((S : Set V)ᶜ)
  have hw := (K.reachable_iff_reflTransGen x ⟨v,hvS⟩).mp hr
  have inside (u : ↥((S : Set V)ᶜ)) (hq : Relation.ReflTransGen K.Adj x u) :
      ∃ w ∈ region G S x, G.Adj u.val w := by
    induction hq with
    | refl => exact hroot
    | tail hu e _ =>
      rename_i u v huv
      exact ⟨u.val, region_mem.mpr ⟨u.property, (K.reachable_iff_reflTransGen _ _).mpr hu⟩,
        (show G.Adj u.val v.val from e).symm⟩
  exact inside _ hw

theorem min_cut_isolates [DecidableRel G.Adj] (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ v, vertexConnectivity G ≤ (G.neighborFinset v).card)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G+2)
    (S : Finset V) (hs : S.card = vertexConnectivity G)
    (x y : ↥((S : Set V)ᶜ)) (hp : ¬ (G.induce ((S : Set V)ᶜ)).Reachable x y) :
    G.neighborFinset x.val = S ∨ G.neighborFinset y.val = S := by
  by_contra! hn
  let A := region G S x
  let B := region G S y
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun v hvA hvB => ?_
    obtain ⟨_, h1⟩ := region_mem.mp hvA
    obtain ⟨_, h2⟩ := region_mem.mp hvB
    exact hp (h1.trans h2.symm)
  have hAS : Disjoint A S := Finset.disjoint_left.mpr fun v hv hs' => (region_mem.mp hv).1 hs'
  have hBS : Disjoint B S := Finset.disjoint_left.mpr fun v hv hs' => (region_mem.mp hv).1 hs'
  have hcross : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
    intro a ha b hb e
    have hbS := (region_mem.mp hb).1
    have hbA := region_edge ha e hbS
    exact Finset.disjoint_left.mp hAB hbA hb
  have hcover (z : ↥((S : Set V)ᶜ)) :
      ∀ u ∈ region G S z, ∀ v, G.Adj u v → v ∈ region G S z ∨ v ∈ S := by
    intro u hu v he
    by_cases hv : v ∈ S
    · exact Or.inr hv
    · exact Or.inl (region_edge hu he hv)
  exact cut_both_impossible hAB hAS hBS hcross (hcover x) (hcover y) hs hc hf hd ht
    (fun _ h => region_meets hs hp h)
    (fun _ h => region_meets hs (fun e => hp e.symm) h)
    ⟨x.val, region_root S x⟩ ⟨y.val, region_root S y⟩
    (region_has_neighbor (hs ▸ hd x.val) hn.1) (region_has_neighbor (hs ▸ hd y.val) hn.2)


theorem degree_at_most [DecidableRel G.Adj] (hf : G.CliqueFree 3)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G + 2) (v : V) :
    (G.neighborFinset v).card ≤ vertexConnectivity G + 1 := by
  have hi : G.IsIndepSet (↑(G.neighborFinset v) : Set V) := by
    simpa using G.isIndepSet_neighborSet_of_triangleFree hf v
  have hn : v ∉ G.neighborFinset v := by simp
  have hdis : Disjoint (G.neighborFinset v) ({v} : Finset V) := by
    simpa using hn
  have htree := tree_add_unique_leaves {v} (G.neighborFinset v) (singleton_isTree v)
    hdis hi (by
      intro a ha
      exact ⟨v, mem_singleton_self _, ((G.mem_neighborFinset _ _).mp ha).symm,
        fun _ hy _ => mem_singleton.mp hy⟩)
  have hle := (card_le_largestInducedTreeSize htree).trans ht
  rw [card_union_of_disjoint hdis.symm, card_singleton] at hle
  omega

theorem exists_tight_degree [DecidableRel G.Adj] (hc : G.Connected) (hf : G.CliqueFree 3)
    (hd : ∀ v, vertexConnectivity G ≤ (G.neighborFinset v).card)
    (ht : largestInducedTreeSize G ≤ vertexConnectivity G+2)
    (hn : vertexConnectivity G+2 ≤ Fintype.card V) :
    ∃ v, (G.neighborFinset v).card = vertexConnectivity G := by
  classical
  haveI := hc.nonempty
  let D : Set ℕ := {m | ∃ S : Finset V, S.card = m ∧
    (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have hD : D.Nonempty := by
    let v : V := Classical.choice inferInstance
    exact ⟨Fintype.card V - 1, univ.erase v, by simp, Or.inr (by simp)⟩
  have hk : vertexConnectivity G = sInf D := by
    unfold vertexConnectivity
    rw [if_neg (by omega)]
  obtain ⟨S, hS, hnc | hnS⟩ := Nat.sInf_mem hD
  · have hSe : S.card = vertexConnectivity G := hS.trans hk.symm
    have hx : ∃ x : V, x ∉ S := by
      by_contra! hall
      have he : S = univ := eq_univ_of_forall hall
      rw [he, card_univ] at hSe
      omega
    obtain ⟨x, hx⟩ := hx
    let u : ↥((S : Set V)ᶜ) := ⟨x,hx⟩
    have hy : ∃ v, ¬ (G.induce ((S : Set V)ᶜ)).Reachable u v := by
      by_contra! hall
      letI : Nonempty ↥((S : Set V)ᶜ) := ⟨u⟩
      apply hnc
      constructor
      exact fun a b => (hall a).symm.trans (hall b)
    obtain ⟨v, hv⟩ := hy
    rcases min_cut_isolates hc hf hd ht S hSe u v hv with h | h
    · exact ⟨u.val, (congrArg Finset.card h).trans hSe⟩
    · exact ⟨v.val, (congrArg Finset.card h).trans hSe⟩
  · omega

end OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1

open SimpleGraph Finset OMA.P_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ hc hα ht hf
  have ht' : largestInducedTreeSize G ≤ vertexConnectivity G + 2 := by omega
  have hd : ∀ v, vertexConnectivity G ≤ (G.neighborFinset v).card :=
    fun v => connectivity_le_neighbor_card v
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have hcard := Finset.card_le_univ I
  rw [hI.card_eq] at hcard
  exact ⟨dist_le_three hc hf hd ht', degree_at_most hf ht',
    exists_tight_degree hc hf hd ht' (hα.trans hcard),
    min_cut_isolates hc hf hd ht'⟩
