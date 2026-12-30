import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1

-- Reduction Erdos64.erdos_64.R3.H1.R2.H1.R1.H1.R1 of step Erdos64.erdos_64.R3.H1.R2.H1.R1.H1
-- Credit: @chaplinkyle

/- Structural reduction of the triangle-free odd-cycle-covered 2-connected case
(`R3.H1.R2.H1.R1.H1`): assuming no dyadic cycle of length `2 ^ k` (`k ≥ 2`), the graph is
`C_4`-free and `C_8`-free, and satisfies the girth-5 Moore bound `1 + 3 * G.degree v ≤ |V|`
at every vertex `v`. Splitting on whether the graph is cubic yields:
- `H1` (cubic): handshaking gives `2 ∣ |V|`, and eliminating the Petersen order `|V| = 10`
  via an explicit 8-cycle establishes `12 ≤ |V|`.
- `H2` (non-cubic): a vertex of degree ≥ 4 gives `13 ≤ |V|` together with the general
  Moore bound `∀ v, 1 + 3 * G.degree v ≤ |V|`. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1

open SimpleGraph
open scoped Classical

private theorem exists_four_cycle_of_two_common {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y) (hya : G.Adj y a) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have hax_ne : a ≠ x := G.ne_of_adj hax
  have hay_ne : a ≠ y := (G.ne_of_adj hya).symm
  have hbx_ne : b ≠ x := (G.ne_of_adj hxb).symm
  have hby_ne : b ≠ y := G.ne_of_adj hby
  let c : G.Walk a a := .cons hax (.cons hxb (.cons hby (.cons hya .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp [c, Sym2.eq_iff, hab, hab.symm, hxy, hxy.symm, hax_ne, hax_ne.symm,
        hay_ne, hay_ne.symm, hbx_ne, hbx_ne.symm, hby_ne, hby_ne.symm]
    · simp [c, hab.symm, hxy, hax_ne.symm, hay_ne.symm, hbx_ne.symm, hby_ne]
  exact ⟨2, a, c, le_refl 2, hc, by simp [c]⟩

private theorem common_neighbor_le_one {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (a b : V) (hab : a ≠ b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hlt
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hx hy
  exact hno (exists_four_cycle_of_two_common G hab hxy hx.1 hx.2.symm hy.2 hy.1.symm)

private theorem no_eight_cycle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  rintro ⟨v, c, hc, hlen⟩
  exact hno ⟨3, v, c, by omega, hc, by simpa using hlen⟩

private theorem not_two_common {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hbx : G.Adj b x) (hay : G.Adj a y) (hby : G.Adj b y) : False := by
  have hle := hc4 a b hab
  have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
    rcases hw with rfl | rfl
    · exact ⟨hax, hbx⟩
    · exact ⟨hay, hby⟩
  have h2 : 2 ≤ ({x, y} : Finset V).card := by rw [Finset.card_pair hxy]
  have := Finset.card_le_card hsub
  omega

private theorem moore_bound_at_vertex {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (v : V) :
    1 + 3 * G.degree v ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset v
  let B : V → Finset V := fun u => (G.neighborFinset u).erase v
  let N2 : Finset V := N1.biUnion B
  have hv_not_N1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hv_not_N2 : v ∉ N2 := by
    simp only [N2, B, Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
    intro _ _ h _; exact h rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N1, mem_neighborFinset] at hw1
    simp only [N2, B, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset] at hw2
    obtain ⟨u, hu1, _, huw⟩ := hw2
    exact htf v u w ((mem_neighborFinset G v u).mp hu1) huw hw1.symm
  have hpw : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    have hvu1 : G.Adj v u1 := (mem_neighborFinset G v u1).mp hu1
    have hvu2 : G.Adj v u2 := (mem_neighborFinset G v u2).mp hu2
    exact not_two_common G hc4 hne hw1.1.symm hvu1.symm hvu2.symm hw1.2 hw2.2
  have hN2_card : 2 * G.degree v ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ u ∈ N1, 2 ≤ (B u).card := by
      intro u hu
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
      have hmem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
      have hd : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      simp only [B, Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      omega
    calc 2 * G.degree v = 2 * N1.card := by rw [G.card_neighborFinset_eq_degree]
      _ = ∑ _u ∈ N1, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ N1, (B u).card := Finset.sum_le_sum hterm
  let S : Finset V := insert v (N1 ∪ N2)
  have hv_not_u : v ∉ N1 ∪ N2 := by
    rw [Finset.mem_union]; exact not_or.mpr ⟨hv_not_N1, hv_not_N2⟩
  have hScard : S.card = 1 + N1.card + N2.card := by
    rw [Finset.card_insert_of_notMem hv_not_u, Finset.card_union_of_disjoint hdisj12]
    omega
  have hle : S.card ≤ Fintype.card V := Finset.card_le_univ S
  have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
  omega

private theorem two_dvd_card_of_cubic {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) :
    2 ∣ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
  exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv

private theorem exists_three_neighbors {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := by
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hv]
  rw [Finset.card_eq_three] at hcard
  exact hcard

private theorem exists_two_other_neighbors {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] {u v : V} (hu : G.degree u = 3) (huv : G.Adj u v) :
    ∃ x y : V, x ≠ y ∧ (G.neighborFinset u).erase v = {x, y} := by
  have hmem : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
  have hcard : ((G.neighborFinset u).erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree, hu]
  rw [Finset.card_eq_two] at hcard
  exact hcard

private theorem exists_eight_cycle_from_verts {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (hnodup : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup)
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  let c : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    have htail : c.support.tail.Nodup := by
      have h1 : [v1, v2, v3, v4, v5, v6, v7, v0].Nodup := by
        simpa using (List.nodup_rotate (l := [v0, v1, v2, v3, v4, v5, v6, v7]) (n := 1)).mpr hnodup
      simpa [c] using h1
    have hne : c ≠ Walk.nil := by simp [c]
    have htrail : c.IsTrail := by
      rw [Walk.isTrail_def]
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true, c, Walk.edges_cons, Walk.edges_nil, Sym2.eq_iff]
      simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true] at hnodup
      rcases hnodup with ⟨⟨n01, n02, n03, n04, n05, n06, n07⟩,
        ⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩,
        ⟨n34, n35, n36, n37⟩, ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩,
        ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
        tauto
    exact ⟨htrail, hne, htail⟩
  exact ⟨v0, c, hc, by simp [c]⟩

private theorem petersen_has_eight_cycle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {v a b c a1 a2 b1 b2 c1 c2 : V}
    (hnodup : [v, a, b, c, a1, a2, b1, b2, c1, c2].Nodup)
    (huniv : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = a1 ∨ x = a2 ∨
      x = b1 ∨ x = b2 ∨ x = c1 ∨ x = c2)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (haa1 : G.Adj a a1) (haa2 : G.Adj a a2)
    (hbb1 : G.Adj b b1) (hbb2 : G.Adj b b2)
    (_hcc1 : G.Adj c c1) (_hcc2 : G.Adj c c2)
    (ha1b1 : G.Adj a1 b1) (ha1c1 : G.Adj a1 c1) : False := by
  have hd := hnodup
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_true] at hd
  rcases hd with ⟨⟨nva, nvb, nvc, nva1, nva2, nvb1, nvb2, nvc1, nvc2⟩,
    ⟨nab, nac, naa1, naa2, nab1, nab2, nac1, nac2⟩,
    ⟨nbc, nba1, nba2, nbb1, nbb2, nbc1, nbc2⟩,
    ⟨nca1, nca2, ncb1, ncb2, ncc1, ncc2⟩,
    ⟨na1a2, na1b1, na1b2, na1c1, na1c2⟩,
    ⟨na2b1, na2b2, na2c1, na2c2⟩,
    ⟨nb1b2, nb1c1, nb1c2⟩,
    ⟨nb2c1, nb2c2⟩,
    nc1c2⟩
  have ha2_sub : (G.neighborFinset a2).erase a ⊆ {b2, c2} := by
    intro w hw
    rw [Finset.mem_erase, mem_neighborFinset] at hw
    rcases hw with ⟨hwa, ha2w⟩
    have hwa2 : w ≠ a2 := (G.ne_of_adj ha2w).symm
    rcases huniv w with h | h | h | h | h | h | h | h | h | h
    · rw [h] at ha2w; exact absurd hva (htf a a2 v haa2 ha2w)
    · exact absurd h hwa
    · rw [h] at ha2w; exact False.elim (not_two_common G hc4 nva2 nab hva haa2.symm hvb ha2w)
    · rw [h] at ha2w; exact False.elim (not_two_common G hc4 nva2 nac hva haa2.symm hvc ha2w)
    · rw [h] at ha2w; exact absurd haa2 (htf a2 a1 a ha2w haa1.symm)
    · exact absurd h hwa2
    · rw [h] at ha2w; exact False.elim (not_two_common G hc4 nab1 na1a2 haa1 ha1b1.symm haa2 ha2w.symm)
    · rw [h]; simp
    · rw [h] at ha2w; exact False.elim (not_two_common G hc4 nac1 na1a2 haa1 ha1c1.symm haa2 ha2w.symm)
    · rw [h]; simp
  have ha2_card : ((G.neighborFinset a2).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ((mem_neighborFinset G a2 a).mpr haa2.symm),
      G.card_neighborFinset_eq_degree, hdeg a2]
  have ha2_eq : (G.neighborFinset a2).erase a = {b2, c2} :=
    Finset.eq_of_subset_of_card_le ha2_sub (by rw [ha2_card, Finset.card_pair nb2c2])
  have ha2b2 : G.Adj a2 b2 := by
    have : b2 ∈ (G.neighborFinset a2).erase a := by rw [ha2_eq]; simp
    exact (mem_neighborFinset G a2 b2).mp (Finset.mem_of_mem_erase this)
  have ha2c2 : G.Adj a2 c2 := by
    have : c2 ∈ (G.neighborFinset a2).erase a := by rw [ha2_eq]; simp
    exact (mem_neighborFinset G a2 c2).mp (Finset.mem_of_mem_erase this)
  have hb1_sub : ((G.neighborFinset b1).erase b).erase a1 ⊆ {c2} := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hw
    rcases hw with ⟨hwa1, hwb, hb1w⟩
    have hwb1 : w ≠ b1 := (G.ne_of_adj hb1w).symm
    rcases huniv w with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hb1w; exact absurd hvb (htf b b1 v hbb1 hb1w)
    · rw [h] at hb1w; exact False.elim (not_two_common G hc4 nvb1 nab hva hb1w hvb hbb1.symm)
    · exact absurd h hwb
    · rw [h] at hb1w; exact False.elim (not_two_common G hc4 nvb1 nbc hvb hbb1.symm hvc hb1w)
    · exact absurd h hwa1
    · rw [h] at hb1w; exact False.elim (not_two_common G hc4 nab1 na1a2 haa1 ha1b1.symm haa2 hb1w)
    · exact absurd h hwb1
    · rw [h] at hb1w; exact absurd hbb1 (htf b1 b2 b hb1w hbb2.symm)
    · rw [h] at hb1w; exact absurd ha1c1.symm (htf a1 b1 c1 ha1b1 hb1w)
    · rw [h]; simp
  have hb1_card : (((G.neighborFinset b1).erase b).erase a1).card = 1 := by
    have h1 : b ∈ G.neighborFinset b1 := (mem_neighborFinset G b1 b).mpr hbb1.symm
    have h2 : a1 ∈ (G.neighborFinset b1).erase b :=
      Finset.mem_erase.mpr ⟨Ne.symm nba1, (mem_neighborFinset G b1 a1).mpr ha1b1.symm⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      G.card_neighborFinset_eq_degree, hdeg b1]
  have hb1_eq : ((G.neighborFinset b1).erase b).erase a1 = {c2} :=
    Finset.eq_of_subset_of_card_le hb1_sub (by rw [hb1_card, Finset.card_singleton])
  have hb1c2 : G.Adj b1 c2 := by
    have : c2 ∈ ((G.neighborFinset b1).erase b).erase a1 := by rw [hb1_eq]; simp
    exact (mem_neighborFinset G b1 c2).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))
  have hb2_sub : ((G.neighborFinset b2).erase b).erase a2 ⊆ {c1} := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hw
    rcases hw with ⟨hwa2, hwb, hb2w⟩
    have hwb2 : w ≠ b2 := (G.ne_of_adj hb2w).symm
    rcases huniv w with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hb2w; exact absurd hvb (htf b b2 v hbb2 hb2w)
    · rw [h] at hb2w; exact False.elim (not_two_common G hc4 nvb2 nab hva hb2w hvb hbb2.symm)
    · exact absurd h hwb
    · rw [h] at hb2w; exact False.elim (not_two_common G hc4 nvb2 nbc hvb hbb2.symm hvc hb2w)
    · rw [h] at hb2w; exact False.elim (not_two_common G hc4 nab2 na1a2 haa1 hb2w haa2 ha2b2.symm)
    · exact absurd h hwa2
    · rw [h] at hb2w; exact absurd hbb2 (htf b2 b1 b hb2w hbb1.symm)
    · exact absurd h hwb2
    · rw [h]; simp
    · rw [h] at hb2w; exact absurd ha2c2.symm (htf a2 b2 c2 ha2b2 hb2w)
  have hb2_card : (((G.neighborFinset b2).erase b).erase a2).card = 1 := by
    have h1 : b ∈ G.neighborFinset b2 := (mem_neighborFinset G b2 b).mpr hbb2.symm
    have h2 : a2 ∈ (G.neighborFinset b2).erase b :=
      Finset.mem_erase.mpr ⟨Ne.symm nba2, (mem_neighborFinset G b2 a2).mpr ha2b2.symm⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
      G.card_neighborFinset_eq_degree, hdeg b2]
  have hb2_eq : ((G.neighborFinset b2).erase b).erase a2 = {c1} :=
    Finset.eq_of_subset_of_card_le hb2_sub (by rw [hb2_card, Finset.card_singleton])
  have hb2c1 : G.Adj b2 c1 := by
    have : c1 ∈ ((G.neighborFinset b2).erase b).erase a2 := by rw [hb2_eq]; simp
    exact (mem_neighborFinset G b2 c1).mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))
  have h8nd : [a, a1, c1, b2, b, b1, c2, a2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨naa1, nac1, nab2, nab, nab1, nac2, naa2⟩,
      ⟨na1c1, na1b2, Ne.symm nba1, na1b1, na1c2, na1a2⟩,
      ⟨Ne.symm nb2c1, Ne.symm nbc1, Ne.symm nb1c1, nc1c2, Ne.symm na2c1⟩,
      ⟨Ne.symm nbb2, Ne.symm nb1b2, nb2c2, Ne.symm na2b2⟩,
      ⟨nbb1, nbc2, nba2⟩, ⟨nb1c2, Ne.symm na2b1⟩, Ne.symm na2c2⟩
  exact hc8 (exists_eight_cycle_from_verts G h8nd haa1 ha1c1 hb2c1.symm hbb2.symm hbb1 hb1c2 ha2c2.symm haa2.symm)

private theorem nodup_swap_last2 {α : Type} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : α}
    (h : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].Nodup) :
    [x0, x1, x2, x3, x4, x5, x6, x7, x9, x8].Nodup := by
  have hp : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].Perm
      [x0, x1, x2, x3, x4, x5, x6, x7, x9, x8] :=
    ((((((((List.Perm.swap x9 x8 []).cons x7).cons x6).cons x5).cons x4).cons x3).cons x2).cons x1).cons x0
  exact hp.nodup_iff.mp h

private theorem nodup_swap_67 {α : Type} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : α}
    (h : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].Nodup) :
    [x0, x1, x2, x3, x4, x5, x7, x6, x8, x9].Nodup := by
  have hp : [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9].Perm
      [x0, x1, x2, x3, x4, x5, x7, x6, x8, x9] :=
    ((((((List.Perm.swap x7 x6 [x8, x9]).cons x5).cons x4).cons x3).cons x2).cons x1).cons x0
  exact hp.nodup_iff.mp h

private theorem card_ge_twelve_of_cubic_triangleFree {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hdeg : ∀ v, G.degree v = 3)
    (heven : 2 ∣ Fintype.card V)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) :
    12 ≤ Fintype.card V := by
  have hne : Nonempty V := by
    by_contra hempty
    have : IsEmpty V := not_nonempty_iff.mp hempty
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  obtain ⟨v⟩ := hne
  obtain ⟨a, b, c, nab, nac, nbc, hNv⟩ := exists_three_neighbors G (hdeg v)
  have hva : G.Adj v a := (mem_neighborFinset G v a).mp (by rw [hNv]; simp)
  have hvb : G.Adj v b := (mem_neighborFinset G v b).mp (by rw [hNv]; simp)
  have hvc : G.Adj v c := (mem_neighborFinset G v c).mp (by rw [hNv]; simp)
  obtain ⟨a1, a2, na1a2, hNa⟩ := exists_two_other_neighbors G (hdeg a) hva.symm
  obtain ⟨b1, b2, nb1b2, hNb⟩ := exists_two_other_neighbors G (hdeg b) hvb.symm
  obtain ⟨c1, c2, nc1c2, hNc⟩ := exists_two_other_neighbors G (hdeg c) hvc.symm
  have mem_er (u w x : V) (hx : x ∈ (G.neighborFinset u).erase w) : x ≠ w ∧ G.Adj u x := by
    rw [Finset.mem_erase, mem_neighborFinset] at hx; exact hx
  have ⟨nva1', haa1⟩ := mem_er a v a1 (by rw [hNa]; simp)
  have ⟨nva2', haa2⟩ := mem_er a v a2 (by rw [hNa]; simp)
  have ⟨nvb1', hbb1⟩ := mem_er b v b1 (by rw [hNb]; simp)
  have ⟨nvb2', hbb2⟩ := mem_er b v b2 (by rw [hNb]; simp)
  have ⟨nvc1', hcc1⟩ := mem_er c v c1 (by rw [hNc]; simp)
  have ⟨nvc2', hcc2⟩ := mem_er c v c2 (by rw [hNc]; simp)
  have nva : v ≠ a := G.ne_of_adj hva
  have nvb : v ≠ b := G.ne_of_adj hvb
  have nvc : v ≠ c := G.ne_of_adj hvc
  have naa1 : a ≠ a1 := G.ne_of_adj haa1
  have naa2 : a ≠ a2 := G.ne_of_adj haa2
  have nbb1 : b ≠ b1 := G.ne_of_adj hbb1
  have nbb2 : b ≠ b2 := G.ne_of_adj hbb2
  have ncc1 : c ≠ c1 := G.ne_of_adj hcc1
  have ncc2 : c ≠ c2 := G.ne_of_adj hcc2
  have nba1 : b ≠ a1 := fun h => htf v a b hva (h ▸ haa1) hvb.symm
  have nba2 : b ≠ a2 := fun h => htf v a b hva (h ▸ haa2) hvb.symm
  have nca1 : c ≠ a1 := fun h => htf v a c hva (h ▸ haa1) hvc.symm
  have nca2 : c ≠ a2 := fun h => htf v a c hva (h ▸ haa2) hvc.symm
  have nab1 : a ≠ b1 := fun h => htf v b a hvb (h ▸ hbb1) hva.symm
  have nab2 : a ≠ b2 := fun h => htf v b a hvb (h ▸ hbb2) hva.symm
  have ncb1 : c ≠ b1 := fun h => htf v b c hvb (h ▸ hbb1) hvc.symm
  have ncb2 : c ≠ b2 := fun h => htf v b c hvb (h ▸ hbb2) hvc.symm
  have nac1 : a ≠ c1 := fun h => htf v c a hvc (h ▸ hcc1) hva.symm
  have nac2 : a ≠ c2 := fun h => htf v c a hvc (h ▸ hcc2) hva.symm
  have nbc1 : b ≠ c1 := fun h => htf v c b hvc (h ▸ hcc1) hvb.symm
  have nbc2 : b ≠ c2 := fun h => htf v c b hvc (h ▸ hcc2) hvb.symm
  have na1b1 : a1 ≠ b1 := fun h => not_two_common G hc4 nab nva1'.symm hva.symm hvb.symm haa1 (h ▸ hbb1)
  have na1b2 : a1 ≠ b2 := fun h => not_two_common G hc4 nab nva1'.symm hva.symm hvb.symm haa1 (h ▸ hbb2)
  have na2b1 : a2 ≠ b1 := fun h => not_two_common G hc4 nab nva2'.symm hva.symm hvb.symm haa2 (h ▸ hbb1)
  have na2b2 : a2 ≠ b2 := fun h => not_two_common G hc4 nab nva2'.symm hva.symm hvb.symm haa2 (h ▸ hbb2)
  have na1c1 : a1 ≠ c1 := fun h => not_two_common G hc4 nac nva1'.symm hva.symm hvc.symm haa1 (h ▸ hcc1)
  have na1c2 : a1 ≠ c2 := fun h => not_two_common G hc4 nac nva1'.symm hva.symm hvc.symm haa1 (h ▸ hcc2)
  have na2c1 : a2 ≠ c1 := fun h => not_two_common G hc4 nac nva2'.symm hva.symm hvc.symm haa2 (h ▸ hcc1)
  have na2c2 : a2 ≠ c2 := fun h => not_two_common G hc4 nac nva2'.symm hva.symm hvc.symm haa2 (h ▸ hcc2)
  have nb1c1 : b1 ≠ c1 := fun h => not_two_common G hc4 nbc nvb1'.symm hvb.symm hvc.symm hbb1 (h ▸ hcc1)
  have nb1c2 : b1 ≠ c2 := fun h => not_two_common G hc4 nbc nvb1'.symm hvb.symm hvc.symm hbb1 (h ▸ hcc2)
  have nb2c1 : b2 ≠ c1 := fun h => not_two_common G hc4 nbc nvb2'.symm hvb.symm hvc.symm hbb2 (h ▸ hcc1)
  have nb2c2 : b2 ≠ c2 := fun h => not_two_common G hc4 nbc nvb2'.symm hvb.symm hvc.symm hbb2 (h ▸ hcc2)
  have hnodup : [v, a, b, c, a1, a2, b1, b2, c1, c2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨nva, nvb, nvc, nva1'.symm, nva2'.symm, nvb1'.symm, nvb2'.symm, nvc1'.symm, nvc2'.symm⟩,
      ⟨nab, nac, naa1, naa2, nab1, nab2, nac1, nac2⟩,
      ⟨nbc, nba1, nba2, nbb1, nbb2, nbc1, nbc2⟩,
      ⟨nca1, nca2, ncb1, ncb2, ncc1, ncc2⟩,
      ⟨na1a2, na1b1, na1b2, na1c1, na1c2⟩,
      ⟨na2b1, na2b2, na2c1, na2c2⟩,
      ⟨nb1b2, nb1c1, nb1c2⟩,
      ⟨nb2c1, nb2c2⟩,
      nc1c2⟩
  let S : Finset V := [v, a, b, c, a1, a2, b1, b2, c1, c2].toFinset
  have hScard : S.card = 10 := by
    rw [List.toFinset_card_of_nodup hnodup]; rfl
  have h10 : 10 ≤ Fintype.card V := by
    calc 10 = S.card := hScard.symm
      _ ≤ Fintype.card V := Finset.card_le_univ S
  have hne10 : Fintype.card V ≠ 10 := by
    intro hcard10
    have hSuniv : S = Finset.univ :=
      Finset.eq_univ_of_card S (by rw [hScard, hcard10])
    have huniv : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = a1 ∨ x = a2 ∨
        x = b1 ∨ x = b2 ∨ x = c1 ∨ x = c2 := by
      intro x
      have hx : x ∈ S := hSuniv ▸ Finset.mem_univ x
      simpa [S] using hx
    have ha1_sub : (G.neighborFinset a1).erase a ⊆ {b1, b2, c1, c2} := by
      intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      rcases hw with ⟨hwa, ha1w⟩
      have hwa1 : w ≠ a1 := (G.ne_of_adj ha1w).symm
      rcases huniv w with h | h | h | h | h | h | h | h | h | h
      · rw [h] at ha1w; exact absurd hva (htf a a1 v haa1 ha1w)
      · exact absurd h hwa
      · rw [h] at ha1w; exact False.elim (not_two_common G hc4 nva1'.symm nab hva haa1.symm hvb ha1w)
      · rw [h] at ha1w; exact False.elim (not_two_common G hc4 nva1'.symm nac hva haa1.symm hvc ha1w)
      · exact absurd h hwa1
      · rw [h] at ha1w; exact absurd haa1 (htf a1 a2 a ha1w haa2.symm)
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
      · rw [h]; simp
    obtain ⟨p, q, hpq, ha1_eq⟩ := exists_two_other_neighbors G (hdeg a1) haa1.symm
    have hp_mem : p ∈ ({b1, b2, c1, c2} : Finset V) := ha1_sub (by rw [ha1_eq]; simp)
    have hq_mem : q ∈ ({b1, b2, c1, c2} : Finset V) := ha1_sub (by rw [ha1_eq]; simp)
    have ha1p : G.Adj a1 p := (mem_er a1 a p (by rw [ha1_eq]; simp)).2
    have ha1q : G.Adj a1 q := (mem_er a1 a q (by rw [ha1_eq]; simp)).2
    have hnot_bb : ¬ (G.Adj a1 b1 ∧ G.Adj a1 b2) := fun ⟨h1, h2⟩ =>
      not_two_common G hc4 nba1.symm nb1b2 h1 hbb1 h2 hbb2
    have hnot_cc : ¬ (G.Adj a1 c1 ∧ G.Adj a1 c2) := fun ⟨h1, h2⟩ =>
      not_two_common G hc4 nca1.symm nc1c2 h1 hcc1 h2 hcc2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem hq_mem
    have hpair : (G.Adj a1 b1 ∨ G.Adj a1 b2) ∧ (G.Adj a1 c1 ∨ G.Adj a1 c2) := by
      rcases hp_mem with rfl | rfl | rfl | rfl <;> rcases hq_mem with rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact absurd ⟨ha1p, ha1q⟩ hnot_bb
      · exact ⟨Or.inl ha1p, Or.inl ha1q⟩
      · exact ⟨Or.inl ha1p, Or.inr ha1q⟩
      · exact absurd ⟨ha1q, ha1p⟩ hnot_bb
      · exact absurd rfl hpq
      · exact ⟨Or.inr ha1p, Or.inl ha1q⟩
      · exact ⟨Or.inr ha1p, Or.inr ha1q⟩
      · exact ⟨Or.inl ha1q, Or.inl ha1p⟩
      · exact ⟨Or.inr ha1q, Or.inl ha1p⟩
      · exact absurd rfl hpq
      · exact absurd ⟨ha1p, ha1q⟩ hnot_cc
      · exact ⟨Or.inl ha1q, Or.inr ha1p⟩
      · exact ⟨Or.inr ha1q, Or.inr ha1p⟩
      · exact absurd ⟨ha1q, ha1p⟩ hnot_cc
      · exact absurd rfl hpq
    rcases hpair with ⟨hb_adj, hc_adj⟩
    rcases hb_adj with ha1b1 | ha1b2 <;> rcases hc_adj with ha1c1 | ha1c2
    · exact petersen_has_eight_cycle G hdeg hc4 htf hc8 hnodup huniv hva hvb hvc haa1 haa2 hbb1 hbb2 hcc1 hcc2 ha1b1 ha1c1
    · have huniv' : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = a1 ∨ x = a2 ∨
          x = b1 ∨ x = b2 ∨ x = c2 ∨ x = c1 := fun x => by
        rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact petersen_has_eight_cycle G hdeg hc4 htf hc8 (nodup_swap_last2 hnodup) huniv' hva hvb hvc haa1 haa2 hbb1 hbb2 hcc2 hcc1 ha1b1 ha1c2
    · have huniv' : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = a1 ∨ x = a2 ∨
          x = b2 ∨ x = b1 ∨ x = c1 ∨ x = c2 := fun x => by
        rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact petersen_has_eight_cycle G hdeg hc4 htf hc8 (nodup_swap_67 hnodup) huniv' hva hvb hvc haa1 haa2 hbb2 hbb1 hcc1 hcc2 ha1b2 ha1c1
    · have huniv' : ∀ x : V, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = a1 ∨ x = a2 ∨
          x = b2 ∨ x = b1 ∨ x = c2 ∨ x = c1 := fun x => by
        rcases huniv x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact petersen_has_eight_cycle G hdeg hc4 htf hc8 (nodup_swap_last2 (nodup_swap_67 hnodup)) huniv' hva hvb hvc haa1 haa2 hbb2 hbb1 hcc2 hcc1 ha1b2 ha1c2
  rcases heven with ⟨m, hm⟩
  omega

/-- Cubic girth ≥ 5 (`C_4`-free, `C_8`-free) 2-connected odd-cycle-covered case with
`2 ∣ |V|` and `12 ≤ |V|` (eliminating the Petersen order `|V| = 10`). -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    12 ≤ Fintype.card V →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, G.degree v = 3) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Non-cubic girth ≥ 5 (`C_4`-free, `C_8`-free) 2-connected odd-cycle-covered case with
`13 ≤ |V|` and the vertexwise Moore bound `∀ v, 1 + 3 * G.degree v ≤ |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    13 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v, 1 + 3 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1.H1 := by
  intro h1 h2 V G _ _ hmin hcut htf hcov
  by_contra hno
  have hc4 := common_neighbor_le_one G hno
  have hc8 := no_eight_cycle G hno
  have hmoore : ∀ v, 1 + 3 * G.degree v ≤ Fintype.card V :=
    moore_bound_at_vertex G hmin hc4 htf
  by_cases hcub : ∀ v, G.degree v = 3
  · have heven := two_dvd_card_of_cubic G hcub
    have h12 := card_ge_twelve_of_cubic_triangleFree G hmin hcub heven hc4 htf hc8
    exact hno (h1 V G h12 heven hmin hcub hcut htf hc4 hc8 hcov)
  · have hhi : ∃ v, 4 ≤ G.degree v := by
      by_contra hnone
      apply hcub
      intro v
      have hge : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
      have hlt : ¬ 4 ≤ G.degree v := fun h => hnone ⟨v, h⟩
      omega
    obtain ⟨v0, hv0⟩ := hhi
    have h13 : 13 ≤ Fintype.card V := by
      have hm := hmoore v0
      omega
    exact hno (h2 V G h13 hmin ⟨v0, hv0⟩ hmoore hcut htf hc4 hc8 hcov)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H1_R1
