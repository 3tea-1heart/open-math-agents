import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H2_R1

-- Reduction Erdos64.erdos_64.R3.H1.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R3.H1.R1.H2.R1.H2
-- Credit: @chaplinkyle

/- Structural reduction of the heavy-edge-cut 2-connected case (`R3.H1.R1.H2.R1.H2`):
assuming no dyadic cycle of length `2 ^ k` (`k ≥ 2`), the graph is `C_4`-free and `C_8`-free,
and every heavy-edge separator `(z, S)` induces minimum degree ≥ 3 on `S \ {z}` (since the
sole crossing edge from `S \ {z}` is incident to a vertex of degree ≥ 4). Splitting on the
presence of a triangle yields:
- `H1` (girth ≥ 5): the Moore expansion around a heavy edge `ab` (`deg a ≥ 4, deg b ≥ 4`)
  establishes `14 ≤ |V|` (sharpening `10 < |V|`) together with the vertexwise bound
  `∀ v, 1 + 3 * G.degree v ≤ |V|`.
- `H2` (triangle-containing): every vertex satisfies `1 + 2 * G.degree v ≤ |V|` and every
  triangle has three pairwise distinct external neighbors. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H2_R1_H2_R1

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

private theorem heavy_sep_interior_deg {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hsep : ∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Set V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        ∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b))
    (a b : V) (hab : G.Adj a b) (hda : 3 < G.degree a) (hdb : 3 < G.degree b) :
    ∃ z : V, ∃ S : Finset V, z ∈ S ∧
      ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
      (∀ x ∈ S, x ≠ z → 3 ≤ (G.neighborFinset x ∩ S).card) ∧
      (∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b)) := by
  obtain ⟨z, Sset, hzS, hside, hcross⟩ := hsep a b hab hda hdb
  let S : Finset V := Sset.toFinset
  refine ⟨z, S, Set.mem_toFinset.mpr hzS, ?_, ?_, ?_⟩
  · rcases hside with ⟨ha, haz, hb⟩ | ⟨hb, hbz, ha⟩
    · exact Or.inl ⟨Set.mem_toFinset.mpr ha, haz, by simpa [S] using hb⟩
    · exact Or.inr ⟨Set.mem_toFinset.mpr hb, hbz, by simpa [S] using ha⟩
  · intro x hxS hxz
    have hxSet : x ∈ Sset := Set.mem_toFinset.mp hxS
    have hdegx : 3 ≤ G.degree x := le_trans hmin (G.minDegree_le_degree x)
    have hcard_eq : (G.neighborFinset x \ S).card + (G.neighborFinset x ∩ S).card =
        (G.neighborFinset x).card := Finset.card_sdiff_add_card_inter _ _
    rw [G.card_neighborFinset_eq_degree] at hcard_eq
    by_cases hxa : x = a
    · subst hxa
      have hsub : G.neighborFinset x \ S ⊆ {b} := by
        intro y hy
        rw [Finset.mem_sdiff, mem_neighborFinset] at hy
        have hyNot : y ∉ Sset := by simpa [S] using hy.2
        have heq := hcross x hxSet hxz y hyNot hy.1
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · exact absurd (G.ne_of_adj hab) (by simp)
      have hle1 : (G.neighborFinset x \ S).card ≤ 1 :=
        le_trans (Finset.card_le_card hsub) (by simp)
      omega
    · by_cases hxb : x = b
      · subst hxb
        have hsub : G.neighborFinset x \ S ⊆ {a} := by
          intro y hy
          rw [Finset.mem_sdiff, mem_neighborFinset] at hy
          have hyNot : y ∉ Sset := by simpa [S] using hy.2
          have heq := hcross x hxSet hxz y hyNot hy.1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (G.ne_of_adj hab) (by simp)
          · simp
        have hle1 : (G.neighborFinset x \ S).card ≤ 1 :=
          le_trans (Finset.card_le_card hsub) (by simp)
        omega
      · have hempty : G.neighborFinset x \ S = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [Finset.mem_sdiff, mem_neighborFinset] at hy
          have hyNot : y ∉ Sset := by simpa [S] using hy.2
          have heq := hcross x hxSet hxz y hyNot hy.1
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hxa h1
          · exact hxb h1
        rw [hempty, Finset.card_empty] at hcard_eq
        omega
  · intro x hxS hxz y hyS hxy
    exact hcross x (Set.mem_toFinset.mp hxS) hxz y (by simpa [S] using hyS) hxy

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
  have hv_not_u : v ∉ N1 ∪ N2 := by
    rw [Finset.mem_union]; exact not_or.mpr ⟨hv_not_N1, hv_not_N2⟩
  have hScard : (insert v (N1 ∪ N2)).card = 1 + N1.card + N2.card := by
    rw [Finset.card_insert_of_notMem hv_not_u, Finset.card_union_of_disjoint hdisj12]
    omega
  have hle : (insert v (N1 ∪ N2)).card ≤ Fintype.card V := Finset.card_le_univ _
  have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
  omega

private theorem card_ge_fourteen_of_heavy_edge_triangleFree {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {a b : V} (hab : G.Adj a b) (hda : 3 < G.degree a) (hdb : 3 < G.degree b) :
    14 ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset a
  let B : V → Finset V := fun u => (G.neighborFinset u).erase a
  let N2 : Finset V := N1.biUnion B
  have ha_not_N1 : a ∉ N1 := by simp [N1, mem_neighborFinset]
  have ha_not_N2 : a ∉ N2 := by
    simp only [N2, B, Finset.mem_biUnion, Finset.mem_erase, not_exists, not_and]
    intro _ _ h _; exact h rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N1, mem_neighborFinset] at hw1
    simp only [N2, B, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset] at hw2
    obtain ⟨u, hu1, _, huw⟩ := hw2
    exact htf a u w ((mem_neighborFinset G a u).mp hu1) huw hw1.symm
  have hpw : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    have hau1 : G.Adj a u1 := (mem_neighborFinset G a u1).mp hu1
    have hau2 : G.Adj a u2 := (mem_neighborFinset G a u2).mp hu2
    exact not_two_common G hc4 hne hw1.1.symm hau1.symm hau2.symm hw1.2 hw2.2
  have hbN1 : b ∈ N1 := (mem_neighborFinset G a b).mpr hab
  have hBb : 3 ≤ (B b).card := by
    have hmem : a ∈ G.neighborFinset b := (mem_neighborFinset G b a).mpr hab.symm
    simp only [B, Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
    omega
  have hN2_card : 9 ≤ N2.card := by
    rw [Finset.card_biUnion hpw, ← Finset.add_sum_erase _ _ hbN1]
    have hterm : ∀ u ∈ N1.erase b, 2 ≤ (B u).card := by
      intro u hu
      have hau : G.Adj a u := (mem_neighborFinset G a u).mp (Finset.mem_of_mem_erase hu)
      have hmem : a ∈ G.neighborFinset u := (mem_neighborFinset G u a).mpr hau.symm
      have hd : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      simp only [B, Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      omega
    have hrest : 2 * (N1.erase b).card ≤ ∑ u ∈ N1.erase b, (B u).card := by
      calc 2 * (N1.erase b).card = ∑ _u ∈ N1.erase b, 2 := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ N1.erase b, (B u).card := Finset.sum_le_sum hterm
    have her : (N1.erase b).card = G.degree a - 1 := by
      rw [Finset.card_erase_of_mem hbN1, G.card_neighborFinset_eq_degree]
    omega
  have ha_not_u : a ∉ N1 ∪ N2 := by
    rw [Finset.mem_union]; exact not_or.mpr ⟨ha_not_N1, ha_not_N2⟩
  have hScard : (insert a (N1 ∪ N2)).card = 1 + N1.card + N2.card := by
    rw [Finset.card_insert_of_notMem ha_not_u, Finset.card_union_of_disjoint hdisj12]
    omega
  have hle : (insert a (N1 ∪ N2)).card ≤ Fintype.card V := Finset.card_le_univ _
  have hN1_card : N1.card = G.degree a := G.card_neighborFinset_eq_degree a
  omega

private theorem c4free_degree_order_bound {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (v : V) :
    1 + 2 * G.degree v ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset v
  let B : V → Finset V := fun u => (G.neighborFinset u) \ insert v N1
  let N2 : Finset V := N1.biUnion B
  have hv_not_N1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hdisj : Disjoint (insert v N1) N2 := by
    rw [Finset.disjoint_right]
    intro w hw
    simp only [N2, B, Finset.mem_biUnion, Finset.mem_sdiff] at hw
    obtain ⟨_, _, _, hnot⟩ := hw
    exact hnot
  have hpw : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, not_or] at hw1 hw2
    have hvu1 : G.Adj v u1 := (mem_neighborFinset G v u1).mp hu1
    have hvu2 : G.Adj v u2 := (mem_neighborFinset G v u2).mp hu2
    exact not_two_common G hc4 hne hw1.2.1 hw1.1 hw2.1 hvu1.symm hvu2.symm
  have hN2_card : G.degree v ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ u ∈ N1, 1 ≤ (B u).card := by
      intro u hu
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
      have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      have hinter_le : (G.neighborFinset u ∩ N1).card ≤ 1 :=
        hc4 u v (G.ne_of_adj hvu).symm
      have hsub_le : (G.neighborFinset u ∩ insert v N1).card ≤ 2 := by
        have h1 : G.neighborFinset u ∩ insert v N1 ⊆ insert v (G.neighborFinset u ∩ N1) := by
          intro w hw
          simp only [Finset.mem_inter, Finset.mem_insert] at hw ⊢
          rcases hw.2 with rfl | hwN
          · exact Or.inl rfl
          · exact Or.inr ⟨hw.1, hwN⟩
        calc (G.neighborFinset u ∩ insert v N1).card
            ≤ (insert v (G.neighborFinset u ∩ N1)).card := Finset.card_le_card h1
          _ ≤ (G.neighborFinset u ∩ N1).card + 1 := Finset.card_insert_le _ _
          _ ≤ 2 := by omega
      have hcard_sdiff : (B u).card + (G.neighborFinset u ∩ insert v N1).card =
          (G.neighborFinset u).card := Finset.card_sdiff_add_card_inter _ _
      rw [G.card_neighborFinset_eq_degree] at hcard_sdiff
      omega
    calc G.degree v = N1.card := (G.card_neighborFinset_eq_degree v).symm
      _ = ∑ _u ∈ N1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ ∑ u ∈ N1, (B u).card := Finset.sum_le_sum hterm
  have hUcard : (insert v N1 ∪ N2).card = 1 + N1.card + N2.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hv_not_N1]
    omega
  have hle : (insert v N1 ∪ N2).card ≤ Fintype.card V := Finset.card_le_univ _
  have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
  omega

private theorem triangle_ext_neighbors_distinct {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (x y z a b c : V)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hxa : G.Adj x a) (_hay : a ≠ y) (haz : a ≠ z)
    (hyb : G.Adj y b) (hbx : b ≠ x) (_hbz : b ≠ z)
    (hzc : G.Adj z c) (_hcx : c ≠ x) (hcy : c ≠ y) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    exact not_two_common G hc4 (G.ne_of_adj hxy) haz.symm hzx.symm hyz hxa (hab ▸ hyb)
  · intro hbc
    exact not_two_common G hc4 (G.ne_of_adj hyz) hbx.symm hxy.symm hzx hyb (hbc ▸ hzc)
  · intro hca
    exact not_two_common G hc4 (G.ne_of_adj hzx) hcy.symm hyz.symm hxy hzc (hca ▸ hxa)

/-- Triangle-free (girth ≥ 5) heavy-edge-cut 2-connected case with `14 ≤ |V|`,
`C_4`-freeness, `C_8`-freeness, vertexwise Moore bound `1 + 3 * G.degree v ≤ |V|`,
and interior minimum degree ≥ 3 on every heavy-edge separator. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    14 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 1 + 3 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b) →
    (∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
    (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Finset V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        (∀ x ∈ S, x ≠ z → 3 ≤ (G.neighborFinset x ∩ S).card) ∧
        (∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b))) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Triangle-containing heavy-edge-cut 2-connected case with `10 < |V|`,
`C_4`-freeness, `C_8`-freeness, vertexwise bound `1 + 2 * G.degree v ≤ |V|`,
distinct external neighbors for every triangle, and interior minimum degree ≥ 3 on every
heavy-edge separator. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    10 < Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∃ a b, G.Adj a b ∧ 3 < G.degree a ∧ 3 < G.degree b) →
    (∀ (T : Finset V) (r : V), (∃ x ∈ T, x ≠ r) → (∀ x ∈ T, 3 < G.degree x) →
      ∃ x ∈ T, x ≠ r ∧ (T.filter (G.Adj x)).card ≤ 2) →
    (∀ a b, G.Adj a b → 3 < G.degree a → 3 < G.degree b →
      ∃ z : V, ∃ S : Finset V, z ∈ S ∧
        ((a ∈ S ∧ a ≠ z ∧ b ∉ S) ∨ (b ∈ S ∧ b ≠ z ∧ a ∉ S)) ∧
        (∀ x ∈ S, x ≠ z → 3 ≤ (G.neighborFinset x ∩ S).card) ∧
        (∀ x ∈ S, x ≠ z → ∀ y ∉ S, G.Adj x y → s(x, y) = s(a, b))) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hcard10 hmin hcut hheavy hdeg2 hsep
  by_contra hno
  have hc4 := common_neighbor_le_one G hno
  have hc8 := no_eight_cycle G hno
  have hsep3 := heavy_sep_interior_deg G hmin hsep
  by_cases htri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have hbound := c4free_degree_order_bound G hmin hc4
    have hext := triangle_ext_neighbors_distinct G hc4
    exact hno (h2 V G hcard10 hmin hbound hcut hheavy hdeg2 hsep3 hc4 hc8 hext htri)
  · push Not at htri
    obtain ⟨a, b, hab, hda, hdb⟩ := hheavy
    have h14 := card_ge_fourteen_of_heavy_edge_triangleFree G hmin hc4 htri hab hda hdb
    have hmoore := moore_bound_at_vertex G hmin hc4 htri
    exact hno (h1 V G h14 hmin hmoore hcut ⟨a, b, hab, hda, hdb⟩ hdeg2 hsep3 hc4 hc8 htri)

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H2_R1_H2_R1
