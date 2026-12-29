import OMAReductions.R_Erdos64_erdos_64_R3_H1_R2_H1_R1

-- Reduction Erdos64.erdos_64.R3.H1.R2.H1.R1.H2.R1 of step Erdos64.erdos_64.R3.H1.R2.H1.R1.H2
-- Credit: @chaplinkyle

/- Structural reduction of the mixed-triangle odd-cycle-covered 2-connected case
(`R3.H1.R2.H1.R1.H2`): assuming no dyadic cycle of length `2 ^ k` (`k ≥ 2`), the graph is
`C_8`-free, every triangle has pairwise distinct external neighbors, every vertex satisfies
the `C_4`-free degree-order bound `1 + 2 * G.degree v ≤ |V|`, and `7 ≤ |V|` (since `|V| = 6`
around a triangle forces a 4-cycle). Splitting on whether the graph is cubic yields:
- `H1` (cubic): handshaking gives `2 ∣ |V|` and hence `8 ≤ |V|`, together with uniqueness
  of triangles at every vertex.
- `H2` (non-cubic): a vertex of degree ≥ 4 gives `9 ≤ |V|` together with the vertexwise
  bound `∀ v, 1 + 2 * G.degree v ≤ |V|`. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem no_eight_cycle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  rintro ⟨v, c, hc, hlen⟩
  exact hno ⟨3, v, c, by omega, hc, by simpa using hlen⟩

private theorem two_dvd_card_of_cubic {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v = 3) :
    2 ∣ Fintype.card V := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hdiv : 2 ∣ Fintype.card V * 3 := ⟨G.edgeFinset.card, hsum⟩
  exact (Nat.Coprime.dvd_mul_right (by decide : Nat.Coprime 2 3)).mp hdiv

private theorem triangle_ext_neighbors_distinct {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hcn : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (x y z a b c : V)
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzx : G.Adj z x)
    (hxa : G.Adj x a) (_hay : a ≠ y) (haz : a ≠ z)
    (hyb : G.Adj y b) (hbx : b ≠ x) (_hbz : b ≠ z)
    (hzc : G.Adj z c) (_hcx : c ≠ x) (hcy : c ≠ y) :
    a ≠ b ∧ b ≠ c ∧ c ≠ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro hab
    exact haz (hcn x y a z (G.ne_of_adj hxy) hxa (hab ▸ hyb) hzx.symm hyz)
  · intro hbc
    exact hbx (hcn y z b x (G.ne_of_adj hyz) hyb (hbc ▸ hzc) hxy.symm hzx)
  · intro hca
    exact hcy (hcn z x c y (G.ne_of_adj hzx) hzc (hca ▸ hxa) hyz.symm hxy)

private theorem unique_triangle_at_vertex {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hcn : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (u x y z : V) (hux : G.Adj u x) (huy : G.Adj u y) (hxy : G.Adj x y)
    (huz : G.Adj u z) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  constructor
  · intro hxz
    exact hzy (hcn u x z y (G.ne_of_adj hux) huz hxz huy hxy)
  · intro hyz
    exact hzx (hcn u y z x (G.ne_of_adj huy) huz hyz hux hxy.symm)

private theorem card_ge_seven_of_triangle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcn : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
    (htri : ∃ x y z, G.Adj x y ∧ G.Adj x z ∧ G.Adj z y) :
    7 ≤ Fintype.card V := by
  obtain ⟨x, y, z, hxy, hxz, hzy⟩ := htri
  have hyz : G.Adj y z := hzy.symm
  have hzx : G.Adj z x := hxz.symm
  have nxy : x ≠ y := G.ne_of_adj hxy
  have nyz : y ≠ z := G.ne_of_adj hyz
  have nzx : z ≠ x := G.ne_of_adj hzx
  have ext_of {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
      ∃ t : V, t ≠ v ∧ t ≠ w ∧ G.Adj u t := by
    have h1 : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr huv
    have h2 : w ∈ (G.neighborFinset u).erase v :=
      Finset.mem_erase.mpr ⟨hvw.symm, (mem_neighborFinset G u w).mpr huw⟩
    have hd : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
    have hpos : 0 < (((G.neighborFinset u).erase v).erase w).card := by
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1,
        G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨t, ht⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at ht
    exact ⟨t, ht.2.1, ht.1, ht.2.2⟩
  obtain ⟨a, hay, haz, hxa⟩ := ext_of hxy hzx.symm nyz
  obtain ⟨b, hbx, hbz, hyb⟩ := ext_of hxy.symm hyz nzx.symm
  obtain ⟨c, hcx, hcy, hzc⟩ := ext_of hzx hyz.symm nxy
  have ⟨nab, nbc, nca⟩ := triangle_ext_neighbors_distinct G hcn x y z a b c
    hxy hyz hzx hxa hay haz hyb hbx hbz hzc hcx hcy
  have hnodup : [x, y, z, a, b, c].Nodup := by
    simp [List.nodup_cons, nxy, nzx.symm, G.ne_of_adj hxa, hbx.symm, hcx.symm,
      nyz, hay.symm, G.ne_of_adj hyb, hcy.symm, haz.symm, hbz.symm, G.ne_of_adj hzc,
      nab, nca.symm, nbc]
  let S : Finset V := [x, y, z, a, b, c].toFinset
  have hScard : S.card = 6 := by rw [List.toFinset_card_of_nodup hnodup]; rfl
  have h6 : 6 ≤ Fintype.card V := by
    calc 6 = S.card := hScard.symm
      _ ≤ Fintype.card V := Finset.card_le_univ S
  have hne6 : Fintype.card V ≠ 6 := by
    intro hcard6
    have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by rw [hScard, hcard6])
    have ha_sub : (G.neighborFinset a).erase x ⊆ {b, c} := by
      intro w hw
      rw [Finset.mem_erase, mem_neighborFinset] at hw
      rcases hw with ⟨hwx, haw⟩
      have hwa : w ≠ a := (G.ne_of_adj haw).symm
      have hwS : w ∈ S := hSuniv ▸ Finset.mem_univ w
      simp only [S, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hwS
      rcases hwS with h | h | h | h | h | h
      · exact absurd h hwx
      · rw [h] at haw; exact absurd (hcn x y a z nxy hxa haw.symm hzx.symm hyz) haz
      · rw [h] at haw; exact absurd (hcn x z a y nzx.symm hxa haw.symm hxy hyz.symm) hay
      · exact absurd h hwa
      · rw [h]; simp
      · rw [h]; simp
    have hda : 3 ≤ G.degree a := le_trans hmin (G.minDegree_le_degree a)
    have ha_card : 2 ≤ ((G.neighborFinset a).erase x).card := by
      rw [Finset.card_erase_of_mem ((mem_neighborFinset G a x).mpr hxa.symm),
        G.card_neighborFinset_eq_degree]
      omega
    have ha_eq : (G.neighborFinset a).erase x = {b, c} :=
      Finset.eq_of_subset_of_card_le ha_sub (by rw [Finset.card_pair nbc]; exact ha_card)
    have hab : G.Adj a b := by
      have : b ∈ (G.neighborFinset a).erase x := by rw [ha_eq]; simp
      exact (mem_neighborFinset G a b).mp (Finset.mem_of_mem_erase this)
    exact hay (hcn x b a y hbx.symm hxa hab.symm hxy hyb.symm)
  omega

private theorem c4free_degree_order_bound {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcn : ∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q)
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
    exact hw1.2.1 (hcn u1 u2 w v hne hw1.1 hw2.1 hvu1.symm hvu2.symm)
  have hN2_card : G.degree v ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    have hterm : ∀ u ∈ N1, 1 ≤ (B u).card := by
      intro u hu
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
      have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      -- u has at most 1 neighbor in N1 (by C_4-freeness with v)
      have hinter_le : (G.neighborFinset u ∩ N1).card ≤ 1 := by
        by_contra hlt
        push Not at hlt
        obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hlt
        rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hp hq
        exact hpq (hcn u v p q (G.ne_of_adj hvu).symm hp.1 hp.2 hq.1 hq.2)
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

/-- Cubic mixed-triangle odd-cycle-covered 2-connected case with `C_8`-freeness,
`2 ∣ |V|`, `8 ≤ |V|`, unique triangles at every vertex, and distinct external neighbors. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    8 ≤ Fintype.card V →
    2 ∣ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, G.degree v = 3) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Non-cubic mixed-triangle odd-cycle-covered 2-connected case with `C_8`-freeness,
`9 ≤ |V|`, vertexwise `C_4`-free bound `1 + 2 * G.degree v ≤ |V|`, and distinct
external neighbors for every triangle. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    9 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∃ v, 4 ≤ G.degree v) →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → ∃ (k : ℕ) (w : V) (c : G.Walk w w),
      1 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(a, b) ∈ c.edges) →
    (∀ x y p q : V, x ≠ y → G.Adj x p → G.Adj y p → G.Adj x q → G.Adj y q → p = q) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∃ a b t, G.Adj a b ∧ G.Adj a t ∧ G.Adj t b) →
    (∃ a b, G.Adj a b ∧ ∀ t, ¬ (G.Adj a t ∧ G.Adj t b)) →
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 V G _ _ hmin hcut hcov hcn htri hnotri
  by_contra hno
  have hc8 := no_eight_cycle G hno
  have h7 := card_ge_seven_of_triangle G hmin hcn htri
  have hbound := c4free_degree_order_bound G hmin hcn
  have hext := triangle_ext_neighbors_distinct G hcn
  by_cases hcub : ∀ v, G.degree v = 3
  · have heven := two_dvd_card_of_cubic G hcub
    have h8 : 8 ≤ Fintype.card V := by rcases heven with ⟨m, hm⟩; omega
    exact hno (h1 V G h8 heven hmin hcub hcut hcov hcn hc8
      (unique_triangle_at_vertex G hcn) hext htri hnotri)
  · have hhi : ∃ v, 4 ≤ G.degree v := by
      by_contra hnone
      apply hcub
      intro v
      have hge : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
      have hlt : ¬ 4 ≤ G.degree v := fun h => hnone ⟨v, h⟩
      omega
    obtain ⟨v0, hv0⟩ := hhi
    have h9 : 9 ≤ Fintype.card V := by
      have hb := hbound v0
      omega
    exact hno (h2 V G h9 hmin ⟨v0, hv0⟩ hbound hcut hcov hcn hc8 hext htri hnotri)

end OMA.R_Erdos64_erdos_64_R3_H1_R2_H1_R1_H2_R1
