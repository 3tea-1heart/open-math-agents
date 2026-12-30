import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1

-- Reduction Erdos64.erdos_64.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H2.R1.H2
-- Credit: @chaplinkyle

/- Structural reduction of the critical bridgeless non-cubic case (`R1.H2.R1.H2`):
assuming no dyadic cycle (in particular no 4-cycle), every graph in this class is connected,
`C_4`-free (distinct vertices share at most one common neighbor), satisfies the degree-ratio bound
`4 * |V| ≤ 7 * |V_3|` (via double-counting edges out of the independent set of high-degree
vertices), and has a degree-3 neighbor for every vertex (by vertex-minimality). Splitting on the
presence of a triangle further yields the Moore lower bounds `13 ≤ |V|` in the triangle-free
branch `H1` and `9 ≤ |V|` together with triangle-uniqueness at degree-3 vertices in the
triangle-containing branch `H2`. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

private theorem ncard_neighborSet_eq_degree {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, G.coe_neighborFinset]

private theorem connected_of_vertex_minimal {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj] (hne : Nonempty V)
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hmin : ∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) :
    G.Connected := by
  refine ⟨fun u v => ?_⟩
  let S : Set V := {w | G.Reachable u w}
  have hSne : S.Nonempty := ⟨u, Reachable.refl u⟩
  have hSuniv : S = Set.univ := by
    by_contra hne_u
    obtain ⟨w, hwS, hwlt⟩ := hmin S hSne hne_u
    have hsub : G.neighborSet w ⊆ S := fun z hz => hwS.trans (Adj.reachable hz)
    rw [Set.inter_eq_left.mpr hsub, ncard_neighborSet_eq_degree] at hwlt
    exact absurd (hdeg w) (not_le.mpr hwlt)
  have hv : v ∈ S := hSuniv ▸ Set.mem_univ v
  exact hv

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
    · simp [c, hab, hab.symm, hxy, hxy.symm, hax_ne, hax_ne.symm,
        hay_ne, hay_ne.symm, hbx_ne, hbx_ne.symm, hby_ne, hby_ne.symm]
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

private theorem exists_deg_three_neighbor {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hmin : ∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3)
    (x : V) :
    ∃ y, G.Adj x y ∧ G.degree y = 3 := by
  by_cases hx3 : G.degree x = 3
  · by_contra hno
    push Not at hno
    have hhi : ∀ y, G.Adj x y → 4 ≤ G.degree y := fun y hxy => by
      have hd := hdeg y
      have hne := hno y hxy
      omega
    have hpos : 0 < (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree, hx3]; omega
    obtain ⟨y0, hy0⟩ := Finset.card_pos.mp hpos
    rw [mem_neighborFinset] at hy0
    let S : Set V := {w | w ≠ x}
    have hSne : S.Nonempty := ⟨y0, (G.ne_of_adj hy0).symm⟩
    have hSuniv : S ≠ Set.univ := fun h => by
      have : x ∈ S := h ▸ Set.mem_univ x
      exact this rfl
    obtain ⟨w, hwS, hwlt⟩ := hmin S hSne hSuniv
    by_cases hxw : G.Adj x w
    · have h4 : 4 ≤ G.degree w := hhi w hxw
      have hset : G.neighborSet w ∩ S = G.neighborSet w \ {x} := by
        ext z; simp [S, Set.mem_singleton_iff]
      have hxmem : x ∈ G.neighborSet w := hxw.symm
      rw [hset, Set.ncard_sdiff_singleton_of_mem hxmem,
        ncard_neighborSet_eq_degree] at hwlt
      omega
    · have hsub : G.neighborSet w ⊆ S := fun z hz hzx => hxw (hzx ▸ hz.symm)
      rw [Set.inter_eq_left.mpr hsub, ncard_neighborSet_eq_degree] at hwlt
      exact absurd (hdeg w) (not_le.mpr hwlt)
  · have hpos : 0 < (G.neighborFinset x).card := by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg x; omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [mem_neighborFinset] at hy
    exact ⟨y, hy, (hind hy).resolve_left hx3⟩

private theorem four_mul_card_le_seven_mul_deg_three {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hdeg : ∀ v, 3 ≤ G.degree v)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) :
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card := by
  let V3 := Finset.univ.filter (fun v => G.degree v = 3)
  let VH := Finset.univ.filter (fun v => 3 < G.degree v)
  have hpart : V3.card + VH.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint]
    · have huniv : V3 ∪ VH = Finset.univ := by
        ext v
        simp only [V3, VH, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have := hdeg v; omega
      rw [huniv, Finset.card_univ]
    · rw [Finset.disjoint_left]
      intro v hv3 hvH
      simp only [V3, VH, Finset.mem_filter, Finset.mem_univ, true_and] at hv3 hvH
      omega
  have hlow : 4 * VH.card ≤ ∑ v ∈ VH, ∑ u ∈ V3, (if G.Adj v u then (1 : ℕ) else 0) := by
    calc 4 * VH.card = ∑ _v ∈ VH, 4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ VH, G.degree v := Finset.sum_le_sum fun v hv => by
          simp only [VH, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
      _ = ∑ v ∈ VH, ∑ u ∈ V3, (if G.Adj v u then (1 : ℕ) else 0) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          simp only [VH, Finset.mem_filter, Finset.mem_univ, true_and] at hv
          rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          congr 1
          ext u
          simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
          exact ⟨fun h => ⟨(hind h).resolve_left (by omega), h⟩, fun h => h.2⟩
  have hhigh : ∑ v ∈ VH, ∑ u ∈ V3, (if G.Adj v u then (1 : ℕ) else 0) ≤ 3 * V3.card := by
    rw [Finset.sum_comm]
    calc ∑ u ∈ V3, ∑ v ∈ VH, (if G.Adj v u then (1 : ℕ) else 0)
        ≤ ∑ u ∈ V3, G.degree u := Finset.sum_le_sum fun u _ => by
          rw [← G.card_neighborFinset_eq_degree, Finset.sum_boole, Nat.cast_id]
          refine Finset.card_le_card fun v hv => ?_
          simp only [Finset.mem_filter, mem_neighborFinset] at hv ⊢
          exact hv.2.symm
      _ = ∑ _u ∈ V3, 3 := Finset.sum_congr rfl fun u hu => by
          simp only [V3, Finset.mem_filter, Finset.mem_univ, true_and] at hu; exact hu
      _ = 3 * V3.card := by simp [mul_comm]
  change 4 * Fintype.card V ≤ 7 * V3.card
  omega

private theorem card_ge_thirteen_of_triangleFree {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : 3 < G.degree v)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    13 ≤ Fintype.card V := by
  let N1 := G.neighborFinset v
  let f : V → Finset V := fun u => (G.neighborFinset u).erase v
  let N2 := N1.biUnion f
  have hvN1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hvN2 : v ∉ N2 := by
    simp [N2, f]
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset] at hw2
    obtain ⟨u, hu1, _, huw⟩ := hw2
    rw [mem_neighborFinset] at hw1 hu1
    exact htf v u w hu1 huw hw1.symm
  have hpw : (N1 : Set V).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    have hle := hc4 u1 u2 hne
    have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨hu1.symm, hu2.symm⟩
      · exact ⟨hw1.2, hw2.2⟩
    have h2 : 2 ≤ ({v, w} : Finset V).card := by
      rw [Finset.card_pair hw1.1.symm]
    have := Finset.card_le_card hsub
    omega
  have hN2card : N2.card = 2 * N1.card := by
    rw [Finset.card_biUnion hpw]
    calc ∑ u ∈ N1, (f u).card = ∑ _u ∈ N1, 2 := Finset.sum_congr rfl fun u hu => by
          rw [mem_neighborFinset] at hu
          have hdu : G.degree u = 3 := (hind hu).resolve_left (by omega)
          have hvu : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hu.symm
          rw [Finset.card_erase_of_mem hvu, G.card_neighborFinset_eq_degree, hdu]
      _ = 2 * N1.card := by simp [mul_comm]
  have hdisj_v : Disjoint ({v} : Finset V) (N1 ∪ N2) := by
    simp [hvN1, hvN2]
  have htot : ({v} ∪ (N1 ∪ N2)).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12, hN2card, G.card_neighborFinset_eq_degree] at htot
  omega

private theorem card_ge_nine_of_no_four_cycle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : 3 < G.degree v)
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) :
    9 ≤ Fintype.card V := by
  let N1 := G.neighborFinset v
  let B := insert v N1
  let f : V → Finset V := fun u => G.neighborFinset u \ B
  let N2 := N1.biUnion f
  have hvN1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hdisjB : Disjoint B N2 := by
    rw [Finset.disjoint_left]
    intro w hwB hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_sdiff] at hw2
    obtain ⟨_, _, _, hwNotB⟩ := hw2
    exact hwNotB hwB
  have hpw : (N1 : Set V).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_sdiff, B, Finset.mem_insert, not_or, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    have hle := hc4 u1 u2 hne
    have hsub : ({v, w} : Finset V) ⊆ G.neighborFinset u1 ∩ G.neighborFinset u2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact ⟨hu1.symm, hu2.symm⟩
      · exact ⟨hw1.1, hw2.1⟩
    have h2 : 2 ≤ ({v, w} : Finset V).card := by
      rw [Finset.card_pair (Ne.symm hw1.2.1)]
    have := Finset.card_le_card hsub
    omega
  have hN2card : N1.card ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    calc N1.card = ∑ _u ∈ N1, 1 := by simp
      _ ≤ ∑ u ∈ N1, (f u).card := Finset.sum_le_sum fun u hu => by
          rw [mem_neighborFinset] at hu
          have hdu : G.degree u = 3 := (hind hu).resolve_left (by omega)
          have hne_uv : u ≠ v := (G.ne_of_adj hu).symm
          have hinter1 : (G.neighborFinset u ∩ N1).card ≤ 1 := hc4 u v hne_uv
          have hinterB : (G.neighborFinset u ∩ B).card ≤ 2 := by
            have hsub : G.neighborFinset u ∩ B ⊆ insert v (G.neighborFinset u ∩ N1) := by
              intro z hz
              simp only [B, Finset.mem_inter, Finset.mem_insert] at hz ⊢
              rcases hz.2 with rfl | hz1
              · exact Or.inl rfl
              · exact Or.inr ⟨hz.1, hz1⟩
            have h1 := Finset.card_le_card hsub
            have h2 := Finset.card_insert_le v (G.neighborFinset u ∩ N1)
            omega
          have hsdiff : (G.neighborFinset u \ B).card + (G.neighborFinset u ∩ B).card =
              (G.neighborFinset u).card := Finset.card_sdiff_add_card_inter _ _
          rw [G.card_neighborFinset_eq_degree, hdu] at hsdiff
          dsimp only [f]
          omega
  have htot : (B ∪ N2).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisjB, Finset.card_insert_of_notMem hvN1,
    G.card_neighborFinset_eq_degree] at htot
  rw [G.card_neighborFinset_eq_degree] at hN2card
  omega

private theorem deg_three_unique_triangle {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (u x y z : V) (_hdu : G.degree u = 3)
    (hux : G.Adj u x) (huy : G.Adj u y) (hxy : G.Adj x y)
    (huz : G.Adj u z) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  constructor
  · intro hxz
    have hle := hc4 u x (G.ne_of_adj hux)
    have hsub : ({y, z} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset x := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ⟨huy, hxy⟩
      · exact ⟨huz, hxz⟩
    have h2 : 2 ≤ ({y, z} : Finset V).card := by rw [Finset.card_pair hzy.symm]
    have := Finset.card_le_card hsub
    omega
  · intro hyz
    have hle := hc4 u y (G.ne_of_adj huy)
    have hsub : ({x, z} : Finset V) ⊆ G.neighborFinset u ∩ G.neighborFinset y := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact ⟨hux, hxy.symm⟩
      · exact ⟨huz, hyz⟩
    have h2 : 2 ≤ ({x, z} : Finset V).card := by rw [Finset.card_pair hzx.symm]
    have := Finset.card_le_card hsub
    omega

/-- Triangle-free critical bridgeless non-cubic case, with proved connectedness, `C_4`-freeness,
degree-3 neighbor existence, degree-ratio bound `4 |V| ≤ 7 |V_3|`, and Moore bound `13 ≤ |V|`. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    13 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Triangle-containing critical bridgeless non-cubic case, with proved connectedness,
`C_4`-freeness, degree-3 neighbor existence, degree-ratio bound `4 |V| ≤ 7 |V_3|`, Moore bound
`9 ≤ |V|`, and uniqueness of triangles at every degree-3 vertex. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    9 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (∀ u x y z, G.degree u = 3 → G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hminDeg hhi hind hmin hnob
  by_contra hno
  have hdeg : ∀ v, 3 ≤ G.degree v := fun v => le_trans hminDeg (G.minDegree_le_degree v)
  obtain ⟨v0, hv0⟩ := hhi
  have hconn : G.Connected := connected_of_vertex_minimal G ⟨v0⟩ hdeg hmin
  have hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 :=
    common_neighbor_le_one G hno
  have hnbr3 : ∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3 :=
    exists_deg_three_neighbor G hdeg hind hmin
  have hratio : 4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card :=
    four_mul_card_le_seven_mul_deg_three G hdeg hind
  by_cases htri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · have hcard9 : 9 ≤ Fintype.card V := card_ge_nine_of_no_four_cycle G hv0 hind hc4
    have huniq := deg_three_unique_triangle G hc4
    exact hno (h2 V G hconn hcard9 hminDeg ⟨v0, hv0⟩ hind hnbr3 hratio hmin hnob hc4 huniq htri)
  · push Not at htri
    have hcard13 : 13 ≤ Fintype.card V :=
      card_ge_thirteen_of_triangleFree G hv0 hind hc4 htri
    exact hno (h1 V G hconn hcard13 hminDeg ⟨v0, hv0⟩ hind hnbr3 hratio hmin hnob hc4 htri)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1
