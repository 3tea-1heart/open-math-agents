import OMAReductions.R_Erdos64_erdos_64_R3_H1_R1_H1_R1

-- Reduction Erdos64.erdos_64.R3.H1.R1.H1.R1.H2.R1 of step Erdos64.erdos_64.R3.H1.R1.H1.R1.H2
-- Credit: @chaplinkyle

/- Structural reduction of the 2-connected min-degree-3 leaf with an independent high-degree set
(R3.H1.R1.H1.R1.H2):
1. Any 4-cycle immediately yields a power-of-two cycle (length 2^2 = 4), so we reduce to C_4-free graphs.
2. The vertex-cut hypothesis together with minDegree >= 3 and nonemptiness yields connectivity.
3. Double-counting edges between the independent high-degree set H = {v | 4 <= deg v} and the
   degree-3 set L = {v | deg v = 3} proves 7 * |H| <= 3 * |V|.
4. Around a high-degree vertex v0, C_4-freeness forces G[N(v0)] to have max degree <= 1, giving
   disjoint second neighborhoods of size >= 1 each (so 9 <= |V| in general, and 13 <= |V| when
   triangle-free).
Splitting on the presence of a triangle gives H1 (girth >= 5, |V| >= 13) and H2 (C_4-free with
a triangle, |V| >= 9). -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1

open SimpleGraph Finset
open scoped Classical

private theorem connected_of_cut {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcut : ∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y)
    (hex : ∃ v, 4 ≤ G.degree v) : G.Connected := by
  obtain ⟨v0, _⟩ := hex
  haveI : Nonempty V := ⟨v0⟩
  refine ⟨fun u w => ?_⟩
  by_contra hnr
  let S : Set V := {x : V | G.Reachable u x}
  have huS : u ∈ S := Reachable.refl u
  have hwS : w ∉ S := hnr
  have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
  have hneN : (G.neighborFinset u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : G.degree u = 0 := by rw [← G.card_neighborFinset_eq_degree, hemp, Finset.card_empty]
    omega
  obtain ⟨x0, hx0⟩ := hneN
  rw [mem_neighborFinset] at hx0
  obtain ⟨a, haS, _, b, hbS, hab⟩ :=
    hcut u S huS ⟨x0, hx0.reachable, hx0.ne.symm⟩ ⟨w, hwS⟩
  exact hbS (haS.trans hab.reachable)

private theorem four_cycle_of_quad {V : Type} (G : SimpleGraph V)
    {a x b y : V} (hab : a ≠ b) (hxy : x ≠ y)
    (hax : G.Adj a x) (hxb : G.Adj x b) (hby : G.Adj b y) (hya : G.Adj y a) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  let c : G.Walk a a := .cons hax (.cons hxb (.cons hby (.cons hya .nil)))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    have hax' : a ≠ x := hax.ne
    have hxb' : x ≠ b := hxb.ne
    have hby' : b ≠ y := hby.ne
    have hya' : y ≠ a := hya.ne
    refine ⟨⟨?_⟩, by simp [c], ?_⟩
    · simp [c, Sym2.eq_iff, hax', hxb', hby', hya', hab, hxy,
        hax'.symm, hxb'.symm, hby'.symm, hya'.symm, hab.symm, hxy.symm]
    · simp [c, hax', hxb', hby', hya', hab, hxy,
        hax'.symm, hxb'.symm, hby'.symm, hya'.symm, hab.symm, hxy.symm]
  exact ⟨2, a, c, le_refl 2, hc, by simp [c]⟩

private theorem high_degree_density {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hedge : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) :
    7 * (Finset.univ.filter (fun v : V => 4 ≤ G.degree v)).card ≤ 3 * Fintype.card V := by
  let H : Finset V := Finset.univ.filter (fun v => 4 ≤ G.degree v)
  let L : Finset V := Finset.univ.filter (fun v => G.degree v = 3)
  have hdisj : Disjoint H L := by
    rw [Finset.disjoint_left]
    intro v hvH hvL
    simp only [H, L, Finset.mem_filter, Finset.mem_univ, true_and] at hvH hvL
    omega
  have hunion : H ∪ L = Finset.univ := by
    ext v
    simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hge : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
    omega
  have hcard_sum : H.card + L.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have h4H : 4 * H.card ≤ ∑ v ∈ H, ((G.neighborFinset v) ∩ L).card := by
    calc 4 * H.card = ∑ _v ∈ H, 4 := by simp [mul_comm]
      _ ≤ ∑ v ∈ H, ((G.neighborFinset v) ∩ L).card := by
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [H, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hsub : G.neighborFinset v ⊆ L := by
          intro u hu
          rw [mem_neighborFinset] at hu
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hedge v u hu with h3 | h3
          · omega
          · exact h3
        rw [Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree]
        exact hv
  have hdouble : ∑ v ∈ H, ((G.neighborFinset v) ∩ L).card =
      ∑ u ∈ L, ((G.neighborFinset u) ∩ H).card := by
    have lhs_eq : ∑ v ∈ H, ((G.neighborFinset v) ∩ L).card =
        ∑ v ∈ H, ∑ u ∈ L, if G.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp [mem_neighborFinset, and_comm]
    have rhs_eq : ∑ u ∈ L, ((G.neighborFinset u) ∩ H).card =
        ∑ u ∈ L, ∑ v ∈ H, if G.Adj v u then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.card_filter]
      congr 1
      ext v
      simp [mem_neighborFinset, G.adj_comm, and_comm]
    rw [lhs_eq, rhs_eq, Finset.sum_comm]
  have h3L : ∑ u ∈ L, ((G.neighborFinset u) ∩ H).card ≤ 3 * L.card := by
    calc ∑ u ∈ L, ((G.neighborFinset u) ∩ H).card
        ≤ ∑ u ∈ L, (G.neighborFinset u).card :=
          Finset.sum_le_sum fun u _ => Finset.card_le_card Finset.inter_subset_left
      _ = ∑ _u ∈ L, 3 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          rw [G.card_neighborFinset_eq_degree, hu]
      _ = 3 * L.card := by simp [mul_comm]
  change 7 * H.card ≤ 3 * Fintype.card V
  omega

private theorem card_ge_nine_of_c4_free {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hedge : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    {v0 : V} (hv0 : 4 ≤ G.degree v0) : 9 ≤ Fintype.card V := by
  let N1 := G.neighborFinset v0
  let f : V → Finset V := fun u => (G.neighborFinset u).filter (fun w => w ≠ v0 ∧ w ∉ N1)
  let N2 := N1.biUnion f
  have hv0N1 : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  have hv0N2 : v0 ∉ N2 := by
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter]
    rintro ⟨_, _, _, hne, _⟩
    exact hne rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter] at hw2
    obtain ⟨_, _, _, _, hnot⟩ := hw2
    exact hnot hw1
  have hpw : (N1 : Set V).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_filter, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    rcases hc4 u1 v0 u2 w hu1.symm hu2 hw2.1 hw1.1.symm with h | h
    · exact hne h
    · exact hw1.2.1 h.symm
  have hfu : ∀ u ∈ N1, 1 ≤ (f u).card := by
    intro u hu
    rw [mem_neighborFinset] at hu
    have hdu : G.degree u = 3 := by
      rcases hedge v0 u hu with h3 | h3
      · omega
      · exact h3
    have hinter_le : ((G.neighborFinset u) ∩ N1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      simp only [Finset.mem_inter, N1, mem_neighborFinset] at hw1 hw2
      rcases hc4 v0 w1 u w2 hw1.2 hw1.1.symm hw2.1 hw2.2.symm with h | h
      · exact False.elim (hu.ne h)
      · exact h
    have hsub : G.neighborFinset u ⊆ f u ∪ ({v0} ∪ ((G.neighborFinset u) ∩ N1)) := by
      intro w hw
      by_cases hwv : w = v0
      · simp [hwv]
      · by_cases hwN1 : w ∈ N1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwN1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwv, hwN1⟩)
    have hcard_le := Finset.card_le_card hsub
    have h3 : (G.neighborFinset u).card = 3 := by rw [G.card_neighborFinset_eq_degree, hdu]
    have h1 := Finset.card_union_le (f u) ({v0} ∪ ((G.neighborFinset u) ∩ N1))
    have h2 := Finset.card_union_le ({v0} : Finset V) ((G.neighborFinset u) ∩ N1)
    simp only [Finset.card_singleton] at h2
    omega
  have hN2card : N1.card ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    calc N1.card = ∑ _u ∈ N1, 1 := by simp
      _ ≤ ∑ u ∈ N1, (f u).card := Finset.sum_le_sum hfu
  have hdisj_v : Disjoint ({v0} : Finset V) (N1 ∪ N2) := by
    simp [hv0N1, hv0N2]
  have htot : ({v0} ∪ (N1 ∪ N2)).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12] at htot
  have hN1 : 4 ≤ N1.card := by rw [G.card_neighborFinset_eq_degree]; exact hv0
  omega

private theorem card_ge_thirteen_of_tri_free {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hedge : ∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {v0 : V} (hv0 : 4 ≤ G.degree v0) : 13 ≤ Fintype.card V := by
  let N1 := G.neighborFinset v0
  let f : V → Finset V := fun u => (G.neighborFinset u).erase v0
  let N2 := N1.biUnion f
  have hv0N1 : v0 ∉ N1 := by simp [N1, mem_neighborFinset]
  have hv0N2 : v0 ∉ N2 := by simp [N2, f]
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset] at hw2
    obtain ⟨u, hu1, _, huw⟩ := hw2
    rw [mem_neighborFinset] at hw1 hu1
    exact htri v0 u w hu1 huw hw1.symm
  have hpw : (N1 : Set V).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    rcases hc4 u1 v0 u2 w hu1.symm hu2 hw2.2 hw1.2.symm with h | h
    · exact hne h
    · exact hw1.1 h.symm
  have hN2card : N2.card = 2 * N1.card := by
    rw [Finset.card_biUnion hpw]
    calc ∑ u ∈ N1, (f u).card = ∑ _u ∈ N1, 2 := Finset.sum_congr rfl fun u hu => by
          rw [mem_neighborFinset] at hu
          have hdu : G.degree u = 3 := by
            rcases hedge v0 u hu with h3 | h3
            · omega
            · exact h3
          have hvu : v0 ∈ G.neighborFinset u := (mem_neighborFinset G u v0).mpr hu.symm
          rw [Finset.card_erase_of_mem hvu, G.card_neighborFinset_eq_degree, hdu]
      _ = 2 * N1.card := by simp [mul_comm]
  have hdisj_v : Disjoint ({v0} : Finset V) (N1 ∪ N2) := by
    simp [hv0N1, hv0N2]
  have htot : ({v0} ∪ (N1 ∪ N2)).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12, hN2card] at htot
  have hN1 : 4 ≤ N1.card := by rw [G.card_neighborFinset_eq_degree]; exact hv0
  omega

/-- Girth >= 5 (triangle-free and C_4-free), connected, 2-connected, order >= 13,
with independent high-degree set satisfying 7 * |H| <= 3 * |V|. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    13 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    7 * (Finset.univ.filter (fun v : V => 4 ≤ G.degree v)).card ≤ 3 * Fintype.card V →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- C_4-free with a triangle, connected, 2-connected, order >= 9,
with independent high-degree set satisfying 7 * |H| <= 3 * |V|. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    9 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ (z : V) (S : Set V), z ∈ S → (∃ x ∈ S, x ≠ z) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ z ∧ ∃ y ∉ S, G.Adj x y) →
    (∀ a b, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∃ v, 4 ≤ G.degree v) →
    7 * (Finset.univ.filter (fun v : V => 4 ≤ G.degree v)).card ≤ 3 * Fintype.card V →
    (∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 V G _ _ hmin hcut hedge hex
  by_cases hc4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y
  · have hconn : G.Connected := connected_of_cut G hmin hcut hex
    have hdens : 7 * (Finset.univ.filter (fun v : V => 4 ≤ G.degree v)).card ≤ 3 * Fintype.card V :=
      high_degree_density G hmin hedge
    obtain ⟨v0, hv0⟩ := hex
    by_cases htri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
    · have h9 : 9 ≤ Fintype.card V := card_ge_nine_of_c4_free G hedge hc4 hv0
      exact h2 V G hconn h9 hmin hcut hedge ⟨v0, hv0⟩ hdens hc4 htri
    · push Not at htri
      have h13 : 13 ≤ Fintype.card V := card_ge_thirteen_of_tri_free G hedge hc4 htri hv0
      exact h1 V G hconn h13 hmin hcut hedge ⟨v0, hv0⟩ hdens hc4 htri
  · push Not at hc4
    obtain ⟨a, x, b, y, hax, hxb, hby, hya, hab, hxy⟩ := hc4
    exact four_cycle_of_quad G hab hxy hax hxb hby hya

end OMA.R_Erdos64_erdos_64_R3_H1_R1_H1_R1_H2_R1
