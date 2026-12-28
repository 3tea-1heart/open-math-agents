import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1

-- Reduction Erdos64.erdos_64.R1.H2.R1.H2.R1.H2.R1 of step Erdos64.erdos_64.R1.H2.R1.H2.R1.H2
-- Credit: @chaplinkyle

/- Structural reduction of the triangle-containing critical bridgeless non-cubic case
(`R1.H2.R1.H2.R1.H2`): assuming no dyadic cycle of length `2 ^ k` (`k ≥ 2`), the graph is
`C_8`-free, satisfies `1 + 2 * G.degree v ≤ |V|` at every vertex, every triangle has pairwise
distinct external neighbors, and at least two vertices of every triangle have degree 3.
Splitting on whether a heavy vertex (`degree > 3`) lies on a triangle yields:
- `H1` (all triangles are all-cubic): every heavy vertex has an independent neighborhood,
  yielding `1 + 3 * G.degree v ≤ |V|` for all `v` with `3 < G.degree v` and sharpening the
  order bound from `9 ≤ |V|` to `13 ≤ |V|`.
- `H2` (heavy-triangle case): there exists a triangle `a - b - c` with `3 < G.degree a`
  and `G.degree b = 3 ∧ G.degree c = 3`. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph
open scoped Classical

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

private theorem c4free_degree_order_bound {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (v : V) :
    1 + 2 * G.degree v ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset v
  let B : V → Finset V := fun u => G.neighborFinset u \ insert v N1
  let N2 : Finset V := N1.biUnion B
  have hv_not_N1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hdisj_B : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (B u1) (B u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset] at hw1 hw2
    simp only [N1, Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    have hwv : w ≠ v := fun h => hw1.2 (Or.inl h)
    exact not_two_common G hc4 hne hwv.symm hu1.symm hu2.symm hw1.1 hw2.1
  have hdisj : Disjoint (insert v N1) N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, Finset.mem_biUnion, B, Finset.mem_sdiff] at hw2
    rcases hw2 with ⟨_, _, _, hw_not⟩
    exact hw_not hw1
  have hN2_ge : G.degree v ≤ N2.card := by
    rw [Finset.card_biUnion hdisj_B]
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

private theorem moore_bound_triangle_free_vertex {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {v : V} (hnotri : ∀ u w, G.Adj v u → G.Adj v w → ¬ G.Adj u w) :
    1 + 3 * G.degree v ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset v
  let B : V → Finset V := fun u => (G.neighborFinset u).erase v
  let N2 : Finset V := N1.biUnion B
  have hv_not_N1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hdisj_B : (N1 : Set V).PairwiseDisjoint B := by
    intro u1 hu1 u2 hu2 hne
    change Disjoint (B u1) (B u2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [B, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    simp only [N1, Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    exact not_two_common G hc4 hne hw1.1.symm hu1.symm hu2.symm hw1.2 hw2.2
  have hdisj12 : Disjoint (insert v N1) N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, Finset.mem_biUnion, B, Finset.mem_erase, mem_neighborFinset, N1] at hw2
    rcases hw2 with ⟨u, hvu, hwv, huw⟩
    simp only [Finset.mem_insert, N1, mem_neighborFinset] at hw1
    rcases hw1 with hw_eq | hvw
    · exact hwv hw_eq
    · exact hnotri u w hvu hvw huw
  have hN2_ge : 2 * G.degree v ≤ N2.card := by
    rw [Finset.card_biUnion hdisj_B]
    have hterm : ∀ u ∈ N1, 2 ≤ (B u).card := by
      intro u hu
      have hvu : G.Adj v u := (mem_neighborFinset G v u).mp hu
      have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      have hv_in : v ∈ G.neighborFinset u := (mem_neighborFinset G u v).mpr hvu.symm
      have hcard : (B u).card = G.degree u - 1 := by
        simp [B, Finset.card_erase_of_mem hv_in, G.card_neighborFinset_eq_degree]
      omega
    calc 2 * G.degree v = 2 * N1.card := by rw [G.card_neighborFinset_eq_degree]
      _ = ∑ _u ∈ N1, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ N1, (B u).card := Finset.sum_le_sum hterm
  have hUcard : (insert v N1 ∪ N2).card = 1 + N1.card + N2.card := by
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_insert_of_notMem hv_not_N1]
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

private theorem triangle_at_least_two_cubic {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hind : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (a b c : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    (G.degree a = 3 ∧ G.degree b = 3) ∨
    (G.degree b = 3 ∧ G.degree c = 3) ∨
    (G.degree c = 3 ∧ G.degree a = 3) := by
  rcases hind hab with ha | hb
  · rcases hind hbc with hb | hc
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr (Or.inr ⟨hc, ha⟩)
  · rcases hind hca with hc | ha
    · exact Or.inr (Or.inl ⟨hb, hc⟩)
    · exact Or.inl ⟨ha, hb⟩

/-- All-cubic-triangles critical bridgeless non-cubic case: every triangle consists solely of
degree-3 vertices, every heavy vertex satisfies `1 + 3 * G.degree v ≤ |V|`, the order bound
is sharpened to `13 ≤ |V|`, and the graph is `C_8`-free. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    13 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 3 < G.degree v → 1 + 3 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.degree u = 3 → G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Heavy-triangle critical bridgeless non-cubic case: there exists a triangle `a - b - c`
with `3 < G.degree a` and `G.degree b = 3 ∧ G.degree c = 3`, every vertex satisfies
`1 + 2 * G.degree v ≤ |V|`, every triangle has at least two degree-3 vertices and pairwise
distinct external neighbors, and the graph is `C_8`-free. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    9 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 1 + 2 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ u x y z, G.degree u = 3 → G.Adj u x → G.Adj u y → G.Adj x y →
      G.Adj u z → z ≠ x → z ≠ y → ¬ G.Adj x z ∧ ¬ G.Adj y z) →
    (∀ x y z a b c, G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x a → a ≠ y → a ≠ z → G.Adj y b → b ≠ x → b ≠ z →
      G.Adj z c → c ≠ x → c ≠ y → a ≠ b ∧ b ≠ c ∧ c ≠ a) →
    (∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
      (G.degree a = 3 ∧ G.degree b = 3) ∨
      (G.degree b = 3 ∧ G.degree c = 3) ∨
      (G.degree c = 3 ∧ G.degree a = 3)) →
    (∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
      3 < G.degree a ∧ G.degree b = 3 ∧ G.degree c = 3) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V G _ _ hconn hcard9 hminDeg hhi hind hnbr3 hratio hmin hnob hc4 huniq htri
  by_contra hno
  have hc8 := no_eight_cycle G hno
  have hext := triangle_ext_neighbors_distinct G hc4
  by_cases hheavy : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧ 3 < G.degree a
  · rcases hheavy with ⟨a, b, c, hab, hbc, hca, hda⟩
    have hdb : G.degree b = 3 := by
      rcases hind hab with ha | hb
      · omega
      · exact hb
    have hdc : G.degree c = 3 := by
      rcases hind hca with hc | ha
      · exact hc
      · omega
    have hbound := c4free_degree_order_bound G hminDeg hc4
    have htwo := triangle_at_least_two_cubic G hind
    exact hno (h2 V G hconn hcard9 hminDeg hbound hhi hind hnbr3 hratio hmin hnob hc4 hc8
      huniq hext htwo ⟨a, b, c, hab, hbc, hca, hda, hdb, hdc⟩)
  · push Not at hheavy
    have hallcubic : ∀ a b c, G.Adj a b → G.Adj b c → G.Adj c a →
        G.degree a = 3 ∧ G.degree b = 3 ∧ G.degree c = 3 := by
      intro a b c hab hbc hca
      have hda3 : 3 ≤ G.degree a := le_trans hminDeg (G.minDegree_le_degree a)
      have hdb3 : 3 ≤ G.degree b := le_trans hminDeg (G.minDegree_le_degree b)
      have hdc3 : 3 ≤ G.degree c := le_trans hminDeg (G.minDegree_le_degree c)
      have ha : G.degree a ≤ 3 := hheavy a b c hab hbc hca
      have hb : G.degree b ≤ 3 := hheavy b c a hbc hca hab
      have hc : G.degree c ≤ 3 := hheavy c a b hca hab hbc
      exact ⟨by omega, by omega, by omega⟩
    have hmoore : ∀ v, 3 < G.degree v → 1 + 3 * G.degree v ≤ Fintype.card V := by
      intro v hv
      refine moore_bound_triangle_free_vertex G hminDeg hc4 ?_
      intro u w hvu hvw huw
      have := hheavy v u w hvu huw hvw.symm
      omega
    obtain ⟨v0, hv0⟩ := hhi
    have h13 : 13 ≤ Fintype.card V := by
      have := hmoore v0 hv0
      omega
    exact hno (h1 V G hconn h13 hminDeg hmoore ⟨v0, hv0⟩ hind hnbr3 hratio hmin hnob hc4 hc8
      huniq hext hallcubic htri)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H2_R1
