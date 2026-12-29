import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H2_R1

-- Reduction Erdos64.erdos_64.R1.H2.R1.H2.R1.H1.R1 of step Erdos64.erdos_64.R1.H2.R1.H2.R1.H1
-- Credit: @chaplinkyle

/- Structural reduction of the triangle-free critical bridgeless non-cubic case
(`R1.H2.R1.H2.R1.H1`): assuming no dyadic cycle of length `2 ^ k` (`k ≥ 2`), the graph is
`C_8`-free and satisfies the vertexwise Moore bound `1 + 3 * G.degree v ≤ |V|`. Splitting on
the presence of a 5-cycle yields:
- `H1` (girth ≥ 6): every second neighborhood `N_2(v)` is an independent set, every vertex
  satisfies `5 + 3 * G.degree v ≤ |V|`, and evaluating at a vertex of degree ≥ 4 sharpens
  the order bound from `13 ≤ |V|` to `17 ≤ |V|`.
- `H2` (contains a 5-cycle): every 5-cycle is induced and any choice of external neighbors
  at its five vertices is pairwise distinct. -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H1_R1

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

private theorem moore_bound_at_vertex {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (v : V) :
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
    rcases hw1 with rfl | hvw
    · exact hwv rfl
    · exact htri v u w hvu huw hvw.symm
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

private theorem n2_independent_of_girth6 {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (v u1 u2 x y : V)
    (hvu1 : G.Adj v u1) (hvu2 : G.Adj v u2)
    (hu1x : G.Adj u1 x) (_hxv : x ≠ v)
    (hu2y : G.Adj u2 y) (_hyv : y ≠ v) :
    ¬ G.Adj x y := by
  intro hxy
  by_cases hu : u1 = u2
  · subst hu
    exact htri u1 x y hu1x hxy hu2y.symm
  · exact hno5 v u1 x y u2 hvu1 hu1x hxy hu2y.symm hvu2.symm

private theorem girth6_order_bound_at_vertex {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hno5 : ∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a)
    (v : V) :
    5 + 3 * G.degree v ≤ Fintype.card V := by
  let N1 : Finset V := G.neighborFinset v
  let B : V → Finset V := fun u => (G.neighborFinset u).erase v
  let N2 : Finset V := N1.biUnion B
  let S : Finset V := insert v N1 ∪ N2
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
    rcases hw1 with rfl | hvw
    · exact hwv rfl
    · exact htri v u w hvu huw hvw.symm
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
  have hScard : 1 + 3 * G.degree v ≤ S.card := by
    have h1 : S.card = 1 + N1.card + N2.card := by
      simp only [S]
      rw [Finset.card_union_of_disjoint hdisj12, Finset.card_insert_of_notMem hv_not_N1]
      omega
    have hN1_card : N1.card = G.degree v := G.card_neighborFinset_eq_degree v
    omega
  have hdv : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
  have hN1_nonempty : N1.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have : N1.card = 0 := by simp [hemp]
    rw [G.card_neighborFinset_eq_degree] at this
    omega
  obtain ⟨u0, hu0⟩ := hN1_nonempty
  have hvu0 : G.Adj v u0 := (mem_neighborFinset G v u0).mp hu0
  have hdu0 : 3 ≤ G.degree u0 := le_trans hmin (G.minDegree_le_degree u0)
  have hv_in_u0 : v ∈ G.neighborFinset u0 := (mem_neighborFinset G u0 v).mpr hvu0.symm
  have hBu0_card : 2 ≤ (B u0).card := by
    have : (B u0).card = G.degree u0 - 1 := by
      simp [B, Finset.card_erase_of_mem hv_in_u0, G.card_neighborFinset_eq_degree]
    omega
  obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < (B u0).card)
  have hx1_ne_v : x1 ≠ v := (Finset.mem_erase.mp hx1).1
  have hu0x1 : G.Adj u0 x1 := (mem_neighborFinset G u0 x1).mp (Finset.mem_erase.mp hx1).2
  have hx2_ne_v : x2 ≠ v := (Finset.mem_erase.mp hx2).1
  have hu0x2 : G.Adj u0 x2 := (mem_neighborFinset G u0 x2).mp (Finset.mem_erase.mp hx2).2
  let M1 : Finset V := (G.neighborFinset x1).erase u0
  let M2 : Finset V := (G.neighborFinset x2).erase u0
  have hM1_card : 2 ≤ M1.card := by
    have hdx1 : 3 ≤ G.degree x1 := le_trans hmin (G.minDegree_le_degree x1)
    have hu0_in : u0 ∈ G.neighborFinset x1 := (mem_neighborFinset G x1 u0).mpr hu0x1.symm
    have : M1.card = G.degree x1 - 1 := by
      simp [M1, Finset.card_erase_of_mem hu0_in, G.card_neighborFinset_eq_degree]
    omega
  have hM2_card : 2 ≤ M2.card := by
    have hdx2 : 3 ≤ G.degree x2 := le_trans hmin (G.minDegree_le_degree x2)
    have hu0_in : u0 ∈ G.neighborFinset x2 := (mem_neighborFinset G x2 u0).mpr hu0x2.symm
    have : M2.card = G.degree x2 - 1 := by
      simp [M2, Finset.card_erase_of_mem hu0_in, G.card_neighborFinset_eq_degree]
    omega
  have hdisj_S_M : ∀ x, G.Adj u0 x → x ≠ v → Disjoint S ((G.neighborFinset x).erase u0) := by
    intro x hu0x hxv
    rw [Finset.disjoint_left]
    intro w hwS hwM
    simp only [Finset.mem_erase, mem_neighborFinset] at hwM
    rcases hwM with ⟨hwu0, hxw⟩
    simp only [S, Finset.mem_union, Finset.mem_insert, N1, N2, Finset.mem_biUnion, B,
      Finset.mem_erase, mem_neighborFinset] at hwS
    rcases hwS with (hwv | hvw) | ⟨u, hvu, hwv, huw⟩
    · exact htri v u0 x hvu0 hu0x (hwv ▸ hxw)
    · exact not_two_common G hc4 hxv.symm hwu0.symm hvu0 hu0x.symm hvw hxw
    · exact n2_independent_of_girth6 G htri hno5 v u0 u x w hvu0 hvu hu0x hxv huw hwv hxw
  have hdisj_M1_M2 : Disjoint M1 M2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [M1, M2, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    exact not_two_common G hc4 hx12 hw1.1.symm hu0x1.symm hu0x2.symm hw1.2 hw2.2
  have hdisj_S_M12 : Disjoint S (M1 ∪ M2) :=
    Finset.disjoint_union_right.mpr ⟨hdisj_S_M x1 hu0x1 hx1_ne_v, hdisj_S_M x2 hu0x2 hx2_ne_v⟩
  have htot : (S ∪ (M1 ∪ M2)).card = S.card + M1.card + M2.card := by
    rw [Finset.card_union_of_disjoint hdisj_S_M12, Finset.card_union_of_disjoint hdisj_M1_M2]
    omega
  have hle : (S ∪ (M1 ∪ M2)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private theorem five_cycle_ext_neighbors_distinct {V : Type} (G : SimpleGraph V)
    [Fintype V] [DecidableRel G.Adj]
    (hc4 : ∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    (htri : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (a b c d e wa wb wc wd we : V)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hawa : G.Adj a wa) (hwa_b : wa ≠ b) (hwa_e : wa ≠ e)
    (hbwb : G.Adj b wb) (hwb_a : wb ≠ a) (hwb_c : wb ≠ c)
    (hcwc : G.Adj c wc) (hwc_b : wc ≠ b) (hwc_d : wc ≠ d)
    (hdwd : G.Adj d wd) (hwd_c : wd ≠ c) (hwd_e : wd ≠ e)
    (hewe : G.Adj e we) (hwe_d : we ≠ d) (hwe_a : we ≠ a) :
    wa ≠ wb ∧ wa ≠ wc ∧ wa ≠ wd ∧ wa ≠ we ∧ wb ≠ wc ∧
    wb ≠ wd ∧ wb ≠ we ∧ wc ≠ wd ∧ wc ≠ we ∧ wd ≠ we := by
  have hac : a ≠ c := fun h => htri a d e (h ▸ hcd) hde hea
  have had : a ≠ d := fun h => htri a b c hab hbc (h ▸ hcd)
  have hbd : b ≠ d := fun h => htri b e a (h ▸ hde) hea hab
  have hbe : b ≠ e := fun h => htri b c d hbc hcd (h ▸ hde)
  have hce : c ≠ e := fun h => htri c a b (h ▸ hea) hab hbc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; exact htri a b wa hab (h ▸ hbwb) hawa.symm
  · intro h; exact not_two_common G hc4 hac hwa_b.symm hab hbc.symm hawa (h ▸ hcwc)
  · intro h; exact not_two_common G hc4 had hwa_e.symm hea.symm hde hawa (h ▸ hdwd)
  · intro h; exact htri e a wa hea hawa (h ▸ hewe).symm
  · intro h; exact htri b c wb hbc (h ▸ hcwc) hbwb.symm
  · intro h; exact not_two_common G hc4 hbd hwb_c.symm hbc hcd.symm hbwb (h ▸ hdwd)
  · intro h; exact not_two_common G hc4 hbe hwb_a.symm hab.symm hea hbwb (h ▸ hewe)
  · intro h; exact htri c d wc hcd (h ▸ hdwd) hcwc.symm
  · intro h; exact not_two_common G hc4 hce hwc_d.symm hcd hde.symm hcwc (h ▸ hewe)
  · intro h; exact htri d e wd hde (h ▸ hewe) hdwd.symm

/-- Girth-≥-6 critical bridgeless non-cubic case, with sharpened order bound `17 ≤ |V|`,
vertexwise bound `5 + 3 * G.degree v ≤ |V|`, independent second neighborhoods, and `C_8`-freeness. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    17 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 5 + 3 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b c d e, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → ¬ G.Adj e a) →
    (∀ v u1 u2 x y, G.Adj v u1 → G.Adj v u2 → G.Adj u1 x → x ≠ v →
      G.Adj u2 y → y ≠ v → ¬ G.Adj x y) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Girth-5 (triangle-free, 5-cycle-containing) critical bridgeless non-cubic case, with
`C_8`-freeness, vertexwise Moore bound `1 + 3 * G.degree v ≤ |V|`, and pairwise distinct
external neighbors on every 5-cycle. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    13 ≤ Fintype.card V →
    3 ≤ G.minDegree →
    (∀ v, 1 + 3 * G.degree v ≤ Fintype.card V) →
    (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ x, ∃ y, G.Adj x y ∧ G.degree y = 3) →
    4 * Fintype.card V ≤ 7 * (Finset.univ.filter (fun v => G.degree v = 3)).card →
    (∀ S : Set V, S.Nonempty → S ≠ Set.univ → ∃ v ∈ S, (G.neighborSet v ∩ S).ncard < 3) →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b, a ≠ b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (∀ a b c d e wa wb wc wd we,
      G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d e → G.Adj e a →
      G.Adj a wa → wa ≠ b → wa ≠ e → G.Adj b wb → wb ≠ a → wb ≠ c →
      G.Adj c wc → wc ≠ b → wc ≠ d → G.Adj d wd → wd ≠ c → wd ≠ e →
      G.Adj e we → we ≠ d → we ≠ a →
      wa ≠ wb ∧ wa ≠ wc ∧ wa ≠ wd ∧ wa ≠ we ∧ wb ≠ wc ∧
      wb ≠ wd ∧ wb ≠ we ∧ wc ≠ wd ∧ wc ≠ we ∧ wd ≠ we) →
    (∃ a b c d e, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 V G _ _ hconn hcard13 hminDeg hhi hind hnbr3 hratio hmin hnob hc4 htri
  by_contra hno
  have hc8 := no_eight_cycle G hno
  by_cases h5 : ∃ a b c d e, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d e ∧ G.Adj e a
  · have hmoore := moore_bound_at_vertex G hminDeg hc4 htri
    have hext := five_cycle_ext_neighbors_distinct G hc4 htri
    exact hno (h2 V G hconn hcard13 hminDeg hmoore hhi hind hnbr3 hratio hmin hnob hc4 hc8 htri hext h5)
  · push Not at h5
    have hbound := girth6_order_bound_at_vertex G hminDeg hc4 htri h5
    have hn2 := n2_independent_of_girth6 G htri h5
    obtain ⟨v0, hv0⟩ := hhi
    have h17 : 17 ≤ Fintype.card V := by
      have := hbound v0
      omega
    exact hno (h1 V G hconn h17 hminDeg hbound ⟨v0, hv0⟩ hind hnbr3 hratio hmin hnob hc4 hc8 htri h5 hn2)

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1_H1_R1
