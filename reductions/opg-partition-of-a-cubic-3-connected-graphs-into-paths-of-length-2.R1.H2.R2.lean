import OMAReductions.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1

/-!
# Parity (`Even k`), Exact Discharge of `k = 2` (`|V| = 6`), and Bipartite vs. Non-Bipartite Split for `P₃`-Partitions of 3-Connected Cubic Graphs (`R1.H2`)

Unconditionally establishes three structural reductions for
`opg-partition-of-a-cubic-3-connected-graphs-into-paths-of-length-2.R1.H2`:
1. By the handshaking lemma (`3 * (3 * k) = 2 * |E|`), `k` must be even (`Even k`), and `3`-connectivity
   (`3 < |V| = 3 * k`) forces `2 ≤ k`.
2. Every cubic graph on `6` vertices (`k = 2`) admits a `P₃`-partition into two paths of length `2`:
   picking any vertex `v₀`, its 3-element neighborhood `N`, and the 2 remaining vertices `{x, y}`:
   - if `G.Adj x y`, `x` has a neighbor `a ∈ N` and `{b, c} = N \ {a}` gives `y - x - a` and `b - v₀ - c`;
   - if `¬ G.Adj x y`, both `x` and `y` are adjacent to all of `N`, giving `x - a - y` and `b - v₀ - c`.
   This discharges `k = 2` completely, forcing `4 ≤ k` (hence `12 ≤ |V|`, divisible by `6`).
3. Splits the remaining non-Hamiltonian 3-connected cubic graphs (`4 ≤ k`, `Even k`) into:
   - `H1`: bipartite (`G.Colorable 2`);
   - `H2`: non-bipartite (`¬ G.Colorable 2`).
-/

open OMA.S_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2

namespace OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R2

private lemma even_k_of_cubic {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hcard : Fintype.card V = 3 * k) (hreg : G.IsRegularOfDegree 3) : Even k := by
  classical
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : (∑ v : V, G.degree v) = 3 * Fintype.card V := by
    calc (∑ v : V, G.degree v) = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = Fintype.card V * 3 := by simp
      _ = 3 * Fintype.card V := Nat.mul_comm _ _
  rw [h3, hcard] at hsum
  rw [Nat.even_iff]
  omega

private lemma p3Partition_of_six_distinct {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 6) (p0 p1 p2 q0 q1 q2 : V)
    (hnd : ([p0, p1, p2, q0, q1, q2] : List V).Nodup)
    (hp01 : G.Adj p0 p1) (hp12 : G.Adj p1 p2) (hq01 : G.Adj q0 q1) (hq12 : G.Adj q1 q2) :
    HasP3Partition G 2 := by
  let f : Fin 2 × Fin 3 → V
    | (⟨0, _⟩, ⟨0, _⟩) => p0
    | (⟨0, _⟩, ⟨1, _⟩) => p1
    | (⟨0, _⟩, ⟨2, _⟩) => p2
    | (⟨1, _⟩, ⟨0, _⟩) => q0
    | (⟨1, _⟩, ⟨1, _⟩) => q1
    | (⟨1, _⟩, ⟨2, _⟩) => q2
  have hne : ∀ a b : Fin 2 × Fin 3, f a = f b → a = b := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, or_false, and_true, not_or] at hnd
    rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩,
      ⟨h34, h35⟩, h45⟩
    rintro ⟨i, j⟩ ⟨i', j'⟩ heq
    fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;>
      first | rfl | exact absurd heq (by assumption) | exact absurd heq.symm (by assumption)
  have hbij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).mpr ⟨hne, ?_⟩
    simp [hcard]
  refine ⟨Equiv.ofBijective f hbij, fun i => ?_⟩
  fin_cases i
  · exact ⟨hp01, hp12⟩
  · exact ⟨hq01, hq12⟩

private lemma cubic_six_p3Partition {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 6) (hreg : G.IsRegularOfDegree 3) : HasP3Partition G 2 := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  let N : Finset V := G.neighborFinset v₀
  have hN_card : N.card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₀]
  let S : Finset V := insert v₀ N
  have hv0_notN : v₀ ∉ N := by simp [N]
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem hv0_notN, hN_card]
  let R : Finset V := Finset.univ \ S
  have hR_card : R.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard, hS_card]
  obtain ⟨x, hxR, y, hyR, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have hR_eq : R = {x, y} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hxy, hR_card]
  have hx_notS : x ∉ S := (Finset.mem_sdiff.mp hxR).2
  have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hyR).2
  have hxv0 : x ≠ v₀ := fun h => hx_notS (by simp [S, h])
  have hyv0 : y ≠ v₀ := fun h => hy_notS (by simp [S, h])
  have hx_notN : x ∉ N := fun h => hx_notS (Finset.mem_insert_of_mem h)
  have hy_notN : y ∉ N := fun h => hy_notS (Finset.mem_insert_of_mem h)
  have hmem_cases : ∀ w : V, w = v₀ ∨ w ∈ N ∨ w = x ∨ w = y := by
    intro w
    by_cases hwS : w ∈ S
    · simp only [S, Finset.mem_insert] at hwS
      rcases hwS with rfl | hwN
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hwN)
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
      rw [hR_eq] at hwR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  have extract_bc : ∀ a ∈ N, ∃ b c : V, b ∈ N ∧ c ∈ N ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    intro a haN
    have hcard_er : (N.erase a).card = 2 := by
      rw [Finset.card_erase_of_mem haN, hN_card]
    obtain ⟨b, hb, c, hc, hbc⟩ := Finset.one_lt_card.mp (by omega : 1 < (N.erase a).card)
    obtain ⟨hba, hbN⟩ := Finset.mem_erase.mp hb
    obtain ⟨hca, hcN⟩ := Finset.mem_erase.mp hc
    exact ⟨b, c, hbN, hcN, hba.symm, hca.symm, hbc⟩
  by_cases hadj_xy : G.Adj x y
  · have hnx_sub : G.neighborFinset x ⊆ insert y N := by
      intro w hw
      have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hw
      rcases hmem_cases w with hw0 | hwN | hwx | hwy
      · rw [hw0] at hxw
        exact absurd hxw.symm (fun h => hx_notN ((SimpleGraph.mem_neighborFinset G v₀ x).mpr h))
      · exact Finset.mem_insert_of_mem hwN
      · rw [hwx] at hxw; exact absurd hxw G.irrefl
      · rw [hwy]; exact Finset.mem_insert_self y N
    have hnx_inter : 0 < (G.neighborFinset x ∩ N).card := by
      have hsub : G.neighborFinset x \ {y} ⊆ G.neighborFinset x ∩ N := by
        intro w hw
        obtain ⟨hw1, hwy⟩ := Finset.mem_sdiff.mp hw
        have hwy' : w ≠ y := by simpa using hwy
        have hw2 := hnx_sub hw1
        simp only [Finset.mem_insert] at hw2
        exact Finset.mem_inter.mpr ⟨hw1, hw2.resolve_left hwy'⟩
      have h1 : 2 ≤ (G.neighborFinset x \ {y}).card := by
        have hcard_x : (G.neighborFinset x).card = 3 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
        have hle := Finset.card_sdiff_add_card_inter (G.neighborFinset x) ({y} : Finset V)
        have hi : (G.neighborFinset x ∩ {y}).card ≤ 1 := by
          exact (Finset.card_le_card Finset.inter_subset_right).trans (by simp)
        omega
      exact lt_of_lt_of_le (by norm_num) (h1.trans (Finset.card_le_card hsub))
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hnx_inter
    obtain ⟨hxa_mem, haN⟩ := Finset.mem_inter.mp ha
    have hxa : G.Adj x a := (SimpleGraph.mem_neighborFinset G x a).mp hxa_mem
    obtain ⟨b, c, hbN, hcN, hab, hac, hbc⟩ := extract_bc a haN
    have hv0b : G.Adj b v₀ := ((SimpleGraph.mem_neighborFinset G v₀ b).mp hbN).symm
    have hv0c : G.Adj v₀ c := (SimpleGraph.mem_neighborFinset G v₀ c).mp hcN
    have hnd : ([y, x, a, b, v₀, c] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, or_false, and_true, not_or]
      refine ⟨⟨hxy.symm, fun h => hy_notN (h ▸ haN), fun h => hy_notN (h ▸ hbN), hyv0,
        fun h => hy_notN (h ▸ hcN)⟩,
        ⟨fun h => hx_notN (h ▸ haN), fun h => hx_notN (h ▸ hbN), hxv0,
        fun h => hx_notN (h ▸ hcN)⟩,
        ⟨hab, fun h => hv0_notN (h ▸ haN), hac⟩,
        ⟨fun h => hv0_notN (h ▸ hbN), hbc⟩,
        fun h => hv0_notN (h.symm ▸ hcN)⟩
    exact p3Partition_of_six_distinct G hcard y x a b v₀ c hnd hadj_xy.symm hxa hv0b hv0c
  · have hnx_sub : G.neighborFinset x ⊆ N := by
      intro w hw
      have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hw
      rcases hmem_cases w with hw0 | hwN | hwx | hwy
      · rw [hw0] at hxw
        exact absurd hxw.symm (fun h => hx_notN ((SimpleGraph.mem_neighborFinset G v₀ x).mpr h))
      · exact hwN
      · rw [hwx] at hxw; exact absurd hxw G.irrefl
      · rw [hwy] at hxw; exact absurd hxw hadj_xy
    have hny_sub : G.neighborFinset y ⊆ N := by
      intro w hw
      have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hw
      rcases hmem_cases w with hw0 | hwN | hwx | hwy
      · rw [hw0] at hyw
        exact absurd hyw.symm (fun h => hy_notN ((SimpleGraph.mem_neighborFinset G v₀ y).mpr h))
      · exact hwN
      · rw [hwx] at hyw; exact absurd hyw.symm hadj_xy
      · rw [hwy] at hyw; exact absurd hyw G.irrefl
    have hnx_eq : G.neighborFinset x = N :=
      Finset.eq_of_subset_of_card_le hnx_sub (by
        rw [hN_card, SimpleGraph.card_neighborFinset_eq_degree, hreg x])
    have hny_eq : G.neighborFinset y = N :=
      Finset.eq_of_subset_of_card_le hny_sub (by
        rw [hN_card, SimpleGraph.card_neighborFinset_eq_degree, hreg y])
    obtain ⟨a, haN⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
    have hxa : G.Adj x a := (SimpleGraph.mem_neighborFinset G x a).mp (hnx_eq.symm ▸ haN)
    have hay : G.Adj a y := ((SimpleGraph.mem_neighborFinset G y a).mp (hny_eq.symm ▸ haN)).symm
    obtain ⟨b, c, hbN, hcN, hab, hac, hbc⟩ := extract_bc a haN
    have hv0b : G.Adj b v₀ := ((SimpleGraph.mem_neighborFinset G v₀ b).mp hbN).symm
    have hv0c : G.Adj v₀ c := (SimpleGraph.mem_neighborFinset G v₀ c).mp hcN
    have hnd : ([x, a, y, b, v₀, c] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, or_false, and_true, not_or]
      refine ⟨⟨fun h => hx_notN (h ▸ haN), hxy, fun h => hx_notN (h ▸ hbN), hxv0,
        fun h => hx_notN (h ▸ hcN)⟩,
        ⟨fun h => hy_notN (h.symm ▸ haN), hab, fun h => hv0_notN (h ▸ haN), hac⟩,
        ⟨fun h => hy_notN (h ▸ hbN), hyv0, fun h => hy_notN (h ▸ hcN)⟩,
        ⟨fun h => hv0_notN (h ▸ hbN), hbc⟩,
        fun h => hv0_notN (h.symm ▸ hcN)⟩
    exact p3Partition_of_six_distinct G hcard x a y b v₀ c hnd hxa hay hv0b hv0c

/-- Bipartite non-Hamiltonian 3-connected cubic graphs on `3k` vertices (`4 ≤ k`, `Even k`). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    4 ≤ k → Even k → Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    G.Colorable 2 →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Partition G k

/-- Non-bipartite non-Hamiltonian 3-connected cubic graphs on `3k` vertices (`4 ≤ k`, `Even k`). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    4 ≤ k → Even k → Fintype.card V = 3 * k → G.IsRegularOfDegree 3 → IsKConnected G 3 →
    ¬ G.Colorable 2 →
    (¬ ∃ f : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ f i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (f i) (f (i + 1))) →
    HasP3Partition G k

theorem main :
    H1 → H2 → OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1.H2 := by
  intro h1 h2 V _ G _ k hcard hreg hcon hnham
  have hev : Even k := even_k_of_cubic G hcard hreg
  have h3lt : 3 < Fintype.card V := by
    have := hcon.1
    rwa [Nat.card_eq_fintype_card] at this
  by_cases hk2 : k = 2
  · subst hk2
    exact cubic_six_p3Partition G (by omega) hreg
  · have hk4 : 4 ≤ k := by
      rw [Nat.even_iff] at hev
      omega
    by_cases hbip : G.Colorable 2
    · exact h1 V G k hk4 hev hcard hreg hcon hbip hnham
    · exact h2 V G k hk4 hev hcard hreg hcon hbip hnham

end OMA.R_opg_partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2_R1_H2_R2
