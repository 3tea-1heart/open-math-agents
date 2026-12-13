import OMAReductions.R_opg_domination_in_cubic_graphs_R2

/-!
# Parity Forcing (`Even |V|`), Exact Discharge of `|V| = 6`, and Bipartite vs. Non-Bipartite Split for Domination in 3-Connected Cubic Graphs (`R2.H2`)

Unconditionally establishes two structural reductions for `opg-domination-in-cubic-graphs.R2.H2`
(3-connected cubic graphs on `5 ≤ |V|` vertices):
1. By the handshaking lemma (`∑ v, G.degree v = 2 * G.edgeFinset.card`), every 3-regular graph
   has an even number of vertices (`Even (Fintype.card V)`), immediately upgrading `5 ≤ |V|` to
   `6 ≤ |V|`.
2. Every 3-regular graph on `6` vertices has a dominating set of size at most `2 = (6 + 2) / 3`:
   picking any vertex `v`, the two vertices `x, y` outside `{v} ∪ N(v)` either satisfy `G.Adj x y`
   (so `{v, x}` dominates `V`) or are nonadjacent (so all 3 neighbors of `x` and `y` lie in `N(v)`,
   hence `{v, u}` dominates `V` for any `u ∈ N(v)`). This discharges `|V| = 6` completely,
   leaving `8 ≤ |V|` with `Even |V|`.
3. Splits the remaining 3-connected cubic graphs (`8 ≤ |V|`, `Even |V|`) into:
   - `H1`: bipartite 3-connected cubic graphs (`G.Colorable 2`);
   - `H2`: non-bipartite 3-connected cubic graphs (`¬ G.Colorable 2`).
-/

open OMA.S_opg_domination_in_cubic_graphs

namespace OMA.R_opg_domination_in_cubic_graphs_R2_H2_R2

private lemma even_card_of_cubic {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) :
    Even (Fintype.card V) := by
  have hsum := G.sum_degrees_eq_twice_card_edges
  have h3 : (∑ v : V, G.degree v) = 3 * Fintype.card V := by
    calc (∑ v : V, G.degree v) = ∑ _v : V, 3 := Finset.sum_congr rfl fun v _ => hreg v
      _ = Fintype.card V * 3 := by simp
      _ = 3 * Fintype.card V := Nat.mul_comm _ _
  rw [h3] at hsum
  rw [Nat.even_iff]
  omega

private lemma cubic_six_dominating {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hcard : Fintype.card V = 6) :
    ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3 := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hne
  let S : Finset V := insert v (G.neighborFinset v)
  have hv_not : v ∉ G.neighborFinset v := by simp
  have hS_card : S.card = 4 := by
    rw [Finset.card_insert_of_notMem hv_not, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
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
  have hmem_cases : ∀ w : V, w = v ∨ G.Adj v w ∨ w = x ∨ w = y := by
    intro w
    by_cases hwS : w ∈ S
    · simp only [S, Finset.mem_insert, SimpleGraph.mem_neighborFinset] at hwS
      rcases hwS with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hadj)
    · have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwS⟩
      rw [hR_eq] at hwR
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwR
      rcases hwR with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  by_cases hadj_xy : G.Adj x y
  · refine ⟨{v, x}, ?_, ?_⟩
    · intro w
      rcases hmem_cases w with rfl | hadj | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨v, by simp, hadj.symm⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨x, by simp, hadj_xy.symm⟩
    · have h2 : ({v, x} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
  · have hx_notS : x ∉ S := (Finset.mem_sdiff.mp hxR).2
    have hy_notS : y ∉ S := (Finset.mem_sdiff.mp hyR).2
    have hxv : x ≠ v := fun h => hx_notS (by simp [S, h])
    have hyv : y ≠ v := fun h => hy_notS (by simp [S, h])
    have hnx_sub : G.neighborFinset x ⊆ G.neighborFinset v := by
      intro w hw
      have hxw : G.Adj x w := (SimpleGraph.mem_neighborFinset G x w).mp hw
      rcases hmem_cases w with rfl | hadj | rfl | rfl
      · exact absurd hxw.symm (fun h => hx_notS (by simp [S, h]))
      · exact (SimpleGraph.mem_neighborFinset G v w).mpr hadj
      · exact absurd hxw G.irrefl
      · exact absurd hxw hadj_xy
    have hny_sub : G.neighborFinset y ⊆ G.neighborFinset v := by
      intro w hw
      have hyw : G.Adj y w := (SimpleGraph.mem_neighborFinset G y w).mp hw
      rcases hmem_cases w with rfl | hadj | rfl | rfl
      · exact absurd hyw.symm (fun h => hy_notS (by simp [S, h]))
      · exact (SimpleGraph.mem_neighborFinset G v w).mpr hadj
      · exact absurd hyw.symm hadj_xy
      · exact absurd hyw G.irrefl
    have hnx_eq : G.neighborFinset x = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hnx_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hreg x, hreg v])
    have hny_eq : G.neighborFinset y = G.neighborFinset v :=
      Finset.eq_of_subset_of_card_le hny_sub (by
        rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
          hreg y, hreg v])
    have hdeg_pos : 0 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]; norm_num
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hdeg_pos
    have hux : G.Adj x u := (SimpleGraph.mem_neighborFinset G x u).mp (hnx_eq.symm ▸ hu)
    have huy : G.Adj y u := (SimpleGraph.mem_neighborFinset G y u).mp (hny_eq.symm ▸ hu)
    refine ⟨{v, u}, ?_, ?_⟩
    · intro w
      rcases hmem_cases w with rfl | hadj | rfl | rfl
      · exact Or.inl (by simp)
      · exact Or.inr ⟨v, by simp, hadj.symm⟩
      · exact Or.inr ⟨u, by simp, hux⟩
      · exact Or.inr ⟨u, by simp, huy⟩
    · have h2 : ({v, u} : Finset V).card ≤ 2 := Finset.card_le_two
      omega

/-- Bipartite 3-connected cubic graphs on an even number `8 ≤ |V|` of vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 8 ≤ Fintype.card V → Even (Fintype.card V) →
    G.Colorable 2 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

/-- Non-bipartite 3-connected cubic graphs on an even number `8 ≤ |V|` of vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → IsKConnected G 3 → 8 ≤ Fintype.card V → Even (Fintype.card V) →
    ¬ G.Colorable 2 →
      ∃ D : Finset V, IsDominating G D ∧ D.card ≤ (Fintype.card V + 2) / 3

theorem main :
    H1 → H2 → OMA.R_opg_domination_in_cubic_graphs_R2.H2 := by
  intro h1 h2 V _ _ G _ hreg hk h5
  have hev : Even (Fintype.card V) := even_card_of_cubic G hreg
  by_cases h6 : Fintype.card V = 6
  · exact cubic_six_dominating G hreg h6
  · have h8 : 8 ≤ Fintype.card V := by
      rw [Nat.even_iff] at hev
      omega
    by_cases hbip : G.Colorable 2
    · exact h1 V G hreg hk h8 hev hbip
    · exact h2 V G hreg hk h8 hev hbip

end OMA.R_opg_domination_in_cubic_graphs_R2_H2_R2
