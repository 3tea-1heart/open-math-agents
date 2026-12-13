import OMAReductions.R_Erdos128_erdos_128_R1_H2_R3_H1_R1

/-!
# Bipartite Discharge and Chromatic Split (`χ = 3` vs. `χ ≥ 4`) for Erdős Problem 128 (`R1.H2.R3.H1.R1.H2`)

Unconditionally discharges every bipartite graph (`G.Colorable 2`) from the bounded-degree
triangle-free sparse-half core `Erdos128.erdos_128.R1.H2.R3.H1.R1.H2`: the larger color class `S`
of a 2-coloring satisfies `2 * S.card ≥ Fintype.card V` (hence `2 * S.card + 1 ≥ Fintype.card V`)
and is an independent set, giving internal degree sum `0 ≤ Fintype.card V ^ 2`.

Splits the remaining non-bipartite triangle-free graphs (`¬ G.Colorable 2`) into:
- `H1`: 3-colorable non-bipartite triangle-free graphs (`G.Colorable 3`);
- `H2`: non-3-colorable triangle-free graphs (`¬ G.Colorable 3`).
-/

namespace OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2

open Finset

private lemma bipartite_sparse_half {V : Type} [Fintype V] (G : SimpleGraph V)
    (hbip : G.Colorable 2) :
    letI := Classical.decEq V
    letI := Classical.decRel G.Adj
    ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
      25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2 := by
  classical
  obtain ⟨c⟩ := hbip
  let C₀ : Finset V := Finset.univ.filter (fun v => c v = 0)
  let C₁ : Finset V := Finset.univ.filter (fun v => c v = 1)
  have hdisj : Disjoint C₀ C₁ := by
    rw [Finset.disjoint_left]
    intro v h0 h1
    have hc0 : c v = 0 := (Finset.mem_filter.mp h0).2
    have hc1 : c v = 1 := (Finset.mem_filter.mp h1).2
    rw [hc0] at hc1
    exact absurd hc1 (by decide)
  have hunion : C₀ ∪ C₁ = Finset.univ := by
    ext v
    simp only [Finset.mem_union, C₀, C₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hlt := (c v).isLt
    rcases (by omega : (c v).val = 0 ∨ (c v).val = 1) with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  have hsum_card : C₀.card + C₁.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hindep : ∀ (a : Fin 2),
      let C := Finset.univ.filter (fun v => c v = a)
      (∑ v ∈ C, (C.filter (G.Adj v)).card) = 0 := by
    intro a
    refine Finset.sum_eq_zero fun v hv => ?_
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w hw hadj
    have hcv : c v = a := (Finset.mem_filter.mp hv).2
    have hcw : c w = a := (Finset.mem_filter.mp hw).2
    exact c.valid hadj (hcv.trans hcw.symm)
  by_cases hle : C₁.card ≤ C₀.card
  · refine ⟨C₀, by omega, ?_⟩
    rw [hindep 0]
    simp
  · refine ⟨C₁, by omega, ?_⟩
    rw [hindep 1]
    simp

/-- 3-colorable non-bipartite bounded-degree triangle-free graphs. -/
def H1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ G.Colorable 2 → G.Colorable 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

/-- Non-3-colorable bounded-degree triangle-free graphs (`χ(G) ≥ 4`). -/
def H2 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ G.Colorable 2 → ¬ G.Colorable 3 →
    (∀ v : V, 2 * (G.neighborFinset v).card + 1 < Fintype.card V) →
    2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard →
    5 * G.edgeSet.ncard < Fintype.card V ^ 2 →
      ∃ S : Finset V, 2 * S.card + 1 ≥ Fintype.card V ∧
        25 * (∑ v ∈ S, (S.filter (G.Adj v)).card) ≤ Fintype.card V ^ 2

theorem main :
    H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1.H2 := by
  classical
  intro h1 h2 V _ G htri hdeg hlo hhi
  by_cases hbip : G.Colorable 2
  · exact bipartite_sparse_half G hbip
  · by_cases h3 : G.Colorable 3
    · exact h1 V G htri hbip h3 hdeg hlo hhi
    · exact h2 V G htri hbip h3 hdeg hlo hhi

end OMA.R_Erdos128_erdos_128_R1_H2_R3_H1_R1_H2_R2
