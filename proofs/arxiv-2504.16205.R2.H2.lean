import OMAReductions.R_arxiv_2504_16205_R2
import Mathlib

/-!
# Connected bicirculants with one spoke per vertex are Hamiltonian, except G(m,2) with m % 6 = 5

Step arxiv-2504.16205.R2.H2, a hypothesis of @bigdegenenergy's reduction.
Credit: @calderaprime (assembly only).

This file assembles accepted work from the other route to the same problem, arxiv-2504.16205.R1.H1.
The mathematics is not ours. The result is known: Alspach (JCT B 34, 1983) for generalized Petersen
graphs, Bonvicini and Pisanski (arXiv:1508.01865) for I-graphs, and arXiv:2510.23420 for higher
valence, as cited in the files below.
What is new here is only the observation that @mjkang-estrella's file for valence at least four
already contains solvers for m ≤ 100 and m > 100 which also give the cubic case.

The pieces, renamed but otherwise unchanged:
* `SpokeBase`, from reductions/arxiv-2504.16205.R1.lean, with @pmaster's representation
  (pull request 149026).
* `SpokeSplit`, from reductions/arxiv-2504.16205.R1.H1.R1.lean, by @zxcipo753 (pull request 280014).
* `RimTour`, `Strips` and `Wide`, from proofs/arxiv-2504.16205.R1.H1.R1.H2.lean, by @mjkang-estrella,
  with a gluing construction by @kumagi. Their notes and credits are kept below.
The root statement is by @max-otc.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16205.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/arxiv-2504.16205.R1.H1.R1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2504.16205.R1.H1.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2504.16205.R1.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/arxiv-2504.16205.R1.H1.R1.H1.R1.H2.lean (via LTS Wiki)

namespace SpokeBase

open OMA.S_arxiv_2504_16205

/-- The conjecture for valence at least 3 and exactly one spoke per vertex. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- The conjecture for valence at least 3 and at least two spokes per vertex, when no two distinct
spokes differ by a unit of `ZMod m`. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 3 ≤ d → G.Connected →
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) →
    (∃ a b : ZMod m, a ≠ b ∧ G.Adj (0, 0) (a, 1) ∧ G.Adj (0, 0) (b, 1)) →
    (∀ a b : ZMod m, a ≠ b → G.Adj (0, 0) (a, 1) → G.Adj (0, 0) (b, 1) → ¬ IsUnit (a - b)) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- A finite connected graph in which every vertex has exactly two neighbours has a Hamiltonian
cycle. -/
theorem exists_hamiltonianCycle_of_two_regular {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 2) (hconn : G.Connected) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨v⟩ := hconn.nonempty
  have hcyc : G.IsCycles := fun w _ => hreg w
  have hn : (G.neighborSet v).Nonempty := by
    apply Set.nonempty_of_ncard_ne_zero
    rw [hreg v]
    norm_num
  obtain ⟨p, hp, hverts⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    (c := G.connectedComponentMk v) (v := v) SimpleGraph.ConnectedComponent.connectedComponentMk_mem
    hn
  have hall : ∀ w, w ∈ p.support := by
    intro w
    rw [← SimpleGraph.Walk.mem_verts_toSubgraph, hverts, SimpleGraph.ConnectedComponent.mem_supp_iff]
    exact SimpleGraph.ConnectedComponent.sound (hconn.preconnected w v)
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_support_count_tail_eq_one]
  refine ⟨hp, fun a => ?_⟩
  have hmem : a ∈ p.support.tail := by
    rcases (SimpleGraph.Walk.mem_support_iff p).mp (hall a) with rfl | h
    · exact p.end_mem_tail_support hp.not_nil
    · exact h
  exact List.count_eq_one_of_mem hp.support_nodup hmem

/-- A Hamiltonian cycle of a spanning subgraph is a Hamiltonian cycle of the graph. -/
theorem hamiltonianCycle_mono {V : Type*} [DecidableEq V] {H G : SimpleGraph V} (hle : H ≤ G)
    (h : ∃ (a : V) (p : H.Walk a a), p.IsHamiltonianCycle) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨a, p, hp⟩ := h
  have hb : Function.Bijective (SimpleGraph.Hom.ofLE hle) := ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
  exact ⟨a, p.map (SimpleGraph.Hom.ofLE hle), hp.map hb⟩

/-- Invariance under `x ↦ x + 1` gives invariance under every translation by a natural number. -/
lemma adj_add_nat {m : ℕ} {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (k : ℕ) :
    ∀ u v, G.Adj u v → G.Adj (u.1 + (k : ZMod m), u.2) (v.1 + (k : ZMod m), v.2) := by
  induction k with
  | zero =>
    intro u v h
    simpa using h
  | succ k ih =>
    intro u v h
    have h2 := hinv _ _ (ih u v h)
    simpa [add_assoc] using h2

/-- Invariance under every translation of `ZMod m`. -/
lemma adj_add {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (t : ZMod m)
    (u v : ZMod m × Fin 2) (h : G.Adj u v) : G.Adj (u.1 + t, u.2) (v.1 + t, v.2) := by
  have h2 := adj_add_nat hinv t.val u v h
  rw [ZMod.natCast_zmod_val] at h2
  exact h2

/-- The graph is determined by the neighbours of `(0, 0)` and `(0, 1)`: the sets `R`, `S`, `T` of
the bicirculant `B(m, R, S, T)`. -/
lemma adj_iff_base {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (x y : ZMod m) (i j : Fin 2) :
    G.Adj (x, i) (y, j) ↔ G.Adj (0, i) (y - x, j) := by
  constructor
  · intro h
    have h2 := adj_add hinv (-x) _ _ h
    simpa [sub_eq_add_neg] using h2
  · intro h
    have h2 := adj_add hinv x _ _ h
    simpa using h2

/-- A connected invariant graph has a spoke. -/
lemma exists_spoke {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) (hconn : G.Connected) :
    ∃ c : ZMod m, G.Adj (0, 0) (c, 1) := by
  by_contra hno
  have hlev : ∀ u v : ZMod m × Fin 2, G.Adj u v → u.2 = v.2 := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    by_contra hij
    have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) :=
      (by decide : ∀ i j : Fin 2, ¬ i = j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j hij
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hno ⟨y - x, (adj_iff_base hinv x y 0 1).mp h⟩
    · exact hno ⟨x - y, (adj_iff_base hinv y x 0 1).mp h.symm⟩
  have hwalk : ∀ (u v : ZMod m × Fin 2) (p : G.Walk u v), u.2 = v.2 := by
    intro u v p
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hlev _ _ h).trans ih
  obtain ⟨p⟩ := hconn.preconnected ((0 : ZMod m), (0 : Fin 2)) ((0 : ZMod m), (1 : Fin 2))
  exact absurd (hwalk _ _ p) (by decide : ¬ (0 : Fin 2) = 1)

/-- Representation as the bicirculant `B(m, R, S, T)` of the paper: an invariant `d`-regular graph
is given by rim sets `R`, `T` (symmetric, without `0`) and a spoke set `S`, with
`|R| + |S| = |T| + |S| = d`. So `|R| = |T| = d - s` for `s = |S|`. -/
theorem bicirculant_representation {m : ℕ} [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ)
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hreg : ∀ v, (G.neighborSet v).ncard = d) :
    ∃ R S T : Finset (ZMod m),
      (∀ x y : ZMod m, G.Adj (x, 0) (y, 0) ↔ y - x ∈ R) ∧
      (∀ x y : ZMod m, G.Adj (x, 0) (y, 1) ↔ y - x ∈ S) ∧
      (∀ x y : ZMod m, G.Adj (x, 1) (y, 1) ↔ y - x ∈ T) ∧
      (∀ t : ZMod m, t ∈ R ↔ -t ∈ R) ∧ (∀ t : ZMod m, t ∈ T ↔ -t ∈ T) ∧
      (0 : ZMod m) ∉ R ∧ (0 : ZMod m) ∉ T ∧ R.card + S.card = d ∧ T.card + S.card = d := by
  classical
  have hbase := adj_iff_base hinv
  have hsymm : ∀ (i j : Fin 2) (t : ZMod m), G.Adj (0, i) (t, j) ↔ G.Adj (0, j) (-t, i) := by
    intro i j t
    rw [SimpleGraph.adj_comm, hbase t 0 j i, zero_sub]
  obtain ⟨R, hR⟩ : ∃ R : Finset (ZMod m), ∀ t, t ∈ R ↔ G.Adj (0, 0) (t, 0) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 0) (t, 0), fun t => by simp⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset (ZMod m), ∀ t, t ∈ S ↔ G.Adj (0, 0) (t, 1) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 0) (t, 1), fun t => by simp⟩
  obtain ⟨S', hS'⟩ : ∃ S' : Finset (ZMod m), ∀ t, t ∈ S' ↔ G.Adj (0, 1) (t, 0) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 1) (t, 0), fun t => by simp⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (ZMod m), ∀ t, t ∈ T ↔ G.Adj (0, 1) (t, 1) :=
    ⟨Finset.univ.filter fun t => G.Adj (0, 1) (t, 1), fun t => by simp⟩
  have hcard : S'.card = S.card :=
    Finset.card_bijective Neg.neg neg_involutive.bijective fun t => by
      rw [hS', hS]
      exact hsymm 1 0 t
  have hdisj : ∀ A B : Finset (ZMod m),
      Disjoint (A ×ˢ ({0} : Finset (Fin 2))) (B ×ˢ ({1} : Finset (Fin 2))) := by
    intro A B
    rw [Finset.disjoint_left]
    rintro ⟨y, j⟩ h1 h2
    rw [Finset.mem_product, Finset.mem_singleton] at h1 h2
    exact absurd (h1.2.symm.trans h2.2) (by decide : ¬ (0 : Fin 2) = 1)
  have hN0 : G.neighborSet (0, 0) =
      ↑(R ×ˢ ({0} : Finset (Fin 2)) ∪ S ×ˢ ({1} : Finset (Fin 2))) := by
    ext ⟨y, j⟩
    revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [hR, hS]
  have hN1 : G.neighborSet (0, 1) =
      ↑(S' ×ˢ ({0} : Finset (Fin 2)) ∪ T ×ˢ ({1} : Finset (Fin 2))) := by
    ext ⟨y, j⟩
    revert j
    rw [Fin.forall_fin_two]
    constructor <;> simp [hS', hT]
  have h0 := hreg (0, 0)
  rw [hN0, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdisj R S), Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, mul_one] at h0
  have h1 := hreg (0, 1)
  rw [hN1, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdisj S' T), Finset.card_product,
    Finset.card_product, Finset.card_singleton, Finset.card_singleton, mul_one, mul_one, hcard,
    add_comm] at h1
  refine ⟨R, S, T, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun t => ?_, fun t => ?_, ?_, ?_,
    h0, h1⟩
  · rw [hbase, hR]
  · rw [hbase, hS]
  · rw [hbase, hT]
  · rw [hR, hR]
    exact hsymm 0 0 t
  · rw [hT, hT]
    exact hsymm 1 1 t
  · rw [hR]
    exact G.irrefl
  · rw [hT]
    exact G.irrefl


end SpokeBase


/-!
# Reduction of `arxiv-2504.16205.R1.H1` (single-spoke connected bicirculants)

This reduction establishes four unconditional results on connected `d`-regular (`d ≥ 3`)
bicirculants on `ZMod m × Fin 2` with a unique spoke (`s = 1`):

1. **Common unit rim step (`hamiltonianCycle_of_common_unit_rim`)**: If there exists a unit
   `r : ZMod m` present in both rim connection sets (`G.Adj (0, 0) (r, 0)` and
   `G.Adj (0, 1) (r, 1)`), then `G` is Hamiltonian via a spanning prism. This settles all
   prisms `G(m, 1)` and all higher-valence single-spoke bicirculants sharing a unit rim step.

2. **Hamiltonicity of `GP2 m` for `m ≥ 3, m % 6 ≠ 5` (`gp2_hamiltonian_of_mod_six_ne_five`)**:
   Constructs explicit Hamiltonian cycles in the generalized Petersen graph `G(m, 2)` across
   all five non-exceptional residue classes modulo `6`:
   * even `m ≥ 4` (`m % 6 ∈ {0, 2, 4}`): direct four-segment alternating outer/inner cycle;
   * `m % 6 = 3` (`m = 3 q` with `q` odd): two-lap periodic width-3 crossed-block cycle;
   * `m % 6 = 1` (`m = 6 t + 1`, `t ≥ 1`): left/right U-turn caps joined by `t - 1` parallel
     width-6 two-strand blocks.
   Lifting along `(x, 0) ↦ (x * r, 0)`, `(y, 1) ↦ (y * r + c, 1)` (and the orbit-swapped version)
   settles every single-spoke bicirculant containing a spanning copy of `GP2 m` with `m % 6 ≠ 5`.

3. **Exact `GP2` classification at `d = 3, m % 6 = 5` (`iso_gp2_of_three_regular`)**: If `d = 3`,
   `s = 1`, `m % 6 = 5`, and `G` contains a unit `r` with `(r ∈ R ∧ 2r ∈ T)` or
   `(2r ∈ R ∧ r ∈ T)`, then `G ≃g GP2 m`, contradicting the exclusion hypothesis.

4. **Valence separation (`not_iso_gp2_of_four_le_reg`)**: Every vertex of `GP2 m'` has degree at
   most `3`, so no `d`-regular graph with `d ≥ 4` is isomorphic to any `GP2 m'`.

Combining these results eliminates the `GP2` exception clause completely and splits
`SpokeBase.H1` cleanly into:
* `H1`: Cubic single-spoke bicirculants (`d = 3`, I-graphs) with no common unit rim step and no
  spanning `GP2 m` (for any `m`).
* `H2`: Higher-valence single-spoke bicirculants (`d ≥ 4`) with no common unit rim step and no
  spanning `GP2 m` for `m % 6 ≠ 5`.
-/

namespace SpokeSplit

open OMA.S_arxiv_2504_16205 SpokeBase

/-- Cubic single-spoke regime (`d = 3`, connected I-graphs) with no common unit rim step and no
`GP2`-type `(r, 2r)` or `(2r, r)` rim steps; the `GP2` exception clause is completely discharged. -/
def H1 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = 3) → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-- Higher-valence single-spoke regime (`d ≥ 4`) with no common unit rim step and no non-`5 mod 6`
spanning `GP2` subgraph; the `GP2` exception clause is vacuous for `d ≥ 4`. -/
def H2 : Prop :=
  ∀ (m : ℕ) [NeZero m] (G : SimpleGraph (ZMod m × Fin 2)) (d : ℕ),
    (∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2)) →
    (∀ v, (G.neighborSet v).ncard = d) → 4 ≤ d → G.Connected →
    (∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) →
    (∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    (m % 6 ≠ 5 → ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1))) →
    (m % 6 ≠ 5 → ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) →
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle

/-! ### Part 1: List-chain helpers and degree/size lemmas -/

section Helpers

private lemma walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) {u v : V},
      l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, u, v, hch, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hch
    have hv' : (b :: t).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    obtain ⟨q, hq⟩ := walk_of_chain (b :: t) hch.2 rfl hv'
    exact ⟨SimpleGraph.Walk.cons hch.1 q, by simp [hq]⟩

private lemma hamiltonianCycle_of_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} {u v : V}
    (hch : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hu : l.head? = some u) (hv : l.getLast? = some v)
    (hadj : G.Adj v u) (hall : ∀ w : V, w ∈ l) (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨q, hq⟩ := walk_of_chain l hch hu hv
  let p : G.Walk v v := SimpleGraph.Walk.cons hadj q
  have hlen_l : l.length = Fintype.card V := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w
      simp [hall w])
    simpa [Finset.length_toList] using hperm.length_eq
  have hqlen : q.length + 1 = l.length := by
    rw [← hq, SimpleGraph.Walk.length_support]
  have hplen : p.length = Fintype.card V := by
    simp only [p, SimpleGraph.Walk.length_cons]
    omega
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq ▸ hnodup)
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [p] using hqpath
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hplen⟩

private lemma chain_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hch : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => h.symm)

private lemma chain_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {l : List V} (hch : l.IsChain G.Adj) : (l.map f).IsChain H.Adj := by
  rw [List.isChain_map]
  exact hch.imp hf

private lemma ne_nil_of_head?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma ne_nil_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma chain_append_of_adj {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V} {x y : V}
    (h1 : l₁.IsChain G.Adj) (h2 : l₂.IsChain G.Adj)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hadj : G.Adj x y) :
    (l₁ ++ l₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha; rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hadj

private lemma nodup_of_card_le {α : Type*} [DecidableEq α] {l : List α}
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  by_contra hnd
  have hlt : l.toFinset.card < l.length := by
    rw [← List.dedup_eq_self] at hnd
    have h1 : l.dedup.Sublist l := List.dedup_sublist l
    have h2 : l.dedup.length < l.length :=
      lt_of_le_of_ne h1.length_le (fun heq => hnd (h1.eq_of_length heq))
    simpa [List.card_toFinset] using h2
  omega

private lemma three_le_of_single_spoke_three_le_reg {m d : ℕ} [NeZero m]
    {G : SimpleGraph (ZMod m × Fin 2)}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 3 ≤ d)
    (hs1 : ∃ c : ZMod m, ∀ y : ZMod m, G.Adj (0, 0) (y, 1) ↔ y = c) : 3 ≤ m := by
  obtain ⟨c, hc⟩ := hs1
  by_contra hm
  have hm0 : m ≠ 0 := NeZero.ne m
  have hm12 : m = 1 ∨ m = 2 := by omega
  rcases hm12 with rfl | rfl
  · have hle : (G.neighborSet ((0 : ZMod 1), (0 : Fin 2))).ncard ≤
        (Set.univ : Set (ZMod 1 × Fin 2)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [hreg, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card,
      Fintype.card_fin] at hle
    omega
  · -- For m = 2, (0, 0) has at most 1 rim neighbor (1, 0) and 1 spoke neighbor (c, 1), so deg ≤ 2!
    have hsub : G.neighborSet ((0 : ZMod 2), (0 : Fin 2)) ⊆ {((1 : ZMod 2), (0 : Fin 2)), (c, 1)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet] at hw
      rcases w with ⟨x, i⟩
      fin_cases i
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        left
        have hne : x ≠ 0 := by intro h; subst h; simp at hw
        fin_cases x
        · exact absurd rfl hne
        · rfl
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        right
        exact Prod.ext ((hc x).mp hw) rfl
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h2 : ({((1 : ZMod 2), (0 : Fin 2)), (c, 1)} : Set (ZMod 2 × Fin 2)).ncard ≤ 2 := by
      calc ({((1 : ZMod 2), (0 : Fin 2)), (c, 1)} : Set (ZMod 2 × Fin 2)).ncard
          ≤ ({(c, 1)} : Set (ZMod 2 × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    rw [hreg] at hle
    omega

/-- Common unit rim step yields a spanning prism Hamiltonian cycle for `m ≥ 2`. -/
private lemma hamiltonianCycle_of_common_unit_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 2 ≤ m) {r a : ZMod m} (hr : IsUnit r)
    (hr0 : G.Adj (0, 0) (r, 0)) (hr1 : G.Adj (0, 1) (r, 1))
    (ha : G.Adj (0, 0) (a, 1)) :
    ∃ (v : ZMod m × Fin 2) (p : G.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  let f0 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r, 0)
  let f1 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r + a, 1)
  let l0 : List (ZMod m × Fin 2) := (List.range m).map f0
  let l1 : List (ZMod m × Fin 2) := (List.range m).reverse.map f1
  let l : List (ZMod m × Fin 2) := l0 ++ l1
  have hshift0 : ∀ x : ZMod m, G.Adj (x, 0) (x + r, 0) := fun x => by
    have := adj_add hinv x (0, 0) (r, 0) hr0
    simpa [add_comm] using this
  have hshift1 : ∀ x : ZMod m, G.Adj (x, 1) (x + r, 1) := fun x => by
    have := adj_add hinv x (0, 1) (r, 1) hr1
    simpa [add_comm] using this
  have hshifta : ∀ x : ZMod m, G.Adj (x, 0) (x + a, 1) := fun x => by
    have := adj_add hinv x (0, 0) (a, 1) ha
    simpa [add_comm] using this
  have hrange_chain : ∀ n : ℕ, ((List.range n).map f0).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f0 (k + 1) = (((k : ZMod m) * r) + r, 0) := by
          simp only [f0, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift0 _
  have hrange_chain1 : ∀ n : ℕ, ((List.range n).map f1).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f1 (k + 1) = (((k : ZMod m) * r + a) + r, 1) := by
          simp only [f1, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift1 _
  have hl0_ch : l0.IsChain G.Adj := hrange_chain m
  have hl1_ch : l1.IsChain G.Adj := by
    have : l1 = ((List.range m).map f1).reverse := by simp [l1, List.map_reverse]
    rw [this]
    exact chain_reverse (hrange_chain1 m)
  have hl0_head : l0.head? = some (0, 0) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ_eq_map, f0]
  have hl0_last : l0.getLast? = some (f0 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ]
  have hl1_head : l1.head? = some (f1 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l1, List.range_succ, List.reverse_append]
  have hl1_last : l1.getLast? = some (a, 1) := by
    cases m with
    | zero => omega
    | succ k =>
      have : l1 = ((List.range (k + 1)).map f1).reverse := by simp [l1, List.map_reverse]
      rw [this, List.getLast?_reverse]
      simp [List.range_succ_eq_map, f1]
  have hl_ch : l.IsChain G.Adj :=
    chain_append_of_adj hl0_ch hl1_ch hl0_last hl1_head (hshifta _)
  have hl_head : l.head? = some (0, 0) := by
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hl0_head), hl0_head]
  have hl_last : l.getLast? = some (a, 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hl1_last), hl1_last]
  have hinj : ∀ j k : ℕ, j < m → k < m → (j : ZMod m) * r = (k : ZMod m) * r → j = k := by
    intro j k hj hk heq
    have h1 : (j : ZMod m) = (k : ZMod m) := by
      have := congrArg (· * (↑u⁻¹ : ZMod m)) heq
      simpa [← hu, mul_assoc] using this
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at h2
  have hl0_nodup : l0.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj k hk hjk
    simp only [List.mem_range] at hj hk
    exact hinj j k hj hk (congrArg Prod.fst hjk)
  have hl1_nodup : l1.Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro j hj k hk hjk
    simp only [List.mem_reverse, List.mem_range] at hj hk
    exact hinj j k hj hk (add_right_cancel (congrArg Prod.fst hjk))
  have hl_nodup : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨hl0_nodup, hl1_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [l0, l1, List.mem_map] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨k, _, hk⟩ := hy
    exact absurd (congrArg Prod.snd hk) (by simp [f0, f1])
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, i⟩
    fin_cases i
    · apply List.mem_append_left
      simp only [l0, List.mem_map, List.mem_range]
      refine ⟨(x * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f0, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
      rfl
    · apply List.mem_append_right
      simp only [l1, List.mem_map, List.mem_reverse, List.mem_range]
      refine ⟨((x - a) * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f1, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
      rfl
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  exact hamiltonianCycle_of_chain hl_ch hl_nodup hl_head hl_last ha.symm hall hcard

end Helpers

/-! ### Part 2: Complete Hamiltonicity of `GP2 m` for `m ≥ 3, m % 6 ≠ 5` -/

section GP2Hamiltonian

private lemma gp2_adj_outer {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : ZMod m) :
    (GP2 m).Adj (x, 0) (x + 1, 0) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  intro h
  have h1 : (1 : ZMod m) = 0 := by
    have := congrArg Prod.fst h
    simpa using this.symm
  have hv := congrArg ZMod.val h1
  have : Fact (1 < m) := ⟨by omega⟩
  rw [ZMod.val_one, ZMod.val_zero] at hv
  omega

private lemma gp2_adj_spoke {m : ℕ} (x : ZMod m) : (GP2 m).Adj (x, 0) (x, 1) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))⟩

private lemma gp2_adj_inner {m : ℕ} [NeZero m] (hm : 3 ≤ m) (x : ZMod m) :
    (GP2 m).Adj (x, 1) (x + 2, 1) := by
  rw [GP2, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))⟩
  intro h
  have h2 : (2 : ZMod m) = 0 := by
    have := congrArg Prod.fst h
    simpa using this.symm
  have hv := congrArg ZMod.val h2
  have h2lt : (2 : ℕ) < m := by omega
  rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl, ZMod.val_natCast_of_lt h2lt,
    ZMod.val_zero] at hv
  omega

private lemma zmod_natCast_eq_iff {m : ℕ} [NeZero m] {a b : ℕ} (ha : a < m) (hb : b < m) :
    (a : ZMod m) = (b : ZMod m) ↔ a = b := by
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
  · intro h; subst h; rfl

/-- Helper: map a list of `(ℕ × Fin 2)` indices into `ZMod m × Fin 2`. -/
private def toZModVert (m : ℕ) (v : ℕ × Fin 2) : ZMod m × Fin 2 := ((v.1 : ZMod m), v.2)

/-- Case 1: Even `m = 2 * k ≥ 4`: explicit 4-segment Hamiltonian cycle in `GP2 m`. -/
private lemma gp2_hamiltonian_even {m : ℕ} [NeZero m] (hm : 4 ≤ m) (heven : m % 2 = 0) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm3 : 3 ≤ m := by omega
  let k : ℕ := m / 2
  have hk2 : 2 ≤ k := by omega
  have hmk : 2 * k = m := by omega
  let ev1 : List (ℕ × Fin 2) := (List.range k).map (fun i => (2 * i, 1))
  let out : List (ℕ × Fin 2) := (List.range (m - 2)).map (fun i => (m - 2 - i, 0))
  let od1 : List (ℕ × Fin 2) := (List.range k).map (fun i => (2 * i + 1, 1))
  let tail : List (ℕ × Fin 2) := [(m - 1, 0), (0, 0)]
  let raw : List (ℕ × Fin 2) := ev1 ++ out ++ od1 ++ tail
  let l : List (ZMod m × Fin 2) := raw.map (toZModVert m)
  -- Show consecutive elements of each piece are adjacent in GP2 m
  have hev1_ch : (ev1.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n : ℕ, ((List.range n).map (fun i => toZModVert m (2 * i, 1))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih, by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hstep : toZModVert m (2 * (j + 1), 1) = (((2 * j : ℕ) : ZMod m) + 2, 1) := by
            simp only [toZModVert]; push_cast; ring_nf
          rw [hstep]
          exact gp2_adj_inner hm3 _
    simpa [ev1, List.map_map, Function.comp_def] using this k
  have hout_ch : (out.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n ≤ m - 2, ((List.range n).map (fun i => toZModVert m (m - 2 - i, 0))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ n ih =>
        intro hn
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih (by omega), by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hadd : (m - 2 - (j + 1)) + 1 = m - 2 - j := by omega
          have hcast : ((m - 2 - (j + 1) : ℕ) : ZMod m) + 1 = ((m - 2 - j : ℕ) : ZMod m) := by
            simpa using congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [toZModVert, hcast] using (gp2_adj_outer hm3 ((m - 2 - (j + 1) : ℕ) : ZMod m)).symm
    simpa [out, List.map_map, Function.comp_def] using this (m - 2) le_rfl
  have hod1_ch : (od1.map (toZModVert m)).IsChain (GP2 m).Adj := by
    have : ∀ n : ℕ, ((List.range n).map (fun i => toZModVert m (2 * i + 1, 1))).IsChain (GP2 m).Adj := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
        refine ⟨ih, by simp, ?_⟩
        intro x hx y hy
        simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy; subst hy
        cases n with
        | zero => simp at hx
        | succ j =>
          rw [List.range_succ, List.map_append, List.map_singleton,
            List.getLast?_append_of_ne_nil _ (by simp)] at hx
          simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx; subst hx
          have hstep : toZModVert m (2 * (j + 1) + 1, 1) = (((2 * j + 1 : ℕ) : ZMod m) + 2, 1) := by
            simp only [toZModVert]; push_cast; ring_nf
          rw [hstep]
          exact gp2_adj_inner hm3 _
    simpa [od1, List.map_map, Function.comp_def] using this k
  have htail_ch : (tail.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [tail, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    have hadd : (m - 1) + 1 = m := by omega
    have hcast : ((m - 1 : ℕ) : ZMod m) + 1 = 0 := by
      simpa [ZMod.natCast_self] using congrArg (Nat.cast : ℕ → ZMod m) hadd
    simpa [toZModVert, hcast] using gp2_adj_outer hm3 ((m - 1 : ℕ) : ZMod m)
  -- Endpoints of the 4 segments
  have hev1_hd : (ev1.map (toZModVert m)).head? = some (0, 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    simp [ev1, hk', List.range_succ_eq_map, toZModVert]
  have hev1_lt : (ev1.map (toZModVert m)).getLast? = some (((m - 2 : ℕ) : ZMod m), 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    have h2k : 2 * k' = m - 2 := by omega
    simp [ev1, hk', List.range_succ, toZModVert, h2k]
  have hout_hd : (out.map (toZModVert m)).head? = some (((m - 2 : ℕ) : ZMod m), 0) := by
    have : ∃ r, m - 2 = r + 1 := ⟨m - 3, by omega⟩
    obtain ⟨r, hr⟩ := this
    simp [out, hr, List.range_succ_eq_map, toZModVert]
  have hout_lt : (out.map (toZModVert m)).getLast? = some (1, 0) := by
    have : ∃ r, m - 2 = r + 1 := ⟨m - 3, by omega⟩
    obtain ⟨r, hr⟩ := this
    simp [out, hr, List.range_succ, toZModVert]
  have hod1_hd : (od1.map (toZModVert m)).head? = some (1, 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    simp [od1, hk', List.range_succ_eq_map, toZModVert]
  have hod1_lt : (od1.map (toZModVert m)).getLast? = some (((m - 1 : ℕ) : ZMod m), 1) := by
    have : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k', hk'⟩ := this
    have h2k : 2 * k' + 1 = m - 1 := by omega
    simp [od1, hk', List.range_succ, toZModVert, h2k]
  have htail_hd : (tail.map (toZModVert m)).head? = some (((m - 1 : ℕ) : ZMod m), 0) := by
    simp [tail, toZModVert]
  have htail_lt : (tail.map (toZModVert m)).getLast? = some (0, 0) := by
    simp [tail, toZModVert]
  have hl_eq : l = ev1.map (toZModVert m) ++ out.map (toZModVert m) ++
      od1.map (toZModVert m) ++ tail.map (toZModVert m) := by
    simp [l, raw]
  have hc12 := chain_append_of_adj hev1_ch hout_ch hev1_lt hout_hd (gp2_adj_spoke _).symm
  have ht12 : (ev1.map (toZModVert m) ++ out.map (toZModVert m)).getLast? = some (1, 0) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hout_lt), hout_lt]
  have hc123 := chain_append_of_adj hc12 hod1_ch ht12 hod1_hd (gp2_adj_spoke 1)
  have ht123 : (ev1.map (toZModVert m) ++ out.map (toZModVert m) ++ od1.map (toZModVert m)).getLast? =
      some (((m - 1 : ℕ) : ZMod m), 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hod1_lt), hod1_lt]
  have hl_ch : l.IsChain (GP2 m).Adj :=
    hl_eq ▸ chain_append_of_adj hc123 htail_ch ht123 htail_hd (gp2_adj_spoke _).symm
  have hl_hd : l.head? = some (0, 1) := by
    rw [hl_eq]
    have h1 : (ev1.map (toZModVert m) ++ out.map (toZModVert m)).head? = some (0, 1) := by
      rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hev1_hd), hev1_hd]
    have h2 : (ev1.map (toZModVert m) ++ out.map (toZModVert m) ++ od1.map (toZModVert m)).head? = some (0, 1) := by
      rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h1), h1]
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h2), h2]
  have hl_lt : l.getLast? = some (0, 0) := by
    rw [hl_eq, List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some htail_lt), htail_lt]
  -- Every vertex of ZMod m × Fin 2 is in l, and l.length = 2 * m, hence l.Nodup!
  have hl_len : l.length = 2 * m := by
    simp only [l, raw, ev1, out, od1, tail, List.length_map, List.length_append, List.length_range,
      List.length_cons, List.length_nil]
    omega
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    have hxcast : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
    suffices hraw : (x.val, s) ∈ raw by
      exact List.mem_map.mpr ⟨(x.val, s), hraw, by simp [toZModVert, hxcast]⟩
    fin_cases s
    · by_cases h0 : x.val = 0
      · simp [raw, tail, h0]
      · by_cases hm1 : x.val = m - 1
        · simp [raw, tail, hm1]
        · apply List.mem_append_left
          apply List.mem_append_left
          apply List.mem_append_right
          simp only [out, List.mem_map, List.mem_range]
          exact ⟨m - 2 - x.val, by omega, Prod.ext (by omega) rfl⟩
    · by_cases hpar : x.val % 2 = 0
      · apply List.mem_append_left
        apply List.mem_append_left
        apply List.mem_append_left
        simp only [ev1, List.mem_map, List.mem_range]
        exact ⟨x.val / 2, by omega, Prod.ext (by omega) rfl⟩
      · apply List.mem_append_left
        apply List.mem_append_right
        simp only [od1, List.mem_map, List.mem_range]
        exact ⟨x.val / 2, by omega, Prod.ext (by omega) rfl⟩
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt (gp2_adj_spoke 0) hall hcard3

/-- Case 2: `m % 6 = 3` (`m = 3 * q`, `q` odd): two-lap periodic width-3 crossed-block cycle! -/
private lemma gp2_hamiltonian_three_mod_six {m : ℕ} [NeZero m] (hmod : m % 6 = 3) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm3 : 3 ≤ m := by omega
  let q : ℕ := m / 3
  have hmq : 3 * q = m := by omega
  have hq_odd : q % 2 = 1 := by omega
  let blk : ℕ → List (ZMod m × Fin 2) := fun r =>
    let b : ZMod m := (((r % q) * 3 : ℕ) : ZMod m)
    if r % 2 = 0 then [(b, 1), (b, 0), (b + 1, 0), (b + 2, 0), (b + 2, 1)]
    else [(b + 1, 1)]
  have hblk_ch : ∀ r : ℕ, (blk r).IsChain (GP2 m).Adj := by
    intro r
    dsimp only [blk]
    split_ifs
    · rw [List.isChain_cons_cons, List.isChain_cons_cons, List.isChain_cons_cons,
        List.isChain_cons_cons]
      refine ⟨(gp2_adj_spoke _).symm, gp2_adj_outer hm3 _, ?_, gp2_adj_spoke _, by simp⟩
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 1 + 1 = (((r % q) * 3 : ℕ) : ZMod m) + 2 := by ring
      rw [← h12]
      exact gp2_adj_outer hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 1)
    · simp
  have hblk_step : ∀ r : ℕ,
      ∃ x y, (blk r).getLast? = some x ∧ (blk (r + 1)).head? = some y ∧ (GP2 m).Adj x y := by
    intro r
    have hshift : (((((r + 1) % q) * 3 : ℕ) : ZMod m)) = ((((r % q) * 3 : ℕ) : ZMod m)) + 3 := by
      by_cases hr : r % q + 1 < q
      · have hmod1 : (r + 1) % q = r % q + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < q by omega)]
          exact Nat.mod_eq_of_lt hr
        rw [hmod1]; push_cast; ring
      · have hq1 : r % q + 1 = q := by have := Nat.mod_lt r (show 0 < q by omega); omega
        have hmod1 : (r + 1) % q = 0 := by
          have : q ∣ r + 1 := by
            refine ⟨r / q + 1, ?_⟩
            have hd := Nat.div_add_mod r q
            rw [mul_add, mul_one]
            omega
          exact Nat.mod_eq_zero_of_dvd this
        rw [hmod1]
        have h3q : (r % q) * 3 + 3 = m := by omega
        have hcast : (((r % q) * 3 : ℕ) : ZMod m) + 3 = 0 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) h3q
          simp only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] at h1
          exact h1
        rw [hcast]; simp
    dsimp only [blk]
    by_cases he : r % 2 = 0
    · have ho : (r + 1) % 2 ≠ 0 := by omega
      simp only [he, ↓reduceIte, ho, List.getLast?_cons_cons, List.getLast?_singleton,
        List.head?_cons]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hshift]
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 2 + 2 = (((r % q) * 3 : ℕ) : ZMod m) + 3 + 1 := by ring
      rw [← h12]
      exact gp2_adj_inner hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 2)
    · have he1 : (r + 1) % 2 = 0 := by omega
      simp only [he, ↓reduceIte, he1, List.getLast?_singleton, List.head?_cons]
      refine ⟨_, _, rfl, rfl, ?_⟩
      rw [hshift]
      have h12 : (((r % q) * 3 : ℕ) : ZMod m) + 1 + 2 = (((r % q) * 3 : ℕ) : ZMod m) + 3 := by ring
      rw [← h12]
      exact gp2_adj_inner hm3 ((((r % q) * 3 : ℕ) : ZMod m) + 1)
  -- Concatenate blk 0 ++ blk 1 ++ ... ++ blk (2*q - 1)
  have hconcat : ∀ n : ℕ, 0 < n →
      let L := ((List.range n).map blk).flatten
      L.IsChain (GP2 m).Adj ∧ L.head? = (blk 0).head? ∧ L.getLast? = (blk (n - 1)).getLast? := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        simp [hblk_ch 0]
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : ((List.range (k + 2)).map blk).flatten =
            ((List.range (k + 1)).map blk).flatten ++ blk (k + 1) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton]
        rw [hfl]
        obtain ⟨x, y, hx, hy, hadj⟩ := hblk_step k
        have ht' : ((List.range (k + 1)).map blk).flatten.getLast? = some x := by
          simpa using ht.trans hx
        refine ⟨chain_append_of_adj hc (hblk_ch (k + 1)) ht' hy hadj, ?_, ?_⟩
        · have hne : ((List.range (k + 1)).map blk).flatten ≠ [] := ne_nil_of_getLast?_eq_some ht'
          rw [List.head?_append_of_ne_nil _ hne, hh]
        · have hne : blk (k + 1) ≠ [] := ne_nil_of_head?_eq_some hy
          simpa using List.getLast?_append_of_ne_nil ((List.range (k + 1)).map blk).flatten hne
  let l : List (ZMod m × Fin 2) := ((List.range (2 * q)).map blk).flatten
  obtain ⟨hl_ch, hl_hd_raw, hl_lt_raw⟩ := hconcat (2 * q) (by omega)
  have hl_hd : l.head? = some (0, 1) := by
    rw [hl_hd_raw]; simp [blk]
  have hlast_mod : (2 * q - 1) % q = q - 1 := by
    have : 2 * q - 1 = q + (q - 1) := by omega
    rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hlast_odd : (2 * q - 1) % 2 ≠ 0 := by omega
  have hl_lt : l.getLast? = some ((((q - 1) * 3 : ℕ) : ZMod m) + 1, 1) := by
    rw [hl_lt_raw]; dsimp only [blk]; simp [hlast_mod, hlast_odd]
  have hclose : (GP2 m).Adj ((((q - 1) * 3 : ℕ) : ZMod m) + 1, 1) (0, 1) := by
    have h3q : (q - 1) * 3 + 3 = m := by omega
    have hcast : (((q - 1) * 3 : ℕ) : ZMod m) + 1 + 2 = 0 := by
      have h1 := congrArg (Nat.cast : ℕ → ZMod m) h3q
      simp only [Nat.cast_add, Nat.cast_ofNat, ZMod.natCast_self] at h1
      linear_combination h1
    rw [← hcast]
    exact gp2_adj_inner hm3 ((((q - 1) * 3 : ℕ) : ZMod m) + 1)
  -- Length of l is 2 * m = 6 * q (each pair of blocks r, r+q has length 5 + 1 = 6)
  have hpair_len : ∀ n : ℕ, ((List.range (2 * n)).map blk).flatten.length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2n : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
      rw [h2n, List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton, List.length_append, List.length_append, ih]
      have h1 : (blk (2 * n)).length = 5 := by dsimp only [blk]; simp
      have h2 : (blk (2 * n + 1)).length = 1 := by
        dsimp only [blk]
        simp
      omega
  have hl_len : l.length = 2 * m := by
    have := hpair_len q
    dsimp only [l]
    omega
  -- Every vertex (x, s) ∈ ZMod m × Fin 2 belongs to l
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    let j : ℕ := x.val / 3
    have hj_lt : j < q := by omega
    -- Choose r ∈ {j, j + q} with desired parity! Since q is odd, j and j + q have opposite parities!
    have hmem_blk : ∀ r < 2 * q, ∀ v ∈ blk r, v ∈ l := fun r hr v hv =>
      List.mem_flatten.mpr ⟨blk r, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, hv⟩
    let rEven : ℕ := if j % 2 = 0 then j else j + q
    let rOdd : ℕ := if j % 2 = 1 then j else j + q
    have hrE_lt : rEven < 2 * q := by dsimp only [rEven]; split_ifs <;> omega
    have hrE_mod : rEven % q = j := by
      dsimp only [rEven]; split_ifs
      · exact Nat.mod_eq_of_lt hj_lt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    have hrE_par : rEven % 2 = 0 := by dsimp only [rEven]; split_ifs <;> omega
    have hrO_lt : rOdd < 2 * q := by dsimp only [rOdd]; split_ifs <;> omega
    have hrO_mod : rOdd % q = j := by
      dsimp only [rOdd]; split_ifs
      · exact Nat.mod_eq_of_lt hj_lt
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
    have hrO_par : rOdd % 2 ≠ 0 := by dsimp only [rOdd]; split_ifs <;> omega
    have hrem : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    have hxj : x = ((j * 3 : ℕ) : ZMod m) + ((x.val % 3 : ℕ) : ZMod m) := by
      have hd : j * 3 + x.val % 3 = x.val := by omega
      have hcast := congrArg (Nat.cast : ℕ → ZMod m) hd
      simpa [ZMod.natCast_zmod_val] using hcast.symm
    fin_cases s
    · apply hmem_blk rEven hrE_lt
      dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
      rcases hrem with h0 | h1 | h2
      · rw [hxj, h0]; simp
      · rw [hxj, h1]; simp
      · rw [hxj, h2]; simp
    · rcases hrem with h0 | h1 | h2
      · apply hmem_blk rEven hrE_lt
        dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
        rw [hxj, h0]; simp
      · apply hmem_blk rOdd hrO_lt
        dsimp only [blk]; simp only [hrO_mod, hrO_par, ↓reduceIte]
        rw [hxj, h1]; simp
      · apply hmem_blk rEven hrE_lt
        dsimp only [blk]; simp only [hrE_mod, hrE_par, ↓reduceIte]
        rw [hxj, h2]; simp
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt hclose hall hcard3

/-- Case 3: `m % 6 = 1` (`m = 6 * t + 1`, `t ≥ 1`): left/right U-turn caps + `t - 1` parallel
width-6 blocks! -/
private lemma gp2_hamiltonian_one_mod_six {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hmod : m % 6 = 1) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  have hm7 : 7 ≤ m := by omega
  let t : ℕ := m / 6
  have hmt : 6 * t + 1 = m := by omega
  have ht1 : 1 ≤ t := by omega
  let capL : List (ℕ × Fin 2) :=
    [(0, 1), (0, 0), (1, 0), (2, 0), (2, 1), (4, 1), (4, 0), (3, 0), (3, 1), (1, 1)]
  let capR : List (ℕ × Fin 2) := [(6, 1), (6, 0), (5, 0), (5, 1)]
  let p2rev : ℕ → List (ℕ × Fin 2) := fun b =>
    [(b + 5, 1), (b + 5, 0), (b + 4, 0), (b + 3, 0), (b + 3, 1), (b + 1, 1)]
  let p1fwd : ℕ → List (ℕ × Fin 2) := fun b =>
    [(b, 1), (b, 0), (b + 1, 0), (b + 2, 0), (b + 2, 1), (b + 4, 1)]
  let midBack : List (ℕ × Fin 2) :=
    ((List.range (t - 1)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten
  let midFwd : List (ℕ × Fin 2) :=
    ((List.range (t - 1)).map (fun j => p1fwd (7 + 6 * j))).flatten
  let raw : List (ℕ × Fin 2) := capL ++ midBack ++ capR ++ midFwd
  let l : List (ZMod m × Fin 2) := raw.map (toZModVert m)
  -- Helper adjacency shortcuts on Nat-cast coordinates
  have hout_p : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 0)) (toZModVert m (k + 1, 0)) := fun k => by
    simpa [toZModVert, Nat.cast_add] using gp2_adj_outer hm (k : ZMod m)
  have hout_m : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k + 1, 0)) (toZModVert m (k, 0)) :=
    fun k => (hout_p k).symm
  have hinn_p : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 1)) (toZModVert m (k + 2, 1)) := fun k => by
    simpa [toZModVert, Nat.cast_add] using gp2_adj_inner hm (k : ZMod m)
  have hinn_m : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k + 2, 1)) (toZModVert m (k, 1)) :=
    fun k => (hinn_p k).symm
  have hsp01 : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 0)) (toZModVert m (k, 1)) :=
    fun k => gp2_adj_spoke (k : ZMod m)
  have hsp10 : ∀ k : ℕ, (GP2 m).Adj (toZModVert m (k, 1)) (toZModVert m (k, 0)) :=
    fun k => (gp2_adj_spoke (k : ZMod m)).symm
  have hcapL_ch : (capL.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [capL, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 0, hout_p 0, hout_p 1, hsp01 2, hinn_p 2, hsp10 4, hout_m 3, hsp01 3, hinn_m 1, trivial⟩
  have hcapR_ch : (capR.map (toZModVert m)).IsChain (GP2 m).Adj := by
    simp only [capR, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 6, hout_m 5, hsp01 5, trivial⟩
  have hp2_ch : ∀ b : ℕ, ((p2rev b).map (toZModVert m)).IsChain (GP2 m).Adj := by
    intro b
    simp only [p2rev, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 (b + 5), hout_m (b + 4), hout_m (b + 3), hsp01 (b + 3), hinn_m (b + 1), trivial⟩
  have hp1_ch : ∀ b : ℕ, ((p1fwd b).map (toZModVert m)).IsChain (GP2 m).Adj := by
    intro b
    simp only [p1fwd, List.map_cons, List.map_nil, List.isChain_cons_cons, List.isChain_singleton]
    exact ⟨hsp10 b, hout_p b, hout_p (b + 1), hsp01 (b + 2), hinn_p (b + 2), trivial⟩
  -- Prove chain + endpoints for midFwd (for any n) and midBack (for any n)
  have hmidFwd_spec : ∀ n : ℕ, 0 < n →
      let M := (((List.range n).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m)
      M.IsChain (GP2 m).Adj ∧
      M.head? = some (toZModVert m (7, 1)) ∧
      M.getLast? = some (toZModVert m (6 * n + 5, 1)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        refine ⟨by simpa using hp1_ch 7, by simp [p1fwd], by simp [p1fwd]⟩
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : (((List.range (k + 2)).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m) =
            (((List.range (k + 1)).map (fun j => p1fwd (7 + 6 * j))).flatten).map (toZModVert m) ++
              (p1fwd (7 + 6 * (k + 1))).map (toZModVert m) := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_singleton, List.map_append]
        rw [hfl]
        have hne_hd : (p1fwd (7 + 6 * (k + 1))).map (toZModVert m) ≠ [] := by simp [p1fwd]
        have hadj : (GP2 m).Adj (toZModVert m (6 * (k + 1) + 5, 1))
            (toZModVert m (7 + 6 * (k + 1), 1)) := by
          have : 6 * (k + 1) + 5 + 2 = 7 + 6 * (k + 1) := by omega
          simpa [this] using hinn_p (6 * (k + 1) + 5)
        refine ⟨chain_append_of_adj hc (hp1_ch _) ht (by simp [p1fwd]) hadj, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hh), hh]
        · rw [List.getLast?_append_of_ne_nil _ hne_hd]
          have : 7 + 6 * (k + 1) + 4 = 6 * (k + 2) + 5 := by omega
          simp [p1fwd, this]
  have hmidBack_spec : ∀ n : ℕ, 0 < n →
      let M := (((List.range n).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m)
      M.IsChain (GP2 m).Adj ∧
      M.head? = some (toZModVert m (6 * n + 6, 1)) ∧
      M.getLast? = some (toZModVert m (8, 1)) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      cases n with
      | zero =>
        refine ⟨by simpa using hp2_ch 7, by simp [p2rev], by simp [p2rev]⟩
      | succ k =>
        obtain ⟨hc, hh, ht⟩ := ih (by omega)
        have hfl : (((List.range (k + 2)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m) =
            (p2rev (7 + 6 * (k + 1))).map (toZModVert m) ++
              (((List.range (k + 1)).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).map (toZModVert m) := by
          rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
            List.map_singleton, List.flatten_append, List.flatten_singleton, List.map_append]
        rw [hfl]
        have htop_lt : ((p2rev (7 + 6 * (k + 1))).map (toZModVert m)).getLast? =
            some (toZModVert m (7 + 6 * (k + 1) + 1, 1)) := by simp [p2rev]
        have hadj : (GP2 m).Adj (toZModVert m (7 + 6 * (k + 1) + 1, 1))
            (toZModVert m (6 * (k + 1) + 6, 1)) := by
          have : 6 * (k + 1) + 6 + 2 = 7 + 6 * (k + 1) + 1 := by omega
          simpa [this] using hinn_m (6 * (k + 1) + 6)
        refine ⟨chain_append_of_adj (hp2_ch _) hc htop_lt hh hadj, ?_, ?_⟩
        · have htop_hd : ((p2rev (7 + 6 * (k + 1))).map (toZModVert m)).head? =
              some (toZModVert m (6 * (k + 2) + 6, 1)) := by
            have : 7 + 6 * (k + 1) + 5 = 6 * (k + 2) + 6 := by omega
            simp [p2rev, this]
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some htop_hd), htop_hd]
        · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some ht), ht]
  -- Assemble chain, head, last, closing edge (case t = 1 vs t ≥ 2)
  have hl_eq : l = capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
      capR.map (toZModVert m) ++ midFwd.map (toZModVert m) := by simp [l, raw]
  have hcapL_hd : (capL.map (toZModVert m)).head? = some (0, 1) := by simp [capL, toZModVert]
  have hcapL_lt : (capL.map (toZModVert m)).getLast? = some (1, 1) := by simp [capL, toZModVert]
  have hcapR_hd : (capR.map (toZModVert m)).head? = some (toZModVert m (6, 1)) := by simp [capR]
  have hcapR_lt : (capR.map (toZModVert m)).getLast? = some (toZModVert m (5, 1)) := by simp [capR]
  have hl_ch_and_close : l.IsChain (GP2 m).Adj ∧ l.head? = some (0, 1) ∧
      ∃ vlast, l.getLast? = some vlast ∧ (GP2 m).Adj vlast (0, 1) := by
    by_cases ht_eq : t = 1
    · have hm_eq : m = 7 := by omega
      have hmb_nil : midBack = [] := by simp [midBack, ht_eq]
      have hmf_nil : midFwd = [] := by simp [midFwd, ht_eq]
      have hl_simple : l = capL.map (toZModVert m) ++ capR.map (toZModVert m) := by
        simp [hl_eq, hmb_nil, hmf_nil]
      have h16 : (GP2 m).Adj (1, 1) (toZModVert m (6, 1)) := by
        have hcast : ((6 : ℕ) : ZMod m) + 2 = 1 := by subst hm_eq; decide
        dsimp only [toZModVert]
        rw [← hcast]
        exact (gp2_adj_inner hm ((6 : ℕ) : ZMod m)).symm
      have h50 : (GP2 m).Adj (toZModVert m (5, 1)) (0, 1) := by
        have hcast : ((5 : ℕ) : ZMod m) + 2 = 0 := by subst hm_eq; decide
        dsimp only [toZModVert]
        rw [← hcast]
        exact gp2_adj_inner hm ((5 : ℕ) : ZMod m)
      rw [hl_simple]
      refine ⟨chain_append_of_adj hcapL_ch hcapR_ch hcapL_lt hcapR_hd h16, ?_, _, ?_, h50⟩
      · rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hcapL_hd), hcapL_hd]
      · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hcapR_lt), hcapR_lt]
    · have ht2 : 0 < t - 1 := by omega
      obtain ⟨hB_ch, hB_hd, hB_lt⟩ := hmidBack_spec (t - 1) ht2
      obtain ⟨hF_ch, hF_hd, hF_lt⟩ := hmidFwd_spec (t - 1) ht2
      have h1_top : (GP2 m).Adj (1, 1) (toZModVert m (6 * (t - 1) + 6, 1)) := by
        have hadd : (6 * (t - 1) + 6) + 2 = m + 1 := by omega
        have hcast : ((6 * (t - 1) + 6 : ℕ) : ZMod m) + 2 = 1 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [Nat.cast_add, ZMod.natCast_self] using h1
        dsimp only [toZModVert]
        rw [← hcast]
        exact (gp2_adj_inner hm ((6 * (t - 1) + 6 : ℕ) : ZMod m)).symm
      have h8_6 : (GP2 m).Adj (toZModVert m (8, 1)) (toZModVert m (6, 1)) := hinn_m 6
      have h5_7 : (GP2 m).Adj (toZModVert m (5, 1)) (toZModVert m (7, 1)) := hinn_p 5
      have htop_0 : (GP2 m).Adj (toZModVert m (6 * (t - 1) + 5, 1)) (0, 1) := by
        have hadd : (6 * (t - 1) + 5) + 2 = m := by omega
        have hcast : ((6 * (t - 1) + 5 : ℕ) : ZMod m) + 2 = 0 := by
          have h1 := congrArg (Nat.cast : ℕ → ZMod m) hadd
          simpa [Nat.cast_add, ZMod.natCast_self] using h1
        dsimp only [toZModVert]
        rw [← hcast]
        exact gp2_adj_inner hm ((6 * (t - 1) + 5 : ℕ) : ZMod m)
      have hc12 := chain_append_of_adj hcapL_ch hB_ch hcapL_lt hB_hd h1_top
      have ht12 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m)).getLast? =
          some (toZModVert m (8, 1)) := by
        rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hB_lt), hB_lt]
      have hc123 := chain_append_of_adj hc12 hcapR_ch ht12 hcapR_hd h8_6
      have ht123 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
          capR.map (toZModVert m)).getLast? = some (toZModVert m (5, 1)) := by
        rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hcapR_lt), hcapR_lt]
      rw [hl_eq]
      refine ⟨chain_append_of_adj hc123 hF_ch ht123 hF_hd h5_7, ?_, _, ?_, htop_0⟩
      · have h1 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m)).head? = some (0, 1) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hcapL_hd), hcapL_hd]
        have h2 : (capL.map (toZModVert m) ++ midBack.map (toZModVert m) ++
            capR.map (toZModVert m)).head? = some (0, 1) := by
          rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h1), h1]
        rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some h2), h2]
      · rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hF_lt), hF_lt]
  -- Length of l is 2 * m
  have hlen_p2 : ∀ n : ℕ, (((List.range n).reverse.map (fun j => p2rev (7 + 6 * j))).flatten).length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.map_append,
        List.map_singleton, List.flatten_append, List.flatten_singleton, List.length_append, ih]
      simp [p2rev]; omega
  have hlen_p1 : ∀ n : ℕ, (((List.range n).map (fun j => p1fwd (7 + 6 * j))).flatten).length = 6 * n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.length_append, ih]
      simp [p1fwd]; omega
  have hl_len : l.length = 2 * m := by
    simp only [l, raw, List.length_map, List.length_append]
    have h1 : capL.length = 10 := rfl
    have h2 : capR.length = 4 := rfl
    have h3 : midBack.length = 6 * (t - 1) := hlen_p2 (t - 1)
    have h4 : midFwd.length = 6 * (t - 1) := hlen_p1 (t - 1)
    omega
  -- Every vertex (x, s) ∈ ZMod m × Fin 2 is in l
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, s⟩
    have hxlt : x.val < m := ZMod.val_lt x
    have hxcast : ((x.val : ℕ) : ZMod m) = x := ZMod.natCast_zmod_val x
    suffices hraw : (x.val, s) ∈ raw by
      exact List.mem_map.mpr ⟨(x.val, s), hraw, by simp [toZModVert, hxcast]⟩
    by_cases hx7 : x.val < 7
    · interval_cases hxv : x.val <;> fin_cases s <;>
        simp [raw, capL, capR]
    · let j : ℕ := (x.val - 7) / 6
      let r : ℕ := (x.val - 7) % 6
      have hj_lt : j < t - 1 := by omega
      have hxeq : x.val = (7 + 6 * j) + r := by omega
      have hmem_back : ∀ v ∈ p2rev (7 + 6 * j), v ∈ raw := fun v hv =>
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatten.mpr ⟨p2rev (7 + 6 * j),
            List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj_lt), rfl⟩, hv⟩)))
      have hmem_fwd : ∀ v ∈ p1fwd (7 + 6 * j), v ∈ raw := fun v hv =>
        List.mem_append_right _
          (List.mem_flatten.mpr ⟨p1fwd (7 + 6 * j),
            List.mem_map.mpr ⟨j, List.mem_range.mpr hj_lt, rfl⟩, hv⟩)
      have hr6 : r < 6 := Nat.mod_lt _ (by omega)
      rw [hxeq]
      interval_cases r <;> fin_cases s
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_fwd _ (by simp [p1fwd])
      · exact hmem_back _ (by simp [p2rev])
      · exact hmem_back _ (by simp [p2rev])
  have hl_nd : l.Nodup := by
    have hcard_eq : l.length = Fintype.card (ZMod m × Fin 2) := by
      rw [hl_len, Fintype.card_prod, ZMod.card, Fintype.card_fin, mul_comm]
    have hsub : Finset.univ ⊆ l.toFinset := fun w _ => List.mem_toFinset.mpr (hall w)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ, ← hcard_eq] at hle
    exact nodup_of_card_le hle
  obtain ⟨hl_ch, hl_hd, vlast, hl_lt, hclose⟩ := hl_ch_and_close
  have hcard3 : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  exact hamiltonianCycle_of_chain hl_ch hl_nd hl_hd hl_lt hclose hall hcard3

/-- Every generalized Petersen graph `GP2 m` with `m ≥ 3` and `m % 6 ≠ 5` is Hamiltonian. -/
theorem gp2_hamiltonian_of_mod_six_ne_five {m : ℕ} [NeZero m] (hm : 3 ≤ m) (hmod : m % 6 ≠ 5) :
    ∃ (a : ZMod m × Fin 2) (p : (GP2 m).Walk a a), p.IsHamiltonianCycle := by
  by_cases hev : m % 2 = 0
  · exact gp2_hamiltonian_even (by omega) hev
  · have h13 : m % 6 = 1 ∨ m % 6 = 3 := by omega
    rcases h13 with h1 | h3
    · exact gp2_hamiltonian_one_mod_six hm h1
    · exact gp2_hamiltonian_three_mod_six h3

end GP2Hamiltonian

/-! ### Part 3: Lifting `GP2 m` into bicirculants and `GP2` degree / isomorphism classification -/

section GP2Lifting

private lemma gp2_embed_hamiltonian {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2)) (hm : 3 ≤ m) (hmod : m % 6 ≠ 5)
    (e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2))
    (he : ∀ u v, (GP2 m).Adj u v → G.Adj (e u) (e v)) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨a, p, hp⟩ := gp2_hamiltonian_of_mod_six_ne_five hm hmod
  -- Transfer via spanning subgraph `H = GP2.map e.toEmbedding` ≤ G
  let H : SimpleGraph (ZMod m × Fin 2) := (GP2 m).comap e.symm
  have hle : H ≤ G := by
    intro u v huv
    have := he (e.symm u) (e.symm v) huv
    simpa using this
  let iso : GP2 m ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [H] }
  let q : H.Walk (e a) (e a) := p.map iso.toHom
  have hq : q.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.2⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.1.2⟩
    have hnd : p.tail.support.Nodup := hp.1.1.support_nodup
    have hsup : q.tail.support = p.tail.support.map e := by
      cases p with
      | nil => simp [q]
      | cons h w => simp [q, SimpleGraph.Walk.support_map, iso]
    exact SimpleGraph.Walk.IsPath.mk' (hsup ▸ hnd.map e.injective)
  exact hamiltonianCycle_mono hle ⟨e a, q, hq⟩

private lemma hamiltonianCycle_of_gp2_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 3 ≤ m) (hmod : m % 6 ≠ 5) {r c : ZMod m} (hr : IsUnit r)
    (hc : G.Adj (0, 0) (c, 1))
    (hrim : (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)) ∨
            (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  rcases hrim with ⟨hr0, h2r1⟩ | ⟨h2r0, hr1⟩
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r, 0) else (v.1 * r + c, 1)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 0) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 1)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (r, 0) hr0
        have heq : (x + 1) * r = r + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (2 * r, 1) h2r1
        have heq : (x + 2) * r + c = 2 * r + (x * r + c) := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · -- Orbit-swapped embedding: outer of GP2 maps to orbit 1, inner of GP2 maps to orbit 0!
    let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r + c, 1) else (v.1 * r, 0)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 1) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 0)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (r, 1) hr1
        have heq : (x + 1) * r + c = r + (x * r + c) := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        exact (by simpa [e, heq] using hsh : G.Adj (x * r, 0) (x * r + c, 1)).symm
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (2 * r, 0) h2r0
        have heq : (x + 2) * r = 2 * r + x * r := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

/-- Every vertex of `GP2 m'` has degree at most `3`. -/
private lemma gp2_neighborSet_ncard_le_three (m' : ℕ) [NeZero m'] (v : ZMod m' × Fin 2) :
    ((GP2 m').neighborSet v).ncard ≤ 3 := by
  rcases v with ⟨x, i⟩
  fin_cases i
  · have hsub : (GP2 m').neighborSet (x, 0) ⊆ {(x + 1, 0), (x - 1, 0), (x, 1)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, GP2, SimpleGraph.fromRel_adj] at hw
      rcases w with ⟨y, j⟩
      rcases hw.2 with (⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨h1, _, _⟩) | (⟨h1, _, h3⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩)
      · subst h2 h3; simp
      · subst h2 h3; simp
      · simp at h1
      · have hy : y = x - 1 := by linear_combination -h3
        have hj : j = 0 := by simpa using h1
        subst hy; simp [hj]
      · simp at h2
      · simp at h2
    calc ((GP2 m').neighborSet (x, 0)).ncard
        ≤ ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          calc ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard
              ≤ ({(x - 1, 0), (x, 1)} : Set (ZMod m' × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(x, 1)} : Set (ZMod m' × Fin 2)).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp
  · have hsub : (GP2 m').neighborSet (x, 1) ⊆ {(x + 2, 1), (x - 2, 1), (x, 0)} := by
      intro w hw
      rw [SimpleGraph.mem_neighborSet, GP2, SimpleGraph.fromRel_adj] at hw
      rcases w with ⟨y, j⟩
      rcases hw.2 with (⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, h3⟩) | (⟨_, h2, _⟩ | ⟨h1, _, h3⟩ | ⟨h1, _, h3⟩)
      · simp at h1
      · simp at h1
      · subst h2 h3; simp
      · simp at h2
      · have hj : j = 0 := by simpa using h1
        subst h3; simp [hj]
      · have hy : y = x - 2 := by linear_combination -h3
        have hj : j = 1 := by simpa using h1
        subst hy; simp [hj]
    calc ((GP2 m').neighborSet (x, 1)).ncard
        ≤ ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ 3 := by
          calc ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard
              ≤ ({(x - 2, 1), (x, 0)} : Set (ZMod m' × Fin 2)).ncard + 1 := Set.ncard_insert_le _ _
            _ ≤ ({(x, 0)} : Set (ZMod m' × Fin 2)).ncard + 1 + 1 :=
                Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
            _ = 3 := by simp

/-- No `d`-regular graph with `4 ≤ d` is isomorphic to any `GP2 m'`. -/
theorem not_iso_gp2_of_four_le_reg {m d : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hreg : ∀ v, (G.neighborSet v).ncard = d) (hd : 4 ≤ d) :
    ¬ (∃ m' : ℕ, ∃ _ : NeZero m', m' % 6 = 5 ∧ Nonempty (G ≃g GP2 m')) := by
  rintro ⟨m', _, _, ⟨iso⟩⟩
  have h3 := gp2_neighborSet_ncard_le_three m' (iso (0, 0))
  have himg : iso '' G.neighborSet (0, 0) = (GP2 m').neighborSet (iso (0, 0)) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact iso.map_rel_iff.mpr hu
    · intro hw
      refine ⟨iso.symm w, ?_, iso.apply_symm_apply w⟩
      exact iso.map_rel_iff.mp (by simpa using hw)
  have heq : (G.neighborSet (0, 0)).ncard = ((GP2 m').neighborSet (iso (0, 0))).ncard := by
    rw [← himg, Set.ncard_image_of_injective _ iso.injective]
  rw [hreg (0, 0)] at heq
  omega

/-- Every 3-regular single-spoke bicirculant on `ZMod m × Fin 2` with `m % 6 = 5` and a unit `r`
satisfying `(r ∈ R ∧ 2r ∈ T)` or `(2r ∈ R ∧ r ∈ T)` is isomorphic to `GP2 m`. -/
theorem iso_gp2_of_three_regular {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hreg : ∀ v, (G.neighborSet v).ncard = 3) (hmod : m % 6 = 5)
    {r c : ZMod m} (hr : IsUnit r) (hc : G.Adj (0, 0) (c, 1))
    (hrim : (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)) ∨
            (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) :
    Nonempty (G ≃g GP2 m) := by
  have hm5 : 5 ≤ m := by omega
  obtain ⟨u, hu⟩ := hr
  -- First show GP2 m is 3-regular when m ≥ 5!
  have hgp2_deg : ∀ v : ZMod m × Fin 2, ((GP2 m).neighborSet v).ncard = 3 := by
    have h2ne0 : (2 : ZMod m) ≠ 0 := by
      intro h; have hv := congrArg ZMod.val h
      rw [show (2 : ZMod m) = ((2 : ℕ) : ZMod m) from rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    have h4ne0 : (4 : ZMod m) ≠ 0 := by
      intro h; have hv := congrArg ZMod.val h
      rw [show (4 : ZMod m) = ((4 : ℕ) : ZMod m) from rfl,
        ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hv; omega
    rintro ⟨x, i⟩
    fin_cases i
    · have hle := gp2_neighborSet_ncard_le_three m (x, 0)
      have hsub : ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m × Fin 2)) ⊆
          (GP2 m).neighborSet (x, 0) := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rw [SimpleGraph.mem_neighborSet]
        rcases hw with rfl | rfl | rfl
        · exact gp2_adj_outer (by omega) x
        · have hx1 : x - 1 + 1 = x := sub_add_cancel x 1
          have h := (gp2_adj_outer (by omega) (x - 1)).symm
          rwa [hx1] at h
        · exact gp2_adj_spoke x
      have h3 : ({(x + 1, 0), (x - 1, 0), (x, 1)} : Set (ZMod m × Fin 2)).ncard = 3 := by
        refine Set.ncard_eq_three.mpr ⟨(x + 1, 0), (x - 1, 0), (x, 1), ?_, ?_, ?_, rfl⟩
        · intro h; apply h2ne0; have hf := congrArg Prod.fst h; linear_combination hf
        · simp
        · simp
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [Fin.zero_eta]
      omega
    · have hle := gp2_neighborSet_ncard_le_three m (x, 1)
      have hsub : ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m × Fin 2)) ⊆
          (GP2 m).neighborSet (x, 1) := by
        intro w hw
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
        rw [SimpleGraph.mem_neighborSet]
        rcases hw with rfl | rfl | rfl
        · exact gp2_adj_inner (by omega) x
        · have hx2 : x - 2 + 2 = x := sub_add_cancel x 2
          have h := (gp2_adj_inner (by omega) (x - 2)).symm
          rwa [hx2] at h
        · exact (gp2_adj_spoke x).symm
      have h3 : ({(x + 2, 1), (x - 2, 1), (x, 0)} : Set (ZMod m × Fin 2)).ncard = 3 := by
        refine Set.ncard_eq_three.mpr ⟨(x + 2, 1), (x - 2, 1), (x, 0), ?_, ?_, ?_, rfl⟩
        · intro h; apply h4ne0; have hf := congrArg Prod.fst h; linear_combination hf
        · simp
        · simp
      have hge := Set.ncard_le_ncard hsub (Set.toFinite _)
      dsimp only [Fin.mk_one]
      omega
  -- Any bijection e : GP2 m → G that preserves edges between two 3-regular finite graphs is an iso!
  have iso_of_embed : ∀ (e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2)),
      (∀ a b, (GP2 m).Adj a b → G.Adj (e a) (e b)) → Nonempty (G ≃g GP2 m) := by
    intro e he
    have hiff : ∀ a b, (GP2 m).Adj a b ↔ G.Adj (e a) (e b) := by
      intro a b
      refine ⟨he a b, fun hab => ?_⟩
      have hsub : e '' (GP2 m).neighborSet a ⊆ G.neighborSet (e a) := by
        rintro _ ⟨w, hw, rfl⟩
        exact he a w hw
      have heq_card : (e '' (GP2 m).neighborSet a).ncard = (G.neighborSet (e a)).ncard := by
        rw [Set.ncard_image_of_injective _ e.injective, hgp2_deg a, hreg (e a)]
      have heq_set : e '' (GP2 m).neighborSet a = G.neighborSet (e a) :=
        Set.eq_of_subset_of_ncard_le hsub (le_of_eq heq_card.symm) (Set.toFinite _)
      have hmem : e b ∈ e '' (GP2 m).neighborSet a := heq_set.symm ▸ hab
      obtain ⟨w, hw, hwe⟩ := hmem
      have hwb : w = b := e.injective hwe
      exact hwb ▸ hw
    exact ⟨{ toEquiv := e.symm
             map_rel_iff' := by
               intro x y
               simpa using hiff (e.symm x) (e.symm y) }⟩
  rcases hrim with ⟨hr0, h2r1⟩ | ⟨h2r0, hr1⟩
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r, 0) else (v.1 * r + c, 1)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 0) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 1)
        left_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc] }
    refine iso_of_embed e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (r, 0) hr0
        have heq : (x + 1) * r = r + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (2 * r, 1) h2r1
        have heq : (x + 2) * r + c = 2 * r + (x * r + c) := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r + c, 1) else (v.1 * r, 0)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 1) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 0)
        left_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by rintro ⟨x, i⟩; fin_cases i <;> simp [← hu, mul_assoc] }
    refine iso_of_embed e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (r, 1) hr1
        have heq : (x + 1) * r + c = r + (x * r + c) := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        exact (by simpa [e, heq] using hsh : G.Adj (x * r, 0) (x * r + c, 1)).symm
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (2 * r, 0) h2r0
        have heq : (x + 2) * r = 2 * r + x * r := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

end GP2Lifting

/-! ### Part 4: Main reduction theorem -/

theorem main : H1 → H2 → SpokeBase.H1 := by
  intro h1 h2 m _ G d hinv hreg hd hconn hGP hs1
  have hm3 : 3 ≤ m := three_le_of_single_spoke_three_le_reg hreg hd hs1
  obtain ⟨c, hc_iff⟩ := hs1
  have hc : G.Adj (0, 0) (c, 1) := (hc_iff c).mpr rfl
  -- Discharge any common unit rim step immediately
  by_cases hrim : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1)
  · obtain ⟨r, hr, hr0, hr1⟩ := hrim
    exact hamiltonianCycle_of_common_unit_rim G hinv (by omega) hr hr0 hr1 hc
  · push Not at hrim
    have hno_common : ∀ r : ZMod m, IsUnit r → ¬ (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (r, 1)) :=
      fun r hr ⟨h0, h1⟩ => hrim r hr h0 h1
    -- Split by valence: d = 3 vs d ≥ 4
    by_cases hd3 : d = 3
    · subst hd3
      by_cases hgp1 : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)
      · obtain ⟨r, hr, hr0, h2r1⟩ := hgp1
        by_cases hmod : m % 6 = 5
        · exact absurd ⟨m, inferInstance, hmod,
            iso_gp2_of_three_regular hinv hreg hmod hr hc (Or.inl ⟨hr0, h2r1⟩)⟩ hGP
        · exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inl ⟨hr0, h2r1⟩)
      · push Not at hgp1
        by_cases hgp2 : ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1)
        · obtain ⟨r, hr, h2r0, hr1⟩ := hgp2
          by_cases hmod : m % 6 = 5
          · exact absurd ⟨m, inferInstance, hmod,
              iso_gp2_of_three_regular hinv hreg hmod hr hc (Or.inr ⟨h2r0, hr1⟩)⟩ hGP
          · exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inr ⟨h2r0, hr1⟩)
        · push Not at hgp2
          exact h1 m G hinv hreg hconn ⟨c, hc_iff⟩ hno_common
            (fun r hr ⟨h0, h1⟩ => hgp1 r hr h0 h1)
            (fun r hr ⟨h0, h1⟩ => hgp2 r hr h0 h1)
    · have hd4 : 4 ≤ d := by omega
      by_cases hgp1 : m % 6 ≠ 5 ∧ ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)
      · obtain ⟨hmod, r, hr, hr0, h2r1⟩ := hgp1
        exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inl ⟨hr0, h2r1⟩)
      · by_cases hgp2 : m % 6 ≠ 5 ∧ ∃ r : ZMod m, IsUnit r ∧ G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1)
        · obtain ⟨hmod, r, hr, h2r0, hr1⟩ := hgp2
          exact hamiltonianCycle_of_gp2_rim G hinv hm3 hmod hr hc (Or.inr ⟨h2r0, hr1⟩)
        · exact h2 m G d hinv hreg hd4 hconn ⟨c, hc_iff⟩ hno_common
            (fun hmod r hr ⟨h0, h1⟩ => hgp1 ⟨hmod, r, hr, h0, h1⟩)
            (fun hmod r hr ⟨h0, h1⟩ => hgp2 ⟨hmod, r, hr, h0, h1⟩)

end SpokeSplit



/-!
# Single-spoke bicirculants of valence at least four

Credit: @mjkang-estrella

Source: Conjecture 1 of S. Bonvicini, T. Pisanski and A. Žitnik,
https://arxiv.org/pdf/2504.16205v3 . This case is known by their
https://arxiv.org/pdf/2510.23420 , Lemma 3.3, Proposition 4.1 and
Theorem 1.1. The cubic classification is due to B. Alspach (generalized
Petersen graphs, JCT B 34 (1983), 293–312) and S. Bonvicini and
T. Pisanski (I-graphs), https://arxiv.org/pdf/1508.01865v1 .

We give a proof of the full higher-valence single-spoke result. In particular,
the three unit exclusions in this step are unnecessary. The registered root
formalization is by @max-otc, https://lefttosolve.com/p/arxiv-2504.16205 .
We use @pmaster's bicirculant representation and translation lemmas,
https://github.com/lefttosolve2/open-math-agents/pull/149026 .

Lean sources reused here from this repository:
* @zxcipo753, https://github.com/lefttosolve2/open-math-agents/pull/280014 .
  The reduction supplies the GP2 theorem. We include its private chain,
  prism and lifting helpers below.
* @kumagi's gluing construction (including the involution gluing) and
  exceptional-pair strategy,
  https://github.com/lefttosolve2/open-math-agents/blob/6a86ab3d69d768dcae6951a27ba6992193de25b5/reductions/arxiv-2504.16205.R1.H1.R1.H2.R1.lean .
* Our own cubic proofs in the size split by @walterreade,
  https://lefttosolve.com/p/arxiv-2504.16205.R1.H1.R1.H1.R1.H1 and
  https://lefttosolve.com/p/arxiv-2504.16205.R1.H1.R1.H1.R1.H2 .
  We change their cutoff to 100 so they fit in a single file. These results
  are needed here for individual components, including proper subgroups.
  No other solution file is imported.

We avoid the universal endpoint-path hypothesis of the gluing reduction.
See the counterexample reported by @ebastos and @benfavre at
https://lefttosolve.com/p/arxiv-2504.16205.R1.H1.R1.H2.R1.H2 .
Fix an inner generator b and choose any outer generator a, both distinct
from their negatives. The cubic component is transported to a pair graph
on the cyclic group generated by a and b. A cycle on this component
would extend to all cosets. Thus we need only consider the case where
every such a generates the same odd-order subgroup as b and the ratio
is ±2 or ±1/2. If the extra outer step is an involution, cut the outer rim
at 0 and b, insert one path around the entire inner rim, and join two
copies. Otherwise the two outer pairs are forced to have steps 1 and 4
in units of one of the steps. The inner step is then 2 up to sign.
The new outer path 0,1,5,4,3,n-1,n-2,...,6,2 closes through the inner
rim. This settles the exceptional case without any endpoint theorem.

For completeness, the next two sections prove the cubic ingredient.
The finite part normalizes the pair, then checks compressed tours
by counting occurrences as sums of powers of two modulo 2^n-1.
The longer constructions adapt the twisted grid and strip expansions of
Bonvicini and Pisanski (Lemmas 24, 27–28 and 31). They track weights as
vertex multisets, expand tours by inserting columns and rows and handle
the narrow cases by explicit arc constructions. All finite data are
checked by the Lean kernel.
-/

namespace RimTour
def repeatBlock (width size w : ℕ) : ℕ :=
  (w * ((2^(width * (size / width + 1)) - 1) / (2^width - 1))) % (2^size)

def unpack : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, c, k, w => (c,k,w)
  | t+1, c, k, w =>
    let tag := c % 4
    if tag < 2 then
      let base := if tag == 0 then 64 else 4096
      unpack t (c/base) (k+1) (w + (c%base/4+2) * 1024^k)
    else
      let g := c/8 % (if tag == 2 then 16 else 32) + 1
      let z := w / 1024^(k-g)
      let sign := c/4%2
      if tag == 2 then
        unpack t (c/128) (k+1) (w + ((z%1024) ^^^ sign) * 1024^k)
      else
        let l := c/256%32+2
        let word := (z ^^^ (sign * ((1024^g-1)/1023))) + z * 1024^g
        unpack t (c/8192) (k+l) (w + repeatBlock (20*g) (10*l) word * 1024^k)

def decode (m b tag c : ℕ) : ℕ × ℕ × ℕ :=
  if tag == 98 then
    let v := m - 2
    (c,4,2*(m-b)-1 + 1024*(v + 1024*(2*b-2 + 1024*v)))
  else if tag == 99 then
    let t := c/4%256+2
    let l := 2*(m/t)
    let word := 2*(t-1)+c/2%2+1024*(2*(t-1)+c%2)
    (c/1024,l,repeatBlock 20 (10*l) word)
  else unpack tag c 0 0

def tr (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
 | 0, _, x, _, _, f, g, l => x == 0 && 0 < f && 0 < g && f % (2^m-1) == 0 && g % (2^m-1) == 0 && l == 2*m
 | k+1, code, x, a,b,f,g,l =>
   let t := (code/2)%512+1
   let p := (x+a*(t-1)) % m
   let q := (x+(m-a)*(t-1)) % m
   let y := if code%2 == 0 then p else q
   let z := if code%2 == 0 then x else q
   tr m k (code / 1024) y b a g (f+(2^z)*((2^(a*t)-1)/(2^a-1))) (l+t)

def valid (m a b : ℕ) : Bool :=
  (a ≤ Nat.gcd b m) && (Nat.gcd a b == 1) && !(a == 1 && (b ≤ 2 || 2*b+1 == m))

def row (m a : ℕ) : ℕ → ℕ → ℕ
 | 0, c => c
 | b+1, c =>
   if c == 0 then 0 else if valid m a (b+1) then
     let t := c % 256
     if 100 ≤ t then
       let j := t-99
       let r := (b+1)*j%m
       if a == 1 && j < b+1 && (r == 1 || r+1 == m) then row m a b (c/256) else 0
     else
       let u := decode m (b+1) t (c/256)
       if 0 < u.2.1 && u.2.1%2 == 0 && tr m u.2.1 u.2.2 0 a (b+1) 0 0 0
         then row m a b u.1 else 0
   else row m a b c

def grid (m : ℕ) : ℕ → ℕ → ℕ
 | 0, c => c
 | a+1, c =>
   if c == 0 then 0 else if m%(a+1) == 0 then grid m a (row m (a+1) ((m-1)/2) c) else grid m a c

def audit (m c : ℕ) : Bool := grid m ((m-1)/2) c == 1

open Finset SimpleGraph

variable {m : ℕ} [NeZero m]

abbrev Ledger (m : ℕ) := ZMod (2^m-1)

def wt (x : ZMod m) : Ledger m := 2 ^ x.val

omit [NeZero m] in
theorem wt_nat (x : ℕ) : wt (x : ZMod m) = 2 ^ x := by
  have per : (2 : Ledger m)^m = 1 := by
    have h : ((2^m-1 : ℕ) : Ledger m) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (by exact Nat.one_le_pow m 2 (by decide) : 1 ≤ 2^m), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one] at h
    exact sub_eq_zero.mp h
  unfold wt
  rw [ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div x m, pow_add, pow_mul, per, one_pow, mul_one]

theorem wt_next (x : ZMod m) : wt (x+1) = wt x + wt x := by
  have e := wt_nat (m:=m) (x.val+1)
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, pow_succ, mul_two] at e
  exact e

theorem full_sum (m : ℕ) [NeZero m] :
    (∑ z : ZMod m, (2 : ℕ)^z.val) = 2^m-1 := by
  have hh : (univ.image (ZMod.val : ZMod m → ℕ)) = range m := by
    ext n
    simp only [mem_image, mem_univ, true_and, mem_range]
    exact ⟨by rintro ⟨z,rfl⟩; exact z.val_lt,
      fun h => ⟨n, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]⟩⟩
  rw [← sum_image (f:=fun n => (2:ℕ)^n) (ZMod.val_injective m).injOn,
    hh, Nat.geomSum_eq (by decide : 2 ≤ 2)]
  simp

theorem cover_digits (u : List (ZMod m)) (hne : u ≠ []) (hz : (u.map wt).sum = 0) :
    m ≤ u.length ∧ (u.length = m → ∀ x, x ∈ u) := by
  induction u using WellFounded.induction (measure (fun t : List (ZMod m) => t.length)).wf with
  | h u ih =>
    by_cases hu : u.Nodup
    · have hall : ∀ x, x ∈ u := by
        intro x
        by_contra hx
        have hsum : (2^m - 1) ∣ ∑ z ∈ u.toFinset, (2 : ℕ)^z.val := by
          rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum, ← show (u.map wt).sum = 0 from hz,
            ← List.sum_toFinset _ hu]
          simp; rfl
        have hpos : 0 < ∑ z ∈ u.toFinset, (2 : ℕ)^z.val := by
          apply sum_pos (fun _ _ => by positivity)
          simpa using hne
        have hub := sum_le_sum_of_subset (s:=insert x u.toFinset) (t:=univ)
          (f:=fun z : ZMod m => (2:ℕ)^z.val) (subset_univ _)
        rw [sum_insert (by simpa using hx), full_sum] at hub
        have := Nat.le_of_dvd hpos hsum
        have : 0 < (2:ℕ)^x.val := by positivity
        omega
      have h : u.toFinset = univ := by ext x; simp [hall x]
      have he := congrArg Finset.card h
      rw [List.toFinset_card_of_nodup hu, card_univ, ZMod.card] at he
      exact ⟨he.ge,fun _ => hall⟩
    rw [List.nodup_iff_count_le_one] at hu
    push Not at hu
    obtain ⟨x,hx⟩ := hu
    have h1 := List.perm_cons_erase (List.count_pos_iff.mp (show 0 < u.count x by omega))
    rw [h1.count_eq x, List.count_cons_self] at hx
    have h2 := List.perm_cons_erase (List.count_pos_iff.mp (show 0 < (u.erase x).count x by omega))
    have hp := h1.trans (h2.cons x)
    let v := (u.erase x).erase x
    have hl : u.length = v.length + 2 := hp.length_eq
    have hz' : ((x :: x :: v).map wt).sum = 0 := (hp.map wt).sum_eq.symm.trans hz
    have hs : (((x+1) :: v).map wt).sum = 0 := by
      simpa only [List.map_cons, List.sum_cons, wt_next, add_assoc] using hz'
    have hi := (ih ((x+1)::v) (show v.length+1 < u.length by omega) (by simp) hs).1
    simp only [List.length_cons] at hi
    exact ⟨by omega,by intro h; omega⟩

variable {V : Type} {G : SimpleGraph V}

def Rim (G : SimpleGraph V) (i : ZMod m → V) (a : ℕ) : Prop :=
  ∀ z, G.Adj (i z) (i (z+a))

omit [NeZero m] in
theorem positiveRun {i : ZMod m → V} {a : ℕ} (hi : Rim G i a) (x : ZMod m) (k : ℕ) :
    ∃ p : G.Walk (i x) (i (x + (a:ZMod m)*k)), p.length = k ∧
      ∀ j : ℕ, j ≤ k → i (x+(a:ZMod m)*j) ∈ p.support := by
  induction k with
  | zero =>
    rw [show x + (a:ZMod m)*((0:ℕ):ZMod m) = x by simp]
    exact ⟨.nil, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p,hl,hc⟩ := ih
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    refine ⟨p.concat (hi _), by simp [hl], ?_⟩
    intro j hj
    rcases eq_or_lt_of_le hj with rfl|h
    · simp [mul_add, ← add_assoc]
    · exact Walk.support_subset_support_concat _ _ (hc j (by omega))

omit [NeZero m] in
theorem runWeight {a : ℕ} (ha : 0 < a) (x k : ℕ) :
    ∃ u : List (ZMod m), u.length = k+1 ∧
      (u.map wt).sum = ((2^x * ((2^(a*(k+1))-1)/(2^a-1)) : ℕ) : Ledger m) ∧
      ∀ z ∈ u, ∃ j : ℕ, j ≤ k ∧ z = (x:ZMod m)+(a:ZMod m)*j := by
  let f (j : ℕ) := ((x+a*j : ℕ) : ZMod m)
  refine ⟨(List.range (k+1)).map f, by simp, ?_, ?_⟩
  · rw [pow_mul, ← Nat.geomSum_eq (show 2 ≤ 2^a by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha), Finset.mul_sum,
      Nat.cast_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range,
      List.toFinset_range]
    apply sum_congr rfl
    intro j _
    simp only [Function.comp_apply, f, wt_nat, pow_add, pow_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  · intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact ⟨j, Nat.le_of_lt_succ (List.mem_range.mp hj), by simp [f]⟩

theorem checkedRun {i : ZMod m → V} {a : ℕ} (hi : Rim G i a)
    (ha : 0 < a) (ha' : a ≤ m) (x k : ℕ) (forward : Bool) :
    let q := (x+(m-a)*k)%m
    let y := if forward then (x+a*k)%m else q
    let z := if forward then x else q
    ∃ (p : G.Walk (i x) (i y)) (u : List (ZMod m)), p.length = k ∧ u.length = k+1 ∧
      (u.map wt).sum = ((2^z * ((2^(a*(k+1))-1)/(2^a-1)) : ℕ) : Ledger m) ∧
      ∀ t ∈ u, i t ∈ p.support := by
  cases forward
  · let q := (x+(m-a)*k)%m
    have he : (q : ZMod m)+(a:ZMod m)*k = x := by
      rw [show q = _ from rfl, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_sub ha',
        ZMod.natCast_self]
      ring
    have hh := positiveRun hi (q : ZMod m) k
    rw [he] at hh
    obtain ⟨p,hp,hc⟩ := hh
    obtain ⟨u,hu,hw,hz⟩ := runWeight (m:=m) ha q k
    refine ⟨p.reverse,u,by simpa using hp,hu,hw,?_⟩
    intro t ht
    obtain ⟨j,hj,rfl⟩ := hz t ht
    simpa using hc j hj
  · have hh := positiveRun hi (x : ZMod m) k
    rw [show (x:ZMod m)+(a:ZMod m)*k = (((x+a*k)%m : ℕ) : ZMod m) by
      rw [ZMod.natCast_mod]; push_cast; rfl] at hh
    obtain ⟨p,hp,hc⟩ := hh
    obtain ⟨u,hu,hw,hz⟩ := runWeight (m:=m) ha x k
    refine ⟨p,u,hp,hu,hw,?_⟩
    intro t ht
    obtain ⟨j,hj,rfl⟩ := hz t ht
    exact hc j hj

variable [DecidableEq V]

def Goal (G : SimpleGraph V) := ∃ v : V, ∃ p : G.Walk v v, p.IsHamiltonianCycle

theorem byCoverage [Fintype V] {v : V} (p : G.Walk v v) (hp : p.length = Fintype.card V)
    (hl : 3 ≤ p.length) (h : ∀ w, w ∈ p.support) : Goal G := by
  classical
  have hn : ¬ p.Nil := fun hnil => by have := Walk.length_eq_zero_iff.mpr hnil; omega
  have he : p.support.tail.toFinset = univ := by
    apply eq_univ_of_forall
    intro w
    apply List.mem_toFinset.mpr
    rcases p.mem_support_iff.mp (h w) with rfl|hw
    · exact Walk.end_mem_tail_support hn
    · exact hw
  have hd : p.support.tail.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist _).eq_of_length
    rw [← List.card_toFinset, he, card_univ, List.length_tail, Walk.length_support, hp]
    omega
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,hl⟩, hp⟩⟩
  rwa [p.support_tail_of_not_nil hn]

def Together (i j : ZMod m → V) : Prop :=
  ∀ v : V, (∃ z, i z = v) ∨ (∃ z, j z = v)

set_option maxHeartbeats 1200000 in
theorem sound [Fintype V] (hm : 3 ≤ m) (hv : Fintype.card V = 2*m) (s : V)
    (k code x a b f g l : ℕ) (i j : ZMod m → V)
    (ha : 0 < a ∧ a ≤ m) (hb : 0 < b ∧ b ≤ m) (hi : Rim G i a) (hj : Rim G j b)
    (hs : ∀ z, G.Adj (i z) (j z)) (hall : Together i j)
    (hst : (if k%2 = 0 then i else j) ((0:ℕ) : ZMod m) = s)
    (p : G.Walk s (i x)) (hp : p.length = l)
    (u v : List (ZMod m)) (hl : u.length + v.length = l)
    (hu : ∀ z ∈ u, i z ∈ p.support) (hw : ∀ z ∈ v, j z ∈ p.support)
    (hf : (u.map wt).sum = f) (hg : (v.map wt).sum = g)
    (hu' : 0 < f → u ≠ []) (hw' : 0 < g → v ≠ [])
    (ok : tr m k code x a b f g l = true) : Goal G := by
  induction k generalizing code x a b f g l i j u v with
  | zero =>
    simp only [tr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨rfl,fp⟩,gp⟩,fd⟩,gd⟩,le⟩ := ok
    simp only [Nat.zero_mod, ↓reduceIte] at hst
    subst s
    obtain ⟨h₁,h₂⟩ := cover_digits u (hu' fp)
      (hf.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero fd)))
    obtain ⟨h₃,h₄⟩ := cover_digits v (hw' gp)
      (hg.trans ((ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero gd)))
    apply byCoverage p (by omega) (by omega)
    intro y
    rcases hall y with ⟨z,rfl⟩|⟨z,rfl⟩
    · exact hu z (h₂ (by omega) z)
    · exact hw z (h₄ (by omega) z)
  | succ k ih =>
    let t := (code/2)%512
    let q := (x+(m-a)*t)%m
    let y := if code%2 == 0 then (x+a*t)%m else q
    let z := if code%2 == 0 then x else q
    let delta := 2^z * ((2^(a*(t+1))-1)/(2^a-1))
    obtain ⟨r,w,hr,hwlen,hwgt,hmem⟩ := checkedRun hi ha.1 ha.2 x t (code%2 == 0)
    let P := (p.append r).concat (hs (y : ZMod m))
    have hst' : (if k%2 = 0 then j else i) ((0:ℕ) : ZMod m) = s := by
      split_ifs at hst ⊢ <;> first | assumption | omega
    have ok' : tr m k (code/1024) y b a g (f+delta) (l+(t+1)) = true := by
      rw [tr] at ok
      simpa only [Nat.add_sub_cancel] using ok
    refine ih (code/1024) y b a g (f+delta) (l+(t+1)) j i hb ha hj hi
      (fun x => (hs x).symm) (fun y => (hall y).symm) hst' P ?_ v (u++w) ?_ ?_ ?_ hg ?_ hw' ?_ ok'
    · simp only [P, Walk.length_concat, Walk.length_append, hp, hr, Nat.add_assoc]
    · rw [List.length_append]; omega
    · intro x hx
      exact Walk.support_subset_support_concat _ _ (Walk.support_subset_support_append_left _ _ (hw x hx))
    · intro x hx
      apply Walk.support_subset_support_concat
      rcases List.mem_append.mp hx with h|h
      · exact Walk.support_subset_support_append_left _ _ (hu x h)
      · exact Walk.support_subset_support_append_right _ _ (hmem x h)
    · rw [List.map_append, List.sum_append, hf, hwgt, Nat.cast_add]
    · intro _ he
      have := congrArg List.length he
      simp only [List.length_append, List.length_nil] at this
      omega


def Result (m a b : ℕ) : Prop :=
  (∃ k code, k % 2 = 0 ∧ tr m k code 0 a b 0 0 0 = true) ∨
    (a = 1 ∧ ∃ j < b, b*j%m = 1 ∨ b*j%m+1 = m)

theorem row_spec (m a b n c : ℕ) (hp : 0 < b) (hle : b ≤ n)
    (hv : valid m a b = true) (h : row m a n c ≠ 0) : Result m a b := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    rw [row] at h
    split at h
    · contradiction
    split at h
    next hval =>
      dsimp only at h
      split at h
      · split at h
        next hcheck =>
          rcases eq_or_lt_of_le hle with rfl|hlt
          · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hcheck
            exact .inr ⟨hcheck.1.1, _, hcheck.1.2, hcheck.2⟩
          · exact ih _ (Nat.le_of_lt_succ hlt) h
        · contradiction
      · split at h
        next hcheck =>
          rcases eq_or_lt_of_le hle with rfl|hlt
          · simp only [Bool.and_eq_true, beq_iff_eq] at hcheck
            exact .inl ⟨_,_,hcheck.1.2,hcheck.2⟩
          · exact ih _ (Nat.le_of_lt_succ hlt) h
        · contradiction
    next hval =>
      apply ih c _ h
      by_contra! he
      have : b = n+1 := by omega
      exact hval (this ▸ hv)

theorem grid_zero (m n : ℕ) : grid m n 0 = 0 := by
  cases n <;> simp [grid]

theorem grid_spec (m a b n c : ℕ) (hp : 0 < a) (hb : 0 < b) (hle : a ≤ n)
    (had : a ∣ m) (hb' : b ≤ (m-1)/2) (hv : valid m a b = true)
    (h : grid m n c ≠ 0) : Result m a b := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    rw [grid] at h
    split at h
    · contradiction
    split at h
    · rcases eq_or_lt_of_le hle with rfl|hlt
      · apply row_spec m _ b _ c hb hb' hv
        intro hz
        rw [hz,grid_zero] at h
        contradiction
      · exact ih _ (Nat.le_of_lt_succ hlt) h
    next hmod =>
      apply ih c _ h
      by_contra! he
      have : a = n+1 := by omega
      exact hmod (beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (this ▸ had)))

def page : ℕ → List ℕ → Bool
  | _, [] => true
  | m, c::cs => audit m c && page (m+1) cs

theorem page_spec (m lo : ℕ) (cs : List ℕ) (h : page lo cs = true)
    (hlo : lo ≤ m) (hhi : m < lo + cs.length) : ∃ c, audit m c = true := by
  induction cs generalizing lo with
  | nil => simp at hhi; omega
  | cons c cs ih =>
    rw [page, Bool.and_eq_true] at h
    rw [List.length_cons] at hhi
    rcases eq_or_lt_of_le hlo with rfl|hlt
    · exact ⟨c,h.1⟩
    · exact ih _ h.2 hlt (by omega)


structure Steps (R : Finset (ZMod m)) : Prop where
  card : R.card = 2
  neg : ∀ z, z ∈ R ↔ -z ∈ R
  nz : 0 ∉ R

variable {R T : Finset (ZMod m)}

theorem Steps.nonfixed (s : Steps R) {z : ZMod m} (hz : z ∈ R) : -z ≠ z := by
  obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp s.card
  intro he
  have hf : ∀ w ∈ R, -w = w := by
    intro w hw
    have hn := (s.neg w).mp hw
    rw [h] at hz hw hn
    simp only [mem_insert, mem_singleton] at hz hw hn
    have hzw : -w = z → w = z := by intro h; exact neg_injective (h.trans he.symm)
    grind
  have h₁ : x ∈ R := by simp [h]
  have h₂ : y ∈ R := by simp [h]
  have f : ∀ a ∈ R, 2*a.val = m := fun a ha =>
    ((ZMod.neg_eq_self_iff a).mp (hf a ha)).resolve_left (fun e => s.nz (e ▸ ha))
  exact hxy (ZMod.val_injective _ (by have := f x h₁; have := f y h₂; omega))

theorem Steps.other (s : Steps R) {z w : ZMod m} (hz : z ∈ R) (hw : w ∈ R) :
    w = z ∨ w = -z := by
  have eq : ({z,-z} : Finset (ZMod m)) = R := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hz, (s.neg z).mp hz]
    · rw [s.card, card_pair (s.nonfixed hz).symm]
  simpa only [← eq, mem_insert, mem_singleton] using hw

def Pair (R T : Finset (ZMod m)) (a b : ℕ) : Prop :=
  ∃ u : ZMod m, IsUnit u ∧ ((u*a ∈ R ∧ u*b ∈ T) ∨ (u*a ∈ T ∧ u*b ∈ R))

omit [NeZero m] in
theorem Pair.swap {a b : ℕ} (h : Pair R T a b) : Pair R T b a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,h.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩

theorem Pair.change_first {a b d : ℕ} (h : Pair R T a b) {v : ZMod m}
    (hv : IsUnit v) (hd : (a : ZMod m) = v*d) : ∃ c, Pair R T d c := by
  obtain ⟨u,hu,hh⟩ := h
  obtain ⟨w,rfl⟩ := hv
  refine ⟨(↑w⁻¹ * (b:ZMod m) : ZMod m).val,u*w,hu.mul w.isUnit,?_⟩
  rwa [ZMod.natCast_zmod_val, mul_assoc, ← hd, mul_assoc, ← mul_assoc (w : ZMod m), Units.mul_inv,
    one_mul]

theorem Pair.divisor {a b : ℕ} (h : Pair R T a b) :
    ∃ d, d ∣ m ∧ d ∣ a ∧ ∃ c, Pair R T d c := by
  obtain ⟨d,hd,v,hv,he⟩ := ZMod.eq_unit_mul_divisor (a : ZMod m)
  refine ⟨d,hd,?_,h.change_first hv he⟩
  apply (ZMod.natCast_eq_zero_iff a d).mp
  have hh := congrArg (ZMod.castHom hd (ZMod d)) he
  rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hh
  exact hh

theorem Pair.bound {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T z b → a ≤ z) : 0 < a ∧ 2*a < m := by
  obtain ⟨u,hu,hh⟩ := h
  have hz : (a:ZMod m) ≠ 0 := by
    intro e
    simp only [e, mul_zero] at hh
    exact hh.elim (fun h => s.nz h.1) (fun h => t.nz h.1)
  have hn : -(a:ZMod m) ≠ (a:ZMod m) := by
    intro e
    have hn : -(u*a) = u*(a:ZMod m) := by rw [← mul_neg, e]
    exact hh.elim (fun h => s.nonfixed h.1 hn) (fun h => t.nonfixed h.1 hn)
  have hv := hmin (a:ZMod m).val ⟨u,hu,by rw [ZMod.natCast_zmod_val]; exact hh⟩
  have hj := hmin (-(a:ZMod m)).val ⟨u,hu,by
    rw [ZMod.natCast_zmod_val, mul_neg, ← s.neg, ← t.neg]
    exact hh⟩
  have ha : a < m := hv.trans_lt (ZMod.val_lt _)
  have hx := ZMod.val_pos.mpr hz
  have : NeZero (a:ZMod m) := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt ha] at hj
  rw [ZMod.val_cast_of_lt ha] at hx
  rw [Ne, ZMod.neg_eq_self_iff, ZMod.val_cast_of_lt ha] at hn
  omega

theorem choosePair (s : Steps R) (t : Steps T) :
    ∃ a b, Pair R T a b ∧ 0 < a ∧ 2*a < m ∧ 0 < b ∧ 2*b < m ∧
      a ∣ m ∧ a ≤ b.gcd m ∧ (∀ z, Pair R T a z → b ≤ z) := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by rw [s.card]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by rw [t.card]; decide)
  have hh : ∃ a b, Pair R T a b :=
    ⟨x.val,y.val,1,isUnit_one,.inl (by simp [hx,hy])⟩
  let a := Nat.find hh
  have hh' : ∃ b, Pair R T a b := Nat.find_spec hh
  let b := Nat.find hh'
  have h : Pair R T a b := Nat.find_spec hh'
  have minA : ∀ z w, Pair R T z w → a ≤ z := fun _ w e => Nat.find_min' hh ⟨w,e⟩
  have minB : ∀ z, Pair R T a z → b ≤ z := fun _ e => Nat.find_min' hh' e
  obtain ⟨ap,al⟩ := h.bound s t (fun z => minA z b)
  obtain ⟨bp,bl⟩ := h.swap.bound s t (fun z e => minB z e.swap)
  obtain ⟨d,hd,hda,c,hc⟩ := h.divisor
  obtain ⟨e,he,heb,k,hk⟩ := h.swap.divisor
  exact ⟨a,b,h,ap,al,bp,bl,(le_antisymm (minA d c hc) (Nat.le_of_dvd ap hda)).symm ▸ hd,
    (minA e k hk).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ bp) (Nat.dvd_gcd heb he)), minB⟩


theorem Pair.noSmallerInverse {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T a z → b ≤ z) :
    ¬ (a = 1 ∧ ∃ j < b, b*j%m = 1 ∨ b*j%m+1 = m) := by
  rintro ⟨rfl,j,hj,he⟩
  obtain ⟨u,hu,hh⟩ := h
  simp only [Nat.cast_one, mul_one] at hh
  have inv : (b:ZMod m)*j = 1 ∨ (b:ZMod m)*j = -1 := by
    rw [← Nat.cast_mul, ← ZMod.natCast_mod]
    rcases he with he|he
    · exact .inl (by rw [he, Nat.cast_one])
    · right
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_succ, Nat.succ_eq_add_one, he, ZMod.natCast_self]
  have hunit : IsUnit (b:ZMod m) := by
    apply isUnit_of_mul_isUnit_left (y:=(j:ZMod m))
    rcases inv with h|h <;> rw [h] <;> simp
  apply hj.not_ge
  apply hmin
  refine ⟨u*b,hu.mul hunit,?_⟩
  rw [Nat.cast_one,mul_one,mul_assoc]
  rcases inv with he|he
  · rw [he,mul_one]
    exact hh.elim (fun e => .inr e.symm) (fun e => .inl e.symm)
  · rw [he,mul_neg_one, ← s.neg, ← t.neg]
    exact hh.elim (fun e => .inr e.symm) (fun e => .inl e.symm)

theorem Pair.coprime {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (had : a ∣ m)
    {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (hc : H.Connected) : a.gcd b = 1 := by
  let d := a.gcd b
  let π := ZMod.castHom ((Nat.gcd_dvd_left a b).trans had) (ZMod d)
  obtain ⟨u,hu,hh⟩ := h
  have hd (X : Finset (ZMod m)) (sx : Steps X) (z : ℕ) (hz : d ∣ z) (hz' : u*z ∈ X) :
      ∀ w ∈ X, π w = 0 := by
    intro w hw
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    rcases sx.other hz' hw with rfl|rfl <;> simp only [map_neg,map_mul,map_natCast,hz0,mul_zero,neg_zero]
  have hRT : (∀ w ∈ R, π w = 0) ∧ (∀ w ∈ T, π w = 0) := by
    rcases hh with h|h
    · exact ⟨hd R s a (Nat.gcd_dvd_left ..) h.1,hd T t b (Nat.gcd_dvd_right ..) h.2⟩
    · exact ⟨hd R s b (Nat.gcd_dvd_right ..) h.2,hd T t a (Nat.gcd_dvd_left ..) h.1⟩
  let f (x : ZMod m × Fin 2) := π (x.1 - if x.2 = 0 then 0 else c)
  have he : ∀ x y, H.Adj x y → f x = f y := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    fin_cases i <;> fin_cases j <;> simp only [f, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      one_ne_zero, ↓reduceIte, sub_zero]
    · have := hRT.1 _ ((hr x y).mp h)
      rw [map_sub] at this
      exact (sub_eq_zero.mp this).symm
    · have := (hs x y).mp h
      rw [← this, sub_sub_cancel]
    · have := (hs y x).mp h.symm
      rw [← this, sub_sub_cancel]
    · have := hRT.2 _ ((ht x y).mp h)
      rw [map_sub] at this
      rw [map_sub,map_sub,sub_eq_zero.mp this]
  have he' : ∀ {x y}, H.Walk x y → f x = f y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hf _ ih => exact (he _ _ hf).trans ih
  obtain ⟨p⟩ := hc.preconnected (0,0) (1,0)
  have hz : (1:ZMod d) = 0 := by
    have h := (he' p).symm
    simpa only [f, ↓reduceIte, sub_zero, map_one, map_zero] using h
  exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using hz))

def cert1 : List ℕ := [
0x1,
0x1,
0x1,
0x1,
0x1]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done1 : page 1 cert1 = true := by decide +kernel
def cert6 : List ℕ := [
0x1,
0x1,
0x40863,
0x130421c20406,
0x11141088080662]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done6 : page 6 cert6 = true := by decide +kernel
def cert11 : List ℕ := [
0x8860811b2040040866,
0x2a088688080c21b21020405193806080100c61b0041040521030431020408,
0xa9c2823020333046c810c10060008,
0x11143004003141040a626662,
0xb823009ac080c07b180ec606b1982046dc20c20408]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done11 : page 11 cert11 = true := by decide +kernel
def cert16 : List ℕ := [
0x170145c1201018236220821203333104dcc40c11050008,
0x44314110d181001028c202762184182080084061814b00411c1040042040c6668,
0x32090032c020331026c623b30031420021409686240450441c10400411c0c,
0xc80d32094080c1276080024621021860533b308e088042c8610086a,
0x102d8c23623083008a0c04b1b133086d8c181014096370d8020820280628400004bc850c0041040e]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done16 : page 16 cert16 = true := by decide +kernel
def cert21 : List ℕ := [
0x3609403ed020300ac6ce004ecc30830c010000a030056301d8dc40072870041c20282566102182042dc2040a,
0x36040d82602033108a0cae43004003140a6266626862,
0x22192090032d02002050810bb1c11061008501a5408db82302043398204ac870810010430810c1081066686a,
0xe826012b8080c11b1204200650630001c10860011c008d100e09da8a00a28800802285036c6a1b200214050658d8824640022321441400260124120d04100104d0300104100d24120124d0320c24124c2090204b621b2042103043100a,
0xe8133a09c080c07b184ac1f5811c11810219c4c60202094082200086182101ecc07b1b820c2ec604066c]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done21 : page 21 cert21 = true := by decide +kernel
def cert26 : List ℕ := [
0x22046e40938842082040531002c6c460309851b504404086266626a62,
0x1f04e02b781018c71401860861801470c3038076351598210218e03b383ec660853b7080e4080ed6d0a2b30421c20407,
0x1f02c7c1010440608d8942140428309269208c61060c0531016c611b045a30a040666626810dd00a34080a04b1d86c01041014216a00214acc50050c1040c,
0x44334130095e040040a104a04110004714018014704010129004017583000241106001039a19dcf24028024f1cb029c0a5b8c08a30a08c3840633358cad011c110a08a100a6c,
0x8e105062820880cc412b0a58049048040809da8e00e28c00c03a8528ae4200500201d88016351d98018a10010a048cac400410402430236a008006482013bd1c41cd184181029a98b0134130542080082026860c6c450442c18d880082581900920902a504404501343241023608b0690081023b30030e3640042812400c284000080046d80085004005048008db0010a0080011b61420000410]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done26 : page 26 cert26 = true := by decide +kernel
def cert31 : List ℕ := [
0x8a0c90451012440610676239e38221420142477045e43330008190004b40960820122011b60070042400410676a66108de33f10060800c0086000d938904a3c63ca040a6f6e,
0x1104de13f10411990810228a08207046c4c10c029418297238040039229228a06311881829768380a2020484bd4420117a0a20021205b53133046c4c014709019a189400410411b9822f50050801400810,
0x8e10506e824880c238e38220c042e8618403240b99023760940810a093c27ea08c38418438c081aa04ca851b7046040867195b0239e382214201413b180ec612b1b43504dd411870041c80010c108718103043a5b860720407,
0x45070826880a2203311800c2e04003145044045140e626862124085a924823102103018c4ccc426825010b80106808626c62,
0x8860e1010431412440040a03d8c25619b409609408100bb184ac2b4836e08c080e0ab1b3926cc1027610b70810010430810c108110358d99ac0f630558db9c11870617630e3020538230e0c2ec61c6040a]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done31 : page 31 cert31 = true := by decide +kernel
def cert36 : List ℕ := [
0x4708283d414440608d89c21c0628308a0dae4127847e43004003140d09da920122900100528534086f8c3804505095a8808a0850b9101029882b6321e3660862040810dcc4ea8034051d00a011600a10df00e3c080a25b111982088cc41440440c10347083840415420800820328604acc00c12584adc11c4004240d0041040150e1070808a0ca19c1af04f0147804508e00e0d78083e02a84706bc93c051e24083c588ac411410400c40040c00410411,
0x4507c82a880b220338a00c30200010620c20000200640c00a0b14ec819b982002236020640016e30200208e30628220a042ec6040c2b598e28030028e0c0cc0c49590127304008085b041000633895c83279020cacc1087081031b598c70c7023f4202047e860051c0e6b686a70,
0x4408f9ced000c50c0108080c62b0386c08de8260204310810b055d04a01068086230e96a08af43004003240b626a62666268626c62,
0x8e10508682c880ca2b11c110e100701d8fc614500804108718504800101158120158da1457e200380200eced52080b20592588108181321802b180ec66113d001c6040e630e00838407096090142d8a20087350a366048d41187181028b1621b7087660820720409,
0x4508882e880c2203046c41480208728304ac3d701341301021881b63097a8c4012f8185180180650c0658d276a28028a200200ca142480ab208c2a8009008010580e08d8328a051041101999881b6350db1030a02b53115dcc1999820c1d40020636248241286362002080aa1831b1041009431b1201240550c80cd0802809791a190582581c019a1105012f234300b24b0398c1c1065f83123003120630030a318046e07147306140e]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done36 : page 36 cert36 = true := by decide +kernel
def cert41 : List ℕ := [
0x110c1c202887a82c880081443b61011cb1c110a18a100d11c904802d7003c030500103a461c010701254120004b14028024126968104d1428db8030029a08201e0020ce259e5824030b6288028876e081c87181146141187080e502366048d410237630e3020633371893b50060051c31c30c0c6f7370,
0x23841424a0c220331026c613b52c02c5280280d50a0458d892f636b3103046e1070144040b6204d8c277a58859a508500ca1419b1c8ecc00c50800850243163626809d9ab00b01168c285029b98870838405154208008203e861c6c450443c38d8800827818808a0882a1c20e101141f433013413055209009203e8604ac1160124102160ab00814e5b300306364004281233b702b622822060cedc41c10400410c12,
0x1142520ca2034880c2146ec09388830c3080568213a046fc1381020412850480011c900a0090235402012691005fe0980ae016700912f88804ed801c018a18a100d90216e5120810bf2810299dcb432b05d900a009013429b59842b588e042cc71c1106086100e6b686f6c72,
0x816c611b1052009220a0ca48e0031b81082001c9145039894295b8040039a29229206046c11456009210a0cd0c405b1846c1945028824c80da2af0004103c065d015429899823620a0710490450670626a10d8a09104910140963f8d946c01041018a56a002352cc50050c10400410410,
0x8e10509e834880c07b184ac477813c1381020408fbaa009013640280598030c71401832fb0c00a3850330341f6303d8c1d6367515b823023809a0ed41bb19822dadc50390203b8b5a8adc11804d604070758ec800185f1601058c0501ac7e0811b06de017781023c13810037e036f80ba13e0811b06de01778102067614b70408df8c58c081433b0a5b82046fc62c6040a]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done41 : page 41 cert41 = true := by decide +kernel
def cert46 : List ℕ := [
0x8a14106d101c44066222990127204081a8f03102588e0e433200219902075000962686220dc8849008e40e09048806b135313331787bc10d0ac019410440a6274626e62,
0x44307080c224a0d2200205093d4004464040d801471c70c303bc1381001047341300f5e040e10a17e58241440112084c851bb04a040869b1656229428231610142252dc20198e38220c2017631e31630200209630628220a302382302cce2292480500b202140160147065880936a814b7004045ec18c282042ec6040f666e70686a6c72,
0x11c20a155071101823620a401444941bc131f02363840411020276a68068a6006020a14225ac4534504220400500420204025ea41004be08148008029430c8049e11f814766202206088081cc5507111900088c85105000a0ad888193d040636a00a4816dcc5a14fe518214fc10540100140080ed0d90810202c8618a0880817f80400002001c3100414204003063018de9a6808380810d011b105048828c80c6732066e40830350a06204b1150c800c864101d4002070838406154208008204a860e10708082aa41201240950c8049048150e1070808a12a1800820802a1c20e101942543071a1420e0710510650823c30e372012386784281845c6cc10c408102054038d0a04105507508,
0x2285641d440791018c0d58cbc27680832f61801470c3038e964151cc100219b03032000b05d8c25623a41bb04a04076911e566049c800430616e1860634363382ec6e156c417630228c28230e101ae0cc21cadc30206e08830c308062a085f80d208a20248810ea0bb1d821c2fca04067774,
0x2214ee42a3884100d020258825628a01b1c2020880ec562b908014008076208d8d276a38038a3003016a14d8c4a0d6dc02082001c924d249039886b627f1a7e8a08440800a00840407b13331046c6c00c28c6051b81c51cc185039d989c188636268261286362002080fa1831b1241209431b11011407d0c]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done46 : page 46 cert46 = true := by decide +kernel
def cert51 : List ℕ := [
0x2384142da0f220300ac603b185aecb048025f009658e58e381c2049c441276203218618402cc76a00c70c00a58e08c08e581e20cac175c11821588e088024a01ad003b189630628221240058041e31e3163020020b33b7080036b0c58082e098006026d0258250241fb180ec61eb1b5902cc71257628030028e05ba5400a07904d001041b780a6a7724b882095cc30246a081077001080e3046bdb8c0720407,
0x8a17107d1020440608d882900591450610257a08fe4118820c208180d62106762680eba094030d01411b04515802c8628338222e246e41201021880b6310d8a051059065050258d89a823610a281c416440666626e08d882824416411419a189b0436282c41644050258fe36d1b004104060959801866b095b823821b4004240e,
0x8860e101c45541e440040a10406e0883051ba0206c2016285641142363840491021400e17430028e38230238e07062c441840442d98e38e140cc0d3031603832bf06b6e0020821962803002960a348810b07d04d10503482084281f2a346dc118102347430be2c049d04e040a671278885033be18e1801c018a100f6a6d7045e84b40071831870041c203999c5ada1bca770096090042d8e200a6e74,
0x11c20a185081101988136309da9e01e29c01c09a850823fd04a02178020d012c520872bd20d20920102989a0277a78879a7087018a1408b1b10caf0134075d04a018680a6210d8f47660062840042812e8c4a2b904801960101d89a82766bc43c065e010781029c1887083840715420800820568604acc00c12584adc51c800801b43470838406154a08808a056860e10708082ab41301340ad0c,
0x228624214408910180f630958b6806c70809220381ac6234ecc19b900086146dc0819818d4d2a50605ec020c60ca0516a30000200610600400630a08c083a06b18877b10657638e18e38220c201d651e08be002ca1ca2c020b180f6713c5410bf2c3de098024e01806b1b83301ec638418583e824880c06b1b4ac175811c1181021bdcc47624bf2002c049b0083c6031d8257620edc10217e3020484aec41db82042fc60409]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done51 : page 51 cert51 = true := by decide +kernel
def cert56 : List ℕ := [
0x110d5e35f10422990127204081a82081c11b105200c22ca0c6b3681883035042040681014c412b15520de826020384bd4a20097c142940140728629a29a24ac115c02001cd03189a02361850288308428336ec59e19f5180e028400a0042800744ed45005144004021428480490462020490114801c100210014010a0406590686368512506ac92c051a240c51a772097c25ea00a10028010a001ec4cc11b105048860650619d84af4130075c0408627450dd00834280ad8c4123200219902075001041046e6206045c05101338d8920906a38d88008203a861c6c41040351c6c4804901d43021609b07852b334034304f0330204d781007010b049938008c040f60756c2941c6c0400628518318304033725041c2c0408a2410d91210e07906c0500728295842c8610a1c0140f,
0x8e1050ce844880c215afc22784ae840470443840340763515896090034c00f24b11c11008590c2012d5200805ec011ba00b0082c000904438004140158e496638638a00c00a381661e6cc093a80049c051c71c181981ca2b06d800b00801d9c2962414402596396042fcb2c0e515c80500480da0edb20811200a05505d40840c0f90c0158c076370e772014024d0049e0538340b7d811c11081c01011fe840821012b00c60c0088041069cdba496a042cc6141181024eb61cb30469db840720409,
0x450d084688122203310a18104d08d8e10144408621ade96018016082f49240b623c59e6cc1398c1c44660882880818c4200bcf0868502884082484b136310812711848da104103014c424852b227c82310080d08180c6266626e6268626a627262,
0x8860e1020461422440040a3095ec30c10fcc30c71c11061011c70c3051d00e8534124c0000551010580040e10a962042c136c120e200a1048667f7044029640321861840344104d00a1c08f83cf00680ab20368020a30a08d6b7100e438c0816d2231e1009a800e03cc8250a480500590202382cd0d962095b60073850408ff0e0080733b7353a54680059001542341341f428666800333010215881dc202999c5add485684b50165408db82302056811bb005e7b413804de040b7c7b76,
0x11c20a1b5091101823620a401a46141825632a01b1c2028880e13b505003941400208b2852920cbf0604197e1061000e481c11b0451580348828358ad4110114d01d276a48048a4004020a1415b1b0030a318246e07147306140e0a58d89411051a772181d0102423610a281c41a411419a82760130010615802085284896c7f1b08d90010a03092c6c4e121b610624050a58d8ac19fd826030b834c040a08d832908112046c1145600ab2064d2c4be12f5005080140085000d1c20e1020550820020818a1831b107080832863620020814a1900920902a1c20e1019431433e3751b004104061c20e1018554824024818a1831b1041009431b1070808a14a1800820802a1c20e102143143071a1420e091069085081c2046c254504282888102801c68504083684a8404ed490091430dc00400ca1638d0a9070488348328410b1b24da06c810840c10c408103870811b0951410a0a22040e3428d0e091069045085c6162009e12f209180822840550d4a5a800956b314014308360082081e01858802784bc824600281141543700008f8000080046c04780e0070008a2040eecc10c19d9023800031b610624000704142104da108509a808d820a04694014682400060860cec811c00018db013b00070421062416]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done56 : page 56 cert56 = true := by decide +kernel
def cert61 : List ℕ := [
0x11437212a204c880c20820aad401819fb8a08e38220c10639638e002e95b20eae6080190d8281900058965960905050be28a200cd05e7428df82702040811b05d017f82602b8049c02e41599123760940810d2ccf1bf8041d2d8119980040c80031a0a7740810b04db048388029c19caf60d264b50236e00c00a02e8589e046f8260ab803c038079c039d1cd98c19ba800cae819b80a080dc0b14781544342812423416440a6b3bdb044bb18b1001ca1c0100d796a6c7b78,
0x142b980215cc301a820812c488b300225980042e0400314504404514126250bd6a0eace7624f08fc8400a00428007b1353100bfc00d00bcf2603c055d0114318ae96a00a20218818221220207313811b50246e0851bd20920103189b989c1899988c2a19889738380507404096268627a627262,
0x11c20a1cd09910184495d8337110101b08048a1a905508d8e10164408f9584acc10810c702025631a41bf04e040707d8c2562da81bb04a04070758c07634d5a00048c0404b650721c61c2035412952236e08c0811e0851b05de013781023e5612b30420431c086707d8c31700031ba1ca2c020b18718b18106d13d8cc12336e401c8101dddb969612b06d7046047044016500c68742a584eec1021609b408100eb1b87cac2566084384081012b07de04f04085846f02050cec01611be09c09e03e8484ac1f7813c1021611bc081560945870bf28b28102ac128b0e17e516502055825161c2fca2ca040a,
0x22874427440a1101823620a401c469418448de81271188208180a622af85ed430ebea0880810b91410840810097a984012f8305300301250c6a6229dc0208fe4118085c18301611b065140a20e218a0cd0c4e04bd8708045117918480400480080a2a390082a12f510814de82861b4004240c72621414b3ca84f0f78202082ae01811b0a5141220e220333312a08582a84882e880c220460060a146c1570041c140a7a6276e00542501634080ea0701ea18dcc49b730ea660870750008,
0x8860e102446d426440040a03d8c25637a01b1c202c880ee5920071ba18a28024b1c703907648b11c0959861812f7044182184042ca0400412ca0c904824285f940801ec762b50060053c07690bd8dc11e576081d8101c2d6331ce08134018d2810005d085826d025825028cee7852b120e2012cf0416e581ac7b7140e438c08a30a08c3840701ec6621fd0004ae4073020ee00838c3840781ac6cce8ec17b181ac6ded4d962b11c110e100778695f8c08e0810b04d6040a695f8c08e0810b04d6040a]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done61 : page 61 cert61 = true := by decide +kernel
def cert66 : List ℕ := [
0x4708287942844066204d8c276a0a007282800491950a51589a094040d00ec42047dd2a03c085f00041091e03188136328d8328a0510491019a18945610b401a01403b1026c613b342801c08a2b00490d50a6a6290eb7a41a4023812f7048244244043e7613b3003142002140a04d8c73a08d8208ad07038824e814a2bb0206c130101d89d2a005050832800b212a0a214c4f813b342801c0ea2818412540a74621c20e102455082002081ba183841c2030aad04c04d037431e362282200baf1b10010405d0c4045044150e1070810a1ba1900920902a1c20e101d437430708384051543841c202286e86482346f48248040851dc96c4766006284004281631b42dd837b7063635b40450442c10400411c13,
0x450f48528815220311bd40086640c0d8014101b86181a8a7710bea63300381900048913b3002045e4082246dc20c2040f11ab6e100cc081b8220c30c201a224adc21f80d4b20030018190006b56c44184041258c6dc71c30c0d116b66bf0a79020873b09598210e10207b4f813b34036001140160bbe02685a06ec62ca04928904a2c60355fe96f0a1b072b00c0082086082000f6c30c257b040920042812b100f18f18b1811c118176711876f84fd81169612bb0810c108103da9b5cd9848678cfc401656400600430006b8b5bab43789e098242e8e300880707a,
0x40b6308d882900791c506143a20ba11b1c20308810c5e0d8f851b1c2020881011b04515803c8a2830804f3c270a82160c20820a3c05b16877bd0a56239838241a201811b065140a20f21ca0c2042c2941944141220b210c4d821b140e20f210a0a04b1b12844f60039dc0207520900624403823614a282441e640670626608d88282c41e421419d989a2018d8ad012410605200618140c6a626e021846c104c50c0401b150030e81804b184acc00c54584adc11c30da002120700e64acc10c091b840b0140b,
0x4708287f42a44069258810bb1c1106100901d8e496a0010ba180147024c5dd9812750009380a38e3870330380763925846d811c1100694025a8076351d5e19f50461c60390e3020615ac2760b222b800b008013580b6810c33403812783cb00b344122940960329026e0cf24b50236e00c00a0368488a821602f04d10d0ae01641042e4a165611b718728904a040cd0e17671a09c026f02050aec603b18aac6dcd608a2054802827417506107044432496a034a811b704604097631eb6a00c30c00a38e58e381ceefea0ccd411676e103076040a3049d5b920720407,
0x8a2010ad102c4406620958f2806c7080c2203b104ac714836384041101d88236349da960162940140aa85042c6c419b1c4ed4700714600603d42831636290c9ec002275020f200c490488073137386e8828d01421636266621c20c2c29418440662702bdc865b09de8e20e68c20c081a18b1856dd046f4b20b01544374414281ad8c4e8c431b107080a32863620020819a1871b134130d471b1001040ad0c18d88a0884a18d883840450cd0c38d8920906a38d88808a056860c6c4d04c250c6c4804903343070813b1058328a0550411024276a38038a28ec2360aac00c681a38409d882c194502a820881213bd1c41cd147611b0456106040d6031f400c4821d6ec12cc1c10400411cc0490584b6400a08a0044842044821ba0040437a2005120b8a6c001c0c7d8a3800035b010624a10a2461001417]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done66 : page 66 cert66 = true := by decide +kernel
def cert71 : List ℕ := [
0x8860e102847942a440040a11316204aec11fb8220c31430c201e2383840511a5340036800c2a0020708b3b12c05db048012600a3c0602da03f04d00f3800008a2614002088ded2d6a00c70c00a58e08c08e5820d6d52008076c051ba00b0083c0009044012401051a5b9a04085826f826050ba38c02827634bd0d58093602ce82702064834b08dd0e5167165120945940820cee521d2ec115846c80500480fa16259614adc7067f609050c30c5100828a9f1c7a82099cc0e4041d8102d42479844b104323902003076040d667401df832b1413208a20248812f063b32c4adf842b50060052c0c797d73777f7a,
0x23841442a162203046c41480408f283082af00c5cd8abc2fea8b50c01000c5120620884ed41400e505000a238a140db184bd4e20097c1c29c01c0b286032c6c5a6b304861233044144040a33d8d3f091d046f4800801142db9881b63097a9c1a097820f0a7107018a180cb1e4ed450051440040294284104135d80600596382306046c1164d24d001508d8528a09108104506515e826026812a0ec42db191f1b30d98218810204bd3128af4130095c040750df0083c680ad013b342801c0ea2818414411429a9437c030f0a02832c6c496320053190807500081c20e102855082002081ea1812b3003049612b7247300300b50d1c20e1018550e1070808a1ea183841c2020aa1c20e101943d4320302d7282576096690680bb8518182000820802a1c20e102943d43071a1420e0b10810a508a30a04f0000637c020f00aa001e0820801e08c0c6f8085e10604f00401d44054038d001c2142d41c71a1408a382c420419420003c128c2813c00018df0083c02a88112c517019804ec01520248080086064160901605ace17239a01a5840b0240d1a7b9a086d80102a7b1a086dc814114101a7b9a086d88102a7b1a086dc01491410,
0x4510c85a8817220308403704418495d03036100b143f20ca11b1c2034881064be2012cf2c120e28049a38803c4b341301757411b1c0026800832002082823f6144adb8204aec62c61c6040f6b1067620a0ad04d10504c820851dac776a30a08b2b7083087181039a441ad81bc67f6094096090044c01a200bcf0868503485483084b833fb048067f0096596796581c200b6b04963f89e2c6c420433c0df3000616093e018082fca02d9cad628f1aff8e78e08850c00e00c50808b73536bb331828f105d022f42598e38220c20238e083895ae821d826c00580b3601005b8343a6814bf00c045e2ac059d04e040d7382727c,
0x22256e44b3884200d0202588c01617020018b2b5044045140e6251f172212c4be12f50050801400850010629031673b556018016022c9a0631127c67e4352d00140104108104080f6242b980215cc301a8b03102589a189c188c12133a36a0880810c4d4c4e951a001c4006d0b50650a50a6266626e627a621015449450b04106104908626c627662,
0x11c20a22d0b910180f63095906806c7080d220381ac6287a4114a3638404910224247d0e5043f904a2c61c62ca041003d8e496e0830bb18101e41a991a3760940811a042ece3410a1609bc081426f1201a5d0058051c5009347100786ec698b2adb8204aec62c61c6040c7110a176352c471c31c704418403ac08ff120811fe2c020405d8c06b38873b095d02580bb6090024c01832b1c20a0ad04d10504c820853a3848205c802821423502103056430056301d8ec56e08c08e02683b586ec6e08c38f2bb080ec081300d562b704601358101dba496e0830bb18101c0d631c2046c2f45056834881078a760dbc09a1ed04e017680c1c20e10036282f41b42b424c10832296e29acc1100e4081878a760dbc09a1ed04e017680c]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done71 : page 71 cert71 = true := by decide +kernel
def cert76 : List ℕ := [
0x2288c42f440c1101823620a40224814184101c82310246f0081c0c05b13802c2f08007249048049240e08d8228ac022461419c00a16083000e14ae4120124d03989a82360ca28144224494184127e825052b830c30830a03589a023610a281c422431419b1880b6308d8528a0910890650610503a82a88e86160820c209214c405b1846c3145058844880cccc428f0368868503085a83888148056d07411b80502a834820a1a063c313f4031b14a02c830c1a4008306818f4c4e004308dc0e68e0200d8a00184154300963f8dfc6c8360082080f92b0d5a04000242d01000084040e,
0x22183840b12150b91001029c7013425625b11040c131d015bb024e220c30c202382c38402580208e0e101847941a440d05d8c2563fa41b1c2024880e0ab1a72d00066602045b183902077080c09d8c25637ac1bb04a04070958da6c1b5f864f0958085880cad801ce1c010110558cc2245c1228080ea00288468a0bd0690e6c12891405930126412808d0ad89021660808e2940960c3382ec613b182ac6dae6a0eadc01028d90e14fe871850461c60412667719d84ac708282b41244086b75686f59d84aec12805da04080958fcc00385824f8061e5014e4f854b0add8251e042c1368f281030a9615bb04a3c085826d1e50206152c2b760947810b04da3ca040c,
0x11c20a2450c11019885110836846c7080e220404ed41400e505000b23ea1408b1b10dec91f784d6a6832b0457008007340e626a30d8a051059065050458d8b4117d000cac1074c24c34028d200f625410b04506104d102160ea0a220504ecd0a0070228ac01644d4281163620058d89d02766852038194502082c862850c6c7f3b49d98018a10010a050c2c6c409b18e18d8a0651c0e20b2204343128b3b9209080e849008e40e09048808b14004ecd0a40704a8a0710591029d9887083840b15420800820868660268260a870838408510d0c98d88a088036cc6c4004101b430708384041543841c203a886860e10708142a9411011410d0c1c20e1024554824024821a183841c2030aa1c20e10154434302572402482342f48040af4d996c4766006284004281677bb133627b70ef762022822160c6c400411c13,
0x11449218a2064880c20090b608004e95982102186072b1dc537b1ccc0120640012a312582108066dc203048124008d1852c9185240280241c1358020960e1010471403638404910384485826f8261c6011a0f4e891bf04e04086b615880dcb24028024b0206e0648ac4d62396042dc32c7044284039a74006160d3c01a2af04e04f01743bc08582689ac0104f28324120d28f2812c128156871117b621dadc19db820331c704418403e4e2ce08f72142dca24128f28103d9dc9d5eb62ff2a788010b3b60860800c008200117a766610a8e220d3b20806c2012a82160da1720ea203c8810a227cb1ea08457103903076040b807f708be049284bec7011f04d900a0093c106f6a6c6e837e,
0x22047fe76800628600840406046c41480489128304ac8d4036384071101d8be9654b09b98818220a001412f01dc012f805282800411a50bfa5952c426a282108101293b5340345300301a50ab1582ab00480300e11b065140a212228a0d62b700800701541d88c3a998ad76838070740409d0db1030a02963c3a6060648c04bd812412050c059504a003243302040241c62b30b04495822e1a41a60206066c441d1e820b1b5005240b76626a18da003b1c6850328e091041902c8d667b72548031a21a047c105c120104189985056e54011b061a34a200590750c6e49d9ad20d01570830102827e808a6952b90c19fa822022821181025a1b600634057462b528018583882a800920ca0821411b08523020408d8228a07107d1031c18a2f649f1a7a822320011190a20a001a31b107080c3286362002081ea1831b10708083286362402481ea1831b1241209431b1070808a1ea1831b1041009431b107080ca1ea18b8c744013c25e403a980c228407d0d5c63a2009e12f201d4c04115203e86c063a2009e12f201d4c80502283e868063a2009e12f201d4c00503283e868e7424f097838806c5000820ca1412f51880a760c254f81850436c00c681e15b7411b9050288e075148060450c097a8c4053b0612a7c0c2821b6006340f]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done76 : page 76 cert76 = true := by decide +kernel
def cert81 : List ℕ := [
0x8e10512e864880ca6b610108bee0880c6d8a186100e01d8fe56d2b30420431c080158c1f630958fea06fc138101daea96220c20238e18e042ec71c0e5b5a02049c440a9641021b218618403c6f615f124225f90016024d8041e301e03b1bf6d00024602028b58390e30e101ad00fb184ac177813c10a160dbc0814e8cff2b69598210e10204373528afc13813c0ad077019d8cc12f96e581c8101df5c5457e09c056f020380ac6123800091810286eca2c602dd2a00506483e800e217a0d215040fb1f822c2c1378101a1a0ca8680053ba0a860204077080b,
0x1144c219a2068880cc4a07ad6f7208bdc02081082001c9145045885110826946c7080a2204310888f1bf88c61000e0c2d491c020c18116210a160ea0aa20a06104908623005a5c085f31419dc8a48a08808a2822c4dcc463365d990c410606a084080d0203189c188c14133e36808a0880814c404f0c500fba543801c002885882486313d3133313a31002f4d411f55c0811f07104103c0650d6268626a6282627862,
0x443070818248a19220020508d3bb0a8e22040361009144920ea11b1c203c8810c2b11d896036d82400b3005083371108b5980c8101b080529a01c01a2810b05da0c701248134018045a04001b68183578881dad801c00836c50c308070873b710be67b60051c50061820190c2023061601028401a49801e21030e00c4040808a05024a34d409a602c9024801008a27ba0457a1022b09d800b008055a5b8408586683e88282e41c421418953236e08c0810e0eedcb2400a5623fa28024b0206e07a27c4406f652b01c018a18e18a100f091c00046f8091810186eca2c60359d40229611241b700600501f42dd64a111720cedc60416e512094081cdae6e3dac450a9ea08c086dc61c203599de501803e824b8469a05c9a101644055091404126b70687976816c7b747e,
0x4708289d434440608d882900992450692589269208c61060c0584ed41400e505000c244a1412b23520d8e1014440708d8228ac026471419456202289c058f00ec415b195edd0d3f0b0114237a5005014a1814b1c4ed49009148008059428419585ae826042b1341280a1a03423610a281c426441419a027668500381145600c22ca14a2b0b5e000450380710d8a0910990a5052a587ed412a572081d0102589ba8412766845f449421402285852c6c5f2b095a8221a202047c6e2364204080c2047dad7000e0c2d491c020c180e1ce82360822b41c1421819429db80adf0e823600a075051061e140cf9584ad4110114d021882b6390dd1851202be3115ae8034c34028d021608b869007010c2360c262860200d8a041081d033f164282373045ea00a10028010a00203841c2060aa1040041049430e3620e1010751c6c40041039430708384081543841c2022892860e10708142aa41201241250cf8dfc6d8360082080f00920902a1c20e1029449430708384041543841c2042892861c6c41040351c6c41c20228728600208200a87083840c51250c1c68508383442643142025616a03b1c2042c3141444091400e342830427435421ab6a48048a086e00200850b1c68548383442642942054038d0a0a109d0d50823e36e1b304310204091408238d0a08109d0d50809585a80ec70810b0c5051102471a1468706884c83284042c214107514acc14002a98203a8604acc00c75584adc11c50da00212070dafc08582689e009c5000a20070450c19d8a0ad820c40cd867629b02a8820020808a2233b1415b1041002e33b14002a8e1070808114468b560874f05120dd005008a1740032fb413b52c041117d80ab4214681e31b428928b451bc2c92c051a240e,
0x1144f21aa206c880c07b184ac974036384079101d877c40200bec120154024c0183db110093a023a2cc101b89033031cb0ed623ff2400217c5004960681ec6a1a00124004550a360fbc02ef01806b1b508202ca824000809b2246ec02802411d5008051a4c337917ced680895f61801470a0660707ec672b71811c11e1763020507ac6d882b02005d806574016034d80401ace21b7024f20051be024e049659606f8a8d0098004505d305f809a17e10ff003c11ff1e018794794073964802cac47f4500496040dc0d04db432b0cd34002c800aa17a14f2cc07b18e1061619a0f22033735ba81ec61eb1bebd1d2f013c130185d00938053dc858bb0080c9e30b728904a040d80704a9dd840760407704a9dd840760407]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done81 : page 81 cert81 = true := by decide +kernel
def cert86 : List ℕ := [
0x163b98031dcc501a820812c42215c8301a180300c0681014c426845f0a7e82518042c1070c280d6221d830f0200bcf09c0a041071e0318ac201b1a37a0980810c4ccb310435988042e051030656a0882880824c560010b071c00b0a57a09809a0328731343136311978b1b583a9851b500400301943189c98ac01256163801a01801605286317ced4906962135141084080b6266627c6270627e626a626e627862,
0x23841451a1b220308abf3b7888052d8014714018a18a101101d8c429f8d6e8024b240041747100680ac724b73c900a0093c72c0bd35b814b7181146141187080d0158dac408fba5400a0bd3c002c864828860839b495d02580db609002cc01875b05de04d02176024e82702060853b04df0217679e0987147180700ac72046dc091c82246fca2ca040c31705c902042800d216a684003741e438056370925c9c39439c48250205b3962c5097e81179e900a01268024f0394199a8245adc203903076040b6a6d09d29fca90429f854d80500580401c37b180ec636b1b8bb1e2c616c594092042dca24128f281041e9a3c3ca8414781044240ba40bf013436496e79201401278e5816e615b120a2011c56e59658e381b10e8e1b7c69ee1012340028dd012301071870811304cedb980720407,
0x1145221ba2070880c11b105201424ca0c289c41f42363840811021881b6309780ee0097c02941400248f2858844f3c27030b041051e0258b41127620b045c34c040908d8328a0510a11850670f37200c217c236a20a40e0904884900826c40db184bc0766825e0822941500248a2858802f3c21a141021a20f212c529d0c2c1c41542041744061102823618504885086283182f480f14ac4b0f5826008b006fcec041450051440040314301b6309780ecd04bc184528281041242942da989c02361ca2834428440666627450d8a041049055050658d89a14362818412740576626c50d8a0810495015c989bee62dccc1160ea0010f1b1241200b578d88008205a863c6c4104002d5e3624024816a18c26ec050c0624b01490430491400c60c085d80182c026ec8385c871b20c70c02c0858228160815afc08598078c79801878c4871b12410c90500f0b5721c6c490432463cc00c3c63c00c00c16,
0x8860e103449d436440040a1159861d3c6d680874f081b0028e38e18608ba01d11e83c9800010a2038b00081c2346fc093890514510050a25905528d8e101644081200e90af822d0a08fc4f3403803491804d000d0558b686b11c04d7044386007006384041b1ac411f9e115042c1641e41442641f9922376094081008a18f624e144009763800b45e50c02e8248824d3e14acd00092002283e802fc06d0bf38b5049479c09a716504026d0468270201e51e5034d0e3a03ca8ef4156034e8270205ba338861920147147082853f0a7d0049638619639638a103459b1b788a122dc40a76c0010ba1c0100f3bdb84382ab50246a0891bb18718103dec4b664bd0558093a09c02ef02063a54680089002143741f433429c3ed9a5c450a86a085077080b667a7c7e114055908b615204031b11783c9825025809a8093fa12d8d6a044a851b7046040a6f6a7377708780,
0x11c20a2a50e110198825650a01b1c2040880e13b5050039414003492a8549a5802c6f0830c00b349240e62095922a06c708082203a4ed4f00f14e00e07d42a4595d80600580aa20b901142ca360ca281441a431419a98a4112f7a1caf4103c0204b1086c793b51c01c5180181350a1058d277a78879a7087024a1427d6c8b61373049ea081c0508014008500116250cfe039a11fd08065fa3804184003920904ecd0a4070328a0410691250a11d2a08583a82a9e06510504082c86310e10a760ca30b0550411021887363f9dc4ecc00c508008502a018be56d2b114108808086210d8e2f7a046c471073410db0831206ba3138b5b403a90382412181d092010382b6e82372780780ca21be01478d035b827668500382945048834a814f4c43841c2068aa104004104f43063620e101c650c6c400410474302566006092c256e68e0a001043f436e362282200fb71b10010407d0c4045044150e1070818a27a1831b107080c32863622022823a19802a85ae504aec1005f00e05d15402082a87e0268260a87083840a513d0c18d883840419431b13013411d0c1c20e101c550e107080ca27a1838408d8728a0d50811020276a78078a186f80380b50b38dc1c69c1af34f01c78d03070838400d8a0e50850d5091c2046c394506a840881071b40077c1af04f018780550b00dca74a80004002360d2002c8e007000ea2233b0a58e1023610a281d410440aa0237280c0d5085011b069075c00a019441376a1b05509da8e00e28c00c681b4046e52181aa30a02360d20cb8214022880cec29638408d8428a07504110298018518c2a37038a39830a070011b9582a1c00e002360d208a0b3801a08505dba00e0e774000080046f8028d00c00d051029df021b018d1041029df021bd1801090485b7c1cee890080008df033b010a24a1001413]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done86 : page 86 cert86 = true := by decide +kernel
def cert91 : List ℕ := [
0x45154872881d22037cac256238221c2010ce7718fee833005819000482ec612b26d20d8e101644070558fe5612bf1001c010086c2e5d96090153e012c215d830370342f6305d8c2d6369b270dadd093c23e0fba01c01a03686b9b459e6807022f034f2cf061609be781e35b35c036f078056281e4114404910340165b80a5aa0005e780041140920bbc0702ac6ceec17b1d82446fca2ca04080b58c2d64086d51e22b100318137a014720c10400461c604167966103a44f8dd06cc108102451e08510d0a0790dd0891029b9ac7083841158a08d00582e83e8502ac706de33b695d82500db40810f8ee44b12dcac0008582cf806009b40643c12cec29760811b05da01368102967614bb0408d82ed009b40814b3b0a5d82046c176804da040a,
0x102d8c23620a402a4a141944cdb800cdc0708562039145031880b6308d8228ac02a48141b42adf801603c205822e9a05b1016c611b065140a215234a0cd4c4c1bd20d3012cc2c130d200d08d8428a0710a9145060258d880b6308d8528a0910a90e5061065ed5b8007245247008308306041880b6308d8628a0b10a9085066e627408d8728a0d10a99019d989985056e54011b081a34a200710950c01d82a8cac506882e880c2204b13c7031b15a0206100df0083c02a85b4314240e82360c229407d08100dc00400ea1ad8c4e404308d820b9a38080362a00810550c0258fe37f1ba0d80208203d52cc00c155b4adc11c4004240d,
0x8e10515e874880c2180dc11061a774140d8402c514c842846c7081122043854fb0480a9f0096086ecb2c71c0f0158c408f9cef803406dd00e01e700c12237608bd011980e001036100c5158809a20a0c904107475881cc6bda812b30830246a08c38c0821e04bcf086825e0822002c902ef809a1b24bf28124e24128f180b495b0238e38220c342e8618403827740804e097f8c116716024d903826001965025825034a11ff851eb612bf1811c11804d6040f6efc59055b40070041c10390e101b24b73cb04838804b3c0b715158669a001340041070158d9dc0979dec817e58241431440259607d894bd0008582cf006809a14f86333cafe63854bb1cb1c11061011c7045b5ce4103a401416a17a8108183721802b180ec620d6c81609be79679e09871806a8ac506482288092203b5a8005e88bd8e06be0e2e0980060468c6c4b04a04da1e66d612b09d20db0238220112805b542c817b3478d7c53832b9012641281035c1d9433fb0635ed4091a82089c8083b0207362cc204304cb5b8a072040b,
0x8a2c10ed103c440662509de81b8087ea28a49208c40c09248a2826c4a54ee412f84be076a10028010a001cc422afe41184a5c10080d08208180e6234d9cac276e010028c0038aa412012404511621067620a0e506510506882c853118963319eef070120e80812c4dcc4d0c4d8c44a711c4b7b824042b103c8805b139313531383133312a0858428708468812220431019c4f0a9fe081881608b8053142313a08d82a80bcf02e882821418440b628a6286627a62,
0x8860e10384a943a440040a03d8c25655a01b1c2044880f62b12c120069801fe9654b11c11008590c201421d6c418582ef826009380501ec62180d33803528410077c38b8197400f800920f20822806b1b5d8ac1b6002c0200703d8cc967a000a9dc0e6041dc0107187080f69105b8459d2b114a14118b080d11d8c0f631158db1c045e61825f6081240085021763020052b800b0083c60619ec562582400d3003b7353a01ec6a562d40e60ccd41040ec081406b1b33d38d8ae402802406d0780751e5b82ec415b8230e3020508ac620368928636281e41642241842ac572034c8250203852fcd00e00d3c50dd9e59606c6c6552d822d88ac125011c1100594032086761eb704a8dd8c38c081433b0f5b82546ec61c6040a]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done91 : page 91 cert91 = true := by decide +kernel
def cert96 : List ℕ := [
0x2384145aa1e2203046c414805895283412e060411fc823010b8306030276a0a007282800712850a145220ba51b1c2030881012f01dc012f805282800512250bfe5c72c526d03114504210202d88d172152e4103a025711c091b82041e4403caf6e869f86808a11bd300301050c1023612a02f3c21a140c21020b216c4e849e13f04d10b1a145810419414440d8102ad886c1c4a9e8412046c1164024903e556a00a45ae4127847e42005002140040a3612a282041c44066808d8528a0910b11050622fd806065fc3002c10de8103903588837a4035ba00d30d00a34c01170d2011097a88412af41470da00212063d310cac708283941944141a20b21411b0e5141a216208a0c20bbc0327b62ef0dfcb2d4300400314881882213b009800830a061071105091ed8fe3791b200214061e58d89b827726008384825b09d9ad20d01970c305045c189d2a00507884a801121ca1021413b00d8208a5043628204302a853504ecd0a0070528a0910710450a8094e82360826686040806c5001320ea1ba40b4ba00017e80502b0045803589b06400e832180ea00103841c2070aa1040041055430708384041543841c20528aa8640248240a87083840c51550c1c20e1020550e107080ca2aa183841c2030aa1c20e10214554307083840c15520900920aa860e10708142a87083840451550c0041040150e107081ca2aa1838d0a1070788588728471e8c38d8a00155c302f780950c59d81008bf480d08be0d200200450e1500e34283042d43d42071a1408a383c42c429423eb6b5b20420e3660862040819400584606362821411660405502807510140c238d0a0810b50f508,
0x228b643d440f910194f6e0020824b24d8815b50470476418e58e0883080b3e2c86c398200c7361606400162582110053ec204be0ba16b40808fc8050a88b2c1200498066ab680848f7044069611b6186082086101113cf3c130e1216093c718060a27904548d8e10124408104be7849412b140d200b0490590410cd0967468df82702043582080668e29001601039229820201269801e0182920b0d820f3538349d2f8106160bbe098024e01402f7401a0179e069001942341741f43240a5d804022fa1ca2411217e5020792fd401875f8c0d8014101b8903303405e0ca800382b7402cba83408d30c3c002483c82089afed000a8602066b183904077080cf9598ac80939820042c2d820800359c434fd824054ba38081d0c51451007a4af81005fe0980ae01e700b75938585d0e24ae4e241281031b4f300b21620922006c80cd340034800caa081ba22f8cc207c89f1bc0d98210204bb8846f19f8982ae00f00e032700d86787a68747d816c6e7f7684,
0x446bdc8d87108601a0404b10a2c108d08d8e1024440862095952906c7080c2203b1162d2f6e0010b04180073490480493410626c620cd8e276a58058a500503aa14e0c4620b8b8193e15f40c29da82042e44040f62102161ea12a20a0e108908621c2146c25450428308810c4e8c460c099f1b40da8220204b1066c713bd2c42cd284280a50a7e627662666219d84ac708283941844086210ef626811b9025fa0940ac010680e6268620cd8c636851251e92378592580a34481d18c510c4f8c471b107080a3a8e3620020823a1871b114110d471b1070808a23a1871b134130d471b12012411d0c,
0x2384145da1f220369ac471c704418085d0c3080680ec765b500185d0c00a38e08c08e381e2562dc4019830370440406c20180fb184aca35036384049101c2763095936b06fc138101c2563925846e812c1200b98025a8409388844ec820af62049c440256410430c3080a18e280318ef61801472e0660683ec71072024680012301015dc41c87187080f0758da027631a5846a0afc13807de04090958e4091c821dac437e089d8083d020633bb0e1070824b18d836802c134174281d631414b3ca841478194406908d0590c5158e1070809a1ba0ee63fb198277edce0390203c1ba28ac708283741244076b70f95e4acc108708102045cd8852b085b96582414314401d01f2bc9598210218e043d03ec612b1bfc5a914b30ea6a08607604093ad86e8cac337813c138102863635b19586ef827027819a1475b0dd195866f027827020578271e2c2c1378f38102bc138f161609bc79c0815e09c78b0b04de3ce040a,
0x1145e21fa2080880c11b1052017258a0c12b2d500d8e102444076272676a20a0ccdc1040f0081611b04515805c922833901afe0327c0e0904830bd209201041276a0a007282800412450a6c08d8328a0510b91e5067093f83877b095e900920830b0458040f6202d8c23610a281c42e4614188fe230d4b800900105c183018c425b1b002dbf40ad88e193e070636c00c681eecc4e021b1416217218a0a04b1b12bbd6fec0124080752090062440382361ca283442e419418af61a264bb0237a018016062859c6e001d846c2145038820e8130011b105141e217220333310e106161ea1222035015ba1d046c184502a840820d00ea18fcc425b1b0030a318646e07147306140e8a626a9431bc34c0204036282841e540b11d892dd2a00504882a8009210a08218c4e804308dc1602ad8080362800810750c0258c63620e1020650c6c400410514306362482412863620e101945143025660064b2c256e08e386d0010903863620e1018650c6c480490514306362082012863620e1021451431718e8802784bc80953020450814a1b018e8802784bc8095320140ca14a1a54bc2daa2e2b680081800822820801820b8c744013c25e404a980c22a40a50d00c744013c25e404a9800a0850a50d]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
theorem done96 : page 96 cert96 = true := by decide +kernel
theorem complete (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ 100) : ∃ c, audit m c = true := by
  by_cases h1 : m < 6
  · exact page_spec m 1 cert1 done1 (by omega) (by change m < 6; omega)
  by_cases h6 : m < 11
  · exact page_spec m 6 cert6 done6 (by omega) (by change m < 11; omega)
  by_cases h11 : m < 16
  · exact page_spec m 11 cert11 done11 (by omega) (by change m < 16; omega)
  by_cases h16 : m < 21
  · exact page_spec m 16 cert16 done16 (by omega) (by change m < 21; omega)
  by_cases h21 : m < 26
  · exact page_spec m 21 cert21 done21 (by omega) (by change m < 26; omega)
  by_cases h26 : m < 31
  · exact page_spec m 26 cert26 done26 (by omega) (by change m < 31; omega)
  by_cases h31 : m < 36
  · exact page_spec m 31 cert31 done31 (by omega) (by change m < 36; omega)
  by_cases h36 : m < 41
  · exact page_spec m 36 cert36 done36 (by omega) (by change m < 41; omega)
  by_cases h41 : m < 46
  · exact page_spec m 41 cert41 done41 (by omega) (by change m < 46; omega)
  by_cases h46 : m < 51
  · exact page_spec m 46 cert46 done46 (by omega) (by change m < 51; omega)
  by_cases h51 : m < 56
  · exact page_spec m 51 cert51 done51 (by omega) (by change m < 56; omega)
  by_cases h56 : m < 61
  · exact page_spec m 56 cert56 done56 (by omega) (by change m < 61; omega)
  by_cases h61 : m < 66
  · exact page_spec m 61 cert61 done61 (by omega) (by change m < 66; omega)
  by_cases h66 : m < 71
  · exact page_spec m 66 cert66 done66 (by omega) (by change m < 71; omega)
  by_cases h71 : m < 76
  · exact page_spec m 71 cert71 done71 (by omega) (by change m < 76; omega)
  by_cases h76 : m < 81
  · exact page_spec m 76 cert76 done76 (by omega) (by change m < 81; omega)
  by_cases h81 : m < 86
  · exact page_spec m 81 cert81 done81 (by omega) (by change m < 86; omega)
  by_cases h86 : m < 91
  · exact page_spec m 86 cert86 done86 (by omega) (by change m < 91; omega)
  by_cases h91 : m < 96
  · exact page_spec m 91 cert91 done91 (by omega) (by change m < 96; omega)
  by_cases h96 : m < 101
  · exact page_spec m 96 cert96 done96 (by omega) (by change m < 101; omega)
  omega

theorem solvePair {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (s : Steps R) (t : Steps T) (hc : H.Connected)
    (h₁ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ u ∈ T))
    (h₂ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ 2*u ∈ T))
    (h₃ : ∀ u : ZMod m, IsUnit u → ¬ (2*u ∈ R ∧ u ∈ T))
    (hm : m ≤ 100) : Goal H := by
  obtain ⟨a,b,h,ap,al,bp,bl,hd,hg,hmin⟩ := choosePair s t
  have hcop := h.coprime s t hd hr ht hs hc
  have hvalid : valid m a b = true := by
    simp only [valid, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hg,hcop⟩,?_⟩
    by_cases ha : a = 1
    · subst a
      obtain ⟨u,hu,hu'⟩ := h
      simp only [Nat.cast_one,mul_one] at hu'
      have hb : 2 < b := by
        by_contra! hle
        interval_cases b
        · simp only [Nat.cast_one,mul_one] at hu'
          exact h₁ u hu (hu'.elim id And.symm)
        · simp only [Nat.cast_ofNat,mul_comm u] at hu'
          exact hu'.elim (h₂ u hu) (fun e => h₃ u hu e.symm)
      have hm' : 2*b+1 ≠ m := by
        intro he
        have huB : (2:ZMod m)*b = -1 := by
          apply eq_neg_of_add_eq_zero_left
          exact_mod_cast (show ((2*b+1:ℕ) : ZMod m) = 0 by rw [he,ZMod.natCast_self])
        have hbU : IsUnit (u*b) := hu.mul (isUnit_of_mul_isUnit_right
          (show IsUnit ((2:ZMod m)*b) by rw [huB]; simp))
        have e : 2 * (u*b) = -u := by rw [mul_left_comm, huB, mul_neg_one]
        rcases hu' with ⟨hR,hT⟩|⟨hT,hR⟩
        · exact h₃ _ hbU ⟨e.symm ▸ (s.neg u).mp hR,hT⟩
        · exact h₂ _ hbU ⟨hR,e.symm ▸ (t.neg u).mp hT⟩
      simp [hb.not_ge,hm']
    · simp [ha]
  obtain ⟨C,hC⟩ := complete m (by omega) hm
  have hgrid : grid m ((m-1)/2) C ≠ 0 := by
    rw [audit, beq_iff_eq] at hC
    rw [hC]; decide
  have hres := grid_spec m a b _ C ap bp (by omega) hd (by omega) hvalid hgrid
  obtain ⟨k,code,hk,hok⟩ := hres.resolve_right (h.noSmallerInverse s t hmin)
  have go (i j : ZMod m → ZMod m × Fin 2) (hi : Rim H i a) (hj : Rim H j b)
      (hsp : ∀ z, H.Adj (i z) (j z)) (hall : Together i j) : Goal H := by
    refine sound (by omega) (by simp [ZMod.card,Nat.mul_comm]) (i ((0:ℕ):ZMod m))
      k code 0 a b 0 0 0 i j ⟨ap,by omega⟩ ⟨bp,by omega⟩ hi hj hsp hall
      (by simp [hk]) .nil rfl [] [] rfl ?_ ?_ ?_ ?_ ?_ ?_ hok <;> simp
  obtain ⟨u,hu,hh⟩ := h
  let i := fun z : ZMod m => (u*z, (0:Fin 2))
  let j := fun z : ZMod m => (u*z+c,(1:Fin 2))
  have hsp : ∀ z, H.Adj (i z) (j z) := by intro z; exact (hs _ _).mpr (by simp)
  have hall : Together i j := by
    rintro ⟨x,d⟩
    obtain ⟨w,hw⟩ := hu
    fin_cases d
    · exact .inl ⟨↑w⁻¹*x, by simp [i, ← hw, ← mul_assoc]⟩
    · exact .inr ⟨↑w⁻¹*(x-c), by simp [j, ← hw, ← mul_assoc]⟩
  have hi (l : ℕ) (hl : u*l ∈ R) : Rim H i l := by
    intro z; exact (hr _ _).mpr (by simpa [mul_add])
  have hj (l : ℕ) (hl : u*l ∈ T) : Rim H j l := by
    intro z; exact (ht _ _).mpr (by simpa [mul_add])
  rcases hh with h|h
  · exact go i j (hi _ h.1) (hj _ h.2) hsp hall
  · exact go j i (hj _ h.1) (hi _ h.2) (fun z => (hsp z).symm) (fun y => (hall y).symm)

end RimTour

namespace Strips
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {x y z : V}
abbrev W (V : Type) := Multiset V
def one (x : V) : W V := {x}
def Link (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ p : G.Walk x y, (p.support : W V) = one x + w + one y

def Circuit (G : SimpleGraph V) (w : W V) : Prop :=
  ∃ x : V, ∃ p : G.Walk x x, (p.support : W V) = w + one x

variable {a b : W V}

theorem Link.edge (h : G.Adj x y) : Link G x y 0 := by
  refine ⟨.cons h .nil, ?_⟩
  simp [one]; rfl

theorem Link.rev (h : Link G x y a) : Link G y x a := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  rw [Walk.support_reverse, Multiset.coe_reverse, hp]
  ac_rfl

theorem Link.thenL (h : Link G x y a) (k : Link G y z b) :
    Link G x z (a+one y+b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  have ht : (q.support.tail : W V) = b + one z := by
    apply add_left_cancel (a := one y)
    rw [← add_assoc, ← hq]
    cases q <;> simp [one]
  refine ⟨p.append q, ?_⟩
  rw [Walk.support_append, ← Multiset.coe_add, hp, ht]
  ac_rfl

theorem Link.close (h : Link G x x a) : Circuit G (one x+a) :=
  let ⟨p,hp⟩ := h; ⟨x,p,hp⟩

def total (n : ℕ) (w : ℕ → W V) : W V := ∑ i ∈ range n, w i

theorem total_add (m n : ℕ) (w : ℕ → W V) :
    total (m+n) w = total m w + total n (fun i => w (m+i)) :=
  sum_range_add w m n

theorem total_eq {n : ℕ} {f g : ℕ → W V} (h : ∀ i < n, f i = g i) :
    total n f = total n g := sum_congr rfl fun i hi => h i (mem_range.mp hi)

structure Cell (V : Type) where
  A : V
  B : V
  h : W V := 0
  v : W V := 0

def Cell.mass (c : Cell V) := one c.A + one c.B + c.h + c.v
def mass (t s : ℕ) (c : ℕ → ℕ → Cell V) :=
  total t fun i => total s fun j => (c i j).mass

def Sweep (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ p : G.Walk x y, (p.support : W V) = w + one y

theorem Sweep.nil : Sweep G x x 0 := ⟨.nil, by simp [one]⟩

theorem Sweep.link (h : Link G x y a) : Sweep G x y (one x+a) := h

theorem Sweep.trans (h : Sweep G x y a) (k : Sweep G y z b) :
    Sweep G x z (a+b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.append q, ?_⟩
  rw [Walk.support_append, ← Multiset.coe_add, hp, add_assoc, add_assoc, ← hq]
  congr 1
  cases q <;> rfl

theorem Sweep.close (h : Sweep G x x a) : Circuit G a := ⟨x,h⟩

theorem Sweep.join (h : Sweep G x y a) (hx : G.Adj z x) {t : V} (hy : G.Adj y t) :
    Link G z t (a + one y) := by
  have h' := (Sweep.link (Link.edge hx)).trans (h.trans (Sweep.link (Link.edge hy)))
  simpa only [Sweep, Link, add_zero] using h'

/-- A finite piece. Marks 0,1,2 stand for absent, ordinary and compulsory edges.
A compulsory edge can pass through extra vertices, whose multiset is stored in the cell. -/
structure Form where
  t : ℕ
  s : ℕ
  r : ℕ
  h : ℕ → ℕ → ℕ
  v : ℕ → ℕ → ℕ

def Form.next (f : Form) (j : ℕ) := if j+1 < f.s then j+1 else 0
def Form.up (f : Form) (i : ℕ) := if i+1 < f.t then i+1 else 0
def shift (s r j : ℕ) := if j+r < s then j+r else j+r-s
def Form.across (f : Form) (i j : ℕ) :=
  if i+1 < f.t then j else shift f.s f.r j

structure Realizes (G : SimpleGraph V) (f : Form) (c : ℕ → ℕ → Cell V) : Prop where
  sp : ∀ i < f.t, ∀ j < f.s, G.Adj (c i j).A (c i j).B
  h : ∀ i < f.t, ∀ j < f.s, f.h i j ≠ 0 → Link G (c i j).A (c i (f.next j)).A (c i j).h
  v : ∀ i < f.t, ∀ j < f.s, f.v i j ≠ 0 →
    Link G (c i j).B (c (f.up i) (f.across i j)).B (c i j).v
  hz : ∀ i < f.t, ∀ j < f.s, f.h i j ≠ 2 → (c i j).h = 0
  vz : ∀ i < f.t, ∀ j < f.s, f.v i j ≠ 2 → (c i j).v = 0

abbrev Token := ℕ × ℕ × ℕ
abbrev Bag := List Token
def value (c : ℕ → ℕ → Cell V) (p : Token) :=
  let a := c p.1 p.2.1
  match p.2.2 with
  | 0 => one a.A
  | 1 => one a.B
  | 2 => a.h
  | _ => a.v

def weigh (c : ℕ → ℕ → Cell V) (L : Bag) := (L.map (value c)).sum
theorem weigh_append {c : ℕ → ℕ → Cell V} (u v : Bag) :
    weigh c (u++v) = weigh c u + weigh c v := by simp [weigh]
theorem weigh_perm {c : ℕ → ℕ → Cell V} {u v : Bag} (h : u.Perm v) :
    weigh c u = weigh c v := (h.map _).sum_eq

def optionToken (b : ℕ) (p : Token) : Bag := if b = 2 then [p] else []
def tokens (f : Form) (i j : ℕ) : Bag :=
  [(i,j,0),(i,j,1)] ++ optionToken (f.h i j) (i,j,2) ++ optionToken (f.v i j) (i,j,3)
def budget (f : Form) : Bag :=
  (List.range f.t).flatMap fun i => (List.range f.s).flatMap (tokens f i)

variable {f : Form} {c : ℕ → ℕ → Cell V}

theorem weigh_range (c : ℕ → ℕ → Cell V) (n : ℕ) (q : ℕ → Bag) :
    weigh c ((List.range n).flatMap q) = total n (fun i => weigh c (q i)) := by
  induction n with
  | zero => simp [weigh,total]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,weigh_append,ih]
    simp [total,sum_range_succ]

theorem Realizes.budget_eq (h : Realizes G f c) : weigh c (budget f) = mass f.t f.s c := by
  rw [budget,weigh_range]
  apply total_eq
  intro i hi
  rw [weigh_range]
  apply total_eq
  intro j hj
  have u : weigh c (optionToken (f.h i j) (i,j,2)) = (c i j).h := by
    by_cases b : f.h i j = 2
    · simp [optionToken,b,weigh,value]
    · simp [optionToken,b,weigh,h.hz i hi j hj b]
  have v : weigh c (optionToken (f.v i j) (i,j,3)) = (c i j).v := by
    by_cases b : f.v i j = 2
    · simp [optionToken,b,weigh,value]
    · simp [optionToken,b,weigh,h.vz i hi j hj b]
  rw [tokens,weigh_append,weigh_append,u,v]
  simp [weigh,value,Cell.mass]

abbrev Pt := ℕ × ℕ × Bool
def atPt (c : ℕ → ℕ → Cell V) (p : Pt) : V :=
  if p.2.2 then (c p.1 p.2.1).B else (c p.1 p.2.1).A
def token (p : Pt) : Token := (p.1,p.2.1,if p.2.2 then 1 else 0)

theorem weigh_pt (p : Pt) : weigh c [token p] = one (atPt c p) := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [weigh,value,token,atPt]

structure Step where
  i : ℕ
  j : ℕ
  k : ℕ
  back : Bool
def Step.left (e : Step) : Pt := (e.i,e.j,e.k == 1)
def Step.right (f : Form) (e : Step) : Pt :=
  match e.k with
  | 0 => (e.i,f.next e.j,false)
  | 1 => (f.up e.i,f.across e.i e.j,true)
  | _ => (e.i,e.j,true)
def Step.mark (f : Form) (e : Step) : ℕ :=
  match e.k with
  | 0 => f.h e.i e.j
  | 1 => f.v e.i e.j
  | _ => 1
def Step.init (f : Form) (e : Step) := if e.back then e.right f else e.left
def Step.dest (f : Form) (e : Step) := if e.back then e.left else e.right f
def Step.load (f : Form) (e : Step) := optionToken (e.mark f) (e.i,e.j,e.k+2)
def Step.ok (f : Form) (e : Step) : Bool := e.i < f.t && e.j < f.s && e.mark f != 0

theorem Realizes.step (h : Realizes G f c) (e : Step) (he : e.ok f) :
    Sweep G (atPt c (e.init f)) (atPt c (e.dest f))
      (weigh c ([token (e.init f)] ++ e.load f)) := by
  rw [weigh_append,weigh_pt]
  apply Sweep.link
  have hx : Link G (atPt c e.left) (atPt c (e.right f)) (weigh c (e.load f)) := by
    rcases e with ⟨i,j,_|_|k,b⟩ <;>
      simp [Step.ok,Step.mark,Step.left,Step.right,atPt,Step.load,optionToken] at he ⊢
    · obtain ⟨⟨hi,hj⟩,hn⟩ := he
      have hh := h.h i hi j hj hn
      split
      · simpa [weigh,value] using hh
      · next hne => simpa [weigh,h.hz i hi j hj hne] using hh
    · obtain ⟨⟨hi,hj⟩,hn⟩ := he
      have hh := h.v i hi j hj hn
      split
      · simpa [weigh,value] using hh
      · next hne => simpa [weigh,h.vz i hi j hj hne] using hh
    · simpa [weigh] using Link.edge (h.sp i he.1 j he.2)
  unfold Step.init Step.dest
  split <;> first | exact hx | exact hx.rev

def check (f : Form) (y : Pt) : Pt → List Step → Bool
  | x, [] => x == y
  | x, e::es => x == e.init f && e.ok f && check f y (e.dest f) es

def loads (f : Form) (es : List Step) :=
  es.flatMap fun e => [token (e.init f)] ++ e.load f

theorem Realizes.follow (h : Realizes G f c) (x y : Pt) (es : List Step)
    (ok : check f y x es) : Sweep G (atPt c x) (atPt c y) (weigh c (loads f es)) := by
  induction es generalizing x with
  | nil =>
    simp [check] at ok
    subst x
    simpa [weigh,loads] using (Sweep.nil (G:=G) (x:=atPt c y))
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,he⟩,ht⟩ := ok
    rw [loads,List.flatMap_cons,weigh_append]
    exact (h.step e he).trans (ih _ ht)

def loopOK (f : Form) (es : List Step) : Bool :=
  check f (0,0,false) (0,0,false) es && decide ((loads f es).Perm (budget f))

theorem Realizes.loop (h : Realizes G f c) {es : List Step} (ok : loopOK f es) :
    Circuit G (mass f.t f.s c) := by
  simp only [loopOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← h.budget_eq,← weigh_perm ok.2]
  exact (h.follow _ _ _ ok.1).close

/-- A nonempty run, now counting both ends, and a family of parallel runs. -/
def Lane (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ a, Sweep G x y a ∧ w = a + one y

theorem Lane.single (G : SimpleGraph V) (x : V) : Lane G x x (one x) :=
  ⟨0,Sweep.nil,(zero_add _).symm⟩

theorem Lane.fuse {u : V} (h : Lane G x y a) (k : Lane G z u b) (e : G.Adj y z) :
    Lane G x u (a+b) := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,k,rfl⟩ := k
  exact ⟨_,(h.trans (Sweep.link (Link.edge e))).trans k, by simp [add_assoc]⟩

theorem Lane.link {u : V} (h : Lane G x y a) (e : G.Adj z x) (d : G.Adj y u) :
    Link G z u a := by
  obtain ⟨a,h,rfl⟩ := h
  exact h.join e d

def Pass (G : SimpleGraph V) (n : ℕ) (u : ℕ → Bool) (x y : ℕ → V) (w : W V) : Prop :=
  ∃ a : ℕ → W V, total n a = w ∧
    ∀ i < n, if u i then Lane G (x i) (y i) (a i) else a i = 0

variable {n m : ℕ} {u : ℕ → Bool} {X Y Z T : ℕ → V}

theorem Pass.fuse (h : Pass G n u X Y a) (k : Pass G n u Z T b)
    (e : ∀ i < n, u i → G.Adj (Y i) (Z i)) : Pass G n u X T (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => a i + b i,by simp [total,sum_add_distrib],?_⟩
  intro i hi
  specialize h i hi
  specialize k i hi
  split
  · next he =>
      rw [if_pos he] at h k
      exact h.fuse k (e i hi he)
  · next he =>
      rw [if_neg he] at h k
      simp [h,k]

theorem Pass.congr (h : Pass G n u X Y a) {v : ℕ → Bool} (hu : ∀ i < n, u i = v i)
    (hx : ∀ i < n, X i = Z i) (hy : ∀ i < n, Y i = T i) : Pass G n v Z T a := by
  obtain ⟨a,rfl,h⟩ := h
  exact ⟨a,rfl,fun i hi => by rw [← hx i hi,← hy i hi,← hu i hi]; exact h i hi⟩

theorem Pass.append (h : Pass G n u X Y a)
    (k : Pass G m (fun i => u (n+i)) (fun i => X (n+i)) (fun i => Y (n+i)) b) :
    Pass G (n+m) u X Y (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => if i < n then a i else b (i-n),?_,?_⟩
  · rw [total_add]
    congr 1
    · exact total_eq (fun _ hi => if_pos hi)
    · exact total_eq (fun i _ => by simp)
  · intro i hi
    by_cases z : i < n
    · simpa [z] using h i z
    · simpa [z,Nat.add_sub_of_le (by omega : n ≤ i)] using k (i-n) (by omega)

def Bundle (G : SimpleGraph V) (n : ℕ) (u : ℕ → Bool) (x y : ℕ → V) (w : W V) : Prop :=
  ∃ a : ℕ → W V, total n a = w ∧
    ∀ i < n, if u i then Link G (x i) (y i) (a i) else a i = 0

theorem Pass.bundle (h : Pass G n u X Y a) (l : ∀ i < n, u i → G.Adj (Z i) (X i))
    (r : ∀ i < n, u i → G.Adj (Y i) (T i)) : Bundle G n u Z T a := by
  obtain ⟨a,rfl,h⟩ := h
  refine ⟨a,rfl,?_⟩
  intro i hi
  specialize h i hi
  split
  · next he => rw [if_pos he] at h; exact h.link (l i hi he) (r i hi he)
  · next he => rwa [if_neg he] at h

theorem bundleZero (u : ℕ → Bool) (e : ∀ i < n, u i → G.Adj (X i) (Y i)) :
    Bundle G n u X Y 0 := by
  refine ⟨fun _ => 0,by simp [total],?_⟩
  intro i hi
  split
  · next h => exact Link.edge (e i hi h)
  · rfl

def bandLoad (f : Form) (u : ℕ → Bool) (p : ℕ → List Step) (j : ℕ) : Bag :=
  if u j then loads f (p j) ++ [token (f.t-1,j,true)] else []

def bandOK (f : Form) (u : ℕ → Bool) (p : ℕ → List Step) : Bool :=
  (List.range f.s).all (fun j => !u j || check f (f.t-1,j,true) (0,j,true) (p j)) &&
    decide (((List.range f.s).flatMap (bandLoad f u p)).Perm (budget f))

theorem Realizes.band (h : Realizes G f c) {p : ℕ → List Step} (ok : bandOK f u p) :
    Pass G f.s u (fun j => (c 0 j).B) (fun j => (c (f.t-1) j).B) (mass f.t f.s c) := by
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨fun j => weigh c (bandLoad f u p j),?_,?_⟩
  · rw [← weigh_range,weigh_perm ok.2,h.budget_eq]
  · intro j hj
    split
    · next he =>
        have k := ok.1 j hj
        simp only [he,Bool.not_true,Bool.false_or] at k
        refine ⟨_,h.follow _ _ _ k,?_⟩
        simp only [bandLoad, if_pos he,weigh_append,weigh_pt]
        rfl
    · next he => simp [bandLoad,he,weigh]

theorem Link.extend (h : Link G x y a) (k : Lane G y z b) {u : V} (e : G.Adj z u) :
    Link G x u (a+b) := by
  obtain ⟨b,k,rfl⟩ := k
  have hx := (Sweep.link h).trans (k.trans (Sweep.link (Link.edge e)))
  simpa only [Sweep,Link,add_zero,add_assoc] using hx

theorem Bundle.extend (h : Bundle G n u X Y a) (k : Pass G n u Y Z b)
    (e : ∀ i < n, u i → G.Adj (Z i) (T i)) : Bundle G n u X T (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => a i + b i,by simp [total,sum_add_distrib],?_⟩
  intro i hi
  specialize h i hi
  specialize k i hi
  split
  · next he =>
      rw [if_pos he] at h k
      exact h.extend k (e i hi he)
  · next he =>
      rw [if_neg he] at h k
      simp [h,k]

theorem pack (d k : ℕ) (x : ℕ → ℕ → V) (w : ℕ → W V)
    (e : ∀ a ≤ d*k, ∀ i < n, u i → G.Adj (x a i) (x (a+1) i))
    (h : ∀ a, a+d ≤ d*k → Pass G n u (x (a+1)) (x (a+d)) (total d fun i => w (a+i))) :
    Bundle G n u (x 0) (x (d*k+1)) (total (d*k) w) := by
  induction k with
  | zero =>
    simp only [mul_zero,total,range_zero,sum_empty]
    exact bundleZero _ (e 0 (by simp))
  | succ k ih =>
    rw [Nat.mul_succ] at *
    rw [total_add]
    exact (ih (fun a ha => e a (by omega)) (fun a ha => h a (by omega))).extend
      (h (d*k) le_rfl) (e _ le_rfl)

theorem Lane.rev (h : Lane G x y a) : Lane G y x a := by
  obtain ⟨w,⟨p,hp⟩,rfl⟩ := h
  refine ⟨(p.support.tail : W V), ⟨p.reverse,?_⟩,?_⟩
  · rw [Walk.support_reverse, Multiset.coe_reverse, add_comm]
    cases p <;> rfl
  · rw [← hp,add_comm]
    cases p <;> rfl

theorem Lane.row (n : ℕ) (x : ℕ → V) (e : ∀ i < n, G.Adj (x i) (x (i+1))) :
    Lane G (x 0) (x n) (total (n+1) fun i => one (x i)) := by
  induction n with
  | zero => simpa [total] using Lane.single G (x 0)
  | succ n ih =>
    rw [total_add]
    simpa [total] using
      (ih (fun i hi => e i (by omega))).fuse (Lane.single G (x (n+1))) (e n (by omega))

structure Rail (G : SimpleGraph V) (n : ℕ) (X Y Z T : ℕ → V) : Prop where
  xz : ∀ i < n, G.Adj (X i) (Z i)
  yt : ∀ i < n, G.Adj (Y i) (T i)
  xy : ∀ i < n, G.Adj (X i) (Y i)
  zz : ∀ i, i+1 < n → G.Adj (Z i) (Z (i+1))
  tt : ∀ i, i+1 < n → G.Adj (T i) (T (i+1))

def pairMass (X Y Z T : ℕ → V) (i : ℕ) :=
  one (X i)+one (Y i)+one (Z i)+one (T i)

theorem Rail.bridge (h : Rail G (n+1) X Y Z T) {i j : ℕ}
    (hij : (i=0 ∧ j=n) ∨ (i=n ∧ j=0)) :
    Lane G (X i) (Y i)
      (one (X i) + one (Y i) + one (X j) + one (Y j) +
       total (n+1) (fun k => one (Z k)) + total (n+1) (fun k => one (T k))) := by
  have hz := Lane.row n Z (fun k hk => h.zz k (by omega))
  have ht := Lane.row n T (fun k hk => h.tt k (by omega))
  have hz' : Lane G (Z i) (Z j) (total (n+1) fun k => one (Z k)) := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hz.rev
  have ht' : Lane G (T j) (T i) (total (n+1) fun k => one (T k)) := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact ht.rev | exact ht
  have hi : i < n+1 := by omega
  have hj : j < n+1 := by omega
  have b := (Lane.single G (X i)).fuse hz' (h.xz i hi)
  have b' := (b.fuse (Lane.single G (X j)) (h.xz j hj).symm).fuse
    (Lane.single G (Y j)) (h.xy j hj)
  have b'' := (b'.fuse ht' (h.yt j hj)).fuse (Lane.single G (Y i)) (h.yt i hi).symm
  convert b'' using 1
  ac_rfl

theorem Rail.chunk (h : Rail G (n+1) X Y Z T) {i j : ℕ}
    (hij : (i=0 ∧ j=n) ∨ (i=n ∧ j=0)) (hne : i ≠ j)
    (hu : ∀ k < n+1, u k = decide (k ≠ j)) :
    Pass G (n+1) u X Y (total (n+1) (pairMass X Y Z T)) := by
  let lone k := one (X k)+one (Y k)
  let rest := total (n+1) (fun k => one (Z k)) + total (n+1) (fun k => one (T k))
  refine ⟨fun k => (if k = j then 0 else lone k) +
    (if k = i then lone j + rest else 0),?_,?_⟩
  · have hi : i < n+1 := by omega
    have hj : j < n+1 := by omega
    have hs : (∑ k ∈ range (n+1), if k = j then 0 else lone k) + lone j =
        ∑ k ∈ range (n+1), lone k := by
      rw [show lone j = ∑ k ∈ range (n+1), if k=j then lone j else 0 by simp [hj],
        ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split <;> simp_all only [zero_add,add_zero]
    simp only [total,pairMass,sum_add_distrib]
    rw [sum_ite_eq' _ i,if_pos (mem_range.mpr hi),← add_assoc,hs]
    simp [lone,rest,total,sum_add_distrib,add_assoc]
  · intro k hk
    rw [hu k hk]
    by_cases hj : k=j
    · subst k; simp [Ne.symm hne]
    by_cases hi : k=i
    · subst k
      simp only [decide_eq_true_eq,if_pos hne,if_neg hne,if_true,lone,rest]
      convert h.bridge hij using 1
      ac_rfl
    simpa [hj,hi,lone] using
      (Lane.single G (X k)).fuse (Lane.single G (Y k)) (h.xy k hk)

abbrev Blocks := List (ℕ × Bool)
def size : Blocks → ℕ
  | [] => 0
  | (k,_)::l => k+2+size l

def live : Blocks → ℕ → Bool
  | [], _ => false
  | (k,b)::l, i =>
    if i < k+2 then decide (i ≠ if b then k+1 else 0) else live l (i-(k+2))

def fits : Blocks → ℕ → Bool
  | [], _ => false
  | (k,_)::l, i => i < k+1 || (k+2 ≤ i && fits l (i-(k+2)))

def stretch (d : ℕ) : Blocks → ℕ → Blocks
  | [], _ => []
  | (k,b)::l, i =>
    if i < k+1 then (k+d,b)::l else (k,b)::stretch d l (i-(k+2))

def skip (a d i : ℕ) := if i ≤ a then i else i+d

theorem stretch_spec (d : ℕ) (l : Blocks) (a : ℕ) (h : fits l a) :
    size (stretch d l a) = size l + d ∧
    (∀ i, live (stretch d l a) (skip a d i) = live l i) ∧
    (∀ i, a < i → i ≤ a+d → live (stretch d l a) i = true) := by
  induction l generalizing a with
  | nil => simp [fits] at h
  | cons p l ih =>
    obtain ⟨k,b⟩ := p
    simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,h'⟩
    · rw [stretch,if_pos h]
      refine ⟨by simp only [size]; omega,?_,?_⟩
      · intro i
        rw [live,live]
        by_cases hi : i < k+2
        · rw [if_pos hi,if_pos (show skip a d i < k+d+2 by unfold skip; split <;> omega)]
          cases b <;> simp [skip] <;> split <;> omega
        · rw [if_neg hi,skip,if_neg (show ¬ i ≤ a by omega),if_neg (by omega)]
          congr 1
          omega
      · intro i hi hi'
        rw [live,if_pos (by omega),decide_eq_true_eq]
        split <;> omega
    · obtain ⟨hi,hu,hv⟩ := ih _ h'
      rw [stretch,if_neg (by omega)]
      refine ⟨by simp only [size]; omega,?_,?_⟩
      · intro i
        rw [live,live]
        by_cases hj : i < k+2
        · rw [skip,if_pos (show i ≤ a by omega),if_pos hj,if_pos hj]
        rw [if_neg hj, if_neg (show ¬ skip a d i < k+2 by unfold skip; split <;> omega)]
        rw [show skip a d i - (k+2) = skip (a-(k+2)) d (i-(k+2)) by
              unfold skip; split_ifs <;> omega,hu]
      · intro i hi hi'
        rw [live,if_neg (by omega)]
        apply hv <;> omega

theorem Rail.partition (l : Blocks) (h : Rail G (size l) X Y Z T) :
    Pass G (size l) (live l) X Y (total (size l) (pairMass X Y Z T)) := by
  induction l generalizing X Y Z T with
  | nil => exact ⟨_,rfl,by simp [size]⟩
  | cons p l ih =>
    obtain ⟨k,b⟩ := p
    rw [size] at *
    have h₀ : Rail G (k+2) X Y Z T :=
      ⟨fun i hi => h.xz i (by omega),fun i hi => h.yt i (by omega),
       fun i hi => h.xy i (by omega),fun i hi => h.zz i (by omega),fun i hi => h.tt i (by omega)⟩
    have h₁ : Rail G (size l) (fun i => X (k+2+i)) (fun i => Y (k+2+i))
        (fun i => Z (k+2+i)) (fun i => T (k+2+i)) :=
      ⟨fun i hi => h.xz _ (by omega),fun i hi => h.yt _ (by omega),
       fun i hi => h.xy _ (by omega),fun i hi => h.zz _ (by omega),fun i hi => h.tt _ (by omega)⟩
    rw [total_add]
    apply Pass.append
    · refine h₀.chunk (i:=if b then 0 else k+1) (j:=if b then k+1 else 0)
        (by cases b <;> simp) (by cases b <;> simp) ?_
      intro i hi
      rw [live, if_pos hi]
    · apply (ih h₁).congr
      · intro i _
        simp [live]
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl

theorem total_skip (n a d : ℕ) (h : a < n) (w : ℕ → W V) :
    total (n+d) w = total n (fun i => w (skip a d i)) +
      total d (fun i => w (a+1+i)) := by
  let k := n - (a+1)
  have hk : n = a+1+k := by unfold k; omega
  conv_lhs => rw [show n+d = a+1+(d+k) by omega, total_add, total_add d k]
  conv_rhs => lhs; rw [hk,total_add]
  have h₁ : total (a+1) (fun i => w (skip a d i)) = total (a+1) w :=
    total_eq fun i hi => by rw [skip,if_pos (by omega)]
  have h₂ : total k (fun i => w (skip a d (a+1+i))) =
      total k (fun i => w (a+1+(d+i))) :=
    total_eq fun i _ => by rw [skip,if_neg (by omega)]; congr 1; omega
  rw [h₁,h₂]
  ac_rfl

theorem total_flip (n m : ℕ) (w : ℕ → ℕ → W V) :
    (total n fun i => total m (w i)) =
    (total m fun j => total n fun i => w i j) := sum_comm

theorem pairPass (l : Blocks) (a b : ℕ → Cell V)
    (ha : ∀ i < size l, G.Adj (a i).A (a i).B)
    (hb : ∀ i < size l, G.Adj (b i).A (b i).B)
    (hh : ∀ i < size l, G.Adj (a i).A (b i).A)
    (va : ∀ i, i+1 < size l → G.Adj (a i).B (a (i+1)).B)
    (vb : ∀ i, i+1 < size l → G.Adj (b i).B (b (i+1)).B) :
    Pass G (size l) (live l) (fun i => (a i).A) (fun i => (b i).A)
      (total (size l) fun i => (one (a i).A+one (a i).B) + (one (b i).A+one (b i).B)) := by
  have h : Rail G (size l) (fun i => (a i).A) (fun i => (b i).A)
      (fun i => (a i).B) (fun i => (b i).B) := ⟨ha,hb,hh,va,vb⟩
  convert h.partition l using 1
  apply total_eq
  intro i _
  unfold pairMass
  ac_rfl

structure Tile where
  t : ℕ
  s : ℕ
  r : ℕ
  I : ℕ
  d : ℕ
  a : ℕ
  D : List ℕ
  L : Blocks
  R : Blocks

namespace Tile
variable {P : Tile}

def useV (P : Tile) (j : ℕ) := !P.D.contains j
def seam (P : Tile) (j : ℕ) : Bool :=
  P.R.isEmpty || (j + P.r < P.s && (P.L.isEmpty || (j ≤ P.a && P.a < j+P.r)))

def mark (l : Blocks) (i : ℕ) := if l.isEmpty then 1 else if live l i then 2 else 0
def hMark (P : Tile) (l b : Blocks) (i j : ℕ) :=
  if j=P.a then mark l i else if j+1=P.s then mark b i else 1

def base (P : Tile) : Form :=
  ⟨P.t,P.s,P.r,P.hMark P.L P.R,
    fun i j => if i+1 < P.t then
      if i=P.I ∧ P.d≠0 then (if P.useV j then 2 else 0) else 1
    else if P.seam j then 1 else 0⟩

def tall (P : Tile) (n : ℕ) (l b : Blocks) : Form :=
  ⟨n,P.s,P.r,P.hMark l b,
    fun i j => if i+1 < n then 1 else if P.seam j then 1 else 0⟩

def band (P : Tile) : Form :=
  ⟨P.d,P.s,0,fun _ j =>
    if j=P.a then (if P.L.isEmpty then 1 else 2)
    else if j+1=P.s then (if P.R.isEmpty then 1 else 2) else 1,
    fun i _ => if i+1 < P.d then 1 else 0⟩

def fitsTile (P : Tile) (l : Blocks) : Bool :=
  l.isEmpty || (size l == P.t && (P.d == 0 || fits l P.I))

structure Sound (P : Tile) : Prop where
  hs : P.a+1 < P.s
  ht : P.I+1 < P.t
  hr : P.r < P.s
  needs : P.R.isEmpty → P.L.isEmpty
  left : P.fitsTile P.L
  right : P.fitsTile P.R
  cycle : ∀ {V : Type} {G : SimpleGraph V} {c}, Realizes G P.base c →
    Circuit G (mass P.t P.s c)
  strips : ∀ {V : Type} {G : SimpleGraph V} {c}, P.d ≠ 0 → Realizes G P.band c →
    Pass G P.s P.useV (fun j => (c 0 j).B) (fun j => (c (P.d-1) j).B) (mass P.d P.s c)

def audit (P : Tile) (es : List Step) (p : ℕ → List Step) : Bool :=
  P.a+1 < P.s && P.I+1 < P.t && P.r < P.s && (!P.R.isEmpty || P.L.isEmpty) &&
    P.fitsTile P.L && P.fitsTile P.R && loopOK P.base es &&
    (P.d == 0 || bandOK P.band P.useV p)

theorem sound_of_audit {es : List Step} {p : ℕ → List Step} (h : audit P es p) :
    Sound P := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hr⟩,h⟩,hl⟩,hb⟩,he⟩,hp⟩ := h
  refine ⟨hs,ht,hr,fun he => h.resolve_left (by simp [he]),hl,hb,?_,?_⟩
  · intro V G c hc
    exact hc.loop he
  · intro V G c hd hc
    exact hc.band (hp.resolve_left hd)

structure Grows (P : Tile) (l l' : Blocks) (w : ℕ) : Prop where
  empty : l'.isEmpty = l.isEmpty
  dim : l'.isEmpty = false → size l' = P.t+w
  old : ∀ i, live l' (skip P.I w i) = live l i
  mid : ∀ i, P.I < i → i ≤ P.I+w → l'.isEmpty = false → live l' i

theorem grow {l : Blocks} (h : P.fitsTile l) (k : ℕ) :
    ∃ l', Grows P l l' (P.d*k) := by
  simp only [fitsTile,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h|⟨hs,hd|ha⟩
  · simp only [List.isEmpty_iff] at h
    subst l
    exact ⟨[],rfl,by simp,by simp [live],by simp⟩
  · refine ⟨l,rfl,?_,?_,?_⟩ <;> simp [hs,hd,skip]; omega
  · have he : l.isEmpty = false := by
      cases l <;> simp_all [fits]
    obtain ⟨hs',ho,hm⟩ := stretch_spec (P.d*k) l P.I ha
    refine ⟨stretch (P.d*k) l P.I,?_,by simp [hs',hs],ho,fun i hi hi' _ => hm i hi hi'⟩
    cases l with
    | nil => simp at he
    | cons p l =>
      obtain ⟨k,b⟩ := p
      rw [stretch]
      split <;> rfl

theorem Grows.hOld {l b : Blocks} {w : ℕ} (hl : P.Grows P.L l w)
    (hr : P.Grows P.R b w) (i j : ℕ) :
    P.hMark l b (skip P.I w i) j = P.hMark P.L P.R i j := by
  simp [hMark,mark,hl.empty,hr.empty,hl.old,hr.old]

theorem Grows.hMid {l b : Blocks} {w : ℕ} (hl : P.Grows P.L l w)
    (hr : P.Grows P.R b w) (i j k : ℕ) (hi : P.I < i) (hi' : i ≤ P.I+w) :
    P.hMark l b i j = P.band.h k j := by
  have z (a a' : Blocks) (h : P.Grows a a' w) :
      mark a' i = if a.isEmpty then 1 else 2 := by
    cases he : a'.isEmpty
    · simp [mark,he,← h.empty,h.mid i hi hi' he]
    · simp [mark,he,← h.empty]
  simp [hMark,band,z _ _ hl,z _ _ hr]

variable {l b : Blocks} {w : ℕ}

theorem _root_.Strips.Link.adj (h : Link G x y 0) : G.Adj x y := by
  obtain ⟨p,hp⟩ := h
  apply p.adj_of_length_eq_one
  have := congrArg Multiset.card hp
  simpa [one] using this

theorem vert_zero (h : Realizes G (P.tall w l b) c)
    (i j : ℕ) (hi : i < w) (hj : j < P.s) : (c i j).v = 0 := by
  apply h.vz i hi j hj
  simp only [tall]
  split_ifs <;> decide

theorem vert_adj (h : Realizes G (P.tall w l b) c)
    (i j : ℕ) (hi : i+1 < w) (hj : j < P.s) :
    G.Adj (c i j).B (c (i+1) j).B := by
  have hi' : i < w := by omega
  have a := h.v i hi' j hj (by simp [tall,hi])
  simp only [Form.across,Form.up,tall,hi,if_true,vert_zero h i j hi' hj] at a
  exact a.adj

theorem extract_band (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (a : ℕ) (ha : a+P.d ≤ w) :
    Realizes G P.band (fun i => c (P.I+1+(a+i))) := by
  have ht := S.ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    change i < P.d at hi
    exact h.sp _ (show P.I+1+(a+i) < P.t+w by omega) j hj
  · intro i hi j hj hm
    change i < P.d at hi
    apply h.h _ (show P.I+1+(a+i) < P.t+w by omega) j hj
    simp only [tall,hl.hMid hb (P.I+1+(a+i)) j i (by omega) (by omega)]; exact hm
  · intro i hi j hj hm
    simp [band] at hm
    simp only [Form.up,Form.across,band,hm,if_true]
    rw [vert_zero h _ _ (by omega) hj]
    exact Link.edge (vert_adj h (P.I+1+(a+i)) _ (by omega) hj)
  · intro i hi j hj hm
    change i < P.d at hi
    apply h.hz _ (show P.I+1+(a+i) < P.t+w by omega) j hj
    simp only [tall,hl.hMid hb (P.I+1+(a+i)) j i (by omega) (by omega)]; exact hm
  · intro i hi j hj _
    change i < P.d at hi
    exact vert_zero h _ _ (by omega) hj

def useAt (P : Tile) (j : ℕ) := if P.d=0 then true else P.useV j

theorem vertical_bundle (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (k : ℕ) (hw : w = P.d*k) :
    Bundle G P.s P.useAt (fun j => (c P.I j).B) (fun j => (c (P.I+1+w) j).B)
      (mass w P.s (fun i => c (P.I+1+i))) := by
  have ht := S.ht
  by_cases hd : P.d = 0
  · rw [hd,zero_mul] at hw
    subst w
    simp only [mass,total,range_zero,sum_empty,add_zero]
    exact bundleZero _ fun j hj _ => vert_adj h _ _ (by omega) hj
  subst w
  have hu : P.useAt = P.useV := by funext j; simp [useAt,hd]
  rw [hu,show P.I+1+P.d*k = P.I+(P.d*k+1) by omega]
  apply pack P.d k (fun a j => (c (P.I+a) j).B)
    (fun i => total P.s fun j => (c (P.I+1+i) j).mass)
  · exact fun a ha j hj _ => vert_adj h _ _ (by omega) hj
  · intro a ha
    have hp := S.strips hd (extract_band S hl hb h a ha)
    apply hp.congr
    · exact fun _ _ => rfl
    · intro j _
      rw [show P.I+1+(a+0) = P.I+(a+1) by omega]
    · intro j _
      rw [show P.I+1+(a+(P.d-1)) = P.I+(a+P.d) by omega]

def crush (P : Tile) (c : ℕ → ℕ → Cell V) (w : ℕ) (v : ℕ → W V) (i j : ℕ) : Cell V :=
  { c (skip P.I w i) j with v := if i=P.I then v j else 0 }

theorem skip_lt {i : ℕ} (hi : i < P.t) : skip P.I w i < P.t+w := by
  unfold skip; split <;> omega

theorem contractV (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (k : ℕ) (hw : w = P.d*k) :
    Circuit G (mass (P.t+w) P.s c) := by
  have ht := S.ht
  have hI : P.I < P.t := by omega
  obtain ⟨v,hv,hb'⟩ := vertical_bundle S hl hb h k hw
  have v0 (j : ℕ) (hj : j < P.s) (hd : P.d = 0) : v j = 0 := by
    have hw0 : w = 0 := by simp [hw,hd]
    have ht0 : total P.s v = 0 := by rw [hv,hw0]; simp [mass,total]
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Multiset.zero_le _)).mp ht0 j (mem_range.mpr hj)
  have e : mass (P.t+w) P.s c = mass P.t P.s (P.crush c w v) := by
    rw [mass,total_skip _ P.I w hI,show total w (fun i => total P.s fun j =>
      (c (P.I+1+i) j).mass) = total P.s v from hv.symm]
    have hm (i : ℕ) (hi : i < P.t) :
        total P.s (fun j => (P.crush c w v i j).mass) =
        total P.s (fun j => (c (skip P.I w i) j).mass) +
          (if i=P.I then total P.s v else 0) := by
      have hh (j : ℕ) (hj : j < P.s) := vert_zero h _ _ (skip_lt hi) hj
      split
      · next hi' =>
          unfold total
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j hj => by
            simp [Cell.mass,crush,hi',vert_zero h _ _ (skip_lt hI) (mem_range.mp hj)]
      · next hi' =>
          rw [add_zero]
          exact total_eq fun j hj => by simp [Cell.mass,crush,hi',hh j hj]
    rw [mass,total_eq hm]
    simp [total,sum_add_distrib,hI]
  rw [e]
  apply S.cycle
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact h.sp _ (skip_lt (P:=P) hi) j hj
  · intro i hi j hj hm
    apply h.h _ (skip_lt (P:=P) hi) j hj
    simp only [tall,hl.hOld hb]
    exact hm
  · intro i hi j hj hm
    change i < P.t at hi
    change j < P.s at hj
    simp only [base] at hm
    simp only [crush,base,Form.up,Form.across]
    by_cases hu : i+1 < P.t
    · simp only [hu,if_true] at hm ⊢
      by_cases hq : i=P.I
      · subst i
        have hu' : P.useAt j := by
          unfold useAt
          split
          · rfl
          · next hd => simpa [hd] using hm
        specialize hb' j hj
        rw [if_pos hu'] at hb'
        simpa [skip] using hb'
      · rw [if_neg hq]
        have eq : skip P.I w (i+1) = skip P.I w i + 1 := by unfold skip; split_ifs <;> omega
        rw [eq]
        exact Link.edge (vert_adj h _ _ (by unfold skip; split <;> omega) hj)
    · have hh : ¬ skip P.I w i + 1 < P.t+w := by unfold skip; split <;> omega
      have hz := h.v _ (skip_lt hi) _ hj (by simpa [tall,hh,hu] using hm)
      rw [vert_zero h _ _ (skip_lt hi) hj] at hz
      have hi' : i ≠ P.I := by omega
      simpa [Form.up,Form.across,tall,hu,hi',hh,show skip P.I w 0 = 0 by simp [skip]] using hz
  · intro i hi j hj hm
    apply h.hz _ (skip_lt (P:=P) hi) j hj
    simp only [tall,hl.hOld hb]
    exact hm
  · intro i _ j hj hm
    change j < P.s at hj
    simp only [crush]
    split
    · next hi =>
        subst i
        by_cases hd : P.d = 0
        · exact v0 j hj hd
        specialize hb' j hj
        have hu : ¬ P.useV j := by simpa [base,ht,hd] using hm
        simpa [useAt,hd,hu] using hb'
    · rfl

def atom (x : Cell V) := one x.A + one x.B
def basicMass (t s : ℕ) (c : ℕ → ℕ → Cell V) :=
  total t fun i => total s fun j => atom (c i j)

def wrap (s j : ℕ) := if j < s then j else 0

structure Plain (G : SimpleGraph V) (t s r : ℕ) (c : ℕ → ℕ → Cell V) : Prop where
  sp : ∀ i < t, ∀ j < s, G.Adj (c i j).A (c i j).B
  hor : ∀ i < t, ∀ j < s, G.Adj (c i j).A (c i (wrap s (j+1))).A
  ver : ∀ i, i+1 < t → ∀ j < s, G.Adj (c i j).B (c (i+1) j).B
  top : ∀ i, i+1 = t → ∀ j < s, G.Adj (c i j).B (c 0 (shift s r j)).B

def allowed (l : Blocks) (i : ℕ) := l.isEmpty || live l i

variable {s r : ℕ}

theorem across (h : Plain G n s r c) (l : Blocks)
    (a k : ℕ) (ha : a+2*k < s)
    (he : l.isEmpty → k=0) (hs : l.isEmpty = false → size l = n) :
    Bundle G n (allowed l) (fun i => (c i a).A)
      (fun i => (c i (wrap s (a+2*k+1))).A)
      (total (2*k) fun j => total n fun i => atom (c i (a+1+j))) := by
  by_cases h0 : l.isEmpty
  · have hk := he h0
    subst k
    simp only [mul_zero,add_zero,total,range_zero,sum_empty]
    exact bundleZero _ fun i hi _ => h.hor i hi a (by omega)
  have hl : l.isEmpty = false := Bool.eq_false_iff.mpr h0
  have ha' : wrap s a = a := if_pos (by omega)
  rw [show (fun i => (c i a).A) = (fun i => (c i (wrap s a)).A) by simp [ha'],
    show a+2*k+1 = a+(2*k+1) by omega]
  apply pack 2 k (fun j i => (c i (wrap s (a+j))).A)
    (fun j => total n fun i => atom (c i (a+1+j)))
  · intro j hj i hi _
    rw [show wrap s (a+j) = a+j by exact if_pos (by omega)]
    exact h.hor _ hi _ (by omega)
  · intro j hj
    have h1 : a+1+j < s := by omega
    have h2 : a+1+(j+1) < s := by omega
    have hp := pairPass l (fun i => c i (a+1+j)) (fun i => c i (a+1+(j+1)))
      (G:=G) (fun i hi => h.sp i (by rw [← hs hl]; exact hi) _ h1)
      (fun i hi => h.sp i (by rw [← hs hl]; exact hi) _ h2)
      (fun i hi => by
        have hq := h.hor i (by rw [← hs hl]; exact hi) _ h1
        rw [show wrap s (a+1+j+1) = a+1+j+1 from if_pos (by omega)] at hq; exact hq)
      (fun i hi => h.ver i (by rwa [← hs hl]) _ h1)
      (fun i hi => h.ver i (by rwa [← hs hl]) _ h2)
    rw [hs hl] at hp
    have hu : allowed l = live l := by funext i; simp [allowed,hl]
    rw [hu,show wrap s (a+(j+1)) = a+1+j by unfold wrap; split <;> omega,
      show wrap s (a+(j+2)) = a+1+(j+1) by unfold wrap; split <;> omega]
    convert hp using 1
    simp [total,sum_range_succ,atom,sum_add_distrib]; ac_rfl

theorem shifted (S : Sound P) (p q : ℕ) (hl : P.L.isEmpty → p=0)
    (hr : P.R.isEmpty → q=0) (j : ℕ) (_hj : j < P.s) (h : P.seam j) :
    shift (P.s+2*p+2*q) (P.r+2*p) (skip P.a (2*p) j) =
      skip P.a (2*p) (shift P.s P.r j) := by
  by_cases z : P.R.isEmpty
  · simp [hl (S.needs z),hr z,skip]
  simp only [seam,z,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨h,h'|⟨h₁,h₂⟩⟩
  · simp [hl h',shift,skip,h,show j+P.r<P.s+2*q by omega]
  · unfold shift skip
    split_ifs <;> omega

def compress (P : Tile) (c : ℕ → ℕ → Cell V) (p : ℕ) (u v : ℕ → W V)
    (i j : ℕ) : Cell V :=
  { c i (skip P.a (2*p) j) with
    h := (if j=P.a then u i else 0) + (if j+1=P.s then v i else 0)
    v := 0 }

theorem compress_mass (S : Sound P) (p q : ℕ) {u v : ℕ → W V}
    (hu : total n u = total (2*p) fun j => total n fun i => atom (c i (P.a+1+j)))
    (hv : total n v = total (2*q) fun j => total n fun i => atom (c i (P.s-1+2*p+1+j))) :
    basicMass n (P.s+2*p+2*q) c = mass n P.s (P.compress c p u v) := by
  have hs := S.hs
  rw [basicMass,total_flip,mass,total_flip n P.s,total_add,total_skip _ P.a _ (by omega)]
  have hm (j : ℕ) (hj : j < P.s) :
      total n (fun i => (P.compress c p u v i j).mass) =
      total n (fun i => atom (c i (skip P.a (2*p) j))) +
      (if j=P.a then total n u else 0) + (if j=P.s-1 then total n v else 0) := by
    have hq : j+1=P.s ↔ j=P.s-1 := by omega
    simp only [Cell.mass,atom,compress,add_zero,hq]
    split_ifs <;> simp [total,sum_add_distrib,add_assoc]
  rw [total_eq hm]
  have hz : P.s-1+2*p+1 = P.s+2*p := by omega
  have ha : P.a < P.s := by omega
  have hb : P.s-1 < P.s := by omega
  simp only [hz] at hv
  simp only [total,sum_add_distrib,sum_ite_eq',mem_range,if_pos ha,if_pos hb] at hu hv ⊢
  rw [hu,hv]

theorem contractH (S : Sound P) (p q : ℕ)
    (hl : P.L.isEmpty → p=0) (hr : P.R.isEmpty → q=0)
    (h : Plain G n (P.s+2*p+2*q) (P.r+2*p) c)
    (el : l.isEmpty = P.L.isEmpty) (er : b.isEmpty = P.R.isEmpty)
    (dl : l.isEmpty = false → size l = n) (dr : b.isEmpty = false → size b = n) :
    ∃ c', Realizes G (P.tall n l b) c' ∧ mass n P.s c' = basicMass n (P.s+2*p+2*q) c := by
  have hs := S.hs
  obtain ⟨u,hu,hu'⟩ := across h l P.a p (by omega) (by rwa [el]) dl
  obtain ⟨v,hv,hv'⟩ := across h b (P.s-1+2*p) q (by omega) (by rwa [er]) dr
  have hsj (j : ℕ) (hj : j < P.s) : skip P.a (2*p) j < P.s+2*p+2*q := by
    unfold skip; split <;> omega
  have hL (i : ℕ) (_hi : i < n) (hm : mark l i ≠ 0) : allowed l i := by
    simp [allowed,mark] at hm ⊢
    grind
  have hR (i : ℕ) (_hi : i < n) (hm : mark b i ≠ 0) : allowed b i := by
    simp [allowed,mark] at hm ⊢
    grind
  have hz {f : Blocks} {a : W V} {x y : V} {i : ℕ}
      (e : if allowed f i then Link G x y a else a=0)
      (hm : mark f i ≠ 2) (hs : f.isEmpty = false) : a=0 := by
    simp [mark,hs] at hm
    simpa [allowed,hs,hm] using e
  have h0 (u : ℕ → W V) (hu : total n u = 0) (i : ℕ) (hi : i < n) :
      u i = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Multiset.zero_le _)).mp hu i (mem_range.mpr hi)
  refine ⟨P.compress c p u v,?_,(compress_mass S p q hu hv).symm⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact h.sp i hi _ (hsj j hj)
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    simp only [Form.next,tall,compress,hMark] at hm ⊢
    by_cases ha : j=P.a
    · subst j
      have ne : P.a+1 ≠ P.s := by omega
      simp only [if_true,if_neg ne,add_zero,hs] at hm ⊢
      specialize hu' i hi
      rw [if_pos (hL i hi hm)] at hu'
      have e : wrap (P.s+2*p+2*q) (P.a+2*p+1) = P.a+1+2*p := by
        unfold wrap; split <;> omega
      simpa [skip,e] using hu'
    rw [if_neg ha] at hm ⊢
    by_cases hb : j+1=P.s
    ·
      rw [if_pos hb] at hm ⊢
      specialize hv' i hi
      rw [if_pos (hR i hi hm)] at hv'
      have e : wrap (P.s+2*p+2*q) (P.s-1+2*p+2*q+1) = 0 := by
        unfold wrap; split <;> omega
      rw [e] at hv'
      simp only [show ¬ j+1 < P.s by omega,if_false,show skip P.a (2*p) 0 = 0 by simp [skip],
        show skip P.a (2*p) j = P.s-1+2*p by unfold skip; split <;> omega,zero_add]
      exact hv'
    · have e : wrap (P.s+2*p+2*q) (skip P.a (2*p) j+1) = skip P.a (2*p) (j+1) := by
        unfold wrap skip; split_ifs <;> omega
      have hh := h.hor i hi _ (hsj j hj)
      rw [e] at hh
      simp only [hb,if_false,show j+1<P.s by omega,if_true,add_zero]
      exact Link.edge hh
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    by_cases hi' : i+1<n
    · simpa [compress,Form.up,Form.across,tall,hi'] using
        Link.edge (h.ver i hi' _ (hsj j hj))
    · have hz : P.seam j := by simpa [tall,hi'] using hm
      have e := h.top i (by omega) _ (hsj j hj)
      rw [shifted S p q hl hr j hj hz] at e
      simpa [compress,Form.up,Form.across,tall,hi'] using Link.edge e
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    simp only [tall,hMark,compress] at hm ⊢
    by_cases ha : j=P.a
    · have ne : j+1≠P.s := by omega
      rw [if_pos ha] at hm ⊢
      rw [if_neg ne, add_zero]
      cases he : l.isEmpty
      · exact hz (hu' i hi) hm he
      · apply h0 u _ i hi
        rw [hu,hl (el ▸ he)]
        simp [total]
    rw [if_neg ha] at hm ⊢
    rw [zero_add]
    split
    · next hq =>
        rw [if_pos hq] at hm
        cases he : b.isEmpty
        · exact hz (hv' i hi) hm he
        · apply h0 v _ i hi
          rw [hv,hr (er ▸ he)]
          simp [total]
    · rfl
  · exact fun _ _ _ _ _ => rfl

theorem solve (S : Sound P) (p q k : ℕ)
    (hl : P.L.isEmpty → p=0) (hr : P.R.isEmpty → q=0)
    (h : Plain G (P.t+P.d*k) (P.s+2*p+2*q) (P.r+2*p) c) :
    Circuit G (basicMass (P.t+P.d*k) (P.s+2*p+2*q) c) := by
  obtain ⟨l,el⟩ := grow S.left k
  obtain ⟨b,eb⟩ := grow S.right k
  obtain ⟨c',hc',he⟩ := contractH S p q hl hr h el.empty eb.empty el.dim eb.dim
  rw [← he]
  exact contractV S el eb hc' k rfl

def Covered (t s r : ℕ) : Prop :=
  ∃ (P : Tile) (p q k : ℕ), Sound P ∧ (P.L.isEmpty → p=0) ∧ (P.R.isEmpty → q=0) ∧
    t=P.t+P.d*k ∧ s=P.s+2*p+2*q ∧ r=P.r+2*p

theorem Covered.realize (h : Covered n s r) (g : Plain G n s r c) :
    Circuit G (basicMass n s c) := by
  obtain ⟨P,p,q,k,h,hl,hb,rfl,rfl,rfl⟩ := h
  exact solve h p q k hl hb g

def c4_3_0 : Tile := ⟨4,3,0,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_3_0_ok : Sound c4_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c4_3_1 : Tile := ⟨4,3,1,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_3_1_ok : Sound c4_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c5_3_0 : Tile := ⟨5,3,0,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_3_0_ok : Sound c5_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,2,0,true⟩,⟨4,1,0,true⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c5_3_1 : Tile := ⟨5,3,1,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_3_1_ok : Sound c5_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c6_3_0 : Tile := ⟨6,3,0,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c6_3_0_ok : Sound c6_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c6_3_1 : Tile := ⟨6,3,1,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c6_3_1_ok : Sound c6_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c7_3_0 : Tile := ⟨7,3,0,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c7_3_0_ok : Sound c7_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,2,0,false⟩,⟨6,0,0,false⟩,⟨6,1,2,false⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c7_3_1 : Tile := ⟨7,3,1,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c7_3_1_ok : Sound c7_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c4_4_1 : Tile := ⟨4,4,1,0,2,0,[1, 2],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_4_1_ok : Sound c4_4_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,2,true⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩] else []) (by decide +kernel)

def c5_4_0 : Tile := ⟨5,4,0,0,2,0,[2, 3],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_0_ok : Sound c5_4_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,0,2,false⟩] else if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else []) (by decide +kernel)

def c5_4_1 : Tile := ⟨5,4,1,0,2,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_1_ok : Sound c5_4_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else []) (by decide +kernel)

def c5_4_2 : Tile := ⟨5,4,2,1,2,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_2_ok : Sound c5_4_2 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else []) (by decide +kernel)

def c4_5_0 : Tile := ⟨4,5,0,0,0,0,[],[],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_0_ok : Sound c4_5_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_5_1 : Tile := ⟨4,5,1,0,0,0,[],[],[(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_1_ok : Sound c4_5_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_5_2 : Tile := ⟨4,5,2,0,0,0,[],[],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_2_ok : Sound c4_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_6_1 : Tile := ⟨4,6,1,0,0,0,[],[],[(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_6_1_ok : Sound c4_6_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_6_3 : Tile := ⟨4,6,3,0,0,4,[],[(0,true),(0,false)],[(0,false),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_6_3_ok : Sound c4_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_7_3 : Tile := ⟨4,7,3,0,0,5,[],[(0,true),(0,false)],[(2,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_7_3_ok : Sound c4_7_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,6,0,true⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_9_4 : Tile := ⟨4,9,4,0,0,4,[],[(0,false),(0,false)],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_9_4_ok : Sound c4_9_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,8,0,true⟩,⟨3,8,2,false⟩,⟨2,8,1,true⟩,⟨2,8,2,true⟩,⟨2,7,0,true⟩,⟨2,6,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨0,8,1,false⟩,⟨1,8,2,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,6,0,false⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨1,7,1,true⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_0 : Tile := ⟨5,5,0,0,0,0,[],[],[(1,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_0_ok : Sound c5_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_1 : Tile := ⟨5,5,1,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_1_ok : Sound c5_5_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_2 : Tile := ⟨5,5,2,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_2_ok : Sound c5_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_0 : Tile := ⟨5,6,0,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_0_ok : Sound c5_6_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_1 : Tile := ⟨5,6,1,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_1_ok : Sound c5_6_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_2 : Tile := ⟨5,6,2,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_2_ok : Sound c5_6_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_3 : Tile := ⟨5,6,3,0,0,3,[],[(1,true),(0,true)],[(1,true),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_3_ok : Sound c5_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨3,5,2,true⟩,⟨3,5,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_7_3 : Tile := ⟨5,7,3,0,0,4,[],[(0,false),(1,true)],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_7_3_ok : Sound c5_7_3 :=
  sound_of_audit (es := [⟨0,6,0,true⟩,⟨0,5,0,true⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨0,6,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,5,0,false⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨2,6,1,true⟩,⟨2,6,2,true⟩,⟨2,6,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_8_4 : Tile := ⟨5,8,4,0,0,2,[],[(3,false)],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_8_4_ok : Sound c5_8_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,7,0,true⟩,⟨3,7,2,false⟩,⟨3,7,1,false⟩,⟨4,7,2,true⟩,⟨4,6,0,true⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,2,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,7,0,true⟩,⟨2,7,2,false⟩,⟨1,7,1,true⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_9_4 : Tile := ⟨5,9,4,0,0,2,[],[(3,true)],[(0,false),(1,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_9_4_ok : Sound c5_9_4 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,2,true⟩,⟨4,5,0,true⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,6,0,false⟩,⟨3,7,0,false⟩,⟨3,8,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,2,false⟩,⟨0,8,1,false⟩,⟨1,8,1,false⟩,⟨2,8,1,false⟩,⟨3,8,1,false⟩,⟨4,8,2,true⟩,⟨4,7,0,true⟩,⟨4,7,2,false⟩,⟨3,7,1,true⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,7,0,false⟩,⟨2,8,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c6_5_0 : Tile := ⟨6,5,0,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_0_ok : Sound c6_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨5,3,1,true⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_5_1 : Tile := ⟨6,5,1,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_1_ok : Sound c6_5_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,0,false⟩,⟨5,3,2,false⟩,⟨5,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨4,4,1,false⟩,⟨5,4,2,true⟩,⟨5,4,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_5_2 : Tile := ⟨6,5,2,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_2_ok : Sound c6_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_6_1 : Tile := ⟨6,6,1,0,2,0,[1, 4],[],[(0,true),(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_6_1_ok : Sound c6_6_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,0,0,true⟩,⟨5,5,0,true⟩,⟨5,5,2,false⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c6_6_3 : Tile := ⟨6,6,3,2,2,2,[4, 1],[(2,false),(0,false)],[(0,true),(2,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_6_3_ok : Sound c6_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c6_7_3 : Tile := ⟨6,7,3,0,2,2,[5],[(2,true),(0,false)],[(0,false),(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_7_3_ok : Sound c6_7_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,1,false⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,0,2,false⟩,⟨5,0,1,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,6,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,6,0,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=6 then [⟨0,6,2,true⟩,⟨0,6,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩] else []) (by decide +kernel)

def c6_9_4 : Tile := ⟨6,9,4,0,2,4,[6],[(0,false),(2,false)],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_9_4_ok : Sound c6_9_4 :=
  sound_of_audit (es := [⟨0,8,0,true⟩,⟨0,7,0,true⟩,⟨0,7,2,false⟩,⟨0,7,1,false⟩,⟨1,7,2,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,6,2,false⟩,⟨4,6,1,false⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,7,2,false⟩,⟨4,7,1,true⟩,⟨4,7,2,true⟩,⟨4,7,0,false⟩,⟨4,8,2,false⟩,⟨4,8,1,false⟩,⟨5,8,2,true⟩,⟨5,8,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,8,0,true⟩,⟨2,8,2,false⟩,⟨2,8,1,false⟩,⟨3,8,2,true⟩,⟨3,7,0,true⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,6,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨5,4,1,false⟩,⟨0,8,1,false⟩,⟨1,8,2,true⟩,⟨1,8,0,false⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=7 then [⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩] else if j=8 then [⟨0,8,1,false⟩] else []) (by decide +kernel)

def c7_5_0 : Tile := ⟨7,5,0,0,2,0,[2],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_0_ok : Sound c7_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨6,1,2,true⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,2,false⟩,⟨6,3,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,4,0,false⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else []) (by decide +kernel)

def c7_5_1 : Tile := ⟨7,5,1,1,2,0,[3],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_1_ok : Sound c7_5_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,3,1,true⟩,⟨6,3,2,true⟩,⟨6,2,0,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,4,0,true⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨6,2,1,true⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c7_5_2 : Tile := ⟨7,5,2,1,2,0,[2],[],[(5,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_2_ok : Sound c7_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,2,false⟩,⟨6,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,3,0,true⟩,⟨6,3,2,false⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨6,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else []) (by decide +kernel)

def c7_6_0 : Tile := ⟨7,6,0,4,2,0,[3, 0],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_0_ok : Sound c7_6_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨6,3,1,true⟩,⟨5,3,1,true⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,2,true⟩,⟨6,2,0,false⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨6,4,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,0,0,false⟩,⟨6,1,2,false⟩,⟨6,1,1,false⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_6_1 : Tile := ⟨7,6,1,0,2,0,[4],[],[(2,true),(1,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_1_ok : Sound c7_6_1 :=
  sound_of_audit (es := [⟨0,5,0,true⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨6,1,2,true⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,3,1,true⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c7_6_2 : Tile := ⟨7,6,2,5,2,0,[0, 3],[],[(1,true),(0,false),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_2_ok : Sound c7_6_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨6,0,1,true⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,2,false⟩,⟨6,3,1,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,5,2,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,4,0,true⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,5,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_6_3 : Tile := ⟨7,6,3,2,2,3,[1],[(0,false),(3,false)],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_3_ok : Sound c7_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,5,0,true⟩,⟨6,5,2,false⟩,⟨5,5,1,true⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,1,2,false⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,0,0,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨4,3,1,false⟩,⟨5,3,1,false⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_7_3 : Tile := ⟨7,7,3,5,2,3,[2],[(0,true),(0,false),(1,false)],[(5,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_7_3_ok : Sound c7_7_3 :=
  sound_of_audit (es := [⟨0,6,0,true⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,4,0,true⟩,⟨4,4,2,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,3,0,true⟩,⟨6,3,2,false⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,5,2,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,6,2,false⟩,⟨5,6,1,true⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨6,1,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,6,0,true⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨2,6,1,true⟩,⟨2,6,2,true⟩,⟨2,6,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=6 then [⟨0,6,1,false⟩] else []) (by decide +kernel)

def c7_8_4 : Tile := ⟨7,8,4,2,2,2,[6, 1],[(0,false),(1,true),(0,true)],[(0,true),(0,true),(1,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_8_4_ok : Sound c7_8_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,0,1,true⟩,⟨6,0,2,true⟩,⟨6,7,0,true⟩,⟨6,7,2,false⟩,⟨5,7,1,true⟩,⟨4,7,1,true⟩,⟨4,7,2,true⟩,⟨4,6,0,true⟩,⟨4,5,0,true⟩,⟨4,5,2,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,6,2,false⟩,⟨5,6,1,true⟩,⟨4,6,1,true⟩,⟨3,6,1,true⟩,⟨3,6,2,true⟩,⟨3,6,0,false⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,7,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,0,false⟩,⟨5,3,2,false⟩,⟨5,3,1,false⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,4,0,false⟩,⟨5,5,0,false⟩,⟨5,6,0,false⟩,⟨5,7,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,1,2,false⟩,⟨6,1,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,1,false⟩,⟨2,6,2,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,2,false⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,6,0,false⟩,⟨1,7,2,false⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=7 then [⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩] else []) (by decide +kernel)

def c7_9_4 : Tile := ⟨7,9,4,2,2,4,[2],[(5,true)],[(0,false),(0,false),(1,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_9_4_ok : Sound c7_9_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,8,0,true⟩,⟨1,8,2,false⟩,⟨0,8,1,true⟩,⟨0,8,2,true⟩,⟨0,7,0,true⟩,⟨0,7,2,false⟩,⟨6,3,1,true⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,0,false⟩,⟨2,7,0,false⟩,⟨2,8,2,false⟩,⟨2,8,1,false⟩,⟨3,8,1,false⟩,⟨4,8,1,false⟩,⟨5,8,1,false⟩,⟨6,8,2,true⟩,⟨6,7,0,true⟩,⟨6,7,2,false⟩,⟨5,7,1,true⟩,⟨4,7,1,true⟩,⟨3,7,1,true⟩,⟨2,7,1,true⟩,⟨1,7,1,true⟩,⟨1,7,2,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,1,false⟩,⟨5,6,1,false⟩,⟨6,6,2,true⟩,⟨6,5,0,true⟩,⟨6,5,2,false⟩,⟨5,5,1,true⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,2,false⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,8,0,true⟩,⟨5,7,0,true⟩,⟨5,6,0,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,6,0,false⟩,⟨4,7,0,false⟩,⟨4,8,0,false⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,8,0,true⟩,⟨3,7,0,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=6 then [⟨0,6,1,false⟩] else if j=7 then [⟨0,7,1,false⟩] else if j=8 then [⟨0,8,1,false⟩] else []) (by decide +kernel)

set_option maxHeartbeats 1500000 in
theorem cover4 (n s r : ℕ) (ht : n=4) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c4_5_1,0,(s-r-4)/2,0,c4_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_1] <;> omega
      refine ⟨c4_7_3,(r-3)/2,(s-r-4)/2,0,c4_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c4_5_0,0,(s-r-5)/2,0,c4_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c4_5_2,0,(s-r-3)/2,0,c4_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_2] <;> omega
    refine ⟨c4_9_4,(r-4)/2,(s-r-5)/2,0,c4_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_9_4] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c4_6_1,0,(s-r-5)/2,0,c4_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_6_1] <;> omega
  refine ⟨c4_6_3,(r-3)/2,(s-r-3)/2,0,c4_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_6_3] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover5 (n s r : ℕ) (ht : n=5) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (_hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c5_5_1,0,(s-r-4)/2,0,c5_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_1] <;> omega
      refine ⟨c5_7_3,(r-3)/2,(s-r-4)/2,0,c5_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c5_5_0,0,(s-r-5)/2,0,c5_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c5_5_2,0,(s-r-3)/2,0,c5_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_2] <;> omega
    refine ⟨c5_9_4,(r-4)/2,(s-r-5)/2,0,c5_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_9_4] <;> omega
  by_cases h3 : r%2=1
  · by_cases h1 : r≤2
    · refine ⟨c5_6_1,0,(s-r-5)/2,0,c5_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_1] <;> omega
    refine ⟨c5_6_3,(r-3)/2,(s-r-3)/2,0,c5_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_3] <;> omega
  by_cases h2 : r=0
  · refine ⟨c5_6_0,0,(s-r-6)/2,0,c5_6_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_0] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c5_6_2,0,(s-r-4)/2,0,c5_6_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_2] <;> omega
  refine ⟨c5_8_4,(r-4)/2,(s-r-4)/2,0,c5_8_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_8_4] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover6 (n s r : ℕ) (ht : 6≤n ∧ n%2=0) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c6_5_1,0,(s-r-4)/2,(n-6)/2,c6_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_1] <;> omega
      refine ⟨c6_7_3,(r-3)/2,(s-r-4)/2,(n-6)/2,c6_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c6_5_0,0,(s-r-5)/2,(n-6)/2,c6_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c6_5_2,0,(s-r-3)/2,(n-6)/2,c6_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_2] <;> omega
    refine ⟨c6_9_4,(r-4)/2,(s-r-5)/2,(n-6)/2,c6_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_9_4] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c6_6_1,0,(s-r-5)/2,(n-6)/2,c6_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_6_1] <;> omega
  refine ⟨c6_6_3,(r-3)/2,(s-r-3)/2,(n-6)/2,c6_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_6_3] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover7 (n s r : ℕ) (ht : 7≤n ∧ n%2=1) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (_hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c7_5_1,0,(s-r-4)/2,(n-7)/2,c7_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_1] <;> omega
      refine ⟨c7_7_3,(r-3)/2,(s-r-4)/2,(n-7)/2,c7_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c7_5_0,0,(s-r-5)/2,(n-7)/2,c7_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c7_5_2,0,(s-r-3)/2,(n-7)/2,c7_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_2] <;> omega
    refine ⟨c7_9_4,(r-4)/2,(s-r-5)/2,(n-7)/2,c7_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_9_4] <;> omega
  by_cases h3 : r%2=1
  · by_cases h1 : r≤2
    · refine ⟨c7_6_1,0,(s-r-5)/2,(n-7)/2,c7_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_1] <;> omega
    refine ⟨c7_6_3,(r-3)/2,(s-r-3)/2,(n-7)/2,c7_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_3] <;> omega
  by_cases h2 : r=0
  · refine ⟨c7_6_0,0,(s-r-6)/2,(n-7)/2,c7_6_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_0] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c7_6_2,0,(s-r-4)/2,(n-7)/2,c7_6_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_2] <;> omega
  refine ⟨c7_8_4,(r-4)/2,(s-r-4)/2,(n-7)/2,c7_8_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_8_4] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover (n s r : ℕ) (ht : 4 ≤ n) (hs : 3 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h : 5 ≤ s
  · by_cases h4 : n = 4
    · exact cover4 n s r h4 h hr hp
    by_cases h5 : n = 5
    · exact cover5 n s r h5 h hr hp
    by_cases h6 : n%2 = 0
    · exact cover6 n s r (by omega) h hr hp
    exact cover7 n s r (by omega) h hr hp
  by_cases h5 : s=3
  · by_cases h4 : r=0
    · by_cases h2 : n%2=0
      · by_cases h1 : n%4≤1
        · refine ⟨c4_3_0,0,0,(n-4)/4,c4_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_3_0] <;> omega
        refine ⟨c6_3_0,0,0,(n-6)/4,c6_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_3_0] <;> omega
      by_cases h1 : n%4≤1
      · refine ⟨c5_3_0,0,0,(n-5)/4,c5_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_3_0] <;> omega
      refine ⟨c7_3_0,0,0,(n-7)/4,c7_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_3_0] <;> omega
    by_cases h2 : n%2=0
    · by_cases h1 : n%4≤1
      · refine ⟨c4_3_1,0,0,(n-4)/4,c4_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_3_1] <;> omega
      refine ⟨c6_3_1,0,0,(n-6)/4,c6_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_3_1] <;> omega
    by_cases h1 : n%4≤1
    · refine ⟨c5_3_1,0,0,(n-5)/4,c5_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_3_1] <;> omega
    refine ⟨c7_3_1,0,0,(n-7)/4,c7_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_3_1] <;> omega
  by_cases h4 : r=0
  · refine ⟨c5_4_0,0,0,(n-5)/2,c5_4_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_0] <;> omega
  by_cases h3 : r=1
  · by_cases h2 : n%2=0
    · refine ⟨c4_4_1,0,0,(n-4)/2,c4_4_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_4_1] <;> omega
    refine ⟨c5_4_1,0,0,(n-5)/2,c5_4_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_1] <;> omega
  refine ⟨c5_4_2,0,0,(n-5)/2,c5_4_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_2] <;> omega
end Tile

variable [NeZero m]

def GridCover (t s : ℕ) (a b : ZMod m) :=
  ∀ z : ZMod m, ∃ i < t, ∃ j < s, (i:ZMod m)*a+j*b = z

omit [NeZero m] in
theorem cast_lift {t s : ℕ} (hm : m = t*s) (a b : ℕ) (h : (a:ZMod s) = b) :
    (t:ZMod m)*a = (t:ZMod m)*b := by
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  rw [ZMod.natCast_eq_natCast_iff] at h
  rw [hm]
  exact h.mul_left' t

theorem choose_residue (s a : ℕ) [NeZero s] (h : a.Coprime s) (x : ZMod s) :
    ∃ j < s, (j:ZMod s) * a = x := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h
  exact ⟨(x*↑u⁻¹).val,ZMod.val_lt _,by rw [ZMod.natCast_zmod_val,← hu,mul_assoc,Units.inv_mul,mul_one]⟩

theorem grid_cover {t s a b u : ℕ} [NeZero t] [NeZero s]
    (hm : m=t*s) (hb : b=t*u) (hu : u.Coprime s) (ha : a.Coprime t) :
    GridCover t s (a:ZMod m) b := by
  let π := ZMod.castHom (show t ∣ m from ⟨s,hm⟩) (ZMod t)
  intro z
  obtain ⟨i,hi,he⟩ := choose_residue t a ha (π z)
  let y := z - i*(a:ZMod m)
  have ht : t ∣ y.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast π, ZMod.natCast_zmod_val]
    simp [y,he]
  obtain ⟨k,hk⟩ := ht
  obtain ⟨j,hj,hj'⟩ := choose_residue s u hu k
  have e := cast_lift hm (j*u) k (by simpa using hj')
  have hh : (j:ZMod m)*b = y := by
    rw [← ZMod.natCast_zmod_val y,hk,Nat.cast_mul,← e,hb]
    push_cast
    ring
  exact ⟨i,hi,j,hj,by rw [hh]; unfold y; abel⟩

omit [NeZero m] in
theorem GridCover.negB {t s : ℕ} {a b : ZMod m} (h : GridCover t s a b)
    (e : (s:ZMod m)*b=0) : GridCover t s a (-b) := by
  intro z
  obtain ⟨i,hi,j,hj,rfl⟩ := h z
  by_cases hj' : j=0
  · exact ⟨i,hi,j,hj,by simp [hj']⟩
  refine ⟨i,hi,s-j,by omega,?_⟩
  rw [Nat.cast_sub hj.le, mul_neg,sub_mul,e]
  simp

structure Frame (t s r : ℕ) (a b : ZMod m) : Prop where
  dim : m=t*s
  side : 3 ≤ s
  twist : 2*r ≤ s
  parity : ¬ (t%2=0 ∧ s%2=0 ∧ r%2=0)
  lap : (s:ZMod m)*b=0
  seam : (t:ZMod m)*a=(r:ZMod m)*b
  cover : GridCover t s a b

theorem frame {a b t : ℕ} (ha : a.Coprime b) (hp : 0 < b) (hl : 2*b < m)
    (ht : t=b.gcd m) :
    ∃ s r, Frame t s r (a:ZMod m) b ∨ Frame t s r (a:ZMod m) (-(b:ZMod m)) := by
  subst t
  let t := b.gcd m
  let s := m/t
  let u := b/t
  have tp : 0<t := Nat.gcd_pos_of_pos_left _ hp
  have hm : m=t*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hb : b=t*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hu : u.Coprime s := Nat.coprime_div_gcd_div_gcd tp
  have hat : a.Coprime t := ha.of_dvd_right (Nat.gcd_dvd_left _ _)
  have hs : 3 ≤ s := by
    have ht : t ≤ b := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
    by_contra! he
    nlinarith
  let : NeZero t := ⟨tp.ne'⟩
  let : NeZero s := ⟨by omega⟩
  have cv := grid_cover hm hb hu hat
  have lap : (s:ZMod m)*b=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨u,by rw [hm,hb]; ring⟩
  obtain ⟨r,hr,he⟩ := choose_residue s u hu a
  have se : (t:ZMod m)*a=(r:ZMod m)*b := by
    rw [← cast_lift hm (r*u) a (by simpa using he),hb]
    push_cast
    ring
  have par : ¬ (t%2=0 ∧ s%2=0 ∧ r%2=0) := by
    rintro ⟨et,es,er⟩
    let π := ZMod.castHom (show 2 ∣ s by omega) (ZMod 2)
    have hr' : (r:ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    have ha' : 2 ∣ a := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast π, ← he,map_mul,map_natCast,hr',zero_mul]
    have he' := Nat.dvd_gcd ha' (show 2 ∣ t by omega)
    rw [hat.gcd_eq_one] at he'
    omega
  by_cases z : 2*r ≤ s
  · exact ⟨s,r,.inl ⟨hm,hs,z,par,lap,se,cv⟩⟩
  refine ⟨s,s-r,.inr ⟨hm,hs,by omega,by change ¬ (t%2=0 ∧ _); omega,?_,?_,cv.negB lap⟩⟩
  · rwa [mul_neg,neg_eq_zero]
  · change (t:ZMod m)*a = _
    rw [se,Nat.cast_sub hr.le, mul_neg,sub_mul,lap]
    simp

theorem mem_total {v : V} {w : ℕ → W V} {i : ℕ} (hi : i < n) (hv : v ∈ w i) :
    v ∈ total n w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total, sum_range_succ,Multiset.mem_add]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact .inr hv
    · exact .inl (ih h)

theorem card_total (n : ℕ) (w : ℕ → W V) (k : ℕ) (h : ∀ i < n, (w i).card = k) :
    (total n w).card = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,sum_range_succ,Multiset.card_add,h _ (by omega),Nat.succ_mul]
    exact congrArg (·+k) (ih fun i hi => h i (by omega))

variable [DecidableEq V]

def Goal (G : SimpleGraph V) := ∃ v : V, ∃ p : G.Walk v v, p.IsHamiltonianCycle

theorem byCoverage [Fintype V] {v : V} (p : G.Walk v v) (hp : p.length = Fintype.card V)
    (hl : 3 ≤ p.length) (h : ∀ w, w ∈ p.support) : Goal G := by
  classical
  have hn : ¬ p.Nil := fun hnil => by have := Walk.length_eq_zero_iff.mpr hnil; omega
  have he : p.support.tail.toFinset = univ := by
    apply eq_univ_of_forall
    intro w
    apply List.mem_toFinset.mpr
    rcases p.mem_support_iff.mp (h w) with rfl|hw
    · exact Walk.end_mem_tail_support hn
    · exact hw
  have hd : p.support.tail.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist _).eq_of_length
    rw [← List.card_toFinset, he, card_univ, List.length_tail, Walk.length_support, hp]
    omega
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,hl⟩, hp⟩⟩
  rwa [p.support_tail_of_not_nil hn]

def Together (i j : ZMod m → V) : Prop :=
  ∀ v : V, (∃ z, i z = v) ∨ (∃ z, j z = v)

structure Rims (G : SimpleGraph V) (I J : ZMod m → V) (a b : ZMod m) : Prop where
  left : ∀ z, G.Adj (I z) (I (z+a))
  right : ∀ z, G.Adj (J z) (J (z+b))
  spoke : ∀ z, G.Adj (I z) (J z)
  cover : Together I J

variable {I J : ZMod m → V} {α β : ZMod m}

omit [NeZero m] [DecidableEq V] in
theorem Rims.negB (H : Rims G I J α β) : Rims G I J α (-β) :=
  ⟨H.left,fun z => by simpa using (H.right (z + -β)).symm,H.spoke,H.cover⟩

theorem Circuit.goal [Fintype V] {w : W V} (h : Circuit G w)
    (hcard : w.card = Fintype.card V) (hn : 3 ≤ w.card) (hc : ∀ v : V, v ∈ w) : Goal G := by
  obtain ⟨x,p,hp⟩ := h
  have hl := congrArg Multiset.card hp
  simp only [Multiset.coe_card,Walk.length_support,Multiset.card_add,one,Multiset.card_singleton] at hl
  apply byCoverage p (by omega) (by omega)
  intro v
  change v ∈ (p.support : W V)
  rw [hp]
  exact Multiset.mem_add.mpr (.inl (hc v))

omit [NeZero m] in
theorem Frame.solve [Fintype V] {t s r : ℕ} (f : Frame t s r α β)
    (H : Rims G I J α β) (ht : 4 ≤ t) (hv : Fintype.card V = 2*m) : Goal G := by
  let u (i j : ℕ) := (i:ZMod m)*α+j*β
  let g (i j : ℕ) : Cell V := {A := J (u i j), B := I (u i j)}
  have hh : Tile.Plain G t s r g := by
    refine ⟨fun i _ j _ => (H.spoke (u i j)).symm,?_,?_,?_⟩
    · intro i _ j hj
      have e : u i (Tile.wrap s (j+1)) = u i j + β := by
        unfold Tile.wrap u
        split
        · push_cast; ring
        · have he : j+1=s := by omega
          have hz := f.lap
          rw [← he,Nat.cast_succ] at hz
          push_cast
          linear_combination -hz
      change G.Adj (J _) (J _)
      rw [e]
      exact H.right _
    · intro i _ j _
      have e : u (i+1) j = u i j + α := by unfold u; push_cast; ring
      change G.Adj (I _) (I _)
      rw [e]
      exact H.left _
    · intro i hi j hj
      have e : u 0 (shift s r j) = u i j + α := by
        have he := f.seam
        rw [← hi,Nat.cast_succ] at he
        unfold u shift
        split
        · push_cast
          linear_combination -he
        · rw [Nat.cast_sub (by omega)]
          push_cast
          linear_combination -he - f.lap
      change G.Adj (I _) (I _)
      rw [e]
      exact H.left _
  have h := (Tile.cover t s r ht f.side f.twist f.parity).realize hh
  have hc : (Tile.basicMass t s g).card = t*(s*2) :=
    card_total t _ _ fun i _ => card_total s _ _ fun j _ => by simp [Tile.atom,one]
  have hs := f.side
  apply h.goal
  · rw [hc,hv,f.dim]; ring
  · rw [hc]; nlinarith
  · intro v
    rcases H.cover v with ⟨z,rfl⟩|⟨z,rfl⟩ <;>
      obtain ⟨i,hi,j,hj,he⟩ := f.cover z <;>
      apply mem_total hi <;> apply mem_total hj <;>
      simp [Tile.atom,one,g,u,he]

section Arcs
omit [NeZero m] [DecidableEq V]

theorem Lane.close (h : Lane G x y a) (e : G.Adj y x) : Circuit G a := by
  obtain ⟨b,h,rfl⟩ := h
  simpa using (h.trans (Sweep.link (Link.edge e))).close

/-- Enumerate an orbit beginning just beyond the first deleted edge. -/
def pos (z u : ZMod m) (i : ℕ) := z+(i:ZMod m)*u
def spanW (I : ZMod m → V) (z u : ZMod m) (i j : ℕ) :=
  total (j-i) (fun k => one (I (pos z u (i+k+1))))

theorem combine (I : ZMod m → V) (z u : ZMod m) {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    spanW I z u i j + spanW I z u j k = spanW I z u i k := by
  unfold spanW
  rw [show k-i = (j-i)+(k-j) by omega,total_add]
  congr 1
  exact total_eq fun a _ => by rw [show i+(j-i+a)=j+a by omega]

theorem segment (I : ZMod m → V) (z u : ZMod m) (i j : ℕ) {x y : ZMod m}
    (h : ∀ p, G.Adj (I p) (I (p+u))) (hi : i < j)
    (hx : pos z u i + u = x) (hy : pos z u j = y) :
    Lane G (I x) (I y) (spanW I z u i j) := by
  have hl (k : ℕ) : pos z u (k+1) = pos z u k + u := by
    simp [pos,add_mul,add_assoc]
  have e : ∀ k < j-i-1, G.Adj (I (pos z u (i+k+1))) (I (pos z u (i+(k+1)+1))) := by
    intro k _
    rw [show i+(k+1)+1=i+k+1+1 by omega,hl (i+k+1)]
    exact h _
  have hs := Lane.row (j-i-1) (fun k => I (pos z u (i+k+1))) e
  simp only [Nat.add_zero,show i+(j-i-1)+1=j by omega,show j-i-1+1=j-i by omega,
    hl i,hx,hy] at hs
  exact hs

def belt (I : ZMod m → V) (g d : ℕ) (u v : ZMod m) :=
  total g (fun k => spanW I (k*v) u 0 d)

theorem belt_card (I : ZMod m → V) (g d : ℕ) (u v : ZMod m) :
    (belt I g d u v).card = g*d := by
  apply card_total
  intro i _
  unfold spanW
  rw [Nat.sub_zero,card_total _ _ 1 (fun k _ => by simp [one]),mul_one]

theorem belt_mem (I : ZMod m → V) {g d : ℕ} {u v : ZMod m} (h : GridCover g d v u) (z : ZMod m) :
    I z ∈ belt I g d u v := by
  obtain ⟨k,hk,j,hj,e⟩ := h (z-u)
  apply mem_total hk
  unfold spanW
  rw [Nat.sub_zero]
  apply mem_total hj
  have he : pos ((k:ZMod m)*v) u (j+1) = z := by
    unfold pos
    push_cast
    linear_combination e
  simp [one,he]

structure Orbits (m g d t s : ℕ) (u v : ZMod m) : Prop where
  dimL : m=g*d
  dimR : m=t*s
  coverL : GridCover g d v u
  coverR : GridCover t s u v
  lapL : (d:ZMod m)*u = 0
  lapR : (s:ZMod m)*v = 0

def traceMass (I J : ZMod m → V) (g d t s : ℕ) (u v : ZMod m) :=
  belt I g d u v + belt J t s v u

variable {g d t s : ℕ}

end Arcs

omit [NeZero m] in
theorem Orbits.solve [Fintype V] (h : Orbits m g d t s α β)
    (H : Rims G I J α β) (hv : Fintype.card V = 2*m) (hm : 100 < m)
    (p : Circuit G (traceMass I J g d t s α β)) : Goal G := by
  have hw : (traceMass I J g d t s α β).card = 2*m := by
    rw [traceMass,Multiset.card_add,belt_card,belt_card,← h.dimL,← h.dimR,two_mul]
  apply p.goal (hw.trans hv.symm) (by omega)
  intro v
  rw [traceMass,Multiset.mem_add]
  rcases H.cover v with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact .inl (belt_mem I h.coverL _)
  · exact .inr (belt_mem J h.coverR _)

section Cases
omit [NeZero m] [DecidableEq V]
theorem belt_one (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 1 d u v = spanW I 0 u 0 d := by simp [belt,total]
theorem belt_two (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 2 d u v = spanW I 0 u 0 d + spanW I v u 0 d := by
  simp [belt,total,sum_range_succ]
theorem belt_three (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 3 d u v = spanW I 0 u 0 d + spanW I v u 0 d + spanW I (2*v) u 0 d := by
  simp [belt,total,sum_range_succ]

set_option maxHeartbeats 1800000 in
theorem arc0 {b c : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hc : (c:ZMod m)*b = 1)
    (h : m < 2*c ∧ 4 < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  subst b
  push_cast at hc
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 0) (spanW I 0 1 4 m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 2) (spanW J 0 (3:ZMod m) 0 (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a11 : Lane G (J 5) (J 1) (spanW J 0 (3:ZMod m) (2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J 4) (J 0) (spanW J 0 (3:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a02.rev.fuse a11 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a01 (H.spoke _).symm
  have b5 := b4.fuse a12 (H.spoke _)
  have p := b5.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=2*c-(m)) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc1 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*b < 2+m ∧ 2+2*m < 3*c ∧ 4+2*m < 3*c ∧ 4*c < 4+3*m ∧ 0 < b ∧ 2 < b ∧ 2+c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2 ≤ 4*b by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 2*c ≤ 4+2*m by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show c ≤ 4+m by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 2 ≤ 5*b by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I (4*b-(2))) (spanW I 0 1 (3*b) (4*b-(2))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w2]; push_cast; ring
  have a06 : Lane G (I (4*b-(1))) (I (5*b-(2))) (spanW I 0 1 (4*b-(2)) (5*b-(2))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w2]; push_cast; ring
    · simp only [pos,w5]; push_cast; ring
  have a07 : Lane G (I (5*b-(1))) (I 0) (spanW I 0 1 (5*b-(2)) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w5]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J (4*b-(1))) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (4+m-(c))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination -1*hc
  have a13 : Lane G (J (5*b-(1))) (J 2) (spanW J 0 (b:ZMod m) (4+m-(c)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination -1*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J (4*b-(2))) (spanW J 0 (b:ZMod m) (2*c-(m)) (4+2*m-(2*c))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination -2*hc
  have a15 : Lane G (J (5*b-(2))) (J 1) (spanW J 0 (b:ZMod m) (4+2*m-(2*c)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination -2*hc
    · simp only [pos]; linear_combination 1*hc
  have a16 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a17 : Lane G (J (1+3*b)) (J 0) (spanW J 0 (b:ZMod m) (2+c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a15.rev (H.spoke _)
  have b4 := b3.fuse a06.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a16.rev (H.spoke _)
  have b12 := b11.fuse a02 (H.spoke _).symm
  have b13 := b12.fuse a14 (H.spoke _)
  have b14 := b13.fuse a05.rev (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5*b-(2)) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4*b-(2)) (k:=5*b-(2)) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=4*b-(2)) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=4+2*m-(2*c)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=4+2*m-(2*c)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=4+m-(c)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=4+m-(c)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=3*c-(2*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc2 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 4*m < 1+5*c ∧ 2 < b ∧ 1+c < m ∧ 2+3*b < m ∧ 2+c < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 1+4*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 1+5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2+2*c by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 2+3*c by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (4+b)) (spanW I 0 1 (2+b) (4+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (5+b)) (I (2+2*b)) (spanW I 0 1 (4+b) (2+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (3+2*b)) (I (4+2*b)) (spanW I 0 1 (2+2*b) (4+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a06 : Lane G (I (5+2*b)) (I (2+3*b)) (spanW I 0 1 (4+2*b) (2+3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a07 : Lane G (I (3+3*b)) (I 0) (spanW I 0 1 (2+3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (5+b)) (spanW J 0 (b:ZMod m) 0 (1+5*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+2*b)) (J (4+b)) (spanW J 0 (b:ZMod m) (1+5*c-(4*m)) (1+4*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 4*hc
  have a12 : Lane G (J (4+2*b)) (J 3) (spanW J 0 (b:ZMod m) (1+4*c-(3*m)) (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 4*hc
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a13 : Lane G (J (3+b)) (J (3+2*b)) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (2+3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a14 : Lane G (J (3+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+3*c-(2*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J (2+2*b)) (spanW J 0 (b:ZMod m) (2*c-(m)) (2+2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a16 : Lane G (J (2+3*b)) (J 1) (spanW J 0 (b:ZMod m) (2+2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a17 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a16.rev (H.spoke _)
  have b4 := b3.fuse a06.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a03.rev (H.spoke _).symm
  have b7 := b6.fuse a13 (H.spoke _)
  have b8 := b7.fuse a05 (H.spoke _).symm
  have b9 := b8.fuse a12 (H.spoke _)
  have b10 := b9.fuse a01 (H.spoke _).symm
  have b11 := b10.fuse a10 (H.spoke _)
  have b12 := b11.fuse a04 (H.spoke _).symm
  have b13 := b12.fuse a15.rev (H.spoke _)
  have b14 := b13.fuse a02.rev (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=2+3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4+2*b) (k:=2+3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+2*b) (k:=4+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4+b) (k:=2+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=4+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+2*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=2+2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+3*c-(2*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=2+3*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=1+4*c-(3*m)) (k:=3*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=1+5*c-(4*m)) (k:=1+4*c-(3*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc3 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2+m < 3*c ∧ 0 < b ∧ 2 < b ∧ 2 < c ∧ 2*c < m ∧ 3*b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J 1) (spanW J 0 (b:ZMod m) (3*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a14 : Lane G (J (1+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+c) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J 0) (spanW J 0 (b:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a12.rev (H.spoke _)
  have b4 := b3.fuse a03 (H.spoke _).symm
  have b5 := b4.fuse a10.rev (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a11.rev (H.spoke _)
  have b8 := b7.fuse a04.rev (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a02 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=3*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc4 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 0 < b ∧ 2 < b ∧ 0 < c ∧ 2 < c ∧ 3*b < m ∧ 3*c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 1) (spanW J 0 (b:ZMod m) 2 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a13 : Lane G (J (1+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+c) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J 3) (spanW J 0 (b:ZMod m) (2*c) (3*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; push_cast; linear_combination 3*hc
  have a15 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) (3*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 3*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a14 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a10 (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=3*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc5 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2*m < 3*c ∧ 4*c < 3*m ∧ 5 < b ∧ 5+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 6) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (6*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 2) (spanW J 0 (b:ZMod m) (6*c-(4*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a13 : Lane G (J (2+b)) (J 5) (spanW J 0 (b:ZMod m) (2*c-(m)) (5*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a14 : Lane G (J (5+b)) (J 1) (spanW J 0 (b:ZMod m) (5*c-(3*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a14.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(3*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=5*c-(3*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(4*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=6*c-(4*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc6 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 3*c < 2*m ∧ 3*m < 5*c ∧ 5 < b ∧ 5+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 5) (spanW J 0 (b:ZMod m) 0 (5*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+b)) (J 2) (spanW J 0 (b:ZMod m) (5*c-(3*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a12 : Lane G (J (2+b)) (J 1) (spanW J 0 (b:ZMod m) (2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 6) (spanW J 0 (b:ZMod m) c (6*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 3) (spanW J 0 (b:ZMod m) (6*c-(3*m)) (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a15 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) (3*c-(m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a01 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a13.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a12 (H.spoke _)
  have b8 := b7.fuse a00 (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(3*m)) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=6*c-(3*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(3*m)) (k:=2*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc8 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2*m < 3*c ∧ 3*m < 4*c ∧ 5*c < 4*m ∧ 6 < b ∧ 6+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 6*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 5*m ≤ 7*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 6) (spanW I 0 1 2 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 7) (I b) (spanW I 0 1 6 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (6+b)) (spanW I 0 1 (2+b) (6+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (7+b)) (I 0) (spanW I 0 1 (6+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 7) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (7*c-(5*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
  have a12 : Lane G (J (7+b)) (J 2) (spanW J 0 (b:ZMod m) (7*c-(5*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a13 : Lane G (J (2+b)) (J 6) (spanW J 0 (b:ZMod m) (2*c-(m)) (6*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(4*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a14.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=6+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=6+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=6) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(4*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=6*c-(4*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=7*c-(5*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=7*c-(5*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc9 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : m < 2*c ∧ 5*c < 3*m ∧ 2*m < 4*c ∧ 5 < b ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 2) (spanW J 0 (b:ZMod m) 0 (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a11 : Lane G (J (2+b)) (J 6) (spanW J 0 (b:ZMod m) (2*c-(m)) (6*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(3*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 3) (spanW J 0 (b:ZMod m) c (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a14 : Lane G (J (3+b)) (J 5) (spanW J 0 (b:ZMod m) (3*c-(m)) (5*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a15 : Lane G (J (5+b)) (J 0) (spanW J 0 (b:ZMod m) (5*c-(2*m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a11.rev (H.spoke _)
  have b6 := b5.fuse a03.rev (H.spoke _).symm
  have b7 := b6.fuse a13 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a14.rev (H.spoke _)
  have b10 := b9.fuse a04 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(2*m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=5*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(3*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=6*c-(3*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc10 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 4*c < 2*m ∧ 2*m < 5*c ∧ 5 < b ∧ 2*c < m ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 5) (spanW J 0 (b:ZMod m) 0 (5*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+b)) (J 3) (spanW J 0 (b:ZMod m) (5*c-(2*m)) (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J 1) (spanW J 0 (b:ZMod m) (3*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 6) (spanW J 0 (b:ZMod m) c (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 2) (spanW J 0 (b:ZMod m) (6*c-(2*m)) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J 0) (spanW J 0 (b:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a12.rev (H.spoke _)
  have b4 := b3.fuse a04 (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a01 (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=6*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(2*m)) (k:=3*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc12 {b c : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*c < 2*m ∧ 2*m < 6*c ∧ 0 < b ∧ 2*c < m ∧ 6+3 < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  subst b
  push_cast at hc
  have w0 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 7*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 6) (spanW I 0 1 4 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I 7) (I 9) (spanW I 0 1 6 (6+3)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I 10) (I 0) (spanW I 0 1 (6+3) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 6) (spanW J 0 (3:ZMod m) 0 (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a11 : Lane G (J 9) (J 1) (spanW J 0 (3:ZMod m) (6*c-(2*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J 4) (J 7) (spanW J 0 (3:ZMod m) c (7*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
  have a13 : Lane G (J 10) (J 2) (spanW J 0 (3:ZMod m) (7*c-(2*m)) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J 5) (J 0) (spanW J 0 (3:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a04.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a14 (H.spoke _)
  have p := b9.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=6+3) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=6+3) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=6) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=7*c-(2*m)) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=c) (k:=7*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc13 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*c < 2*m ∧ m < 3*c ∧ 5 < b ∧ 0 < c ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 6) (spanW J 0 (b:ZMod m) (3*c-(m)) (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(2*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 2) (spanW J 0 (b:ZMod m) c (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J 5) (spanW J 0 (b:ZMod m) (2*c) (5*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a15 : Lane G (J (5+b)) (J 0) (spanW J 0 (b:ZMod m) (5*c-(m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a13.rev (H.spoke _)
  have b4 := b3.fuse a03 (H.spoke _).symm
  have b5 := b4.fuse a14 (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=5*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=6*c-(2*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc14 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 6*m < 10*c ∧ 18*c < 11*m ∧ 9*m < 15*c ∧ m < 2*c ∧ 8*c < 5*m ∧ b < 7 ∧ 4*m < 7*c ∧ b < 9 ∧ 0 < b ∧ 2 < b ∧ 18+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show 6*m ≤ 10*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 10*m ≤ 18*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 11*m ≤ 19*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 5*m ≤ 9*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I 9) (spanW I 0 1 (2+b) 9) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I 10) (I (9+b)) (spanW I 0 1 9 (9+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (10+b)) (I 18) (spanW I 0 1 (9+b) 18) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a06 : Lane G (I 19) (I (18+b)) (spanW I 0 1 18 (18+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a07 : Lane G (I (19+b)) (I 0) (spanW I 0 1 (18+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 10) (spanW J 0 (b:ZMod m) 0 (10*c-(6*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 10*hc
  have a11 : Lane G (J (10+b)) (J 2) (spanW J 0 (b:ZMod m) (10*c-(6*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 10*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a12 : Lane G (J (2+b)) (J 9) (spanW J 0 (b:ZMod m) (2*c-(m)) (9*c-(5*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 9*hc
  have a13 : Lane G (J (9+b)) (J 19) (spanW J 0 (b:ZMod m) (9*c-(5*m)) (19*c-(11*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 9*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 19*hc
  have a14 : Lane G (J (19+b)) (J 1) (spanW J 0 (b:ZMod m) (19*c-(11*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 19*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 3) (spanW J 0 (b:ZMod m) c (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a16 : Lane G (J (3+b)) (J 18) (spanW J 0 (b:ZMod m) (3*c-(m)) (18*c-(10*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 18*hc
  have a17 : Lane G (J (18+b)) (J 0) (spanW J 0 (b:ZMod m) (18*c-(10*m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 18*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a05 (H.spoke _).symm
  have b5 := b4.fuse a16.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a12.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a15 (H.spoke _)
  have b10 := b9.fuse a01 (H.spoke _).symm
  have b11 := b10.fuse a10 (H.spoke _)
  have b12 := b11.fuse a04 (H.spoke _).symm
  have b13 := b12.fuse a13 (H.spoke _)
  have b14 := b13.fuse a06 (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=18+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=18) (k:=18+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=9+b) (k:=18) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=9) (k:=9+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=9) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=18*c-(10*m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=18*c-(10*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=19*c-(11*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=9*c-(5*m)) (k:=19*c-(11*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=9*c-(5*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=10*c-(6*m)) (k:=2*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc20 {b s : ℕ} (H : Rims G I J 1 b)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < b ∧ b < m ∧ 0 < s) :
    Circuit G (traceMass I J 1 m 2 s 1 b) := by
  have a00 : Lane G (I 1) (I b) (spanW I 0 1 0 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a01 : Lane G (I (1+b)) (I 0) (spanW I 0 1 b m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 0) (spanW J 0 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 1) (spanW J 1 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a01.rev.fuse a20 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10 (H.spoke _)
  have p := b3.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_two]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=m) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc21 {b s : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : 4 < m ∧ 0 < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  subst b
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 0) (spanW I 0 1 4 m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 0) (spanW J 0 (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J 4) (J 1) (spanW J 1 (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J 5) (J 2) (spanW J (2*1) (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a02.rev.fuse a30 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a20.rev (H.spoke _)
  have b4 := b3.fuse a01.rev (H.spoke _).symm
  have b5 := b4.fuse a10 (H.spoke _)
  have p := b5.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc22 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < b ∧ 2 < b ∧ 2 < c ∧ 3*b < m ∧ 0 < s ∧ 2 < s ∧ c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 1 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a21 : Lane G (J (1+3*b)) (J 1) (spanW J 1 (b:ZMod m) 2 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 2) (spanW J (2*1) (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a21 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a04 (H.spoke _).symm
  have b7 := b6.fuse a11 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a10 (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=c) (by omega) (by omega)]
  rw [← combine J 1 (b:ZMod m) (i:=0) (j:=2) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc23 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : m < 3*b ∧ 0 < b ∧ 0 < c ∧ 2+2*b < m ∧ 0 < s ∧ 2 < s ∧ 2+c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2+3*b by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I (2+3*b)) (spanW I 0 1 2 (2+3*b-(m))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; ring
  have a02 : Lane G (I (3+3*b)) (I b) (spanW I 0 1 (2+3*b-(m)) b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (2+2*b)) (spanW I 0 1 (2+b) (2+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (3+2*b)) (I 0) (spanW I 0 1 (2+2*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a11 : Lane G (J (3+b)) (J (3+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a12 : Lane G (J (3+3*b)) (J 0) (spanW J 0 (b:ZMod m) (2+c) s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 1) (spanW J 1 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J (2+2*b)) (spanW J (2*1) (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a31 : Lane G (J (2+3*b)) (J 2) (spanW J (2*1) (b:ZMod m) 2 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a11.rev (H.spoke _)
  have b2 := b1.fuse a04 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a00 (H.spoke _).symm
  have b7 := b6.fuse a31.rev (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a10.rev (H.spoke _)
  have b10 := b9.fuse a02.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=2+2*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+3*b-(m)) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=2+3*b-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J (2*1) (b:ZMod m) (i:=0) (j:=2) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc24 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : s < 2*c ∧ 2*c < 2*s ∧ 6 < b ∧ 6+b < m ∧ 0 < s ∧ c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show s ≤ 2*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 6) (spanW I 0 1 2 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 7) (I b) (spanW I 0 1 6 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (6+b)) (spanW I 0 1 (2+b) (6+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (7+b)) (I 0) (spanW I 0 1 (6+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 6) (spanW J 0 (b:ZMod m) 0 (2*c-(s))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
  have a11 : Lane G (J (6+b)) (J 3) (spanW J 0 (b:ZMod m) (2*c-(s)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 7) (spanW J 1 (b:ZMod m) 0 (2*c-(s))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
  have a21 : Lane G (J (7+b)) (J 1) (spanW J 1 (b:ZMod m) (2*c-(s)) s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 2) (spanW J (2*1) (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a21 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=6+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=6+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=6) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(s)) (k:=c) (by omega) (by omega)]
  rw [← combine J 1 (b:ZMod m) (i:=0) (j:=2*c-(s)) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc25 {b c d s : ℕ} (H : Rims G I J 2 b)
    (hc : (c:ZMod m)*b = 6)
    (hd : (d:ZMod m)*2 = 0)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < c ∧ 4 < d ∧ c < s) :
    Circuit G (traceMass I J 2 d 3 s 2 b) := by
  have a00 : Lane G (I 2) (I 4) (spanW I 0 2 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 6) (I 8) (spanW I 0 2 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 10) (I 0) (spanW I 0 2 4 d) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hd
  have a10 : Lane G (I (2+b)) (I (4+b)) (spanW I (b:ZMod m) 2 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (I (6+b)) (I (8+b)) (spanW I (b:ZMod m) 2 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a12 : Lane G (I (10+b)) (I b) (spanW I (b:ZMod m) 2 4 d) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hd
  have a20 : Lane G (J b) (J 6) (spanW J 0 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a21 : Lane G (J (6+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 8) (spanW J 2 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a31 : Lane G (J (8+b)) (J 2) (spanW J 2 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a40 : Lane G (J (4+b)) (J 10) (spanW J (2*2) (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a41 : Lane G (J (10+b)) (J 4) (spanW J (2*2) (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have b1 := a02.rev.fuse a40.rev (H.spoke _)
  have b2 := b1.fuse a10.rev (H.spoke _).symm
  have b3 := b2.fuse a30 (H.spoke _)
  have b4 := b3.fuse a01.rev (H.spoke _).symm
  have b5 := b4.fuse a20.rev (H.spoke _)
  have b6 := b5.fuse a12.rev (H.spoke _).symm
  have b7 := b6.fuse a41 (H.spoke _)
  have b8 := b7.fuse a00.rev (H.spoke _).symm
  have b9 := b8.fuse a31.rev (H.spoke _)
  have b10 := b9.fuse a11.rev (H.spoke _).symm
  have b11 := b10.fuse a21 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_three,belt_two]
  rw [← combine I 0 2 (i:=0) (j:=4) (k:=d) (by omega) (by omega)]
  rw [← combine I 0 2 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine I (b:ZMod m) 2 (i:=0) (j:=4) (k:=d) (by omega) (by omega)]
  rw [← combine I (b:ZMod m) 2 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 2 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J (2*2) (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl


theorem reject {b c : ℕ} (hc : (c:ZMod m)*b = 1)
    (k q : ℕ) (hk : 0 < k) (hk' : k < m) : k*c ≠ q*m := by
  intro e
  have h0 : (k:ZMod m)*c = 0 := by
    rw [← Nat.cast_mul,e,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have h : (k:ZMod m) = 0 := by
    simpa [mul_assoc,hc] using congrArg (· * (b:ZMod m)) h0
  exact hk'.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k m).mp h))

theorem unitArcs {b c : ℕ} (H : Rims G I J 1 b)
    (hm : 100 < m) (hb : 2 < b) (hb' : 2*b < m)
    (hc : (c:ZMod m)*b = 1) (hl : b ≤ c) (hr : c+b ≤ m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  by_cases h : b ≤ 6
  · have he : c*b % m = 1 := by
      rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod m),ZMod.natCast_eq_natCast_iff'] at hc
      rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at hc
    obtain ⟨q,hq,hq'⟩ : ∃ q < b, c*b=1+q*m := by
      refine ⟨c*b/m,(Nat.div_lt_iff_lt_mul (by omega)).mpr ?_,?_⟩
      · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      · rw [mul_comm (c*b/m),← he]; exact (Nat.mod_add_div _ _).symm
    have : 1 ≤ q := by
      by_contra! hx
      rw [show q=0 by omega,zero_mul] at hq'
      nlinarith
    interval_cases b
    · interval_cases q
      · exact arc12 H rfl hc (by omega)
      · exact arc0 H rfl hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · omega
      · exact arc1 H hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · exact arc3 H hc (by omega)
      · exact arc14 H hc (by omega)
      · exact arc2 H hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · omega
      · omega
      · omega
      · exact arc2 H hc (by omega)
  have e1 := reject hc 3 1 (by decide) (by omega)
  have e2 := reject hc 5 2 (by decide) (by omega)
  have e3 := reject hc 2 1 (by decide) (by omega)
  have e4 := reject hc 5 3 (by decide) (by omega)
  have e5 := reject hc 3 2 (by decide) (by omega)
  have e6 := reject hc 4 3 (by decide) (by omega)
  by_cases p₁ : 3*c < m
  · exact arc4 H hc (by omega)
  by_cases p₂ : 5*c < 2*m
  · exact arc13 H hc (by omega)
  by_cases p₃ : 2*c < m
  · exact arc10 H hc (by omega)
  by_cases p₄ : 5*c < 3*m
  · exact arc9 H hc (by omega)
  by_cases p₅ : 3*c < 2*m
  · exact arc6 H hc (by omega)
  by_cases p₆ : 4*c < 3*m
  · exact arc5 H hc (by omega)
  by_cases p₇ : 5*c < 4*m
  · exact arc8 H hc (by omega)
  exact arc2 H hc (by omega)

theorem tripleArcs {b c : ℕ} (H : Rims G I J 1 b)
    (hm : 100 < m) (hb : 2 < b) (hb' : 2*b < m) (hd : 3 ∣ b)
    (hm' : m=3*s) (hc : (c:ZMod m)*b = 3) (hcs : c < s) (hs : (s:ZMod m)*b = 0) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  by_cases h : b=3
  · exact arc21 H h hs (by omega)
  have h₂ : 2 < c := by
    by_contra! hl
    have hq : c*b = 3 := by
      have e : (↑(c*b):ZMod m) = (↑(3:ℕ):ZMod m) := by simpa using hc
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show c*b < m by nlinarith),
        Nat.mod_eq_of_lt (by omega : 3 < m)] at e
      exact e
    interval_cases c <;> omega
  by_cases h₁ : 3*b < m
  · exact arc22 H hc hs (by omega)
  have h₃ : 3*b ≠ m := by
    intro he
    have e : (3:ZMod m)*(c*b) = 0 := by
      rw [show (3:ZMod m)*(c*b) = (c:ZMod m)*((3:ZMod m)*b) by ring]
      have hf : (3:ZMod m)*b = 0 := by
        exact_mod_cast (show ((3*b:ℕ):ZMod m)=0 by rw [he,ZMod.natCast_self])
      rw [hf,mul_zero]
    rw [hc] at e
    have hq : m ∣ 9 := (ZMod.natCast_eq_zero_iff 9 m).mp (by norm_num at e ⊢; exact e)
    exact (by omega : 9 < m).not_ge (Nat.le_of_dvd (by decide) hq)
  by_cases h₄ : 2+c < s
  · exact arc23 H hc hs (by omega)
  exact arc24 H hc hs (by omega)

end Cases


omit [NeZero m] [DecidableEq V] in
theorem lap_eq {t s b u : ℕ} (hm : m=t*s) (hb : b=t*u) : (s:ZMod m)*b = 0 := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact ⟨u,by rw [hm,hb]; ring⟩

omit [DecidableEq V] in
theorem orbit_data {a b t : ℕ} (hm : 100 < m) (ap : 0 < a) (bp : 0 < b)
    (hd : a ∣ m) (ht : t = b.gcd m) (ht' : t ≤ 3) (ha : a ≤ t)
    (hc : a.Coprime b) :
    ∃ d s c, Orbits m a d t s a b ∧ 0 < c ∧ c < s ∧ (c:ZMod m)*b = t*(a:ZMod m) := by
  have tp : 0 < t := ht.symm ▸ Nat.gcd_pos_of_pos_left _ bp
  let d := m/a
  let s := m/t
  let u := b/t
  have hmd : m=a*d := (Nat.mul_div_cancel' hd).symm
  have hmt : m=t*s := (Nat.mul_div_cancel' (show t ∣ m by rw [ht]; exact Nat.gcd_dvd_right ..)).symm
  have hbu : b=t*u := (Nat.mul_div_cancel' (show t ∣ b by rw [ht]; exact Nat.gcd_dvd_left ..)).symm
  have hu : u.Coprime s := by unfold u s; rw [ht]; exact Nat.coprime_div_gcd_div_gcd (by omega)
  have hat : a.Coprime t := hc.of_dvd_right ⟨u,hbu⟩
  have ds : 3 < d := by by_contra! he; nlinarith
  have ss : 3 < s := by by_contra! he; nlinarith
  let : NeZero a := ⟨ap.ne'⟩
  let : NeZero t := ⟨tp.ne'⟩
  let : NeZero d := ⟨by omega⟩
  let : NeZero s := ⟨by omega⟩
  obtain ⟨c,hc',he⟩ := choose_residue s u hu a
  have cp : 0 < c := by
    by_contra! z
    rw [show c=0 by omega,Nat.cast_zero,zero_mul] at he
    have := (ZMod.natCast_eq_zero_iff a s).mp he.symm
    have := Nat.le_of_dvd ap this
    omega
  have a1 : a=a*1 := by simp
  refine ⟨d,s,c,⟨hmd,hmt,grid_cover hmd a1 (Nat.coprime_one_left _) hc.symm,
    grid_cover hmt hbu hu hat,lap_eq hmd a1,lap_eq hmt hbu⟩,cp,hc',?_⟩
  rw [← cast_lift hmt (c*u) a (by simpa using he),hbu]
  push_cast
  ring

theorem small [Fintype V] {a b t : ℕ}
    (hm : 100 < m) (hv : Fintype.card V = 2*m) (ap : 0 < a) (bp : 0 < b)
    (bl : 2*b < m) (hd : a ∣ m) (ht : t = b.gcd m) (ht' : t ≤ 3)
    (ha : a ≤ t) (hc : a.Coprime b)
    (hb : a=1 → 2 < b)
    (hmin : a=1 → ∀ c : ℕ, c < m → (c:ZMod m)*b = 1 → b ≤ c ∧ c+b ≤ m)
    (H : Rims G I J a b) : Goal G := by
  obtain ⟨d,s,c,orb,cp,cl,he⟩ := orbit_data hm ap bp hd ht ht' ha hc
  have hgd : t ∣ b := by rw [ht]; exact Nat.gcd_dvd_left ..
  have had : a.gcd t = 1 := (hc.of_dvd_right hgd).gcd_eq_one
  have hd' := orb.dimL
  have hs' := orb.dimR
  have hl := orb.lapL
  have hr := orb.lapR
  apply orb.solve H hv hm
  by_cases g : a=1
  · have hb' := hb g
    specialize hmin g
    subst a
    simp only [Nat.cast_one,mul_one,one_mul] at he hd' H ⊢
    subst d
    interval_cases t
    · simp only [one_mul] at hs'
      subst s
      rw [Nat.cast_one] at he
      obtain ⟨h₁,h₂⟩ := hmin c cl he
      exact unitArcs H hm hb' bl he h₁ h₂
    · exact arc20 H hr (by omega)
    · rw [Nat.cast_ofNat] at he
      exact tripleArcs H hm hb' bl hgd hs' he cl hr
  have ht3 : t=3 := by
    by_contra! h
    have : a=t := by omega
    rw [this,Nat.gcd_self] at had
    omega
  have ha2 : a=2 := by
    by_contra! h
    have : a=t := by omega
    rw [this,Nat.gcd_self] at had
    omega
  simp only [ha2,ht3] at H he hl hd' hs' ⊢
  norm_num at H he hl ⊢
  exact arc25 H he hl hr (by omega)


structure Steps (R : Finset (ZMod m)) : Prop where
  card : R.card = 2
  neg : ∀ z, z ∈ R ↔ -z ∈ R
  nz : 0 ∉ R

variable {R T : Finset (ZMod m)}

theorem Steps.nonfixed (s : Steps R) {z : ZMod m} (hz : z ∈ R) : -z ≠ z := by
  obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp s.card
  intro he
  have hf : ∀ w ∈ R, -w = w := by
    intro w hw
    have hn := (s.neg w).mp hw
    rw [h] at hz hw hn
    simp only [mem_insert, mem_singleton] at hz hw hn
    have hzw : -w = z → w = z := by intro h; exact neg_injective (h.trans he.symm)
    grind
  have h₁ : x ∈ R := by simp [h]
  have h₂ : y ∈ R := by simp [h]
  have f : ∀ a ∈ R, 2*a.val = m := fun a ha =>
    ((ZMod.neg_eq_self_iff a).mp (hf a ha)).resolve_left (fun e => s.nz (e ▸ ha))
  exact hxy (ZMod.val_injective _ (by have := f x h₁; have := f y h₂; omega))

theorem Steps.other (s : Steps R) {z w : ZMod m} (hz : z ∈ R) (hw : w ∈ R) :
    w = z ∨ w = -z := by
  have eq : ({z,-z} : Finset (ZMod m)) = R := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hz, (s.neg z).mp hz]
    · rw [s.card, card_pair (s.nonfixed hz).symm]
  simpa only [← eq, mem_insert, mem_singleton] using hw

def Pair (R T : Finset (ZMod m)) (a b : ℕ) : Prop :=
  ∃ u : ZMod m, IsUnit u ∧ ((u*a ∈ R ∧ u*b ∈ T) ∨ (u*a ∈ T ∧ u*b ∈ R))

omit [NeZero m] in
theorem Pair.swap {a b : ℕ} (h : Pair R T a b) : Pair R T b a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,h.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩

theorem Pair.change_first {a b d : ℕ} (h : Pair R T a b) {v : ZMod m}
    (hv : IsUnit v) (hd : (a : ZMod m) = v*d) : ∃ c, Pair R T d c := by
  obtain ⟨u,hu,hh⟩ := h
  obtain ⟨w,rfl⟩ := hv
  refine ⟨(↑w⁻¹ * (b:ZMod m) : ZMod m).val,u*w,hu.mul w.isUnit,?_⟩
  rwa [ZMod.natCast_zmod_val, mul_assoc, ← hd, mul_assoc, ← mul_assoc (w : ZMod m), Units.mul_inv,
    one_mul]

theorem Pair.divisor {a b : ℕ} (h : Pair R T a b) :
    ∃ d, d ∣ m ∧ d ∣ a ∧ ∃ c, Pair R T d c := by
  obtain ⟨d,hd,v,hv,he⟩ := ZMod.eq_unit_mul_divisor (a : ZMod m)
  refine ⟨d,hd,?_,h.change_first hv he⟩
  apply (ZMod.natCast_eq_zero_iff a d).mp
  have hh := congrArg (ZMod.castHom hd (ZMod d)) he
  rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hh
  exact hh

theorem Pair.bound {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T z b → a ≤ z) : 0 < a ∧ 2*a < m := by
  obtain ⟨u,hu,hh⟩ := h
  have hz : (a:ZMod m) ≠ 0 := by
    intro e
    simp only [e, mul_zero] at hh
    exact hh.elim (fun h => s.nz h.1) (fun h => t.nz h.1)
  have hn : -(a:ZMod m) ≠ (a:ZMod m) := by
    intro e
    have hn : -(u*a) = u*(a:ZMod m) := by rw [← mul_neg, e]
    exact hh.elim (fun h => s.nonfixed h.1 hn) (fun h => t.nonfixed h.1 hn)
  have hv := hmin (a:ZMod m).val ⟨u,hu,by rw [ZMod.natCast_zmod_val]; exact hh⟩
  have hj := hmin (-(a:ZMod m)).val ⟨u,hu,by
    rw [ZMod.natCast_zmod_val, mul_neg, ← s.neg, ← t.neg]
    exact hh⟩
  have ha : a < m := hv.trans_lt (ZMod.val_lt _)
  have hx := ZMod.val_pos.mpr hz
  have : NeZero (a:ZMod m) := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt ha] at hj
  rw [ZMod.val_cast_of_lt ha] at hx
  rw [Ne, ZMod.neg_eq_self_iff, ZMod.val_cast_of_lt ha] at hn
  omega

theorem choosePair (s : Steps R) (t : Steps T) :
    ∃ a b, Pair R T a b ∧ 0 < a ∧ 2*a < m ∧ 0 < b ∧ 2*b < m ∧
      a ∣ m ∧ a ≤ b.gcd m ∧ (∀ z, Pair R T a z → b ≤ z) := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by rw [s.card]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by rw [t.card]; decide)
  have hh : ∃ a b, Pair R T a b :=
    ⟨x.val,y.val,1,isUnit_one,.inl (by simp [hx,hy])⟩
  let a := Nat.find hh
  have hh' : ∃ b, Pair R T a b := Nat.find_spec hh
  let b := Nat.find hh'
  have h : Pair R T a b := Nat.find_spec hh'
  have minA : ∀ z w, Pair R T z w → a ≤ z := fun _ w e => Nat.find_min' hh ⟨w,e⟩
  have minB : ∀ z, Pair R T a z → b ≤ z := fun _ e => Nat.find_min' hh' e
  obtain ⟨ap,al⟩ := h.bound s t (fun z => minA z b)
  obtain ⟨bp,bl⟩ := h.swap.bound s t (fun z e => minB z e.swap)
  obtain ⟨d,hd,hda,c,hc⟩ := h.divisor
  obtain ⟨e,he,heb,k,hk⟩ := h.swap.divisor
  exact ⟨a,b,h,ap,al,bp,bl,(le_antisymm (minA d c hc) (Nat.le_of_dvd ap hda)).symm ▸ hd,
    (minA e k hk).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ bp) (Nat.dvd_gcd heb he)), minB⟩

theorem Pair.coprime {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (had : a ∣ m)
    {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (hc : H.Connected) : a.gcd b = 1 := by
  let d := a.gcd b
  let π := ZMod.castHom ((Nat.gcd_dvd_left a b).trans had) (ZMod d)
  obtain ⟨u,hu,hh⟩ := h
  have hd (X : Finset (ZMod m)) (sx : Steps X) (z : ℕ) (hz : d ∣ z) (hz' : u*z ∈ X) :
      ∀ w ∈ X, π w = 0 := by
    intro w hw
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    rcases sx.other hz' hw with rfl|rfl <;> simp only [map_neg,map_mul,map_natCast,hz0,mul_zero,neg_zero]
  have hRT : (∀ w ∈ R, π w = 0) ∧ (∀ w ∈ T, π w = 0) := by
    rcases hh with h|h
    · exact ⟨hd R s a (Nat.gcd_dvd_left ..) h.1,hd T t b (Nat.gcd_dvd_right ..) h.2⟩
    · exact ⟨hd R s b (Nat.gcd_dvd_right ..) h.2,hd T t a (Nat.gcd_dvd_left ..) h.1⟩
  let f (x : ZMod m × Fin 2) := π (x.1 - if x.2 = 0 then 0 else c)
  have he : ∀ x y, H.Adj x y → f x = f y := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    fin_cases i <;> fin_cases j <;> simp only [f, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      one_ne_zero, ↓reduceIte, sub_zero]
    · have := hRT.1 _ ((hr x y).mp h)
      rw [map_sub] at this
      exact (sub_eq_zero.mp this).symm
    · have := (hs x y).mp h
      rw [← this, sub_sub_cancel]
    · have := (hs y x).mp h.symm
      rw [← this, sub_sub_cancel]
    · have := hRT.2 _ ((ht x y).mp h)
      rw [map_sub] at this
      rw [map_sub,map_sub,sub_eq_zero.mp this]
  have he' : ∀ {x y}, H.Walk x y → f x = f y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hf _ ih => exact (he _ _ hf).trans ih
  obtain ⟨p⟩ := hc.preconnected (0,0) (1,0)
  have hz : (1:ZMod d) = 0 := by
    have h := (he' p).symm
    simpa only [f, ↓reduceIte, sub_zero, map_one, map_zero] using h
  exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using hz))


def Rim (G : SimpleGraph V) (i : ZMod m → V) (a : ℕ) : Prop :=
  ∀ z, G.Adj (i z) (i (z+a))

variable {R T : Finset (ZMod m)}

theorem Pair.inverse_bound {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T a z → b ≤ z) (ha : a=1)
    (c : ℕ) (hc : c < m) (e : (c:ZMod m)*b=1) : b ≤ c ∧ c+b ≤ m := by
  subst a
  obtain ⟨u,hu,hh⟩ := h
  simp only [Nat.cast_one,mul_one] at hh
  have hb : IsUnit (b:ZMod m) := isUnit_of_mul_isUnit_right (show IsUnit ((c:ZMod m)*b) by
    rw [e]; exact isUnit_one)
  rw [mul_comm] at e
  constructor
  · apply hmin c
    refine ⟨u*b,hu.mul hb,?_⟩
    rw [Nat.cast_one,mul_one,mul_assoc,e,mul_one]
    exact hh.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  · suffices b ≤ m-c by omega
    apply hmin (m-c)
    refine ⟨u*b,hu.mul hb,?_⟩
    rw [Nat.cast_one,mul_one,Nat.cast_sub hc.le,ZMod.natCast_self,zero_sub,mul_assoc,mul_neg,
      e,mul_neg_one,← s.neg,← t.neg]
    exact hh.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem solvePair {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (s : Steps R) (t : Steps T) (hc : H.Connected)
    (h₁ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ u ∈ T))
    (h₂ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ 2*u ∈ T))
    (h₃ : ∀ u : ZMod m, IsUnit u → ¬ (2*u ∈ R ∧ u ∈ T))
    (hm : 100 < m) : Goal H := by
  obtain ⟨a,b,h,ap,al,bp,bl,hd,hg,hmin⟩ := choosePair s t
  have hcop := h.coprime s t hd hr ht hs hc
  have hb : a=1 → 2 < b := by
    intro ha
    subst a
    obtain ⟨u,hu,hu'⟩ := h
    simp only [Nat.cast_one,mul_one] at hu'
    by_contra! hle
    interval_cases b
    · simp only [Nat.cast_one,mul_one] at hu'
      exact h₁ u hu (hu'.elim id And.symm)
    · simp only [Nat.cast_ofNat,mul_comm u] at hu'
      exact hu'.elim (h₂ u hu) (fun e => h₃ u hu e.symm)
  have go (i j : ZMod m → ZMod m × Fin 2) (hi : Rim H i a) (hj : Rim H j b)
      (hsp : ∀ z, H.Adj (i z) (j z)) (hall : Together i j) : Goal H := by
    have rims : Rims H i j a b := ⟨hi,hj,hsp,hall⟩
    have hv : Fintype.card (ZMod m × Fin 2) = 2*m := by simp [ZMod.card,Nat.mul_comm]
    by_cases ht' : 4 ≤ b.gcd m
    · obtain ⟨d,r,hf|hf⟩ := frame hcop bp bl rfl
      · exact hf.solve rims ht' hv
      · exact hf.solve rims.negB ht' hv
    exact small hm hv ap bp bl hd rfl (by omega) hg hcop hb
      (h.inverse_bound s t hmin) rims
  obtain ⟨u,hu,hh⟩ := h
  let i := fun z : ZMod m => (u*z, (0:Fin 2))
  let j := fun z : ZMod m => (u*z+c,(1:Fin 2))
  have hsp : ∀ z, H.Adj (i z) (j z) := by intro z; exact (hs _ _).mpr (by simp)
  have hall : Together i j := by
    rintro ⟨x,d⟩
    obtain ⟨w,hw⟩ := hu
    fin_cases d
    · exact .inl ⟨↑w⁻¹*x, by simp [i, ← hw, ← mul_assoc]⟩
    · exact .inr ⟨↑w⁻¹*(x-c), by simp [j, ← hw, ← mul_assoc]⟩
  have hi (l : ℕ) (hl : u*l ∈ R) : Rim H i l := by
    intro z; exact (hr _ _).mpr (by simpa [mul_add])
  have hj (l : ℕ) (hl : u*l ∈ T) : Rim H j l := by
    intro z; exact (ht _ _).mpr (by simpa [mul_add])
  rcases hh with h|h
  · exact go i j (hi _ h.1) (hj _ h.2) hsp hall
  · exact go j i (hj _ h.1) (hi _ h.2) (fun z => (hsp z).symm) (fun y => (hall y).symm)

end Strips

-- Chain, prism and GP2 helpers from @zxcipo753 (see above).
namespace Wide
open OMA.S_arxiv_2504_16205 SpokeBase
section Helpers

private lemma walk_of_chain {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) {u v : V},
      l.IsChain G.Adj → l.head? = some u → l.getLast? = some v →
      ∃ p : G.Walk u v, p.support = l
  | [], _, _, _, hu, _ => by simp at hu
  | [a], u, v, _, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    simp only [List.getLast?_singleton, Option.some.injEq] at hv
    subst hu hv
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | a :: b :: t, u, v, hch, hu, hv => by
    simp only [List.head?_cons, Option.some.injEq] at hu
    subst hu
    rw [List.isChain_cons_cons] at hch
    have hv' : (b :: t).getLast? = some v := by
      simpa [List.getLast?_cons_cons] using hv
    obtain ⟨q, hq⟩ := walk_of_chain (b :: t) hch.2 rfl hv'
    exact ⟨SimpleGraph.Walk.cons hch.1 q, by simp [hq]⟩

private lemma hamiltonianCycle_of_chain {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {l : List V} {u v : V}
    (hch : l.IsChain G.Adj) (hnodup : l.Nodup)
    (hu : l.head? = some u) (hv : l.getLast? = some v)
    (hadj : G.Adj v u) (hall : ∀ w : V, w ∈ l) (hcard : 3 ≤ Fintype.card V) :
    ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨q, hq⟩ := walk_of_chain l hch hu hv
  let p : G.Walk v v := SimpleGraph.Walk.cons hadj q
  have hlen_l : l.length = Fintype.card V := by
    have hperm := List.perm_of_nodup_nodup_toFinset_eq hnodup Finset.univ.nodup_toList (by
      ext w
      simp [hall w])
    simpa [Finset.length_toList] using hperm.length_eq
  have hqlen : q.length + 1 = l.length := by
    rw [← hq, SimpleGraph.Walk.length_support]
  have hplen : p.length = Fintype.card V := by
    simp only [p, SimpleGraph.Walk.length_cons]
    omega
  have hqpath : q.IsPath := SimpleGraph.Walk.IsPath.mk' (hq ▸ hnodup)
  have hcyc : p.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by omega⟩
    simpa [p] using hqpath
  refine ⟨v, p, ?_⟩
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  exact ⟨hcyc, hplen⟩

private lemma chain_reverse {V : Type*} {G : SimpleGraph V} {l : List V}
    (hch : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact hch.imp (fun _ _ h => h.symm)

private lemma chain_map {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : V → W) (hf : ∀ a b, G.Adj a b → H.Adj (f a) (f b))
    {l : List V} (hch : l.IsChain G.Adj) : (l.map f).IsChain H.Adj := by
  rw [List.isChain_map]
  exact hch.imp hf

private lemma ne_nil_of_head?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma ne_nil_of_getLast?_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.getLast? = some a) : l ≠ [] := by
  intro he; simp [he] at h

private lemma chain_append_of_adj {V : Type*} {G : SimpleGraph V} {l₁ l₂ : List V} {x y : V}
    (h1 : l₁.IsChain G.Adj) (h2 : l₂.IsChain G.Adj)
    (hx : l₁.getLast? = some x) (hy : l₂.head? = some y) (hadj : G.Adj x y) :
    (l₁ ++ l₂).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨h1, h2, ?_⟩
  intro a ha b hb
  rw [hx] at ha; rw [hy] at hb
  simp only [Option.mem_def, Option.some.injEq] at ha hb
  subst ha hb
  exact hadj

private lemma nodup_of_card_le {α : Type*} [DecidableEq α] {l : List α}
    (h : l.length ≤ l.toFinset.card) : l.Nodup := by
  by_contra hnd
  have hlt : l.toFinset.card < l.length := by
    rw [← List.dedup_eq_self] at hnd
    have h1 : l.dedup.Sublist l := List.dedup_sublist l
    have h2 : l.dedup.length < l.length :=
      lt_of_le_of_ne h1.length_le (fun heq => hnd (h1.eq_of_length heq))
    simpa [List.card_toFinset] using h2
  omega

private lemma hamiltonianCycle_of_common_unit_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 2 ≤ m) {r a : ZMod m} (hr : IsUnit r)
    (hr0 : G.Adj (0, 0) (r, 0)) (hr1 : G.Adj (0, 1) (r, 1))
    (ha : G.Adj (0, 0) (a, 1)) :
    ∃ (v : ZMod m × Fin 2) (p : G.Walk v v), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  let f0 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r, 0)
  let f1 : ℕ → ZMod m × Fin 2 := fun k => ((k : ZMod m) * r + a, 1)
  let l0 : List (ZMod m × Fin 2) := (List.range m).map f0
  let l1 : List (ZMod m × Fin 2) := (List.range m).reverse.map f1
  let l : List (ZMod m × Fin 2) := l0 ++ l1
  have hshift0 : ∀ x : ZMod m, G.Adj (x, 0) (x + r, 0) := fun x => by
    have := adj_add hinv x (0, 0) (r, 0) hr0
    simpa [add_comm] using this
  have hshift1 : ∀ x : ZMod m, G.Adj (x, 1) (x + r, 1) := fun x => by
    have := adj_add hinv x (0, 1) (r, 1) hr1
    simpa [add_comm] using this
  have hshifta : ∀ x : ZMod m, G.Adj (x, 0) (x + a, 1) := fun x => by
    have := adj_add hinv x (0, 0) (a, 1) ha
    simpa [add_comm] using this
  have hrange_chain : ∀ n : ℕ, ((List.range n).map f0).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f0 (k + 1) = (((k : ZMod m) * r) + r, 0) := by
          simp only [f0, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift0 _
  have hrange_chain1 : ∀ n : ℕ, ((List.range n).map f1).IsChain G.Adj := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.isChain_append]
      refine ⟨ih, by simp, ?_⟩
      intro x hx y hy
      simp only [List.head?_singleton, Option.mem_def, Option.some.injEq] at hy
      subst hy
      cases n with
      | zero => simp at hx
      | succ k =>
        rw [List.range_succ, List.map_append, List.map_singleton,
          List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simp only [List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hx
        subst hx
        have hstep : f1 (k + 1) = (((k : ZMod m) * r + a) + r, 1) := by
          simp only [f1, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hstep]
        exact hshift1 _
  have hl0_ch : l0.IsChain G.Adj := hrange_chain m
  have hl1_ch : l1.IsChain G.Adj := by
    have : l1 = ((List.range m).map f1).reverse := by simp [l1, List.map_reverse]
    rw [this]
    exact chain_reverse (hrange_chain1 m)
  have hl0_head : l0.head? = some (0, 0) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ_eq_map, f0]
  have hl0_last : l0.getLast? = some (f0 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l0, List.range_succ]
  have hl1_head : l1.head? = some (f1 (m - 1)) := by
    cases m with
    | zero => omega
    | succ k => simp [l1, List.range_succ, List.reverse_append]
  have hl1_last : l1.getLast? = some (a, 1) := by
    cases m with
    | zero => omega
    | succ k =>
      have : l1 = ((List.range (k + 1)).map f1).reverse := by simp [l1, List.map_reverse]
      rw [this, List.getLast?_reverse]
      simp [List.range_succ_eq_map, f1]
  have hl_ch : l.IsChain G.Adj :=
    chain_append_of_adj hl0_ch hl1_ch hl0_last hl1_head (hshifta _)
  have hl_head : l.head? = some (0, 0) := by
    rw [List.head?_append_of_ne_nil _ (ne_nil_of_head?_eq_some hl0_head), hl0_head]
  have hl_last : l.getLast? = some (a, 1) := by
    rw [List.getLast?_append_of_ne_nil _ (ne_nil_of_getLast?_eq_some hl1_last), hl1_last]
  have hinj : ∀ j k : ℕ, j < m → k < m → (j : ZMod m) * r = (k : ZMod m) * r → j = k := by
    intro j k hj hk heq
    have h1 : (j : ZMod m) = (k : ZMod m) := by
      have := congrArg (· * (↑u⁻¹ : ZMod m)) heq
      simpa [← hu, mul_assoc] using this
    have h2 := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hk] at h2
  have hl0_nodup : l0.Nodup := by
    refine List.Nodup.map_on ?_ List.nodup_range
    intro j hj k hk hjk
    simp only [List.mem_range] at hj hk
    exact hinj j k hj hk (congrArg Prod.fst hjk)
  have hl1_nodup : l1.Nodup := by
    refine List.Nodup.map_on ?_ (List.nodup_reverse.mpr List.nodup_range)
    intro j hj k hk hjk
    simp only [List.mem_reverse, List.mem_range] at hj hk
    exact hinj j k hj hk (add_right_cancel (congrArg Prod.fst hjk))
  have hl_nodup : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨hl0_nodup, hl1_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    simp only [l0, l1, List.mem_map] at hx hy
    obtain ⟨j, _, rfl⟩ := hx
    obtain ⟨k, _, hk⟩ := hy
    exact absurd (congrArg Prod.snd hk) (by simp [f0, f1])
  have hall : ∀ w : ZMod m × Fin 2, w ∈ l := by
    rintro ⟨x, i⟩
    fin_cases i
    · apply List.mem_append_left
      simp only [l0, List.mem_map, List.mem_range]
      refine ⟨(x * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f0, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one]
      rfl
    · apply List.mem_append_right
      simp only [l1, List.mem_map, List.mem_reverse, List.mem_range]
      refine ⟨((x - a) * (↑u⁻¹ : ZMod m)).val, ZMod.val_lt _, ?_⟩
      simp only [f1, ZMod.natCast_zmod_val, ← hu, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]
      rfl
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]
    omega
  exact hamiltonianCycle_of_chain hl_ch hl_nodup hl_head hl_last ha.symm hall hcard

end Helpers
section GP2Lifting

private lemma gp2_embed_hamiltonian {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2)) (hm : 3 ≤ m) (hmod : m % 6 ≠ 5)
    (e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2))
    (he : ∀ u v, (GP2 m).Adj u v → G.Adj (e u) (e v)) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨a, p, hp⟩ := SpokeSplit.gp2_hamiltonian_of_mod_six_ne_five hm hmod
  -- Transfer via spanning subgraph `H = GP2.map e.toEmbedding` ≤ G
  let H : SimpleGraph (ZMod m × Fin 2) := (GP2 m).comap e.symm
  have hle : H ≤ G := by
    intro u v huv
    have := he (e.symm u) (e.symm v) huv
    simpa using this
  let iso : GP2 m ≃g H :=
    { toEquiv := e
      map_rel_iff' := by intro u v; simp [H] }
  let q : H.Walk (e a) (e a) := p.map iso.toHom
  have hq : q.IsHamiltonianCycle := by
    rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.2⟩
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length] at hp ⊢
    refine ⟨?_, by simpa [q] using hp.1.2⟩
    have hnd : p.tail.support.Nodup := hp.1.1.support_nodup
    have hsup : q.tail.support = p.tail.support.map e := by
      cases p with
      | nil => simp [q]
      | cons h w => simp [q, SimpleGraph.Walk.support_map, iso]
    exact SimpleGraph.Walk.IsPath.mk' (hsup ▸ hnd.map e.injective)
  exact hamiltonianCycle_mono hle ⟨e a, q, hq⟩

private lemma hamiltonianCycle_of_gp2_rim {m : ℕ} [NeZero m]
    (G : SimpleGraph (ZMod m × Fin 2))
    (hinv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1, u.2) (v.1 + 1, v.2))
    (hm : 3 ≤ m) (hmod : m % 6 ≠ 5) {r c : ZMod m} (hr : IsUnit r)
    (hc : G.Adj (0, 0) (c, 1))
    (hrim : (G.Adj (0, 0) (r, 0) ∧ G.Adj (0, 1) (2 * r, 1)) ∨
            (G.Adj (0, 0) (2 * r, 0) ∧ G.Adj (0, 1) (r, 1))) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  obtain ⟨u, hu⟩ := hr
  rcases hrim with ⟨hr0, h2r1⟩ | ⟨h2r0, hr1⟩
  · let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r, 0) else (v.1 * r + c, 1)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 0) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 1)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (r, 0) hr0
        have heq : (x + 1) * r = r + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (2 * r, 1) h2r1
        have heq : (x + 2) * r + c = 2 * r + (x * r + c) := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm
  · -- Orbit-swapped embedding: outer of GP2 maps to orbit 1, inner of GP2 maps to orbit 0!
    let e : (ZMod m × Fin 2) ≃ (ZMod m × Fin 2) :=
      { toFun := fun v => if v.2 = 0 then (v.1 * r + c, 1) else (v.1 * r, 0)
        invFun := fun v => if v.2 = 0 then (v.1 * (↑u⁻¹ : ZMod m), 1) else ((v.1 - c) * (↑u⁻¹ : ZMod m), 0)
        left_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc]
        right_inv := by
          rintro ⟨x, i⟩
          fin_cases i <;> simp [← hu, mul_assoc] }
    refine gp2_embed_hamiltonian G hm hmod e (fun a b hab => ?_)
    rw [GP2, SimpleGraph.fromRel_adj] at hab
    have hstep : ∀ x y : ZMod m × Fin 2,
        ((x.2 = 0 ∧ y.2 = 0 ∧ y.1 = x.1 + 1) ∨
         (x.2 = 0 ∧ y.2 = 1 ∧ y.1 = x.1) ∨
         (x.2 = 1 ∧ y.2 = 1 ∧ y.1 = x.1 + 2)) → G.Adj (e x) (e y) := by
      rintro ⟨x, ix⟩ ⟨y, iy⟩ (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r + c) (0, 1) (r, 1) hr1
        have heq : (x + 1) * r + c = r + (x * r + c) := by ring
        simpa [e, heq] using hsh
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (c, 1) hc
        have heq : x * r + c = c + x * r := by ring
        exact (by simpa [e, heq] using hsh : G.Adj (x * r, 0) (x * r + c, 1)).symm
      · subst h1 h2; dsimp only at h3; rw [h3]
        have hsh := adj_add hinv (x * r) (0, 0) (2 * r, 0) h2r0
        have heq : (x + 2) * r = 2 * r + x * r := by ring
        simpa [e, heq] using hsh
    rcases hab.2 with h | h
    · exact hstep a b h
    · exact (hstep b a h).symm

end GP2Lifting

-- Transport to the cubic component.

section
open SimpleGraph AddSubgroup
variable {n m : ℕ} [NeZero n] [NeZero m]

def pairGraph (a b : ZMod n) : SimpleGraph (ZMod n × Fin 2) :=
  SimpleGraph.fromRel fun p q =>
    (p.2 = 0 ∧ q.2 = 0 ∧ q.1 - p.1 = a) ∨
    (p.2 = 1 ∧ q.2 = 1 ∧ q.1 - p.1 = b) ∨
    (p.2 = 0 ∧ q.2 = 1 ∧ q.1 = p.1)

lemma pr₀ (a b : ZMod n) (h : a ≠ -a) (x y : ZMod n) :
    (pairGraph a b).Adj (x,0) (y,0) ↔ y-x ∈ ({a,-a} : Finset _) := by
  have e : x-y = a ↔ y-x = -a := by rw [← neg_sub x, neg_inj]
  simp [pairGraph,fromRel_adj,e]
  have nz : a ≠ 0 := by rintro rfl; simp at h
  grind

lemma pr₁ (a b : ZMod n) (h : b ≠ -b) (x y : ZMod n) :
    (pairGraph a b).Adj (x,1) (y,1) ↔ y-x ∈ ({b,-b} : Finset _) := by
  have e : x-y = b ↔ y-x = -b := by rw [← neg_sub x, neg_inj]
  simp [pairGraph,fromRel_adj,e]
  have nz : b ≠ 0 := by rintro rfl; simp at h
  grind

lemma pr₂ (a b : ZMod n) (x y : ZMod n) :
    (pairGraph a b).Adj (x,0) (y,1) ↔ y-x = 0 := by
  simp [pairGraph,fromRel_adj,sub_eq_zero]

lemma pinv (a b : ZMod n) : ∀ p q, (pairGraph a b).Adj p q →
    (pairGraph a b).Adj (p.1+1,p.2) (q.1+1,q.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  simp [pairGraph,fromRel_adj]

lemma connectedPair (a b : ZMod n) (ha : a ≠ -a) (hb : b ≠ -b)
    (f : ZMod n →+ ZMod m) (hf : Function.Injective f)
    (gen : ∀ x, f x ∈ AddSubgroup.closure ({f a,f b} : Set (ZMod m))) :
    (pairGraph a b).Connected := by
  let H := pairGraph a b
  let P (x : ZMod n) := H.Reachable (0,0) (x,0)
  have shift (x y : ZMod n) (h : P x) : H.Reachable (y,0) (x+y,0) := by
    let u : H →g H := ⟨fun v => (v.1+y,v.2),fun {_ _} e => adj_add (pinv a b) y _ _ e⟩
    have := Reachable.map u h
    change H.Reachable (0+y,0) (x+y,0) at this
    simpa using this
  have spoke (x) : H.Adj (x,0) (x,1) := (pr₂ a b x x).mpr (sub_self _)
  have A : P a := ((pr₀ a b ha 0 a).mpr (by simp)).reachable
  have B : P b := (spoke 0).reachable.trans
    (((pr₁ a b hb 0 b).mpr (by simp)).reachable.trans (spoke b).symm.reachable)
  have all (x) : P x := by
    obtain ⟨y,hy,ey⟩ : ∃ y, P y ∧ f y = f x := by
      have hx := gen x
      generalize f x = z at hx ⊢
      induction hx using AddSubgroup.closure_induction with
      | mem z hz =>
        rcases Set.mem_insert_iff.mp hz with rfl|hz
        · exact ⟨a,A,rfl⟩
        · exact ⟨b,B,(Set.mem_singleton_iff.mp hz).symm⟩
      | zero => exact ⟨0,Reachable.rfl,map_zero f⟩
      | add u v _ _ ih jh =>
        obtain ⟨w,hw,rfl⟩ := ih
        obtain ⟨t,ht,rfl⟩ := jh
        exact ⟨w+t,Reachable.trans ht (shift w t hw),map_add f _ _⟩
      | neg u _ ih =>
        obtain ⟨w,hw,rfl⟩ := ih
        exact ⟨-w,by simpa [P] using (shift w (-w) hw).symm,map_neg f w⟩
    rwa [hf ey] at hy
  have full : ∀ v, H.Reachable (0,0) v := by
    rintro ⟨x,i⟩
    fin_cases i
    · exact all x
    · exact Reachable.trans (all x) (spoke x).reachable
  exact ⟨fun u v => (full u).symm.trans (full v)⟩

lemma three (a : ZMod n) (ha : a ≠ -a) : 3 ≤ n := by
  have nz : a ≠ 0 := by rintro rfl; simp at ha
  have ht := ZMod.val_lt a
  have hz : a.val ≠ 0 := by simpa using nz
  have h2 : 2*a.val ≠ n := fun e => ha ((ZMod.neg_eq_self_iff a).mpr (.inr e)).symm
  omega

lemma steps (a : ZMod n) (ha : a ≠ -a) : RimTour.Steps {a,-a} := by
  have nz : a ≠ 0 := by rintro rfl; simp at ha
  refine ⟨Finset.card_pair ha,fun z => ?_,by simp [nz,Ne.symm nz]⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rw [neg_eq_iff_eq_neg,neg_inj,or_comm]

lemma normPair (a b : ZMod n) (ha : a ≠ -a) (hb : b ≠ -b)
    (hc : (pairGraph a b).Connected)
    (good : ¬ (n % 6 = 5 ∧ (a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a)))) :
    ∃ v, ∃ p : (pairGraph a b).Walk v v, p.IsHamiltonianCycle := by
  have hr := pr₀ a b ha
  have ht := pr₁ a b hb
  have hs := pr₂ a b
  have hR (r : ZMod n) (h : r ∈ ({a,-a} : Finset _)) : (pairGraph a b).Adj (0,0) (r,0) :=
    (hr 0 r).mpr (by simpa using h)
  have hT (r : ZMod n) (h : r ∈ ({b,-b} : Finset _)) : (pairGraph a b).Adj (0,1) (r,1) :=
    (ht 0 r).mpr (by simpa using h)
  have hS := (hs 0 0).mpr (sub_self _)
  have hn := three a ha
  by_cases h₁ : ∀ u : ZMod n, IsUnit u → ¬ (u ∈ ({a,-a} : Finset _) ∧ u ∈ ({b,-b} : Finset _))
  · by_cases h₂ : ∀ u : ZMod n, IsUnit u → ¬ (u ∈ ({a,-a} : Finset _) ∧ 2*u ∈ ({b,-b} : Finset _))
    · by_cases h₃ : ∀ u : ZMod n, IsUnit u → ¬ (2*u ∈ ({a,-a} : Finset _) ∧ u ∈ ({b,-b} : Finset _))
      · rcases le_or_gt n 100 with h|h
        · exact RimTour.solvePair hr ht hs (steps a ha) (steps b hb) hc h₁ h₂ h₃ h
        · have s := steps a ha
          have t := steps b hb
          exact Strips.solvePair hr ht hs ⟨s.card,s.neg,s.nz⟩ ⟨t.card,t.neg,t.nz⟩ hc h₁ h₂ h₃ h
      · push Not at h₃
        obtain ⟨u,hu,hu',hu''⟩ := h₃
        refine hamiltonianCycle_of_gp2_rim _ (pinv a b) hn ?_ hu hS (.inr ⟨hR _ hu',hT _ hu''⟩)
        intro bad
        apply good
        refine ⟨bad,?_⟩
        simp only [Finset.mem_insert,Finset.mem_singleton] at hu' hu''
        rcases hu'' with rfl|rfl <;> (try simp only [mul_neg] at hu') <;> grind
    · push Not at h₂
      obtain ⟨u,hu,hu',hu''⟩ := h₂
      refine hamiltonianCycle_of_gp2_rim _ (pinv a b) hn ?_ hu hS (.inl ⟨hR _ hu',hT _ hu''⟩)
      intro bad
      apply good
      refine ⟨bad,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu' hu''
      rcases hu' with rfl|rfl <;> (try simp only [mul_neg] at hu'') <;> grind
  · push Not at h₁
    obtain ⟨u,hu,hu',hu''⟩ := h₁
    exact hamiltonianCycle_of_common_unit_rim _ (pinv a b) (by omega) hu (hR u hu') (hT u hu'') hS

lemma cyclicList {V : Type} [DecidableEq V] {G : SimpleGraph V} {v : V} {p : G.Walk v v}
    (h : p.IsHamiltonianCycle) :
    ∃ l : List V, (l ++ l).IsChain G.Adj ∧ l.Nodup ∧ ∀ x, x ∈ l := by
  cases p with
  | nil => exact (h.ne_nil rfl).elim
  | @cons _ w _ e p =>
    have ht : p.IsHamiltonian := by
      intro u
      simpa using h.isHamiltonian_tail u
    refine ⟨p.support,p.isChain_adj_support.append p.isChain_adj_support ?_,
        ht.isPath.support_nodup,ht.mem_support⟩
    rw [List.head?_eq_some_head (by simp), List.getLast?_eq_some_getLast (by simp)]
    simpa using e

lemma twice_gen {x : ZMod m} (n : ℕ) (h : n % 6 = 5) (hx : n • x = 0) :
    zmultiples (2*x) = zmultiples x := by
  apply le_antisymm <;> rw [zmultiples_le]
  · rw [two_mul]
    exact add_mem (mem_zmultiples _) (mem_zmultiples _)
  · have e : -((n / 2) • (2*x)) = x := by
      have h' : (n / 2 * 2 + 1) • x = 0 := by rwa [show n / 2 * 2 + 1 = n by omega]
      rw [add_smul,mul_smul,one_smul,two_smul,← two_mul] at h'
      exact (eq_neg_of_add_eq_zero_right h').symm
    have hmem := (zmultiples (2*x)).neg_mem ((zmultiples (2*x)).nsmul_mem (mem_zmultiples _) (n/2))
    rwa [e] at hmem

lemma forced {a b : ZMod m}
    (h : Nat.card (AddSubgroup.closure ({a,b} : Set (ZMod m))) % 6 = 5)
    (r : a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a)) :
    zmultiples a = zmultiples b ∧ addOrderOf a % 6 = 5 := by
  let S := AddSubgroup.closure ({a,b} : Set (ZMod m))
  have ha : a ∈ S := AddSubgroup.subset_closure (by simp)
  have hb : b ∈ S := AddSubgroup.subset_closure (by simp)
  have dbl (x : ZMod m) (hx : x ∈ S) : zmultiples (2*x) = zmultiples x := by
    apply twice_gen (Nat.card S) h
    exact congrArg (fun z : S => z.1) (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : S)))
  have eq : zmultiples a = zmultiples b := by
    rcases r with e|e|e|e
    · rw [e,dbl b hb]
    · rw [e,zmultiples_neg,dbl b hb]
    · rw [e,dbl a ha]
    · rw [e,zmultiples_neg,dbl a ha]
  have se : S = zmultiples a := by
    refine le_antisymm ((AddSubgroup.closure_le _).mpr ?_) (zmultiples_le.mpr ha)
    simp [Set.insert_subset_iff,mem_zmultiples,show b ∈ zmultiples a by rw [eq]; exact mem_zmultiples _]
  refine ⟨eq,?_⟩
  rwa [← Nat.card_zmultiples,← se]

lemma cubic (G : SimpleGraph (ZMod m × Fin 2)) (c a b : ZMod m)
    (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    (sp : G.Adj (0,0) (c,1)) (outer : G.Adj (0,0) (a,0)) (inner : G.Adj (0,1) (b,1))
    (na : a ≠ -a) (nb : b ≠ -b)
    (good : ¬ (zmultiples a = zmultiples b ∧ addOrderOf a % 6 = 5 ∧
      (a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a)))) :
    ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔
        w.1 - (if w.2 = 0 then 0 else c) ∈ AddSubgroup.closure ({a,b} : Set (ZMod m)) := by
  let S := AddSubgroup.closure ({a,b} : Set (ZMod m))
  let k := Nat.card S
  haveI : NeZero k := ⟨Nat.card_pos.ne'⟩
  let e : ZMod k ≃+ S := zmodAddCyclicAddEquiv inferInstance
  let f : ZMod k →+ ZMod m := S.subtype.comp e.toAddMonoidHom
  have fi : Function.Injective f := fun x y h => e.injective (Subtype.ext h)
  have fs (x : ZMod m) : x ∈ S ↔ ∃ u, f u = x := by
    constructor
    · intro h
      obtain ⟨y,hy⟩ := e.surjective ⟨x,h⟩
      exact ⟨y,congrArg Subtype.val hy⟩
    · rintro ⟨u,rfl⟩
      exact (e u).property
  obtain ⟨x,hx⟩ := (fs a).mp (AddSubgroup.subset_closure (by simp))
  obtain ⟨y,hy⟩ := (fs b).mp (AddSubgroup.subset_closure (by simp))
  have nx : x ≠ -x := by intro h; exact na (by rw [← hx,← map_neg];exact congrArg f h)
  have ny : y ≠ -y := by intro h; exact nb (by rw [← hy,← map_neg];exact congrArg f h)
  have hc := connectedPair x y nx ny f fi (by
    intro u; rw [hx,hy];exact (e u).property)
  have ok : ¬ (k % 6 = 5 ∧ (x = 2*y ∨ x = -(2*y) ∨ y = 2*x ∨ y = -(2*x))) := by
    rintro ⟨hk,h⟩
    have r : a = 2*b ∨ a = -(2*b) ∨ b = 2*a ∨ b = -(2*a) := by
      rw [← hx,← hy]
      simp only [two_mul,← map_add,← map_neg,fi.eq_iff]
      simpa [two_mul] using h
    have h' := forced hk r
    exact good ⟨h'.1,h'.2,r⟩
  obtain ⟨v,p,hp⟩ := normPair x y nx ny hc ok
  obtain ⟨l,ch,nd,all⟩ := cyclicList hp
  let F (w : ZMod k × Fin 2) := (f w.1 + (if w.2 = 0 then 0 else c),w.2)
  have inj : Function.Injective F := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp [F] at h
    obtain ⟨h,rfl⟩ := h
    simp [fi (add_right_cancel h)]
  have forward (u v : ZMod k × Fin 2)
      (h : (u.2 = 0 ∧ v.2 = 0 ∧ v.1-u.1 = x) ∨
           (u.2 = 1 ∧ v.2 = 1 ∧ v.1-u.1 = y) ∨
           (u.2 = 0 ∧ v.2 = 1 ∧ v.1 = u.1)) : G.Adj (F u) (F v) := by
    rcases h with ⟨i,j,r⟩|⟨i,j,r⟩|⟨i,j,r⟩
    · have eq : f v.1 - f u.1 = a := by rw [← map_sub,r,hx]
      simpa [F,i,j,adj_iff_base inv,eq] using outer
    · have eq : f v.1 - f u.1 = b := by rw [← map_sub,r,hy]
      simp only [F,i,j,one_ne_zero,↓reduceIte]
      rwa [adj_iff_base inv,add_sub_add_right_eq_sub,eq]
    · simpa [F,i,j,r,add_comm] using adj_add inv (f u.1) _ _ sp
  refine ⟨l.map F,?_,nd.map inj,?_⟩
  · rw [← List.map_append,List.isChain_map]
    refine ch.imp fun {u v} h => ?_
    rw [pairGraph,fromRel_adj] at h
    exact h.2.elim (forward u v) (fun r => (forward v u r).symm)
  · rintro ⟨u,i⟩
    rw [List.mem_map]
    change _ ↔ u - (if i = 0 then 0 else c) ∈ S
    rw [fs]
    constructor
    · rintro ⟨⟨v,j⟩,_,h⟩
      simp [F] at h
      obtain ⟨h,rfl⟩ := h
      exact ⟨v,by simp [← h]⟩
    · rintro ⟨v,h⟩
      exact ⟨(v,i),all _,by simp [F,h]⟩
end

-- Coset gluing from @kumagi (see above).

section
variable {V : Type} {G : SimpleGraph V}

lemma rotate_cycle {a b : List V}
    (hl : ((a ++ b) ++ (a ++ b)).IsChain G.Adj) :
    ((b ++ a) ++ (b ++ a)).IsChain G.Adj := by
  have h := List.isChain_append.mp hl
  have eq : ((a ++ b) ++ (a ++ b)).head? = (a ++ b).head? := by
    rw [List.head?_append]
    cases (a ++ b).head? <;> rfl
  have h3 := h.1.append hl (by rw [eq]; exact h.2.2)
  have h4 : (a ++ (((b ++ a) ++ (b ++ a)) ++ b)).IsChain G.Adj := by
    simpa only [List.append_assoc] using h3
  exact (List.isChain_append.mp (List.isChain_append.mp h4).2.1).1

lemma join_ends {s t : List V} {a b u v : V}
    (hs : s.IsChain G.Adj) (ht : t.IsChain G.Adj)
    (s1 : s.head? = some a) (s2 : s.getLast? = some b)
    (t1 : t.head? = some u) (t2 : t.getLast? = some v)
    (bu : G.Adj b u) (va : G.Adj v a) :
    ((s ++ t) ++ (s ++ t)).IsChain G.Adj := by
  have h := hs.append ht (by simpa [s2,t1])
  exact h.append h (by simpa [List.getLast?_append,List.head?_append,t2,s1])

lemma insert_copy (f : V → V) (fi : Function.Injective f)
    (fg : ∀ x y, G.Adj x y → G.Adj (f x) (f y))
    {a b t : List V} {u v : V}
    (hs : ((a ++ b) ++ (a ++ b)).IsChain G.Adj)
    (hc : ((a ++ b ++ t) ++ (a ++ b ++ t)).IsChain G.Adj)
    (hn : (a ++ b ++ t).Nodup)
    (hu : a.getLast? = some u) (hv : b.head? = some v)
    (eu : G.Adj u (f u)) (ev : G.Adj v (f v))
    (fresh : ∀ w ∈ a ++ b, f w ∉ a ++ b ++ t) :
    let s' := ((b ++ a).map f).reverse
    let t' := (b ++ t) ++ a
    (s' ++ s').IsChain G.Adj ∧ ((s' ++ t') ++ (s' ++ t')).IsChain G.Adj ∧
      (s' ++ t').Nodup := by
  have h1 := rotate_cycle hs
  rw [List.append_assoc a b t] at hc hn
  have h2 := rotate_cycle hc
  have h3 : (((b ++ a).map f).reverse ++ ((b ++ a).map f).reverse).IsChain G.Adj := by
    rw [← List.reverse_append,← List.map_append,List.isChain_reverse,List.isChain_map]
    exact h1.imp fun {x y} h => (fg x y h).symm
  refine ⟨h3,?_,?_⟩
  · exact join_ends (List.isChain_append.mp h3).1 (List.isChain_append.mp h2).1
      (by simp [hu]) (by simp [hv])
      (by simp [List.head?_append,hv]) (by simp [List.getLast?_append,hu]) ev.symm eu
  · have ht := List.nodup_append_comm.mp hn
    rw [← List.append_assoc a b t] at hn
    have hab := List.nodup_append_comm.mp (List.nodup_append.mp hn).1
    refine List.nodup_append.mpr ⟨List.nodup_reverse.mpr (hab.map fi),ht,?_⟩
    intro x hx y hy h
    subst y
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact fresh w (by simp only [List.mem_append] at hw ⊢;tauto)
      (by simp only [List.mem_append] at hy ⊢;tauto)
end


variable {m : ℕ} {G : SimpleGraph (ZMod m × Fin 2)}

lemma rim_cut (i : Fin 2) {s : List (ZMod m × Fin 2)}
    (hs : s.IsChain G.Adj) (hn : s.Nodup)
    (room : ∀ a b : ZMod m × Fin 2, ∃ w ∈ s, w.2 = i ∧ w ≠ a ∧ w ≠ b)
    (one : ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z) :
    ∃ (a b : List (ZMod m × Fin 2)) (u v : ZMod m × Fin 2),
      s = a ++ b ∧ a.getLast? = some u ∧ b.head? = some v ∧ u.2 = i ∧ v.2 = i := by
  obtain ⟨w,hw,wi,wl,wr⟩ := room (s.head?.getD (0,0)) (s.getLast?.getD (0,0))
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hw
  obtain ⟨v,t,rfl⟩ : ∃ v t, b = v :: t := by
    cases b with
    | nil => simp at wr
    | cons v t => exact ⟨v,t,rfl⟩
  have ane : a ≠ [] := by rintro rfl; simp at wl
  obtain ⟨u,hu⟩ : ∃ u, a.getLast? = some u := by
    cases h : a.getLast? with
    | none => exact (ane (List.getLast?_eq_none_iff.mp h)).elim
    | some u => exact ⟨u,rfl⟩
  by_cases ui : u.2 = i
  · exact ⟨a,w::v::t,u,w,rfl,hu,rfl,ui,wi⟩
  have uw := (List.isChain_append.mp hs).2.2 u hu w rfl
  have wv := (List.isChain_cons_cons.mp (List.isChain_append.mp hs).2.1).1
  have vi : v.2 = i := by
    by_contra bad
    have eq := one w u v uw.symm wv (by rwa [wi]) (by rwa [wi])
    have um : u ∈ a := by
      obtain ⟨q,hq⟩ := List.getLast?_eq_some_iff.mp hu
      simp [hq]
    exact (List.nodup_append.mp hn).2.2 u um v (by simp) eq
  exact ⟨a ++ [w],v::t,w,v,by simp,by simp,rfl,wi,vi⟩

section Coset
variable [NeZero m]

lemma spoke_unique (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {c : ZMod m} (sp : ∀ y, G.Adj (0,0) (y,1) ↔ y = c) :
    ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨z,k⟩ hy hz yi zi
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at yi zi
  · rw [adj_iff_base inv] at hy hz
    replace hy := (sp _).mp hy
    replace hz := (sp _).mp hz
    exact Prod.ext (by change y = z;linear_combination hy - hz) rfl
  · rw [SimpleGraph.adj_comm,adj_iff_base inv] at hy hz
    replace hy := (sp _).mp hy
    replace hz := (sp _).mp hz
    exact Prod.ext (by change y = z;linear_combination hz - hy) rfl


lemma coset_period (S : AddSubgroup (ZMod m)) (r : ZMod m) :
    ∃ n : ℕ, 0 < n ∧ (n : ZMod m) * r ∈ S ∧
      (∀ k : ℕ, 0 < k → (k : ZMod m) * r ∈ S → n ≤ k) := by
  classical
  have h : ∃ k : ℕ, 0 < k ∧ (k : ZMod m) * r ∈ S := ⟨m,NeZero.pos m,by simp⟩
  exact ⟨Nat.find h,(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun k pos hk => Nat.find_min' h ⟨pos,hk⟩⟩

lemma coset_group (S : AddSubgroup (ZMod m)) (r : ZMod m) {n : ℕ}
    (hn : 0 < n) (nr : (n : ZMod m) * r ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧ r ∈ T ∧
      ∀ x, x ∈ T ↔ ∃ j : ℕ, j < n ∧ x - (j : ZMod m) * r ∈ S := by
  let T : AddSubgroup (ZMod m) :=
    { carrier := {x | ∃ a : ZMod m, x - a * r ∈ S}
      zero_mem' := ⟨0,by simp⟩
      add_mem' := by
        rintro x y ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨a+b,by rw [add_mul,add_sub_add_comm];exact S.add_mem ha hb⟩
      neg_mem' := by
        rintro x ⟨a,ha⟩
        exact ⟨-a,by convert S.neg_mem ha using 1;ring⟩ }
  refine ⟨T,fun x hx => ⟨0,by simpa using hx⟩,⟨1,by simp⟩,fun x => ?_⟩
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a.val % n,Nat.mod_lt _ hn,?_⟩
    have h := S.nsmul_mem nr (a.val / n)
    rw [nsmul_eq_mul] at h
    have e : (a.val % n : ℕ) + n * (a.val / n) = a.val := Nat.mod_add_div _ _
    have ez := congrArg (fun t : ℕ => (t : ZMod m)) e
    push_cast at ez
    rw [ZMod.natCast_zmod_val] at ez
    convert S.add_mem ha h using 1
    linear_combination -r * ez
  · rintro ⟨j,_,hj⟩
    exact ⟨j,hj⟩

end Coset

lemma room_three {S : AddSubgroup (ZMod m)} {r : ZMod m}
    (hr : r ∈ S) (ne : r ≠ -r) (off : Fin 2 → ZMod m) (t : ZMod m)
    {s : List (ZMod m × Fin 2)}
    (hs : ∀ w : ZMod m × Fin 2, w ∈ s ↔ w.1 - off w.2 - t ∈ S)
    (i : Fin 2) (a b : ZMod m × Fin 2) :
    ∃ w ∈ s, w.2 = i ∧ w ≠ a ∧ w ≠ b := by
  let W (x : ZMod m) := (x + t + off i,i)
  have mem (x) (hx : x ∈ S) : W x ∈ s := (hs _).mpr (by simpa [W] using hx)
  have inj : Function.Injective W := by
    intro x y h
    simpa [W] using h
  have rz : r ≠ 0 := by intro e; rw [e,neg_zero] at ne; contradiction
  have e1 : W r ≠ W 0 := inj.ne rz
  have e2 : W (-r) ≠ W 0 := inj.ne (neg_ne_zero.mpr rz)
  have e3 : W r ≠ W (-r) := inj.ne ne
  by_cases q : W 0 ≠ a ∧ W 0 ≠ b
  · exact ⟨_,mem 0 S.zero_mem,rfl,q⟩
  by_cases u : W r ≠ a ∧ W r ≠ b
  · exact ⟨_,mem r hr,rfl,u⟩
  exact ⟨_,mem _ (S.neg_mem hr),rfl,by grind⟩


variable [NeZero m]

set_option maxHeartbeats 800000 in
theorem grow (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    (one : ∀ x y z, G.Adj x y → G.Adj x z → y.2 ≠ x.2 → z.2 ≠ x.2 → y = z)
    (S : AddSubgroup (ZMod m)) (off : Fin 2 → ZMod m) {r g : ZMod m}
    (hg : g ∈ S) (ne : g ≠ -g) (i : Fin 2) (edge : G.Adj (0,i) (r,i))
    (l : List (ZMod m × Fin 2)) (lc : (l ++ l).IsChain G.Adj) (ln : l.Nodup)
    (lm : ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - off w.2 ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧ r ∈ T ∧
      ∃ L : List (ZMod m × Fin 2), (L ++ L).IsChain G.Adj ∧ L.Nodup ∧
        ∀ w : ZMod m × Fin 2, w ∈ L ↔ w.1 - off w.2 ∈ T := by
  obtain ⟨n,pos,nr,least⟩ := coset_period S r
  obtain ⟨T,le,rt,cover⟩ := coset_group S r pos nr
  let f (w : ZMod m × Fin 2) := (w.1 + r, w.2)
  have fi : Function.Injective f := by
    rintro ⟨x,j⟩ ⟨y,k⟩ h
    simpa [f] using h
  have fg : ∀ x y, G.Adj x y → G.Adj (f x) (f y) := adj_add inv r
  have jump (u : ZMod m × Fin 2) (h : u.2 = i) : G.Adj u (f u) := by
    rcases u with ⟨x,j⟩
    change j = i at h
    subst j
    simpa [f,add_comm] using adj_add inv x _ _ edge
  let P (k : ℕ) (w : ZMod m × Fin 2) := w.1 - off w.2 - (k : ZMod m)*r ∈ S
  have move (k : ℕ) (w) : P (k+1) (f w) ↔ P k w := by
    unfold P f
    dsimp
    push_cast
    rw [show w.1 + r - off w.2 - ((k : ZMod m)+1)*r =
      w.1 - off w.2 - (k : ZMod m)*r by ring]
  have aux (k : ℕ) (hk : k < n) :
      ∃ s t : List (ZMod m × Fin 2), (s ++ s).IsChain G.Adj ∧
        ((s ++ t) ++ (s ++ t)).IsChain G.Adj ∧ (s ++ t).Nodup ∧
        (∀ w, w ∈ s ↔ P k w) ∧ (∀ w, w ∈ s ++ t ↔ ∃ j ≤ k, P j w) := by
    induction k with
    | zero =>
      refine ⟨l,[],lc,by simpa,by simpa,?_,?_⟩ <;> intro w <;> simp [P,lm]
    | succ k ih =>
      obtain ⟨s,t,sc,stc,stn,sm,stm⟩ := ih (by omega)
      obtain ⟨a,b,u,v,rfl,hu,hv,ui,vi⟩ := rim_cut i (List.isChain_append.mp sc).1
        (List.nodup_append.mp stn).1 (room_three hg ne off ((k:ZMod m)*r) sm i) one
      have fresh : ∀ w ∈ a ++ b, f w ∉ a ++ b ++ t := by
        intro w hw h
        obtain ⟨j,hj,hj'⟩ := (stm _).mp h
        have hq := (move k w).mpr ((sm w).mp hw)
        have hs : ((↑(k+1-j : ℕ) : ZMod m) * r) ∈ S := by
          rw [Nat.cast_sub (by omega : j ≤ k+1)]
          unfold P at hq hj'
          convert S.sub_mem hj' hq using 1
          push_cast
          ring
        have := least _ (by omega : 0 < k+1-j) hs
        omega
      obtain ⟨cc,cc',nd⟩ := insert_copy f fi fg sc stc stn hu hv (jump u ui) (jump v vi) fresh
      let z := ((b ++ a).map f).reverse
      have zm (w) : w ∈ z ↔ P (k+1) w := by
        simp only [z,List.mem_reverse,List.mem_map,List.mem_append]
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact (move k y).mpr ((sm y).mp (by simpa [or_comm] using hy))
        · intro h
          let y := (w.1-r,w.2)
          have e : f y = w := by simp [y,f]
          have hy := (sm y).mpr ((move k y).mp (e.symm ▸ h))
          exact ⟨y,by simpa [or_comm] using hy,e⟩
      refine ⟨z, (b ++ t) ++ a,cc,cc',nd,zm,?_⟩
      intro w
      have rot : w ∈ (b ++ t) ++ a ↔ w ∈ a ++ b ++ t := by
        simp only [List.mem_append];tauto
      rw [List.mem_append,rot,zm,stm]
      constructor
      · rintro (h|⟨j,hj,h⟩)
        · exact ⟨_,le_rfl,h⟩
        · exact ⟨j,by omega,h⟩
      · rintro ⟨j,hj,h⟩
        rcases eq_or_ne j (k+1) with rfl|hj'
        · exact Or.inl h
        · exact Or.inr ⟨j,by omega,h⟩
  obtain ⟨s,t,_,c,h,mem⟩ := aux (n-1) (by omega)
  refine ⟨T,le,rt,s ++ t,c,h,?_⟩
  intro w
  rw [mem.2,cover]
  exact exists_congr fun j => and_congr_left' (by omega)


theorem span_all (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    (conn : G.Connected) (c : ZMod m) (sp : ∀ y, G.Adj (0,0) (y,1) ↔ y = c)
    (S : AddSubgroup (ZMod m)) {g : ZMod m} (hg : g ∈ S) (ne : g ≠ -g)
    (seed : ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - (if w.2 = 0 then 0 else c) ∈ S) :
    ∃ (a : ZMod m × Fin 2) (p : G.Walk a a), p.IsHamiltonianCycle := by
  classical
  let off (i : Fin 2) := if i = 0 then 0 else c
  let A : Set (AddSubgroup (ZMod m)) := {T | g ∈ T ∧
    ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔ w.1 - off w.2 ∈ T}
  obtain ⟨U,hu⟩ := (Set.toFinite A).exists_maximal ⟨S,hg,seed⟩
  obtain ⟨gu,l,lc,ln,lm⟩ := hu.prop
  have rim (r : ZMod m) (i : Fin 2) (edge : G.Adj (0,i) (r,i)) : r ∈ U := by
    obtain ⟨T,le,rt,good⟩ := grow inv (spoke_unique inv sp) U off gu ne i edge l lc ln lm
    exact hu.le_of_ge (y := T) ⟨le gu,good⟩ le rt
  let pos (w : ZMod m × Fin 2) := w.1 - off w.2
  have step (u v) (h : G.Adj u v) : pos v - pos u ∈ U := by
    rcases u with ⟨x,i⟩
    rcases v with ⟨y,j⟩
    by_cases ij : i = j
    · subst j
      simpa [pos] using rim (y-x) i ((adj_iff_base inv x y i i).mp h)
    have cases := (by decide : ∀ i j : Fin 2, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) i j ij
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have e := (sp _).mp ((adj_iff_base inv x y 0 1).mp h)
      have eq : pos (y,1) - pos (x,0) = 0 := by simp [pos,off,← e]
      rw [eq]; exact U.zero_mem
    · have e := (sp _).mp ((adj_iff_base inv y x 0 1).mp h.symm)
      have eq : pos (y,0) - pos (x,1) = 0 := by simp [pos,off,← e]
      rw [eq]; exact U.zero_mem
  have along (u v) (p : G.Walk u v) : pos u ∈ U → pos v ∈ U := by
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro mem
      exact ih (by simpa using U.add_mem (step _ _ h) mem)
  have all (w) : w ∈ l := by
    obtain ⟨p⟩ := conn.preconnected (0,0) w
    exact (lm _).mpr (along _ _ p (by simp [pos,off]))
  have nn : l ≠ [] := List.ne_nil_of_mem (all (0,0))
  have ends := List.isChain_append.mp lc
  have hcard : 3 ≤ Fintype.card (ZMod m × Fin 2) := by
    have hm : 1 < m := by
      by_contra! hm
      have e : g = -g := ZMod.val_injective m (by have := g.val_lt;have := (-g).val_lt;omega)
      exact ne e
    simp [ZMod.card]
    omega
  exact hamiltonianCycle_of_chain ends.1 ln (List.head?_eq_some_head nn)
    (List.getLast?_eq_some_getLast nn) (ends.2.2 _ (List.getLast?_eq_some_getLast nn)
      _ (List.head?_eq_some_head nn)) all hcard


lemma rim_choice (R : Finset (ZMod m)) (size : 3 ≤ R.card) (nz : 0 ∉ R) :
    ∃ a ∈ R, a ≠ -a ∧ ∃ t ∈ R, t ≠ a ∧ t ≠ -a := by
  have ex : ∃ a ∈ R, a ≠ -a := by
    by_contra! h
    have small : R.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      have e (x) (hx : x ∈ R) : x.val = m - x.val := by
        have : NeZero x := ⟨by rintro rfl;exact nz hx⟩
        exact (congrArg ZMod.val (h x hx)).trans (ZMod.val_neg_of_ne_zero x)
      apply ZMod.val_injective
      have ea := e a ha
      have eb := e b hb
      omega
    omega
  obtain ⟨a,ha,na⟩ := ex
  obtain ⟨t,ht,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a,-a} : Finset _).card < R.card by rw [Finset.card_pair na];omega)
  exact ⟨a,ha,na,t,ht,by simpa using h⟩

lemma double_path (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {c t : ZMod m} (S : AddSubgroup (ZMod m)) (ht : t ∉ S) (neg : t = -t)
    (edge : G.Adj (0,0) (t,0)) {l : List (ZMod m × Fin 2)} {w : ZMod m}
    (ch : l.IsChain G.Adj) (nd : l.Nodup) (first : l.head? = some (0,0))
    (last : l.getLast? = some (w,0))
    (mem : ∀ x : ZMod m × Fin 2, x ∈ l ↔ x.1 - (if x.2 = 0 then 0 else c) ∈ S) :
    ∃ T : AddSubgroup (ZMod m), S ≤ T ∧
      ∃ z : List (ZMod m × Fin 2), (z ++ z).IsChain G.Adj ∧ z.Nodup ∧
        ∀ x : ZMod m × Fin 2, x ∈ z ↔ x.1 - (if x.2 = 0 then 0 else c) ∈ T := by
  have two : (↑(2 : ℕ) : ZMod m) * t ∈ S := by
    have h : t + t = 0 := eq_neg_iff_add_eq_zero.mp neg
    simp [two_mul,h]
  obtain ⟨T,le,_,cover⟩ := coset_group S t (by decide : 0 < 2) two
  let f (x : ZMod m × Fin 2) := (x.1+t,x.2)
  have fi : Function.Injective f := by rintro ⟨x,i⟩ ⟨y,j⟩ h;simpa [f] using h
  have tr : (l.map f).reverse.IsChain G.Adj := by
    rw [List.isChain_reverse,List.isChain_map]
    exact ch.imp fun {x y} h => (adj_add inv t x y h).symm
  let pos (x : ZMod m × Fin 2) := x.1 - (if x.2 = 0 then 0 else c)
  have mt (x) : x ∈ (l.map f).reverse ↔ pos x - t ∈ S := by
    simp only [List.mem_reverse,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      convert (mem y).mp hy using 1
      unfold pos f
      dsimp
      ring
    · intro h
      refine ⟨(x.1-t,x.2),(mem _).mpr ?_,by simp [f]⟩
      convert h using 1
      unfold pos
      dsimp
      ring
  refine ⟨T,le,l ++ (l.map f).reverse,?_,?_,?_⟩
  · exact join_ends ch tr first last
      (show (l.map f).reverse.head? = some (w+t,0) by simp [last,f])
      (show (l.map f).reverse.getLast? = some (t,0) by simp [first,f])
      (by simpa [add_comm] using adj_add inv w _ _ edge) edge.symm
  · refine List.nodup_append.mpr ⟨nd,List.nodup_reverse.mpr (nd.map fi),?_⟩
    rintro x hx y hy rfl
    have h : pos x ∈ S := (mem _).mp hx
    exact ht (by simpa using S.sub_mem h ((mt _).mp hy))
  · intro x
    rw [List.mem_append,mt,mem,cover]
    change pos x ∈ S ∨ pos x - t ∈ S ↔ ∃ j : ℕ, j < 2 ∧ pos x - j * t ∈ S
    constructor
    · rintro (h|h)
      · exact ⟨0,by decide,by simpa⟩
      · exact ⟨1,by decide,by simpa⟩
    · rintro ⟨j,hj,h⟩
      interval_cases j
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)


-- The two exceptional constructions.

open AddSubgroup
variable {m : ℕ} [NeZero m] {G : SimpleGraph (ZMod m × Fin 2)}

lemma range_rep {a x : ZMod m} (h : x ∈ zmultiples a) :
    ∃ j : ℕ, j < addOrderOf a ∧ j • a = x := by
  simpa only [Finset.mem_image,Finset.mem_range] using
    (mem_zmultiples_iff_mem_range_addOrderOf.mp h)

lemma check_full (a c : ZMod m) (l : List (ZMod m × Fin 2))
    (len : l.length = 2 * addOrderOf a)
    (T : ∀ j : ℕ, j < addOrderOf a → (j • a,0) ∈ l)
    (B : ∀ x ∈ zmultiples a, (x+c,1) ∈ l) :
    l.Nodup ∧ ∀ w : ZMod m × Fin 2, w ∈ l ↔
      w.1 - (if w.2 = 0 then 0 else c) ∈ zmultiples a := by
  let U := zmultiples a
  let F (w : U × Fin 2) : ZMod m × Fin 2 := (w.1.1 + (if w.2 = 0 then 0 else c),w.2)
  have fi : Function.Injective F := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    simp [F] at h
    obtain ⟨h,rfl⟩ := h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  letI := Fintype.ofFinite U
  let s := Finset.univ.image F
  have card : s.card = l.length := by
    rw [len,← Nat.card_zmultiples]
    simp only [s,Finset.card_image_of_injective _ fi,Finset.card_univ,Fintype.card_prod,
      Fintype.card_fin,Nat.card_eq_fintype_card,U,mul_comm]
  have sub : s ⊆ l.toFinset := by
    intro w hw
    obtain ⟨⟨x,i⟩,_,rfl⟩ := Finset.mem_image.mp hw
    rw [List.mem_toFinset]
    fin_cases i
    · obtain ⟨j,hj,e⟩ := range_rep (a := a) x.property
      simpa [F,e] using T j hj
    · simpa [F] using B x x.property
  have nd := nodup_of_card_le (card ▸ Finset.card_le_card sub : l.length ≤ l.toFinset.card)
  have eq := Finset.eq_of_subset_of_card_le sub (by rw [List.toFinset_card_of_nodup nd,card])
  refine ⟨nd,?_⟩
  rintro ⟨x,i⟩
  rw [← List.mem_toFinset,← eq,Finset.mem_image]
  constructor
  · rintro ⟨⟨y,j⟩,_,h⟩
    simp [F] at h
    obtain ⟨h,rfl⟩ := h
    simpa [← h] using y.property
  · intro h
    exact ⟨(⟨_,h⟩,i),Finset.mem_univ _,by simp [F]⟩

lemma along (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {a : ZMod m} {i : Fin 2} (edge : G.Adj (0,i) (a,i))
    (x : ZMod m) : G.Adj (x,i) (x+a,i) := by
  simpa [add_comm] using adj_add inv x _ _ edge

lemma segment (f : ℕ → ZMod m × Fin 2) (step : ∀ k, G.Adj (f k) (f (k+1)))
    (x n : ℕ) : ((List.range' x n).map f).IsChain G.Adj := by
  rw [List.isChain_map]
  apply (List.isChain_range' x n 1).imp
  intro j k e
  change k = j+1 at e
  subst k
  exact step j

lemma bottom (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {a b : ZMod m} (eq : zmultiples a = zmultiples b)
    (edge : G.Adj (0,1) (b,1)) (c : ZMod m) (x : ZMod m) (hx : x ∈ zmultiples a) :
    ∃ l : List (ZMod m × Fin 2), l.IsChain G.Adj ∧ l.length = addOrderOf a ∧
      l.head? = some (x+b+c,1) ∧ l.getLast? = some (x+c,1) ∧
      ∀ y ∈ zmultiples a, (y+c,1) ∈ l := by
  let f (k : ℕ) : ZMod m × Fin 2 := (x+b+k • b+c,1)
  have step (k) : G.Adj (f k) (f (k+1)) := by
    simpa only [f,add_smul,one_smul,add_assoc,add_comm b c] using along inv edge (x+b+k • b+c)
  have bp := addOrderOf_pos b
  have ord : addOrderOf a = addOrderOf b := by rw [← Nat.card_zmultiples,eq,Nat.card_zmultiples]
  refine ⟨(List.range' 0 (addOrderOf b)).map f,segment f step _ _,by simp [ord],?_,?_,?_⟩
  · simp [f,List.head?_range',bp.ne']
  · have e : (addOrderOf b-1) • b + b = 0 := by
      rw [← succ_nsmul,Nat.sub_add_cancel bp,addOrderOf_nsmul_eq_zero]
    simp only [List.getLast?_map,List.getLast?_range',bp.ne',↓reduceIte,zero_add,Option.map_some,f]
    rw [add_assoc x b,add_comm b,e,add_zero]
  · intro y hy
    rw [eq] at hy hx
    obtain ⟨j,hj,h⟩ := range_rep ((zmultiples b).sub_mem hy
      ((zmultiples b).add_mem hx (mem_zmultiples b)))
    exact List.mem_map.mpr ⟨j,List.mem_range'_1.mpr (by omega),by simp only [f,h,add_sub_cancel]⟩

lemma pred_mul (a : ZMod m) {n : ℕ} (h : 0 < n) : (n-1) • a = n • a - a := by
  rw [eq_sub_iff_add_eq,← succ_nsmul,Nat.sub_add_cancel h]

/-- Cut the outer circuit just before 0 and just before b.
The two resulting arcs are joined by a full traversal of the inner rim. -/
lemma path_between (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {a b c : ZMod m} (eq : zmultiples a = zmultiples b)
    (sp : G.Adj (0,0) (c,1)) (outer : G.Adj (0,0) (a,0)) (inner : G.Adj (0,1) (b,1))
    (nb : b ≠ -b) :
    ∃ l : List (ZMod m × Fin 2), l.IsChain G.Adj ∧ l.Nodup ∧ l.head? = some (0,0) ∧
      l.getLast? = some (b,0) ∧ ∀ w : ZMod m × Fin 2, w ∈ l ↔
        w.1 - (if w.2 = 0 then 0 else c) ∈ zmultiples a := by
  obtain ⟨j,hj,ej⟩ := range_rep (show b ∈ zmultiples a by rw [eq];exact mem_zmultiples _)
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega,zero_smul] at ej
    exact nb (by simp [← ej])
  let n := addOrderOf a
  let f (k : ℕ) : ZMod m × Fin 2 := (k • a,0)
  have step (k) : G.Adj (f k) (f (k+1)) := by
    simpa only [f,succ_nsmul] using along inv outer (k • a)
  obtain ⟨l,ch,len,first,last,full⟩ := bottom inv eq inner c (-a)
    ((zmultiples a).neg_mem (mem_zmultiples _))
  let s := (List.range' 0 j).map f
  let t := ((List.range' j (n-j)).map f).reverse
  have jp' : 0 < n-j := Nat.sub_pos_of_lt hj
  have hfirst : s.head? = some (0,0) := by
    simp only [s,f,List.head?_map,List.head?_range',jp.ne',↓reduceIte,Option.map_some,zero_smul]
  have htlast : t.getLast? = some (b,0) := by
    simp only [t,f,List.getLast?_reverse,List.head?_map,List.head?_range',jp'.ne',↓reduceIte,
      Option.map_some,ej]
  have hlast : s.getLast? = some (-a+b,0) := by
    simp only [s,f,List.getLast?_map,List.getLast?_range',jp.ne',↓reduceIte,Option.map_some,
      zero_add,pred_mul a jp,ej,sub_eq_add_neg,add_comm b]
  have htfirst : t.head? = some (-a,0) := by
    simp only [t,f,List.head?_reverse,List.getLast?_map,List.getLast?_range',jp'.ne',
      ↓reduceIte,Option.map_some,Nat.add_sub_of_le hj.le,n,pred_mul a (addOrderOf_pos a),
      addOrderOf_nsmul_eq_zero,zero_sub]
  have spoke (x) : G.Adj (x,0) (x+c,1) := by simpa [add_comm] using adj_add inv x _ _ sp
  have sch : (s ++ l).IsChain G.Adj :=
    chain_append_of_adj (segment f step 0 j) ch hlast first (spoke _)
  have whole := chain_append_of_adj sch (chain_reverse (segment f step j (n-j)))
    (by simp [List.getLast?_append,last] : (s ++ l).getLast? = some (-a+c,1)) htfirst (spoke _).symm
  have card : (s ++ l ++ t).length = 2*addOrderOf a := by simp [s,t,len,n]; omega
  have top (k : ℕ) (hk : k < addOrderOf a) : (k • a,0) ∈ s ++ l ++ t := by
    rw [List.mem_append,List.mem_append]
    rcases lt_or_ge k j with h|h
    · exact Or.inl (Or.inl (List.mem_map.mpr ⟨k,List.mem_range'_1.mpr (by omega),rfl⟩))
    · exact Or.inr (List.mem_reverse.mpr (List.mem_map.mpr ⟨k,List.mem_range'_1.mpr
        (by dsimp [n];omega),rfl⟩))
  obtain ⟨nd,mem⟩ := check_full a c _ card top
    (fun x hx => List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (full x hx)))))
  exact ⟨_,whole,nd,by simp [List.head?_append,hfirst],
    by rw [List.getLast?_append,htlast];rfl,mem⟩

/-- With steps 1 and 4 in the first rim, reach position 2 by a spanning path
which saves the descending interval n-1,...,6 for the penultimate segment. -/
lemma chord_seed (inv : ∀ u v, G.Adj u v → G.Adj (u.1 + 1,u.2) (v.1 + 1,v.2))
    {a c : ZMod m} (eq : zmultiples a = zmultiples (2*a)) (big : 7 ≤ addOrderOf a)
    (sp : G.Adj (0,0) (c,1)) (outer : G.Adj (0,0) (a,0))
    (chord : G.Adj (0,0) (4*a,0)) (inner : G.Adj (0,1) (2*a,1)) :
    ∃ l : List (ZMod m × Fin 2), (l ++ l).IsChain G.Adj ∧ l.Nodup ∧
      ∀ w : ZMod m × Fin 2, w ∈ l ↔
        w.1 - (if w.2 = 0 then 0 else c) ∈ zmultiples a := by
  let n := addOrderOf a
  let f (k : ℕ) : ZMod m × Fin 2 := (k • a,0)
  have step (k) : G.Adj (f k) (f (k+1)) := by
    simpa only [f,succ_nsmul] using along inv outer (k • a)
  have jump (k) : G.Adj (f k) (f (k+4)) := by
    simpa only [f,add_smul,show (4 : ℕ) • a = 4*a by simp] using along inv chord (k • a)
  obtain ⟨l,ch,len,first,last,full⟩ := bottom inv eq inner c 0 (zero_mem _)
  let s := [f 0,f 1,f 5,f 4,f 3]
  let t := ((List.range' 6 (n-6)).map f).reverse
  have pos : 0 < n-6 := by dsimp [n];omega
  have sch : s.IsChain G.Adj := by
    simp only [s,List.isChain_cons_cons,List.isChain_singleton,and_true]
    exact ⟨step 0,jump 1,(step 4).symm,(step 3).symm⟩
  have htfirst : t.head? = some (-a,0) := by
    simp only [t,f,List.head?_reverse,List.getLast?_map,List.getLast?_range',pos.ne',
      ↓reduceIte,Option.map_some,n,Nat.add_sub_of_le (show 6 ≤ addOrderOf a by omega),
      pred_mul a (addOrderOf_pos a),addOrderOf_nsmul_eq_zero,zero_sub]
  have htlast : t.getLast? = some (f 6) := by
    simp [t,List.head?_range',pos.ne']
  have bridge : G.Adj (f 3) (-a,0) := by
    have h := (along inv chord (-a)).symm
    simpa [f,show -a+4*a=3*a by ring] using h
  have st := chain_append_of_adj sch (chain_reverse (segment f step 6 (n-6)))
    (show s.getLast? = some (f 3) by simp [s]) htfirst bridge
  have endPath := chain_append_of_adj st (List.isChain_singleton (a := f 2))
    (by simp [List.getLast?_append,htlast] : (s ++ t).getLast? = some (f 6)) rfl (jump 2).symm
  let u := s ++ t ++ [f 2]
  have hcycle := join_ends endPath ch
    (show u.head? = some (0,0) by simp [u,s,f])
    (show u.getLast? = some (2*a,0) by simp [u,f])
    first last (by simpa [add_comm] using adj_add inv (2*a) _ _ sp)
    (by simpa using sp.symm)
  have card : (u ++ l).length = 2*addOrderOf a := by simp [u,s,t,len,n];omega
  have top (k : ℕ) (hk : k < addOrderOf a) : (k • a,0) ∈ u ++ l := by
    change f k ∈ _
    apply List.mem_append.mpr
    left
    by_cases h : k < 6
    · interval_cases k <;> simp [u,s]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_reverse.mpr
      (List.mem_map.mpr ⟨k,List.mem_range'_1.mpr (by dsimp [n];omega),rfl⟩)))))
  exact ⟨_,hcycle,check_full a c _ card top
    (fun x hx => List.mem_append.mpr (.inr (full x hx)))⟩

lemma odd_order {a t : ZMod m} (h : addOrderOf a % 6 = 5)
    (ht : t ∈ zmultiples a) (ne : t ≠ 0) : t ≠ -t := by
  intro e
  have h₁ : addOrderOf a • t = 0 := by
    obtain ⟨j,_,rfl⟩ := range_rep ht
    rw [smul_comm,addOrderOf_nsmul_eq_zero,smul_zero]
  have h₂ : (2:ℕ) • t = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp e
  have h₃ : (addOrderOf a / 2 * 2 + 1) • t = 0 := by
    rwa [show addOrderOf a / 2 * 2 + 1 = addOrderOf a by omega]
  rw [add_smul,mul_smul,h₂,smul_zero,zero_add,one_smul] at h₃
  exact ne h₃

lemma other_pair {a t b : ZMod m} (h : addOrderOf a % 6 = 5)
    (ht : t ∈ zmultiples a) (ta : t ≠ a) (tn : t ≠ -a)
    (e : b = 2*a ∨ b = -(2*a)) (e' : b = 2*t ∨ b = -(2*t)) : False := by
  have d : 2*t ≠ 2*a := by
    intro q
    apply odd_order h ((zmultiples a).sub_mem ht (mem_zmultiples a)) (sub_ne_zero.mpr ta)
    rw [eq_neg_iff_add_eq_zero,← two_mul,mul_sub,q,sub_self]
  have u : 2*t ≠ -(2*a) := by
    intro q
    apply odd_order h ((zmultiples a).add_mem ht (mem_zmultiples a))
      (mt eq_neg_iff_add_eq_zero.mpr tn)
    rw [eq_neg_iff_add_eq_zero,← two_mul,mul_add,q,neg_add_cancel]
  grind

lemma larger {a t b : ZMod m} (h : addOrderOf a % 6 = 5)
    (ta : t ≠ a) (tn : t ≠ -a) (e : b = 2*a ∨ b = -(2*a)) (e' : t = 2*b ∨ t = -(2*b)) :
    (t = 4*a ∨ t = -(4*a)) ∧ 7 ≤ addOrderOf a := by
  have r : t = 4*a ∨ t = -(4*a) := by
    rcases e with rfl|rfl <;> rcases e' with rfl|rfl
    · left;ring
    · right;ring
    · right;ring
    · left;ring
  refine ⟨r,?_⟩
  by_contra! hs
  have five : (5:ℕ) • a = 0 := by rw [← show addOrderOf a = 5 by omega];exact addOrderOf_nsmul_eq_zero a
  have ha : 4*a = -a := by
    rw [eq_neg_iff_add_eq_zero,show 4*a+a = 5*a by ring]
    simpa using five
  rw [ha,neg_neg] at r
  exact r.elim tn ta

set_option maxHeartbeats 800000 in
theorem higher : SpokeSplit.H2 := by
  intro m _ G d inv reg degree conn spoke _ _ _
  obtain ⟨c,sp⟩ := spoke
  have spoke0 := (sp c).mpr rfl
  obtain ⟨R,S,T,hR,hS,hT,rneg,tneg,nr,nt,rs,ts⟩ := bicirculant_representation G d inv reg
  have sc : S = {c} := by
    ext x
    simpa using ((hS 0 x).symm.trans (sp x))
  rw [sc,Finset.card_singleton] at rs ts
  obtain ⟨a,ha,na,t,ht,ta,tn⟩ := rim_choice R (by omega) nr
  obtain ⟨b,hb,nb,_⟩ := rim_choice T (by omega) nt
  have inner (x) (h : x ∈ T) : G.Adj (0,1) (x,1) := (hT _ _).mpr (by simpa using h)
  have outer (x) (h : x ∈ R) : G.Adj (0,0) (x,0) := (hR _ _).mpr (by simpa using h)
  by_contra no
  have exceptional (x : ZMod m) (hx : x ∈ R) (nx : x ≠ -x) :
      zmultiples x = zmultiples b ∧ addOrderOf x % 6 = 5 ∧
      (x = 2*b ∨ x = -(2*b) ∨ b = 2*x ∨ b = -(2*x)) := by
    by_contra good
    have cycle := cubic G c x b inv spoke0 (outer x hx) (inner b hb) nx nb good
    exact no (span_all inv conn c sp _ (AddSubgroup.subset_closure (by simp :
      x ∈ ({x,b} : Set (ZMod m)))) nx cycle)
  have e := exceptional a ha na
  by_cases invol : t = -t
  · have outside : t ∉ zmultiples a := fun h =>
      odd_order e.2.1 h (fun q => nr (q ▸ ht)) invol
    obtain ⟨l,ch,nd,first,last,mem⟩ := path_between inv e.1 spoke0 (outer a ha) (inner b hb) nb
    obtain ⟨V,le,seed⟩ := double_path inv _ outside invol (outer t ht) ch nd first last mem
    exact no (span_all inv conn c sp V (le (mem_zmultiples a)) na seed)
  have f := exceptional t ht invol
  have win (x y : ZMod m) (hx : x ∈ R) (hy : y ∈ R) (nx : x ≠ -x)
      (yx : y ≠ x) (yn : y ≠ -x) (base : b = 2*x ∨ b = -(2*x))
      (chord : y = 2*b ∨ y = -(2*b)) : False := by
    have ex := exceptional x hx nx
    obtain ⟨r,big⟩ := larger ex.2.1 yx yn base chord
    have hr : 4*x ∈ R := by
      rcases r with r|r
      · exact r ▸ hy
      · rw [rneg,← r];exact hy
    have hi : 2*x ∈ T := by
      rcases base with r|r
      · exact r ▸ hb
      · rw [tneg,← r];exact hb
    have eq : zmultiples x = zmultiples (2*x) :=
      (twice_gen _ ex.2.1 (addOrderOf_nsmul_eq_zero x)).symm
    exact no (span_all inv conn c sp _ (mem_zmultiples x) nx
      (chord_seed inv eq big spoke0 (outer _ hx) (outer _ hr) (inner _ hi)))
  have hm : t ∈ zmultiples a := by rw [e.1,← f.1];exact mem_zmultiples _
  have cases' (x : ZMod m) (hx : x ∈ R) (nx : x ≠ -x) :
      (x = 2*b ∨ x = -(2*b)) ∨ (b = 2*x ∨ b = -(2*x)) := by
    simpa only [or_assoc] using (exceptional x hx nx).2.2
  rcases cases' a ha na with u|u <;> rcases cases' t ht invol with v|v
  · grind
  · exact win t a ht ha invol (Ne.symm ta) (fun h => tn (by rw [h,neg_neg])) v u
  · exact win a t ha ht na ta tn u v
  · exact other_pair e.2.1 hm ta tn u v

end Wide

theorem spoke_higher : SpokeSplit.H2 := by
  exact Wide.higher


/- The cubic case. The last lines follow @mjkang-estrella's proofs of
arxiv-2504.16205.R1.H1.R1.H1.R1.H1 and arxiv-2504.16205.R1.H1.R1.H1.R1.H2; the two solvers
above meet at m = 100. -/
theorem spoke_cubic : SpokeSplit.H1 := by
  intro m inst G hinv hreg hc hsp h₁ h₂ h₃
  obtain ⟨c,hc'⟩ := hsp
  obtain ⟨R,S,T,hr,hs,ht,rn,tn,rz,tz,rc,tc⟩ :=
    SpokeBase.bicirculant_representation G 3 hinv hreg
  have he : S = {c} := by
    ext y
    simpa using ((hs 0 y).symm.trans (hc' y))
  subst S
  rw [Finset.card_singleton] at rc tc
  have hs' : ∀ x y, G.Adj (x,0) (y,1) ↔ y-x = c := by simpa using hs
  rcases Nat.lt_or_ge 100 m with hm | hm
  · apply Strips.solvePair hr ht hs' ⟨by omega,rn,rz⟩ ⟨by omega,tn,tz⟩ hc _ _ _ hm
    · intro u hu; simpa only [hr,ht,sub_zero] using h₁ u hu
    · intro u hu; simpa only [hr,ht,sub_zero] using h₂ u hu
    · intro u hu; simpa only [hr,ht,sub_zero] using h₃ u hu
  · apply RimTour.solvePair hr ht hs' ⟨by omega,rn,rz⟩ ⟨by omega,tn,tz⟩ hc _ _ _ hm
    · intro u hu; simpa only [hr,ht,sub_zero] using h₁ u hu
    · intro u hu; simpa only [hr,ht,sub_zero] using h₂ u hu
    · intro u hu; simpa only [hr,ht,sub_zero] using h₃ u hu

theorem OMA.solution : OMA.R_arxiv_2504_16205_R2.H2 := by
  intro m inst G d _ hinv hreg hd hconn hgp hsp
  exact SpokeSplit.main spoke_cubic spoke_higher m G d hinv hreg hd hconn hgp hsp
