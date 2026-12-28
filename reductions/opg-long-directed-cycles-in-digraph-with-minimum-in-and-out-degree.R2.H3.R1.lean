import OMAReductions.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2

/-!
# Jackson's conjecture for `n ≥ 2d + 3`: the base case and arc-critical counterexamples

Target (`R2.H3`): a strong oriented graph on at least `2d + 3` vertices with all in- and
outdegrees at least `d ≥ 1` has a directed cycle of length at least `2d + 1`.

What is proved here.

* **The case `d = 1`.**  Following out-arcs from any vertex must eventually revisit a vertex;
  the first repetition closes a directed cycle.  It cannot have length `1` (no loops) or `2`
  (no opposite arcs), so it has length at least `3 = 2d + 1`.  Only `δ⁺ ≥ 1` and orientedness are
  used.
* **Reduction to arc-critical graphs** (for `d ≥ 2`).  Call an arc `u → v` *removable* if
  `outdeg u > d`, `indeg v > d` and `G - uv` is still strong.  Deleting a removable arc keeps all
  hypotheses (oriented, strong, `δ⁰ ≥ d`, same vertex set), and a cycle of `G - uv` is a cycle of
  `G`.  By induction on the number of arcs, it suffices to treat graphs without removable arcs:
  every arc `u → v` has `outdeg u = d`, or `indeg v = d`, or is a strong bridge
  (`G - uv` is not strong).

The arc-critical graphs are then split into the two leaves.

* `H1` -- the `d`-diregular case (every in- and outdegree equals `d`), for `d ≥ 2`.
* `H2` -- arc-critical graphs with `d ≥ 2` having some vertex of in- or outdegree larger than `d`.
-/

namespace OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H3_R1

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

/-- Jackson's conjecture for `d`-diregular strong oriented graphs, `d ≥ 2`, on at least
`2d + 3` vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (d : ℕ),
    2 ≤ d → IsOriented G → IsStrong G →
    (∀ v, indegree G v = d ∧ outdegree G v = d) →
    2 * d + 3 ≤ Fintype.card V →
    ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

/-- Jackson's conjecture, `d ≥ 2`, on at least `2d + 3` vertices, for arc-critical graphs that
are not diregular: some vertex has in- or outdegree above `d`, and every arc `u → v` has
`outdeg u = d`, `indeg v = d`, or its deletion destroys strong connectivity. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj] (d : ℕ),
    2 ≤ d → IsOriented G → IsStrong G →
    (∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) →
    2 * d + 3 ≤ Fintype.card V →
    (∃ v, d < indegree G v ∨ d < outdegree G v) →
    (∀ u v, G.Adj u v → outdegree G u = d ∨ indegree G v = d ∨
      ¬ IsStrong ({ Adj := fun x y => G.Adj x y ∧ ¬ (x = u ∧ y = v) } : Digraph V)) →
    ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

section Basic

/-! ### The case `d = 1` -/

/-- An oriented graph in which every vertex has an out-neighbour has a directed cycle of length
at least `3`. -/
private theorem cycle_ge_three {V : Type} [Fintype V] [Nonempty V] (G : Digraph V)
    (hor : IsOriented G) (hout : ∀ v, ∃ w, G.Adj v w) :
    ∃ k, 3 ≤ k ∧ HasDirectedCycleOfLength G k := by
  choose s hs using hout
  let x0 : V := Classical.arbitrary V
  let f : ℕ → V := fun n => s^[n] x0
  have hf : ∀ n, f (n + 1) = s (f n) := fun n => Function.iterate_succ_apply' s n x0
  have hrep : ∃ j, ∃ i < j, f i = f j := by
    by_contra h
    push Not at h
    have hinj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact absurd hab (h b a hlt)
      · exact heq
      · exact absurd hab.symm (h a b hgt)
    exact not_injective_infinite_finite f hinj
  classical
  obtain ⟨i, hij, hfi⟩ := Nat.find_spec hrep
  have hmin : ∀ j' < Nat.find hrep, ∀ i' < j', f i' ≠ f j' :=
    fun j' hj' i' hi' h => Nat.find_min hrep hj' ⟨i', hi', h⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hrep = i + n + 1 := ⟨Nat.find hrep - i - 1, by omega⟩
  have hcl : f (i + n + 1) = f i := by rw [← hn]; exact hfi.symm
  let c : Fin (n + 1) → V := fun t => f (i + t)
  have hstep : ∀ m, G.Adj (f m) (f (m + 1)) := fun m => by rw [hf]; exact hs _
  refine ⟨n + 1, ?_, c, ?_, ?_⟩
  · by_contra hlt
    have hn1 : n = 0 ∨ n = 1 := by omega
    rcases hn1 with rfl | rfl
    · have h := hstep i
      rw [show i + 1 = i + 0 + 1 by rfl, hcl] at h
      exact hor _ _ h h
    · have h1 := hstep i
      have h2 := hstep (i + 1)
      rw [show i + 1 + 1 = i + 1 + 1 by rfl, hcl] at h2
      exact hor _ _ h1 h2
  · intro a b hab
    simp only [c] at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hmin (i + b) (by omega) (i + a) (by omega) hab
    · exact hmin (i + a) (by omega) (i + b) (by omega) hab.symm
  · intro t
    by_cases ht : t = Fin.last n
    · subst ht
      rw [finRotate_last]
      simp only [c, Fin.val_last, Fin.val_zero, Nat.add_zero]
      have h := hstep (i + n)
      rwa [hcl] at h
    · simp only [c]
      rw [coe_finRotate_of_ne_last ht, ← Nat.add_assoc]
      exact hstep _

/-! ### Deleting one arc -/

/-- `G` with the arc `u → v` removed. -/
private def delArc {V : Type} (G : Digraph V) (u v : V) : Digraph V where
  Adj x y := G.Adj x y ∧ ¬ (x = u ∧ y = v)

private theorem delArc_adj {V : Type} (G : Digraph V) (u v x y : V) :
    (delArc G u v).Adj x y ↔ G.Adj x y ∧ ¬ (x = u ∧ y = v) := Iff.rfl

private theorem out_del_self {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delArc G u v).Adj] (huv : G.Adj u v) :
    outdegree (delArc G u v) u + 1 = outdegree G u := by
  unfold outdegree
  have : (Finset.univ.filter fun w => (delArc G u v).Adj u w) =
      (Finset.univ.filter fun w => G.Adj u w).erase v := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, delArc_adj]
    constructor
    · rintro ⟨-, h, hne⟩
      exact ⟨fun e => hne ⟨rfl, e⟩, Finset.mem_univ _, h⟩
    · rintro ⟨hne, -, h⟩
      exact ⟨Finset.mem_univ _, h, fun e => hne e.2⟩
  rw [this, Finset.card_erase_add_one]
  simpa using huv

private theorem out_del_ne {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delArc G u v).Adj] (w : V) (hw : w ≠ u) :
    outdegree (delArc G u v) w = outdegree G w := by
  unfold outdegree
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, delArc_adj]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hw e.1⟩⟩

private theorem in_del_self {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delArc G u v).Adj] (huv : G.Adj u v) :
    indegree (delArc G u v) v + 1 = indegree G v := by
  unfold indegree
  have : (Finset.univ.filter fun w => (delArc G u v).Adj w v) =
      (Finset.univ.filter fun w => G.Adj w v).erase u := by
    ext w
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter, delArc_adj]
    constructor
    · rintro ⟨-, h, hne⟩
      exact ⟨fun e => hne ⟨e, rfl⟩, Finset.mem_univ _, h⟩
    · rintro ⟨hne, -, h⟩
      exact ⟨Finset.mem_univ _, h, fun e => hne e.1⟩
  rw [this, Finset.card_erase_add_one]
  simpa using huv

private theorem in_del_ne {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delArc G u v).Adj] (w : V) (hw : w ≠ v) :
    indegree (delArc G u v) w = indegree G w := by
  unfold indegree
  congr 1
  ext x
  rw [Finset.mem_filter, Finset.mem_filter, delArc_adj]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hw e.2⟩⟩

/-- The number of arcs. -/
private def arcCount {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => G.Adj p.1 p.2).card

private theorem arcCount_del_lt {V : Type} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (u v : V) [DecidableRel (delArc G u v).Adj] (huv : G.Adj u v) :
    arcCount (delArc G u v) < arcCount G := by
  unfold arcCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(u, v), by simpa using huv, ?_⟩
    rw [Finset.mem_filter, delArc_adj]
    exact fun h => h.2.2 ⟨rfl, rfl⟩
  · intro p
    rw [Finset.mem_filter, Finset.mem_filter, delArc_adj]
    exact fun h => ⟨h.1, h.2.1⟩

/-! ### Induction on the number of arcs -/

private theorem crit_reduce (h1 : H1) (h2 : H2) : ∀ (m : ℕ) (V : Type) [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (d : ℕ), 2 ≤ d → IsOriented G → IsStrong G →
    (∀ v, d ≤ indegree G v ∧ d ≤ outdegree G v) → 2 * d + 3 ≤ Fintype.card V →
    arcCount G = m → ∃ k, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro V _ _ G _ d hd hor hst hdeg hn hm
  by_cases hcrit : ∀ u v, G.Adj u v → outdegree G u = d ∨ indegree G v = d ∨
      ¬ IsStrong (delArc G u v)
  · by_cases hreg : ∀ v, indegree G v = d ∧ outdegree G v = d
    · exact h1 V G d hd hor hst hreg hn
    · refine h2 V G d hd hor hst hdeg hn ?_ hcrit
      push Not at hreg
      obtain ⟨v, hv⟩ := hreg
      refine ⟨v, ?_⟩
      have := hdeg v
      by_cases hi : indegree G v = d
      · exact Or.inr (by have := hv hi; omega)
      · exact Or.inl (by omega)
  · push Not at hcrit
    obtain ⟨u, v, huv, hou, hiv, hs⟩ := hcrit
    classical
    have hlt := arcCount_del_lt G u v huv
    have hdeg' : ∀ w, d ≤ indegree (delArc G u v) w ∧ d ≤ outdegree (delArc G u v) w := by
      intro w
      have hw := hdeg w
      constructor
      · by_cases hwv : w = v
        · subst hwv
          have := in_del_self G u w huv
          have := hdeg w
          omega
        · rw [in_del_ne G u v w hwv]; exact hw.1
      · by_cases hwu : w = u
        · subst hwu
          have := out_del_self G w v huv
          have := hdeg w
          omega
        · rw [out_del_ne G u v w hwu]; exact hw.2
    have hor' : IsOriented (delArc G u v) := fun x y h h' => hor x y h.1 h'.1
    obtain ⟨k, hk, c, hc, hadj⟩ :=
      ih _ (hm ▸ hlt) V (delArc G u v) d hd hor' hs hdeg' hn rfl
    exact ⟨k, hk, c, hc, fun i => (hadj i).1⟩

end Basic

theorem main : H1 → H2 →
    OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2.H3 := by
  intro h1 h2 V _ _ G _ d hd hor hst hdeg hn
  rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
  · have hout : ∀ v, ∃ w, G.Adj v w := by
      intro v
      have h := (hdeg v).2
      unfold outdegree at h
      obtain ⟨w, hw⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter fun w => G.Adj v w).card)
      exact ⟨w, by simpa using hw⟩
    obtain ⟨k, hk, hc⟩ := cycle_ge_three G hor hout
    exact ⟨k, by omega, hc⟩
  · exact crit_reduce h1 h2 _ V G d hd2 hor hst hdeg hn rfl

end OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R2_H3_R1
