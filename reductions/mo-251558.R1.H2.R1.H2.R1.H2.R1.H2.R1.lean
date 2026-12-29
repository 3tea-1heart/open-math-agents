import OMAReductions.R_mo_251558_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction mo-251558.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @minimumnz
-- Parent: @oceancheol, with the earlier closed-set proof by @bigdegenenergy.
-- Source: https://mathoverflow.net/questions/251558

/-!
# Tight paths force two equal sums of pairs

One can test a candidate for this step using just pairs on an interval,
without searching for second paths. Keep a subpath M and select at most
one unordered pair of its neighbours for each outside vertex o. Write L
for the selected rows, N o for the pair. The pairs need not be disjoint.
On the interior of M mark the vertices hit an even number of times,
including zero, as X. The endpoints are unmarked. Suppose the marks
are independent on M and leave at least one internal vertex unmarked.

Then there are *nonempty* subfamilies of marks and rows with exactly the
same incidence counts. A mark contributes its two neighbours along M.
A row contributes N o. These are integer counts, even when two marks
flank the same position. A quick way to exclude equality is to show that
the columns of the marks are independent modulo the span of the rows
over the two-element field. The exact test can also work when this fails.

The new point is the vertex-by-vertex identity in PathExchange.incidence.
For any equal-length exchange missing an independent set Y of old vertices,
each common vertex loses at most as many neighbours in Y as it gains from
outside. Equality of the totals forces equality at every vertex. This
also works for arbitrary outside degrees, before thinning to pairs.

H1 is the elementary parity construction of the subgraph. A direct Lean
proof exists separately. H2 replaces the parent's tight-path premise by
the resulting arithmetic constraint on every choice of pairs. H2 is open.
The hypotheses have no quantification over unknown second paths in the
premises of H2. This does not settle the full conjecture.

Example, using the 25-position graph of the parent reduction: take M from
2 to 24 and select the pairs (17,19), (12,18), (14,24), (9,23), (15,22),
(6,13), (16,21), (4,8), (20,24), (7,10). The marks are 3,5,11. The first
mark exposes 2, which is never selected. The third exposes 10 whose
partner 7 is never exposed. The second exposes 4 whose partner 8 is
never exposed. So equality is impossible. This selects a useful interval
without enumerating paths.

The distinction between integer counts and parity already appears with
20 path positions. In row order take triples (0,9,11), (2,5,16), (4,8,18),
(6,12,14), (0,3,10), (5,15,17), (1,7,19), (0,13,19). Keep the last two
positions in each triple except that the seventh row keeps (1,7).
The marks are 2,4,6. Their three columns sum modulo two to the column
of (1,7). But every nonempty subfamily hits 3 or 5, forcing 10 or 16
on the row side. Neither is adjacent to any mark.

Related work: @para1lel's PR 354467 uses edge budgets and cuts on a
different branch. Du and Zhan (arXiv:2612.21926) refute an earlier ST
conjecture with degree-two vertices outside the path. That example does
not meet the minimum degree hypothesis here.
-/

open SimpleGraph Finset

namespace PathExchange

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Count incidences by the vertices receiving them. -/
theorem degrees (Y : Finset V) (N : V → Finset V)
    (hN : ∀ x ∈ Y, (N x).card = 2) :
    ∑ u : V, (Y.filter fun x => u ∈ N x).card = Y.card * 2 := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _x ∈ Y, (2 : ℕ) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      simp [hN x hx]
    _ = _ := by simp

/-- For two equally large families of pairs, domination of every incidence
count is equality of every incidence count. Pairs can repeat. -/
theorem equality (Y O : Finset V) (A C : V → Finset V)
    (hY : ∀ x ∈ Y, (A x).card = 2) (hO : ∀ x ∈ O, (C x).card = 2)
    (hc : Y.card = O.card)
    (h : ∀ u, (Y.filter fun x => u ∈ A x).card ≤ (O.filter fun x => u ∈ C x).card)
    (u : V) : (Y.filter fun x => u ∈ A x).card = (O.filter fun x => u ∈ C x).card := by
  have ht : ∑ v : V, (Y.filter fun x => v ∈ A x).card =
      ∑ v : V, (O.filter fun x => v ∈ C x).card := by
    rw [degrees _ _ hY, degrees _ _ hO, hc]
  exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun v => (Y.filter fun x => v ∈ A x).card)
    (g := fun v => (O.filter fun x => v ∈ C x).card)
    (fun v _ => h v)).mp ht u (mem_univ _)

omit [Fintype V] in
/-- Each common vertex cannot lose more neighbours than it gains
if every edge between common vertices of the second path is old. -/
theorem boundary (A C P Q : Finset V)
    (hA : A ⊆ P) (hC : C ⊆ Q) (hc : A.card = C.card)
    (hs : ∀ x ∈ C, x ∈ P → x ∈ A) :
    ((P \ Q).filter fun x => x ∈ A).card ≤
    ((Q \ P).filter fun x => x ∈ C).card := by
  have h1 : ((P \ Q).filter fun x => x ∈ A) = A \ Q := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hA h.1, h.2⟩, h.1⟩⟩
  have h2 : ((Q \ P).filter fun x => x ∈ C) = C \ P := by
    ext x
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hC h.1, h.2⟩, h.1⟩⟩
  have hh : C ∩ P ⊆ A ∩ Q := by
    intro x hx
    obtain ⟨h, k⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hs x h k, hC h⟩
  have := card_le_card hh
  have := card_sdiff_add_card_inter A Q
  have := card_sdiff_add_card_inter C P
  rw [h1, h2]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a346ccb0e9a79124d26cc0b8e4a5d4d86b029508/proofs/mo-251558.R1.H2.R1.H2.R1.H2.R1.H1.lean#L3275-L3299 (via LTS Wiki)
-- @oceancheol, OMA.R17W.nbr_set and OMA.R17W.nbr_card
theorem nbr_set (G : SimpleGraph V) {s t : V} (p : G.Walk s t) (y : V) :
    ((Finset.univ.filter (fun z => s(y, z) ∈ p.edges) : Finset V) : Set V) =
      p.toSubgraph.neighborSet y := by
  ext z
  simp [SimpleGraph.Subgraph.mem_neighborSet, SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges]

theorem nbr_card (G : SimpleGraph V) {s t : V} (p : G.Walk s t) (hp : p.IsPath) (hst : s ≠ t)
    (y : V) (hy : y ∈ p.support) :
    (Finset.univ.filter (fun z => s(y, z) ∈ p.edges)).card = if y = s ∨ y = t then 1 else 2 := by
  rw [← Set.ncard_coe_finset, nbr_set]
  have hnp : ¬ p.Nil := SimpleGraph.Walk.not_nil_of_ne hst
  by_cases hys : y = s
  · subst hys
    rw [hp.neighborSet_toSubgraph_startpoint hnp]; simp
  by_cases hyt : y = t
  · subst hyt
    rw [hp.neighborSet_toSubgraph_endpoint hnp]; simp
  obtain ⟨i, hi, hil⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hy
  have h0 : i ≠ 0 := by rintro rfl; exact hys (by rw [← hi, SimpleGraph.Walk.getVert_zero])
  have h1 : i < p.length := lt_of_le_of_ne hil (by
    rintro rfl; exact hyt (by rw [← hi, SimpleGraph.Walk.getVert_length]))
  rw [← hi, hp.ncard_neighborSet_toSubgraph_internal_eq_two h0 h1]
  simp [hi, hys, hyt]



variable {G B : SimpleGraph V} {a b : V}

theorem away_count (M : G.Walk a b) (hM : M.IsPath) (hab : a ≠ b)
    (Q : B.Walk a b) (x : V) (hx : x ∈ M.support.toFinset \ Q.support.toFinset) :
    (univ.filter fun u => s(x, u) ∈ M.edges).card = 2 := by
  simp only [mem_sdiff, List.mem_toFinset] at hx
  rw [nbr_card _ _ hM hab x hx.1, if_neg]
  rintro (rfl | rfl)
  · exact hx.2 Q.start_mem_support
  · exact hx.2 Q.end_mem_support

/-- Exact incidence identity for an equal-length exchange. The graphs
can differ. Only the edges used in the two paths matter. -/
theorem incidence (M : G.Walk a b) (Q : B.Walk a b)
    (hM : M.IsPath) (hQ : Q.IsPath) (hab : a ≠ b)
    (hlen : Q.length = M.length)
    (hgap : ∀ u v, s(u, v) ∈ M.edges → u ∉ Q.support → v ∈ Q.support)
    (hs : ∀ u v, s(u, v) ∈ Q.edges → u ∈ M.support → v ∈ M.support → s(u, v) ∈ M.edges)
    (u : V) :
    ((M.support.toFinset \ Q.support.toFinset).filter fun x => s(x, u) ∈ M.edges).card =
    ((Q.support.toFinset \ M.support.toFinset).filter fun x => s(x, u) ∈ Q.edges).card := by
  let A := fun x => univ.filter fun v => s(x, v) ∈ M.edges
  let C := fun x => univ.filter fun v => s(x, v) ∈ Q.edges
  let S := M.support.toFinset
  let T := Q.support.toFinset
  have hc : S.card = T.card := by
    simp only [S, T, List.toFinset_card_of_nodup hM.support_nodup,
      List.toFinset_card_of_nodup hQ.support_nodup, Walk.length_support, hlen]
  have hl (v : V) : ((S \ T).filter fun x => v ∈ A x).card ≤
      ((T \ S).filter fun x => v ∈ C x).card := by
    by_cases h : v ∈ M.support ∧ v ∈ Q.support
    · have hA : A v ⊆ S := fun _ hx =>
        List.mem_toFinset.mpr (M.snd_mem_support_of_mem_edges (mem_filter.mp hx).2)
      have hC : C v ⊆ T := fun _ hx =>
        List.mem_toFinset.mpr (Q.snd_mem_support_of_mem_edges (mem_filter.mp hx).2)
      have hd : (A v).card = (C v).card :=
        (nbr_card _ M hM hab v h.1).trans (nbr_card _ Q hQ hab v h.2).symm
      have hsub : ∀ x ∈ C v, x ∈ S → x ∈ A v := fun x hx hv =>
        mem_filter.mpr ⟨mem_univ _, hs _ _ (mem_filter.mp hx).2 h.1 (List.mem_toFinset.mp hv)⟩
      have eqA : ((S \ T).filter fun x => v ∈ A x) = ((S \ T).filter fun x => x ∈ A v) := by
        refine Finset.filter_congr fun x _ => ?_
        simp only [A, mem_filter, mem_univ, true_and, Sym2.eq_swap (a := x) (b := v)]
      have eqC : ((T \ S).filter fun x => v ∈ C x) = ((T \ S).filter fun x => x ∈ C v) := by
        refine Finset.filter_congr fun x _ => ?_
        simp only [C, mem_filter, mem_univ, true_and, Sym2.eq_swap (a := x) (b := v)]
      rw [eqA, eqC]
      exact boundary _ _ _ _ hA hC hd hsub
    · suffices he : (S \ T).filter (fun x => v ∈ A x) = ∅ by rw [he]; simp
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      simp only [mem_filter, mem_sdiff, S, T, List.mem_toFinset, A, mem_univ, true_and] at hx
      exact h ⟨M.snd_mem_support_of_mem_edges hx.2, hgap _ _ hx.2 hx.1.2⟩
  have hd := equality _ _ A C (away_count M hM hab Q) (away_count Q hQ hab M)
    (card_sdiff_comm hc) hl u
  simpa only [A, C, S, T, mem_filter, mem_univ, true_and] using hd


/-- In a tight exchange Y is the set of omitted old vertices.
Every used outside vertex provides a distinct row, choosing two
of its old neighbours. The multiset of all choices is prescribed
by Y, including the multiplicities at vertices between two holes. -/
theorem pairs (M : G.Walk a b) (Q : B.Walk a b)
    (hM : M.IsPath) (hQ : Q.IsPath) (hab : a ≠ b)
    (hlen : Q.length = M.length) (X : Finset V)
    (hb : ∀ u v, B.Adj u v → s(u, v) ∉ M.edges → (u ∈ M.support ↔ v ∉ M.support))
    (hi : ∀ u v, s(u, v) ∈ M.edges → u ∈ X → v ∉ X)
    (hr : ∀ v ∈ M.support, v ∉ X → v ∈ Q.support)
    (ho : ∃ o ∈ Q.support, o ∉ M.support ∧ ∀ w, B.Adj o w → w ∈ Q.support) :
    ∃ (Y O : Finset V) (D : V → Finset V),
      Y.Nonempty ∧ Y ⊆ X ∧ (∀ y ∈ Y, y ∈ M.support) ∧ Y.card = O.card ∧
      (∀ o ∈ O, o ∉ M.support ∧ (D o).card = 2 ∧
         ∀ u ∈ D o, u ∈ M.support ∧ u ∉ Y ∧ B.Adj o u) ∧
      (∃ o ∈ O, ∀ y ∈ Y, ¬ B.Adj o y) ∧
      ∀ u, (Y.filter fun y => s(y, u) ∈ M.edges).card =
        (O.filter fun o => u ∈ D o).card := by
  let Y := M.support.toFinset \ Q.support.toFinset
  let O := Q.support.toFinset \ M.support.toFinset
  let D := fun o => univ.filter fun u => s(o, u) ∈ Q.edges
  have eqY (y : V) : y ∈ Y ↔ y ∈ M.support ∧ y ∉ Q.support := by
    simp [Y]
  have eqO (o : V) : o ∈ O ↔ o ∈ Q.support ∧ o ∉ M.support := by
    simp [O]
  have hs : Y ⊆ X := by
    intro y hy
    have h := (eqY y).mp hy
    by_contra hn
    exact h.2 (hr y h.1 hn)
  have hc : Y.card = O.card := by
    apply card_sdiff_comm
    simp only [List.toFinset_card_of_nodup hM.support_nodup,
      List.toFinset_card_of_nodup hQ.support_nodup, Walk.length_support, hlen]
  obtain ⟨z, hz, hz', hw⟩ := ho
  have hzO := (eqO z).mpr ⟨hz, hz'⟩
  have hne : Y.Nonempty := by
    rw [← card_pos, hc, card_pos]
    exact ⟨z, hzO⟩
  refine ⟨Y, O, D, hne, hs, fun y hy => ((eqY y).mp hy).1, hc, ?_,
    ⟨z, hzO, fun y hy h => ((eqY y).mp hy).2 (hw y h)⟩, ?_⟩
  · intro o h
    have hnot := ((eqO o).mp h).2
    refine ⟨hnot, away_count Q hQ hab M o h, ?_⟩
    intro u hu
    have he : s(o, u) ∈ Q.edges := (mem_filter.mp hu).2
    have ha := Q.adj_of_mem_edges he
    have hno : s(o, u) ∉ M.edges := fun e => hnot (M.fst_mem_support_of_mem_edges e)
    have huv := hb _ _ ha hno
    refine ⟨by by_contra hm; exact hnot (huv.mpr hm), fun hy => ?_, ha⟩
    exact ((eqY u).mp hy).2 (Q.snd_mem_support_of_mem_edges he)
  · have hg : ∀ u v, s(u, v) ∈ M.edges → u ∉ Q.support → v ∈ Q.support := by
      intro u v he hu
      have hx := hs ((eqY u).mpr ⟨M.fst_mem_support_of_mem_edges he, hu⟩)
      exact hr v (M.snd_mem_support_of_mem_edges he) (hi _ _ he hx)
    have hsub : ∀ u v, s(u, v) ∈ Q.edges → u ∈ M.support → v ∈ M.support → s(u,v) ∈ M.edges := by
      intro u v he hu hv
      by_contra hn
      exact (hb _ _ (Q.adj_of_mem_edges he) hn).mp hu hv
    intro u
    simpa only [D, Y, O, mem_filter, mem_univ, true_and] using
      incidence M Q hM hQ hab hlen hg hsub u

end PathExchange


namespace OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Build the subgraph keeping the path and the selected pairs, and verify its component parity. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (a b : V) (M : G.Walk a b)
    (X L : Finset V) (N : V → Finset V),
    (∀ o ∈ L, o ∉ M.support ∧ (N o).card = 2 ∧
       ∀ u ∈ N o, u ∈ M.support ∧ G.Adj o u) →
    (∀ u ∈ M.support, u ≠ a → u ≠ b →
       (Odd (L.filter fun o => u ∈ N o).card ↔ u ∉ X)) →
    ∃ B : SimpleGraph V, B ≤ G ∧ (∀ e ∈ M.edges, e ∈ B.edgeSet) ∧
       (∀ u v, B.Adj u v → s(u,v) ∉ M.edges →
         ((u ∈ L ∧ v ∈ N u) ∨ (v ∈ L ∧ u ∈ N v))) ∧
       (∀ y, ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y a →
         ¬ (B.deleteEdges {e | e ∈ M.edges}).Reachable y b →
         Even {z | z ∈ M.support ∧ z ∉ X ∧
           (B.deleteEdges {e | e ∈ M.edges}).Reachable y z}.ncard)

/-- Remaining step with the incidence obstruction on all subpaths and all choices of pairs. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s t : V) (P : G.Walk s t),
    G.Connected → G.minDegree = 3 → P.IsPath →
    (∀ u v, G.Adj u v → s(u, v) ∉ P.edges → (u ∈ P.support ↔ v ∉ P.support)) →
    (¬ ∃ S : Finset V, (∀ u ∈ S, u ∈ P.support) ∧ (∀ u ∈ S, ∀ v, s(u, v) ∈ P.edges → v ∉ S) ∧
      (∃ i j k, i < j ∧ j < k ∧ k ≤ P.length ∧ P.getVert i ∈ S ∧ P.getVert k ∈ S ∧
        P.getVert j ∉ S ∧ (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S)) ∧
      (∀ i j k, i < j → j < k → k ≤ P.length → P.getVert i ∈ S → P.getVert k ∈ S →
        P.getVert j ∉ S → (P.getVert (j - 1) ∈ S ∨ P.getVert (j + 1) ∈ S) →
        ∃ o, o ∉ P.support ∧ G.Adj (P.getVert j) o ∧ ∃ u ∈ S, G.Adj o u)) →
    (¬ ((∃ i o, i < P.length ∧ o ∉ P.support ∧ G.Adj (P.getVert i) o ∧
        G.Adj o (P.getVert (i + 1))) ∨
      (∃ a y x z o1 o2, a < y ∧ y < x ∧ x < z ∧ z ≤ P.length ∧
        (y - a - 1) + (z - x - 1) ≤ 1 ∧ o1 ∉ P.support ∧ o2 ∉ P.support ∧ o1 ≠ o2 ∧
        G.Adj (P.getVert a) o1 ∧ G.Adj o1 (P.getVert x) ∧
        G.Adj (P.getVert y) o2 ∧ G.Adj o2 (P.getVert z)))) →
    (∀ (a b : V) (M : G.Walk a b) (X L : Finset V) (N : V → Finset V),
      M.IsSubwalk P → a ∉ X → b ∉ X →
      (∀ u v, s(u, v) ∈ M.edges → u ∈ X → v ∉ X) →
      (∃ v ∈ M.support, v ≠ a ∧ v ≠ b ∧ v ∉ X) →
      (∀ o ∈ L, o ∉ P.support ∧ (N o).card = 2 ∧
        ∀ u ∈ N o, u ∈ M.support ∧ G.Adj o u) →
      (∀ u ∈ M.support, u ≠ a → u ≠ b →
        (Odd (L.filter fun o => u ∈ N o).card ↔ u ∉ X)) →
      ∃ Y O : Finset V, Y.Nonempty ∧ Y ⊆ X ∧ (∀ y ∈ Y, y ∈ M.support) ∧
        O ⊆ L ∧ Y.card = O.card ∧ ∀ u,
        (Y.filter fun y => s(y, u) ∈ M.edges).card =
        (O.filter fun o => u ∈ N o).card) →
    ∃ Q : G.Walk s t, Q.IsPath ∧ P.length < Q.length

theorem main : H1 → H2 → OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ s t P hcon hd hp hb hclosed hshort ht
  apply h2 V G s t P hcon hd hp hb hclosed hshort
  intro a b M X L N hsub ha hb' hind hint hn hodd
  have hm : M.IsPath := by
    obtain ⟨A, C, he⟩ := hsub
    rw [← Walk.append_assoc] at he
    subst he
    exact hp.of_append_right.of_append_left
  have hab : a ≠ b := by
    rintro rfl
    obtain ⟨v, hv, hne, -⟩ := hint
    have hnil := Walk.isPath_iff_nil.mp hm
    cases hnil
    exact hne (by simpa using hv)
  have hout (o : V) (ho : o ∈ L) : o ∉ M.support :=
    fun h => (hn o ho).1 (hsub.support_subset h)
  obtain ⟨B, hB, hM, he, hc⟩ :=
    h1 V G _ _ M X L N (fun o ho => ⟨hout o ho, (hn o ho).2⟩) hodd
  have hbi : ∀ u v, B.Adj u v → s(u,v) ∉ M.edges →
      (u ∈ M.support ↔ v ∉ M.support) := by
    intro u v huv hnot
    rcases he u v huv hnot with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact ⟨fun h => (hout u hu h).elim, fun h => (h ((hn u hu).2.2 v hv).1).elim⟩
    · exact ⟨fun _ => hout v hv, fun _ => ((hn v hv).2.2 u hu).1⟩
  have hiso : ∀ v ∈ P.support, v ∉ M.support → ∀ w, ¬ B.Adj v w := by
    intro v hv hvm w h
    have hnot : s(v,w) ∉ M.edges := fun e => hvm (M.fst_mem_support_of_mem_edges e)
    rcases he _ _ h hnot with ⟨hv', _⟩ | ⟨hw, hv'⟩
    · exact (hn v hv').1 hv
    · exact hvm ((hn w hw).2.2 v hv').1
  obtain ⟨Q, hq, -, hlen, hr, ho⟩ :=
    ht a b M B X hsub hB hM hiso ha hb' hind hint hc
  obtain ⟨Y, O, D, hy, hyx, hys, hcard, hD, -, hbal⟩ :=
    PathExchange.pairs M Q hm hq hab hlen X hbi hind hr ho
  have pair (o : V) (ho : o ∈ O) : o ∈ L ∧ D o = N o := by
    obtain ⟨hx, hd, hE⟩ := hD o ho
    have hor (v : V) (hv : v ∈ D o) : o ∈ L ∧ v ∈ N o := by
      obtain ⟨hmv, -, h⟩ := hE v hv
      have hne : s(o,v) ∉ M.edges := fun h => hx (M.fst_mem_support_of_mem_edges h)
      exact (he o v h hne).resolve_right (fun h' => hout v h'.1 hmv)
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (D o).card by omega)
    have hol := (hor v hv).1
    exact ⟨hol, eq_of_subset_of_card_le (fun w hw => (hor w hw).2)
      (le_of_eq ((hn o hol).2.1.trans hd.symm))⟩
  refine ⟨Y, O, hy, hyx, hys, fun o ho => (pair o ho).1, hcard, ?_⟩
  intro u
  rw [hbal]
  refine congrArg Finset.card (Finset.filter_congr fun o ho => ?_)
  rw [(pair o ho).2]


end OMA.R_mo_251558_R1_H2_R1_H2_R1_H2_R1_H2_R1

