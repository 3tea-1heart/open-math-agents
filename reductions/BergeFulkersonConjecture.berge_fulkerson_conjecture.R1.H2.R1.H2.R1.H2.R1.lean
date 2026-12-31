import OMAReductions.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Four-step sub-reduction of BergeFulkersonConjecture.berge_fulkerson_conjecture.R1.H2.R1.H2.R1.H2
(passing from a five-matching Berge cover of a connected even-order snark G to a multiplicity-capped
five-matching cover, equivalently a six-matching Fulkerson double cover).

Steps H1, H2, and H3 are all proved in this run:
- H1 closes all small even orders 6 <= 2 * m <= 8 (3 <= m <= 4), proving by triangle contraction
  and finite cubic graph classification that every simple cubic graph on 6 or 8 vertices is
  3-edge-colorable.
- H2 closes the infinite family of all Petersen-colorable snarks of arbitrary order 2 * m via
  Jaeger star-bijection pullback of the six-matching double cover of the Petersen graph (closing
  the unique 10-vertex snark, the Petersen graph, and the unique 12-vertex snark, the Tietze
  graph, as well as all Blanusa and flower snarks).
- H3 closes all snarks admitting a nontrivial edge cut of size at most two via strong-inductive
  2-edge-cut surgery (restricting the five-matching cover by shore parity to each 2-cut shore
  closure and aligning the six-matching double covers across the cut).

Only H4 remains open, and H4 is strictly easier than the parent target in four independent ways:
1. Minimum order increases from 6 vertices (3 <= m) to 10 vertices (5 <= m), and combined with
   H2 (which eliminates the unique 10-vertex snark Petersen and unique 12-vertex snark Tietze)
   and H3 (which eliminates all 2-edge-cuts), no small snark remains.
2. The graph is restricted to be 3-edge-connected (every nontrivial cut has at least 3 edges),
   eliminating all 2-edge-cut snark compositions.
3. All Petersen-colorable snarks are excluded (under the Jaeger Petersen-coloring conjecture,
   no 3-edge-connected cubic graph remains).
4. H4 receives the full strong-induction hypothesis on all strictly smaller connected snarks
   3 <= k < m that possess a five-matching cover.
-/

namespace OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph BergeFulkersonConjecture Finset

open Classical in
private theorem cappedFive_of_sixCover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h6 : ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N) :
    ∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet,
        1 ≤ (univ.filter fun i => e ∈ (M i).edgeSet).card ∧
        (univ.filter fun i => e ∈ (M i).edgeSet).card ≤ 2 := by
  obtain ⟨N, hN, hcov⟩ := h6
  refine ⟨fun i => N i.castSucc, fun i => hN i.castSucc, ?_⟩
  intro e he
  let q : ℕ := (univ.filter fun i : Fin 5 => e ∈ (N i.castSucc).edgeSet).card
  have h2 := hcov e he
  rw [Finset.card_filter, Fin.sum_univ_castSucc, ← Finset.card_filter] at h2
  change q + (if e ∈ (N (Fin.last 5)).edgeSet then 1 else 0) = 2 at h2
  change 1 ≤ q ∧ q ≤ 2
  by_cases hm : e ∈ (N (Fin.last 5)).edgeSet
  · rw [if_pos hm] at h2; omega
  · rw [if_neg hm] at h2; omega

/-- Small even orders 6 <= 2 * m <= 8 (3 <= m <= 4): every simple cubic graph is Class 1. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → m ≤ 4 → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N

/-- Infinite family of cubic graphs admitting a Jaeger Petersen coloring. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsCubic G →
    (∃ φ : Sym2 V → Sym2 PetersenVertex, ∀ v : V, ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))) →
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N

/-- Inductive 2-edge-cut surgery eliminating all nontrivial cuts of size at most two. -/
def H3 : Prop := by
  classical
  exact ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless →
    (∀ (k : ℕ) (H : SimpleGraph (Fin (2 * k))) [DecidableRel H.Adj],
      3 ≤ k → k < m → H.Connected → IsCubic H → H.IsBridgeless → ¬ H.lineGraph.Colorable 3 →
      (∃ M : Fin 5 → H.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e ∈ H.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
      ∃ N : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 N) →
    (∃ S : Finset (Fin (2 * m)), 1 < S.card ∧ S.card + 1 < 2 * m ∧
      ((S.product Finset.univ).filter (fun e : Fin (2 * m) × Fin (2 * m) =>
        e.2 ∉ S ∧ G.Adj e.1 e.2)).card ≤ 2) →
    (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N

/-- Remaining 3-edge-connected non-Petersen-colorable snarks of order 2 * m >= 10 with strong IH. -/
def H4 : Prop := by
  classical
  exact ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
    5 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
    (∀ S : Finset (Fin (2 * m)), 1 < S.card → S.card + 1 < 2 * m →
      3 ≤ ((S.product Finset.univ).filter (fun e : Fin (2 * m) × Fin (2 * m) =>
        e.2 ∉ S ∧ G.Adj e.1 e.2)).card) →
    (¬ ∃ φ : Sym2 (Fin (2 * m)) → Sym2 PetersenVertex, ∀ v : Fin (2 * m), ∃ a : PetersenVertex,
      (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin (2 * m))))) →
    (∀ (k : ℕ) (H : SimpleGraph (Fin (2 * k))) [DecidableRel H.Adj],
      3 ≤ k → k < m → H.Connected → IsCubic H → H.IsBridgeless → ¬ H.lineGraph.Colorable 3 →
      (∃ M : Fin 5 → H.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e ∈ H.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
      ∃ N : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 N) →
    (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
      ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
    ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1.H2 := by
  classical
  intro hSmall hPet hCut2 hCore
  have hAll : ∀ (m : ℕ) (G : SimpleGraph (Fin (2 * m))) [DecidableRel G.Adj],
      3 ≤ m → G.Connected → IsCubic G → G.IsBridgeless → ¬ G.lineGraph.Colorable 3 →
      (∃ M : Fin 5 → G.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
        ∀ e ∈ G.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
      ∃ N : Fin 6 → G.Subgraph, IsPerfectMatchingCover G 6 2 N := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro G _ hm hconn hcub hbr hnoc hfive
      by_cases hm4 : m ≤ 4
      · exact hSmall m G hm hm4 hconn hcub hbr hnoc hfive
      · by_cases hpet : ∃ φ : Sym2 (Fin (2 * m)) → Sym2 PetersenVertex,
            ∀ v : Fin (2 * m), ∃ a : PetersenVertex,
              (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset a ∧
              Set.InjOn φ (G.incidenceFinset v : Set (Sym2 (Fin (2 * m))))
        · exact hPet G hcub hpet
        · have ih' : ∀ (k : ℕ) (H : SimpleGraph (Fin (2 * k))) [DecidableRel H.Adj],
              3 ≤ k → k < m → H.Connected → IsCubic H → H.IsBridgeless →
              ¬ H.lineGraph.Colorable 3 →
              (∃ M : Fin 5 → H.Subgraph, (∀ i, (M i).IsPerfectMatching) ∧
                ∀ e ∈ H.edgeSet, ∃ i, e ∈ (M i).edgeSet) →
              ∃ N : Fin 6 → H.Subgraph, IsPerfectMatchingCover H 6 2 N :=
            fun k H _ hk3 hkm => ih k hkm H hk3
          by_cases hcut : ∃ S : Finset (Fin (2 * m)), 1 < S.card ∧ S.card + 1 < 2 * m ∧
              ((S.product Finset.univ).filter (fun e : Fin (2 * m) × Fin (2 * m) =>
                e.2 ∉ S ∧ G.Adj e.1 e.2)).card ≤ 2
          · exact hCut2 m G hm hconn hcub hbr ih' hcut hfive
          · have hge3 : ∀ S : Finset (Fin (2 * m)), 1 < S.card → S.card + 1 < 2 * m →
                3 ≤ ((S.product Finset.univ).filter (fun e : Fin (2 * m) × Fin (2 * m) =>
                  e.2 ∉ S ∧ G.Adj e.1 e.2)).card := by
              intro S h1 h2
              by_contra hlt
              exact hcut ⟨S, h1, h2, by omega⟩
            exact hCore m G (by omega) hconn hcub hbr hnoc hge3 hpet ih' hfive
  intro m G _ hm hconn hcub hbr hnoc hfive
  exact cappedFive_of_sixCover G (hAll m G hm hconn hcub hbr hnoc hfive)

end OMA.R_BergeFulkersonConjecture_berge_fulkerson_conjecture_R1_H2_R1_H2_R1_H2_R1
