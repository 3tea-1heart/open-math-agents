import FormalConjectures.ErdosProblems.«128»

/-!
# Case B high-density exclusion (`171 n² < 1000 |E(G)|`) for Erdős Problem 128

Proves unconditionally (with zero regularity, parity, or degree assumptions) that every finite
triangle-free graph `G` on `n` vertices satisfying:

1. **Case B:** for every pair of distinct non-adjacent vertices `u, v`,
   `2 * |N(u) ∪ N(v)| ≤ n`, and
2. **Maximum-degree cap:** `5 * deg(u) ≤ 2 * n` (derived automatically from the half-density
   hypothesis via `5 * α(G) < 2 * n`, adapted from @iskamag's merged reduction R2)

has at most `171 * n² / 1000` edges (`1000 * |E(G)| ≤ 171 * n²`).

The proof verifies an exact-integer order-6 flag-algebra sum-of-squares certificate (8 active
PSD blocks, total rank 14, 38 non-isomorphic triangle-free basis graphs) purely inside Lean's
kernel, with zero `O(1/n)` overlap error for all finite `n : ℕ`.

Splits Erdős Problem 128 cleanly into two remaining open hypotheses:
- `H1`: Case B with `1000 * |E(G)| ≤ 171 * n²`,
- `H2`: Case A (some distinct non-adjacent pair satisfies `n < 2 * |N(u) ∪ N(v)|`).

This does not prove unrestricted Erdős Problem 128.
-/
-- Credit: @iskamag (five_mul_indep_lt_two_mul_card from merged R2)

namespace OMA.R_Erdos128_erdos_128_R9


namespace E128Core
open Finset
private def dirEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : ℕ :=
  ∑ v ∈ S, (S.filter (G.Adj v)).card

lemma two_mul_induce_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = dirEdges G S := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [dirEdges, ← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨w.2, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, hwS⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj

/-- Twice the total edge count of `G` equals `dirEdges G Finset.univ`. -/
lemma two_mul_edgeSet_ncard {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard = dirEdges G Finset.univ := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges, dirEdges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

lemma cliqueFree_comap_equiv {V W : Type*} (G : SimpleGraph V) (e : W ≃ V) {k : ℕ}
    (hG : G.CliqueFree k) : (G.comap e).CliqueFree k := by
  intro t ht
  apply hG (t.map e.toEmbedding)
  refine ⟨?_, by simp [ht.2]⟩
  intro x hx y hy hxy
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Equiv.coe_toEmbedding] at hx hy
  rcases hx with ⟨a, ha, rfl⟩
  rcases hy with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h => hxy (congrArg e h)
  exact ht.1 ha hb hab

end E128Core

namespace E128FlagBridge
open Finset E128Core
lemma pullback_cliqueFree {V : Type*} (G : SimpleGraph V) (htf : G.CliqueFree 3)
    {k : ℕ} (z : Fin k → V) : (G.comap z).CliqueFree 3 := by
  classical
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  rcases ht with ⟨a, b, c, hab, hac, hbc, -⟩
  exact htf {z a, z b, z c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

end E128FlagBridge


/-
# Reusable `N = 6` Triangle-Free Flag-SDP Kernel Engine (`E128Fin6Engine`)

Extends `E128FlagBridge` with a 100% GMP-kernel-primitive, zero-`O(1/n)`-error engine for
verifying ANY `N = 6` uncolored Flag-SDP certificate on all finite triangle-free graphs:
1. 15-bit graph encoding on `Fin 6` using pure `Nat.div` / `Nat.mod` (kernel primitives).
2. Symmetry-reduced classification of ALL triangle-free `SimpleGraph (Fin 6)` into the
   38 canonical basis graphs (via 722 normal-form masks, proved in `< 1s`).
3. Tree-balanced 720-leaf `sumPerms6Fast` bridged to `∑ π : Equiv.Perm (Fin 6)`.
4. Generic SOS / weighted-SOS / weighted-linear nonnegativity lemmas and exact
   with-replacement 6-tuple edge counting (`∑ z, e(G.comap z) = 15 * n^4 * (2 * e(G))`).
-/

namespace E128Fin6Engine

open Finset E128Core E128FlagBridge

/- ## Section 1: 15-Bit Graph Encoding on `Fin 6` (100% GMP Kernel Primitives) -/

private def pow2_15 : Nat → Nat
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512
  | 10 => 1024 | 11 => 2048 | 12 => 4096 | 13 => 8192 | 14 => 16384
  | _ => 1

private def pairBit6 (i j : Nat) : Nat :=
  let a := if i ≤ j then i else j
  let b := if i ≤ j then j else i
  match a with
  | 0 => b - 1
  | 1 => 3 + b
  | 2 => 6 + b
  | 3 => 8 + b
  | 4 => 14
  | _ => 0

private def maskEdgeBit (m i j : Nat) : Nat :=
  if i == j then 0 else (m / pow2_15 (pairBit6 i j)) % 2

private def maskAdj (m i j : Nat) : Bool :=
  maskEdgeBit m i j == 1

private def maskEdgeCount (m : Nat) : Nat :=
  (m % 2) + ((m / 2) % 2) + ((m / 4) % 2) + ((m / 8) % 2) + ((m / 16) % 2) +
  ((m / 32) % 2) + ((m / 64) % 2) + ((m / 128) % 2) + ((m / 256) % 2) + ((m / 512) % 2) +
  ((m / 1024) % 2) + ((m / 2048) % 2) + ((m / 4096) % 2) + ((m / 8192) % 2) + ((m / 16384) % 2)

private def maskDeg (m i : Nat) : Nat :=
  maskEdgeBit m i 0 + maskEdgeBit m i 1 + maskEdgeBit m i 2 +
  maskEdgeBit m i 3 + maskEdgeBit m i 4 + maskEdgeBit m i 5

private def maskIsTF (m : Nat) : Bool :=
  (List.range 6).all fun i =>
    (List.range 6).all fun j =>
      if i < j && maskAdj m i j then
        (List.range 6).all fun k => !(j < k && maskAdj m i k && maskAdj m j k)
      else true

private def adjMask6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] : Nat :=
  let b (i j : Fin 6) : Nat := if H.Adj i j then 1 else 0
  b 0 1 + 2 * b 0 2 + 4 * b 0 3 + 8 * b 0 4 + 16 * b 0 5 +
  32 * b 1 2 + 64 * b 1 3 + 128 * b 1 4 + 256 * b 1 5 +
  512 * b 2 3 + 1024 * b 2 4 + 2048 * b 2 5 +
  4096 * b 3 4 + 8192 * b 3 5 + 16384 * b 4 5

private lemma bit_extract15 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : Nat)
    (h0 : b0 ≤ 1) (h1 : b1 ≤ 1) (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1) (h8 : b8 ≤ 1) (h9 : b9 ≤ 1)
    (h10 : b10 ≤ 1) (h11 : b11 ≤ 1) (h12 : b12 ≤ 1) (h13 : b13 ≤ 1) (h14 : b14 ≤ 1) :
    let m := b0 + 2 * b1 + 4 * b2 + 8 * b3 + 16 * b4 + 32 * b5 + 64 * b6 + 128 * b7 +
      256 * b8 + 512 * b9 + 1024 * b10 + 2048 * b11 + 4096 * b12 + 8192 * b13 + 16384 * b14
    (m / 1) % 2 = b0 ∧ (m / 2) % 2 = b1 ∧ (m / 4) % 2 = b2 ∧ (m / 8) % 2 = b3 ∧ (m / 16) % 2 = b4 ∧
    (m / 32) % 2 = b5 ∧ (m / 64) % 2 = b6 ∧ (m / 128) % 2 = b7 ∧ (m / 256) % 2 = b8 ∧ (m / 512) % 2 = b9 ∧
    (m / 1024) % 2 = b10 ∧ (m / 2048) % 2 = b11 ∧ (m / 4096) % 2 = b12 ∧ (m / 8192) % 2 = b13 ∧ (m / 16384) % 2 = b14 := by
  intro m; dsimp only [m]; omega

lemma bit_adjMask6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (i j : Fin 6) (hij : i < j) :
    (adjMask6 H / pow2_15 (pairBit6 i.val j.val)) % 2 = if H.Adj i j then 1 else 0 := by
  have hb : ∀ a b : Fin 6, (if H.Adj a b then (1 : Nat) else 0) ≤ 1 := fun _ _ => by split_ifs <;> omega
  have hex := bit_extract15
    (if H.Adj 0 1 then 1 else 0) (if H.Adj 0 2 then 1 else 0) (if H.Adj 0 3 then 1 else 0)
    (if H.Adj 0 4 then 1 else 0) (if H.Adj 0 5 then 1 else 0) (if H.Adj 1 2 then 1 else 0)
    (if H.Adj 1 3 then 1 else 0) (if H.Adj 1 4 then 1 else 0) (if H.Adj 1 5 then 1 else 0)
    (if H.Adj 2 3 then 1 else 0) (if H.Adj 2 4 then 1 else 0) (if H.Adj 2 5 then 1 else 0)
    (if H.Adj 3 4 then 1 else 0) (if H.Adj 3 5 then 1 else 0) (if H.Adj 4 5 then 1 else 0)
    (hb 0 1) (hb 0 2) (hb 0 3) (hb 0 4) (hb 0 5) (hb 1 2) (hb 1 3) (hb 1 4) (hb 1 5)
    (hb 2 3) (hb 2 4) (hb 2 5) (hb 3 4) (hb 3 5) (hb 4 5)
  fin_cases i <;> fin_cases j <;> try (exfalso; revert hij; decide)
  · exact hex.1
  · exact hex.2.1
  · exact hex.2.2.1
  · exact hex.2.2.2.1
  · exact hex.2.2.2.2.1
  · exact hex.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hex.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma maskEdgeBit_adjMask6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (i j : Fin 6) :
    maskEdgeBit (adjMask6 H) i.val j.val = if H.Adj i j then 1 else 0 := by
  by_cases heq : i = j
  · subst heq; simp [maskEdgeBit]
  · have hne : (i.val == j.val) = false := beq_eq_false_iff_ne.mpr fun h => heq (Fin.ext h)
    unfold maskEdgeBit
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rcases lt_or_gt_of_ne heq with hlt | hgt
    · exact bit_adjMask6 H i j hlt
    · have hcomm : pairBit6 i.val j.val = pairBit6 j.val i.val := by
        unfold pairBit6
        have h1 : ¬ (i.val ≤ j.val) := by omega
        have h2 : j.val ≤ i.val := by omega
        simp [h1, h2]
      rw [hcomm, bit_adjMask6 H j i hgt]
      simp [SimpleGraph.adj_comm]

lemma maskAdj_adjMask6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (i j : Fin 6) :
    maskAdj (adjMask6 H) i.val j.val = decide (H.Adj i j) := by
  unfold maskAdj
  rw [maskEdgeBit_adjMask6 H i j]
  by_cases h : H.Adj i j <;> simp [h]

lemma maskEdgeCount_adjMask6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] :
    (maskEdgeCount (adjMask6 H) : ℚ) =
      (∑ i : Fin 6, ∑ j : Fin 6, if i < j ∧ H.Adj i j then (1 : ℚ) else 0) := by
  have hb : ∀ (k : Nat) (i j : Fin 6), i < j → pow2_15 (pairBit6 i.val j.val) = k →
      (adjMask6 H / k) % 2 = if H.Adj i j then 1 else 0 := by
    intro k i j hij hk; rw [← hk]; exact bit_adjMask6 H i j hij
  unfold maskEdgeCount
  have hdiv1 : adjMask6 H % 2 = (adjMask6 H / 1) % 2 := by simp
  rw [hdiv1,
      hb 1 0 1 (by decide) (by decide), hb 2 0 2 (by decide) (by decide),
      hb 4 0 3 (by decide) (by decide), hb 8 0 4 (by decide) (by decide),
      hb 16 0 5 (by decide) (by decide), hb 32 1 2 (by decide) (by decide),
      hb 64 1 3 (by decide) (by decide), hb 128 1 4 (by decide) (by decide),
      hb 256 1 5 (by decide) (by decide), hb 512 2 3 (by decide) (by decide),
      hb 1024 2 4 (by decide) (by decide), hb 2048 2 5 (by decide) (by decide),
      hb 4096 3 4 (by decide) (by decide), hb 8192 3 5 (by decide) (by decide),
      hb 16384 4 5 (by decide) (by decide)]
  simp only [Fin.sum_univ_six]
  have hite : ∀ a b : Fin 6, (if a < b ∧ H.Adj a b then (1 : ℚ) else 0) =
      if a < b then (if H.Adj a b then 1 else 0) else 0 := fun a b => by
    by_cases h : a < b <;> simp [h]
  simp_rw [hite]
  have hf : ∀ a b : Fin 6, ¬ (a < b) → (if a < b then (if H.Adj a b then (1 : ℚ) else 0) else 0) = 0 :=
    fun a b h => if_neg h
  have ht : ∀ a b : Fin 6, a < b → (if a < b then (if H.Adj a b then (1 : ℚ) else 0) else 0) = if H.Adj a b then 1 else 0 :=
    fun a b h => if_pos h
  rw [hf 0 0 (by decide), ht 0 1 (by decide), ht 0 2 (by decide), ht 0 3 (by decide), ht 0 4 (by decide), ht 0 5 (by decide),
      hf 1 0 (by decide), hf 1 1 (by decide), ht 1 2 (by decide), ht 1 3 (by decide), ht 1 4 (by decide), ht 1 5 (by decide),
      hf 2 0 (by decide), hf 2 1 (by decide), hf 2 2 (by decide), ht 2 3 (by decide), ht 2 4 (by decide), ht 2 5 (by decide),
      hf 3 0 (by decide), hf 3 1 (by decide), hf 3 2 (by decide), hf 3 3 (by decide), ht 3 4 (by decide), ht 3 5 (by decide),
      hf 4 0 (by decide), hf 4 1 (by decide), hf 4 2 (by decide), hf 4 3 (by decide), hf 4 4 (by decide), ht 4 5 (by decide),
      hf 5 0 (by decide), hf 5 1 (by decide), hf 5 2 (by decide), hf 5 3 (by decide), hf 5 4 (by decide), hf 5 5 (by decide)]
  push_cast
  ring

/- ## Section 2: 38 Triangle-Free Basis Graphs & Symmetry-Reduced Classification (722 Masks) -/

private def basisMaskNat : Nat → Nat
  | 0 => 0
  | 1 => 16
  | 2 => 272
  | 3 => 2320
  | 4 => 10512
  | 5 => 26896
  | 6 => 264
  | 7 => 280
  | 8 => 2312
  | 9 => 2328
  | 10 => 10504
  | 11 => 10520
  | 12 => 408
  | 13 => 2200
  | 14 => 2456
  | 15 => 10376
  | 16 => 10392
  | 17 => 10648
  | 18 => 26760
  | 19 => 3480
  | 20 => 9624
  | 21 => 11672
  | 22 => 15768
  | 23 => 2180
  | 24 => 2196
  | 25 => 2452
  | 26 => 2444
  | 27 => 2460
  | 28 => 8588
  | 29 => 10636
  | 30 => 3460
  | 31 => 3476
  | 32 => 3484
  | 33 => 11660
  | 34 => 3404
  | 35 => 3420
  | 36 => 3548
  | 37 => 4060
  | _ => 0

private def basisMask (h : Fin 38) : Nat := basisMaskNat h.val

private def remPairsOf (d : Nat) : List (Nat × Nat) :=
  match d with
  | 0 => []
  | 1 => [(2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]
  | 2 => [(1,3), (1,4), (1,5), (2,3), (2,4), (2,5), (3,4), (3,5), (4,5)]
  | 3 => [(1,4), (1,5), (2,4), (2,5), (3,4), (3,5), (4,5)]
  | 4 => [(1,5), (2,5), (3,5), (4,5)]
  | _ => []

private def normMask (d rmask : Nat) : Nat :=
  let base := match d with
    | 0 => 0
    | 1 => 1
    | 2 => 3
    | 3 => 7
    | 4 => 15
    | _ => 31
  ((remPairsOf d).zipIdx).foldl (fun acc ⟨(i, j), b⟩ =>
    if (rmask / pow2_15 b) % 2 == 1 then acc + pow2_15 (pairBit6 i j) else acc) base

private def normLookup0 : Nat → Nat
  | 0 => 44790
  | _ => 0

private def normLookup1 : Nat → Nat
  | 0 => 82146
  | 1 => 306996
  | 2 => 310236
  | 4 => 323196
  | 8 => 310056
  | 12 => 1111158
  | 16 => 323016
  | 18 => 1117638
  | 32 => 320856
  | 33 => 1115478
  | _ => 0

private def normLookup2 : Nat → Nat
  | 0 => 128777
  | 1 => 352902
  | 2 => 351822
  | 4 => 338862
  | 8 => 352932
  | 9 => 586212
  | 10 => 631788
  | 12 => 618828
  | 16 => 351852
  | 17 => 632868
  | 18 => 585132
  | 20 => 617748
  | 32 => 338892
  | 33 => 626388
  | 34 => 624228
  | 36 => 572172
  | 64 => 401843
  | 65 => 633568
  | 66 => 636808
  | 68 => 1140834
  | 72 => 633538
  | 74 => 1328778
  | 76 => 1232671
  | 80 => 636778
  | 81 => 1324458
  | 84 => 1229431
  | 96 => 1140894
  | 97 => 1232701
  | 98 => 1229461
  | 100 => 1419325
  | 128 => 408323
  | 129 => 627088
  | 130 => 1153794
  | 132 => 649768
  | 136 => 627058
  | 138 => 1239151
  | 140 => 1348218
  | 144 => 1153854
  | 145 => 1239181
  | 146 => 1425805
  | 148 => 1216501
  | 160 => 649738
  | 161 => 1317978
  | 162 => 1216471
  | 192 => 726880
  | 194 => 1231116
  | 196 => 1224636
  | 208 => 1231146
  | 212 => 1597914
  | 224 => 1224666
  | 226 => 1604394
  | 256 => 405083
  | 257 => 1152714
  | 258 => 629248
  | 260 => 648688
  | 264 => 1152774
  | 265 => 1423645
  | 266 => 1237021
  | 268 => 1217581
  | 272 => 629218
  | 273 => 1236991
  | 276 => 1347138
  | 288 => 648658
  | 289 => 1217551
  | 290 => 1321218
  | 320 => 730120
  | 321 => 1235436
  | 324 => 1227876
  | 328 => 1235466
  | 332 => 1601154
  | 352 => 1227906
  | 353 => 1608714
  | 384 => 743080
  | 385 => 1254876
  | 386 => 1253796
  | 392 => 1254906
  | 394 => 1627074
  | 400 => 1253826
  | 401 => 1628154
  | _ => 0

private def normLookup3 : Nat → Nat
  | 0 => 175433
  | 1 => 448889
  | 2 => 455369
  | 3 => 865978
  | 4 => 448859
  | 5 => 682169
  | 6 => 1195385
  | 7 => 1277382
  | 8 => 455339
  | 9 => 1201865
  | 10 => 688649
  | 11 => 1270902
  | 12 => 866128
  | 13 => 1277412
  | 14 => 1270932
  | 15 => 1510692
  | 16 => 448499
  | 17 => 681989
  | 18 => 1195205
  | 19 => 1277562
  | 20 => 681929
  | 21 => 916744
  | 22 => 1475321
  | 23 => 1523272
  | 24 => 1195145
  | 25 => 1475291
  | 26 => 1481411
  | 27 => 1644330
  | 28 => 1277622
  | 29 => 1523242
  | 30 => 1644390
  | 31 => 1697316
  | 32 => 454979
  | 33 => 1201685
  | 34 => 688469
  | 35 => 1271082
  | 36 => 1201625
  | 37 => 1474931
  | 38 => 1481771
  | 39 => 1650810
  | 40 => 688409
  | 41 => 1481801
  | 42 => 929704
  | 43 => 1536232
  | 44 => 1271142
  | 45 => 1650870
  | 46 => 1536202
  | 47 => 1690836
  | 48 => 866848
  | 49 => 1277772
  | 50 => 1271292
  | 51 => 1511052
  | 52 => 1277802
  | 53 => 1522882
  | 54 => 1644570
  | 55 => 1697676
  | 56 => 1271322
  | 57 => 1651050
  | 58 => 1535842
  | 59 => 1691196
  | 60 => 1511082
  | 61 => 1697706
  | 62 => 1691226
  | 63 => 1744362
  | 64 => 498395
  | 65 => 760181
  | 66 => 779621
  | 68 => 760121
  | 69 => 963400
  | 70 => 1384679
  | 72 => 779561
  | 73 => 1358759
  | 74 => 976360
  | 80 => 759581
  | 81 => 963220
  | 82 => 1384859
  | 84 => 963160
  | 86 => 1569928
  | 88 => 1384829
  | 89 => 1569898
  | 90 => 1582498
  | 96 => 779021
  | 97 => 1358939
  | 98 => 976180
  | 100 => 1358909
  | 101 => 1569538
  | 102 => 1582858
  | 104 => 976120
  | 105 => 1582888
  | _ => 0

private def normLookup4 : Nat → Nat
  | 0 => 222089
  | 1 => 548681
  | 2 => 548651
  | 3 => 828617
  | 4 => 548291
  | 5 => 828437
  | 6 => 828377
  | 7 => 1015241
  | 8 => 545051
  | 9 => 826277
  | 10 => 826217
  | 11 => 1014161
  | 12 => 825677
  | 13 => 1013801
  | 14 => 1013711
  | 15 => 1069672
  | _ => 0

private def normLookup5 : Nat → Nat
  | 0 => 268745
  | _ => 0

private def normLookup (d rmask : Nat) : Nat :=
  match d with
  | 0 => normLookup0 rmask
  | 1 => normLookup1 rmask
  | 2 => normLookup2 rmask
  | 3 => normLookup3 rmask
  | 4 => normLookup4 rmask
  | _ => normLookup5 rmask

private def decodePerm (code : Nat) (i : Fin 6) : Fin 6 :=
  ⟨(code / (6 ^ i.val)) % 6, Nat.mod_lt _ (by decide)⟩

private def isPermCode (code : Nat) : Bool :=
  (List.range 6).all fun y => (List.range 6).any fun x => ((code / (6 ^ x)) % 6) == y

private def checkNormEntry (d rmask : Nat) : Bool :=
  let m := normMask d rmask
  if !(maskIsTF m && (List.range 6).all (fun v => maskDeg m v ≤ d)) then true
  else
    let entry := normLookup d rmask
    let h := entry / 46656
    let pcode := entry % 46656
    (h < 38) && isPermCode pcode &&
    (List.range 6).all fun i =>
      (List.range 6).all fun j =>
        maskAdj m i j == maskAdj (basisMaskNat h) ((pcode / (6 ^ i)) % 6) ((pcode / (6 ^ j)) % 6)

private def checkNormPow2 (d lo : Nat) : Nat → Bool
  | 0 => checkNormEntry d lo
  | k + 1 => checkNormPow2 d lo k && checkNormPow2 d (lo + 2 ^ k) k

lemma checkNormPow2_spec (d lo k : Nat) (h : checkNormPow2 d lo k = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ k → checkNormEntry d x = true := by
  induction k generalizing lo with
  | zero =>
    intro x h1 h2
    have hx : x = lo := by omega
    subst hx
    exact h
  | succ k ih =>
    intro x h1 h2
    simp only [checkNormPow2, Bool.and_eq_true] at h
    by_cases hmid : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hmid
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by rw [Nat.pow_succ] at h2; omega)

private lemma checkNorm_d0 : checkNormPow2 0 0 0 = true := by decide
private lemma checkNorm_d1 : checkNormPow2 1 0 6 = true := by decide
private lemma checkNorm_d2 : checkNormPow2 2 0 9 = true := by decide
private lemma checkNorm_d3 : checkNormPow2 3 0 7 = true := by decide
private lemma checkNorm_d4 : checkNormPow2 4 0 4 = true := by decide
private lemma checkNorm_d5 : checkNormPow2 5 0 0 = true := by decide

/- ## Section 3: Exact 720-Leaf Permutation Sum & Bridge to `Equiv.Perm (Fin 6)` -/

private def sum6 (g : Nat → Int) : Int :=
  (g 0 + g 1 + g 2) + (g 3 + g 4 + g 5)

private def sp6Go4 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (l : List Nat) (a0 a1 a2 a3 : Nat) : Int :=
  match l with
  | [x, y] => f a0 a1 a2 a3 x y + f a0 a1 a2 a3 y x
  | _ => 0

private def sp6Go3 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (l : List Nat) (a0 a1 a2 : Nat) : Int :=
  match l with
  | [x, y, z] => sp6Go4 f [y, z] a0 a1 a2 x + sp6Go4 f [x, z] a0 a1 a2 y + sp6Go4 f [x, y] a0 a1 a2 z
  | _ => 0

private def sp6Go2 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (l : List Nat) (a0 a1 : Nat) : Int :=
  match l with
  | [w, x, y, z] =>
    sp6Go3 f [x, y, z] a0 a1 w + sp6Go3 f [w, y, z] a0 a1 x +
    sp6Go3 f [w, x, z] a0 a1 y + sp6Go3 f [w, x, y] a0 a1 z
  | _ => 0

private def sp6Go1 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (l : List Nat) (a0 : Nat) : Int :=
  match l with
  | [v, w, x, y, z] =>
    sp6Go2 f [w, x, y, z] a0 v + sp6Go2 f [v, x, y, z] a0 w + sp6Go2 f [v, w, y, z] a0 x +
    sp6Go2 f [v, w, x, z] a0 y + sp6Go2 f [v, w, x, y] a0 z
  | _ => 0

private def sumPerms6Fast (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  sp6Go1 f [1, 2, 3, 4, 5] 0 + sp6Go1 f [0, 2, 3, 4, 5] 1 + sp6Go1 f [0, 1, 3, 4, 5] 2 +
  sp6Go1 f [0, 1, 2, 4, 5] 3 + sp6Go1 f [0, 1, 2, 3, 5] 4 + sp6Go1 f [0, 1, 2, 3, 4] 5

private def sumPerms6 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) : Int :=
  sum6 fun a0 =>
  sum6 fun a1 => if a1 == a0 then 0 else
  sum6 fun a2 => if a2 == a0 || a2 == a1 then 0 else
  sum6 fun a3 => if a3 == a0 || a3 == a1 || a3 == a2 then 0 else
  sum6 fun a4 => if a4 == a0 || a4 == a1 || a4 == a2 || a4 == a3 then 0 else
    f a0 a1 a2 a3 a4 (15 - a0 - a1 - a2 - a3 - a4)

lemma sum6_eq_fin_sum (g : Nat → Int) : sum6 g = ∑ i : Fin 6, g i.val := by
  unfold sum6
  rw [Fin.sum_univ_six]
  change (g 0 + g 1 + g 2) + (g 3 + g 4 + g 5) = g 0 + g 1 + g 2 + g 3 + g 4 + g 5
  ring

private lemma sum6_compl_list (P : Nat → Bool) (S : List (Fin 6)) (g : Nat → Int)
    (hnd : S.Nodup) (hmem : ∀ i : Fin 6, P i.val = false ↔ i ∈ S) :
    sum6 (fun a => if P a = true then 0 else g a) = (S.map (fun i => g i.val)).sum := by
  rw [sum6_eq_fin_sum]
  have hfilt : Finset.univ.filter (fun i : Fin 6 => P i.val = false) = S.toFinset := by
    ext i; simp [hmem i]
  have hrewrite : (∑ i : Fin 6, if P i.val = true then (0 : Int) else g i.val) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 6 => P i.val = false), g i.val := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => by cases P i.val <;> simp
  rw [hrewrite, hfilt, List.sum_toFinset _ hnd]

private lemma sp6_step2 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (a0 a1 a2 a3 x y : Fin 6)
    (hxy : x ≠ y) (h15 : a0.val + a1.val + a2.val + a3.val + x.val + y.val = 15)
    (hmem : ∀ i : Fin 6, (i.val == a0.val || i.val == a1.val || i.val == a2.val || i.val == a3.val) = false ↔ i ∈ ([x, y] : List (Fin 6))) :
    f a0.val a1.val a2.val a3.val x.val y.val + f a0.val a1.val a2.val a3.val y.val x.val =
    sum6 (fun a4 => if a4 == a0.val || a4 == a1.val || a4 == a2.val || a4 == a3.val then 0 else
      f a0.val a1.val a2.val a3.val a4 (15 - a0.val - a1.val - a2.val - a3.val - a4)) := by
  rw [sum6_compl_list (fun a4 => a4 == a0.val || a4 == a1.val || a4 == a2.val || a4 == a3.val)
    [x, y] (fun a4 => f a0.val a1.val a2.val a3.val a4 (15 - a0.val - a1.val - a2.val - a3.val - a4))
    (by simp [hxy]) hmem]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hx : 15 - a0.val - a1.val - a2.val - a3.val - x.val = y.val := by omega
  have hy : 15 - a0.val - a1.val - a2.val - a3.val - y.val = x.val := by omega
  rw [hx, hy]

private lemma sp6_step3 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (a0 a1 a2 x y z : Fin 6)
    (hnd : ([x, y, z] : List (Fin 6)).Nodup) (h15 : a0.val + a1.val + a2.val + x.val + y.val + z.val = 15)
    (hmem : ∀ i : Fin 6, (i.val == a0.val || i.val == a1.val || i.val == a2.val) = false ↔ i ∈ ([x, y, z] : List (Fin 6))) :
    sp6Go3 f [x.val, y.val, z.val] a0.val a1.val a2.val =
    sum6 (fun a3 => if a3 == a0.val || a3 == a1.val || a3 == a2.val then 0 else
      sum6 (fun a4 => if a4 == a0.val || a4 == a1.val || a4 == a2.val || a4 == a3 then 0 else
        f a0.val a1.val a2.val a3 a4 (15 - a0.val - a1.val - a2.val - a3 - a4))) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd'
  rw [sum6_compl_list (fun a3 => a3 == a0.val || a3 == a1.val || a3 == a2.val) [x, y, z] _ hnd hmem]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sp6Go3, sp6Go4]
  rw [← sp6_step2 f a0 a1 a2 x y z hnd'.2.1 (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h3, hix⟩; rcases this.mp h3 with rfl | h | h
          · exact (hix rfl).elim
          · exact Or.inl h
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr rfl)), fun h => hnd'.1.2 (Fin.ext h).symm⟩),
      ← sp6_step2 f a0 a1 a2 y x z hnd'.1.2 (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h3, hiy⟩; rcases this.mp h3 with h | rfl | h
          · exact Or.inl h
          · exact (hiy rfl).elim
          · exact Or.inr h
        · rintro (rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr rfl)), fun h => hnd'.2.1 (Fin.ext h).symm⟩),
      ← sp6_step2 f a0 a1 a2 z x y hnd'.1.1 (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h3, hiz⟩; rcases this.mp h3 with h | h | rfl
          · exact Or.inl h
          · exact Or.inr h
          · exact (hiz rfl).elim
        · rintro (rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1 (Fin.ext h)⟩)]
  ring

private lemma sp6_step4 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (a0 a1 w x y z : Fin 6)
    (hnd : ([w, x, y, z] : List (Fin 6)).Nodup) (h15 : a0.val + a1.val + w.val + x.val + y.val + z.val = 15)
    (hmem : ∀ i : Fin 6, (i.val == a0.val || i.val == a1.val) = false ↔ i ∈ ([w, x, y, z] : List (Fin 6))) :
    sp6Go2 f [w.val, x.val, y.val, z.val] a0.val a1.val =
    sum6 (fun a2 => if a2 == a0.val || a2 == a1.val then 0 else
      sum6 (fun a3 => if a3 == a0.val || a3 == a1.val || a3 == a2 then 0 else
        sum6 (fun a4 => if a4 == a0.val || a4 == a1.val || a4 == a2 || a4 == a3 then 0 else
          f a0.val a1.val a2 a3 a4 (15 - a0.val - a1.val - a2 - a3 - a4)))) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd'
  rw [sum6_compl_list (fun a2 => a2 == a0.val || a2 == a1.val) [w, x, y, z] _ hnd hmem]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sp6Go2]
  rw [← sp6_step3 f a0 a1 w x y z (by simp [hnd'.2.1.1, hnd'.2.1.2, hnd'.2.2.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h2, hiw⟩; rcases this.mp h2 with rfl | h | h | h
          · exact (hiw rfl).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.1.2.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr rfl))), fun h => hnd'.1.2.2 (Fin.ext h).symm⟩),
      ← sp6_step3 f a0 a1 x w y z (by simp [hnd'.1.2.1, hnd'.1.2.2, hnd'.2.2.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h2, hix⟩; rcases this.mp h2 with h | rfl | h | h
          · exact Or.inl h
          · exact (hix rfl).elim
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.2.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr rfl))), fun h => hnd'.2.1.2 (Fin.ext h).symm⟩),
      ← sp6_step3 f a0 a1 y w x z (by simp [hnd'.1.1, hnd'.1.2.2, hnd'.2.1.2]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h2, hiy⟩; rcases this.mp h2 with h | h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact (hiy rfl).elim
          · exact Or.inr (Or.inr h)
        · rintro (rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr rfl))), fun h => hnd'.2.2.1 (Fin.ext h).symm⟩),
      ← sp6_step3 f a0 a1 z w x y (by simp [hnd'.1.1, hnd'.1.2.1, hnd'.2.1.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h2, hiz⟩; rcases this.mp h2 with h | h | h | rfl
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact (hiz rfl).elim
        · rintro (rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.2.2.1 (Fin.ext h)⟩)]
  ring

private lemma sp6_step5 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) (a0 v w x y z : Fin 6)
    (hnd : ([v, w, x, y, z] : List (Fin 6)).Nodup) (h15 : a0.val + v.val + w.val + x.val + y.val + z.val = 15)
    (hmem : ∀ i : Fin 6, (i.val == a0.val) = false ↔ i ∈ ([v, w, x, y, z] : List (Fin 6))) :
    sp6Go1 f [v.val, w.val, x.val, y.val, z.val] a0.val =
    sum6 (fun a1 => if a1 == a0.val then 0 else
      sum6 (fun a2 => if a2 == a0.val || a2 == a1 then 0 else
        sum6 (fun a3 => if a3 == a0.val || a3 == a1 || a3 == a2 then 0 else
          sum6 (fun a4 => if a4 == a0.val || a4 == a1 || a4 == a2 || a4 == a3 then 0 else
            f a0.val a1 a2 a3 a4 (15 - a0.val - a1 - a2 - a3 - a4))))) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true] at hnd'
  rw [sum6_compl_list (fun a1 => a1 == a0.val) [v, w, x, y, z] _ hnd hmem]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sp6Go1]
  rw [← sp6_step4 f a0 v w x y z (by simp [hnd'.2.1.1, hnd'.2.1.2.1, hnd'.2.1.2.2, hnd'.2.2.1.1, hnd'.2.2.1.2, hnd'.2.2.2.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h1, hiv⟩; rcases this.mp h1 with rfl | h | h | h | h
          · exact (hiv rfl).elim
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.1.2.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun h => hnd'.1.2.2.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun h => hnd'.1.2.2.2 (Fin.ext h).symm⟩),
      ← sp6_step4 f a0 w v x y z (by simp [hnd'.1.2.1, hnd'.1.2.2.1, hnd'.1.2.2.2, hnd'.2.2.1.1, hnd'.2.2.1.2, hnd'.2.2.2.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h1, hiw⟩; rcases this.mp h1 with h | rfl | h | h | h
          · exact Or.inl h
          · exact (hiw rfl).elim
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.2.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun h => hnd'.2.1.2.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun h => hnd'.2.1.2.2 (Fin.ext h).symm⟩),
      ← sp6_step4 f a0 x v w y z (by simp [hnd'.1.1, hnd'.1.2.2.1, hnd'.1.2.2.2, hnd'.2.1.2.1, hnd'.2.1.2.2, hnd'.2.2.2.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h1, hix⟩; rcases this.mp h1 with h | h | rfl | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact (hix rfl).elim
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun h => hnd'.2.2.1.1 (Fin.ext h).symm⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun h => hnd'.2.2.1.2 (Fin.ext h).symm⟩),
      ← sp6_step4 f a0 y v w x z (by simp [hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2.2, hnd'.2.1.1, hnd'.2.1.2.2, hnd'.2.2.1.2]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h1, hiy⟩; rcases this.mp h1 with h | h | h | rfl | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact (hiy rfl).elim
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2.2.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1.2.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.2.2.1.1 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), fun h => hnd'.2.2.2.1 (Fin.ext h).symm⟩),
      ← sp6_step4 f a0 z v w x y (by simp [hnd'.1.1, hnd'.1.2.1, hnd'.1.2.2.1, hnd'.2.1.1, hnd'.2.1.2.1, hnd'.2.2.1.1]) (by omega) (fun i => by
        have := hmem i; simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        constructor
        · rintro ⟨h1, hiz⟩; rcases this.mp h1 with h | h | h | h | rfl
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
          · exact (hiz rfl).elim
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨this.mpr (Or.inl rfl), fun h => hnd'.1.2.2.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inl rfl)), fun h => hnd'.2.1.2.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inl rfl))), fun h => hnd'.2.2.1.2 (Fin.ext h)⟩
          · exact ⟨this.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), fun h => hnd'.2.2.2.1 (Fin.ext h)⟩)]
  ring

lemma sumPerms6Fast_eq_sumPerms6 (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumPerms6Fast f = sumPerms6 f := by
  let F : Nat → Int := fun a0 =>
    sum6 (fun a1 => if a1 == a0 then 0 else
      sum6 (fun a2 => if a2 == a0 || a2 == a1 then 0 else
        sum6 (fun a3 => if a3 == a0 || a3 == a1 || a3 == a2 then 0 else
          sum6 (fun a4 => if a4 == a0 || a4 == a1 || a4 == a2 || a4 == a3 then 0 else
            f a0 a1 a2 a3 a4 (15 - a0 - a1 - a2 - a3 - a4)))))
  have p0 : sp6Go1 f [1, 2, 3, 4, 5] 0 = F 0 :=
    sp6_step5 f 0 1 2 3 4 5 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have p1 : sp6Go1 f [0, 2, 3, 4, 5] 1 = F 1 :=
    sp6_step5 f 1 0 2 3 4 5 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have p2 : sp6Go1 f [0, 1, 3, 4, 5] 2 = F 2 :=
    sp6_step5 f 2 0 1 3 4 5 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have p3 : sp6Go1 f [0, 1, 2, 4, 5] 3 = F 3 :=
    sp6_step5 f 3 0 1 2 4 5 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have p4 : sp6Go1 f [0, 1, 2, 3, 5] 4 = F 4 :=
    sp6_step5 f 4 0 1 2 3 5 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have p5 : sp6Go1 f [0, 1, 2, 3, 4] 5 = F 5 :=
    sp6_step5 f 5 0 1 2 3 4 (by decide) (by decide) (fun i => by fin_cases i <;> decide)
  have hR : sumPerms6 f = (F 0 + F 1 + F 2) + (F 3 + F 4 + F 5) := rfl
  rw [hR]; unfold sumPerms6Fast
  rw [p0, p1, p2, p3, p4, p5]
  simp only [add_assoc]

lemma sumPerms6_eq_fin_sum (f : Nat → Nat → Nat → Nat → Nat → Nat → Int) :
    sumPerms6 f =
      ∑ π : Equiv.Perm (Fin 6),
        f (π 0).val (π 1).val (π 2).val (π 3).val (π 4).val (π 5).val := by
  have h1 :
      (∑ π : Equiv.Perm (Fin 6),
        f (π 0).val (π 1).val (π 2).val (π 3).val (π 4).val (π 5).val) =
      ∑ a0 : Fin 6, ∑ a1 : Fin 6, if a1 = a0 then 0 else
      ∑ a2 : Fin 6, if a2 = a0 ∨ a2 = a1 then 0 else
      ∑ a3 : Fin 6, if a3 = a0 ∨ a3 = a1 ∨ a3 = a2 then 0 else
      ∑ a4 : Fin 6, if a4 = a0 ∨ a4 = a1 ∨ a4 = a2 ∨ a4 = a3 then 0 else
      ∑ a5 : Fin 6, if a5 = a0 ∨ a5 = a1 ∨ a5 = a2 ∨ a5 = a3 ∨ a5 = a4 then 0 else
        f a0.val a1.val a2.val a3.val a4.val a5.val := by
    let S : Finset (Fin 6 → Fin 6) := Finset.univ.filter Function.Injective
    have hbij :
        (∑ π : Equiv.Perm (Fin 6),
          f (π 0).val (π 1).val (π 2).val (π 3).val (π 4).val (π 5).val) =
        ∑ g ∈ S, f (g 0).val (g 1).val (g 2).val (g 3).val (g 4).val (g 5).val := by
      refine Finset.sum_bij (fun π _ => (π : Fin 6 → Fin 6)) ?_ ?_ ?_ ?_
      · intro π _; exact mem_filter.mpr ⟨mem_univ _, π.injective⟩
      · intro π₁ _ π₂ _ h; exact Equiv.ext (congrFun h)
      · intro g hg
        exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp (mem_filter.mp hg).2), mem_univ _, rfl⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
    let e : (Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) ≃ (Fin 6 → Fin 6) :=
      { toFun := fun ⟨a0, a1, a2, a3, a4, a5⟩ => ![a0, a1, a2, a3, a4, a5]
        invFun := fun g => (g 0, g 1, g 2, g 3, g 4, g 5)
        left_inv := fun ⟨_, _, _, _, _, _⟩ => rfl
        right_inv := fun g => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    have hni_of : ∀ (g : Fin 6 → Fin 6) (i j : Fin 6), i ≠ j → g i = g j → ¬ Function.Injective g :=
      fun g i j hij hgj hinj => hij (hinj hgj)
    refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
    by_cases h10 : a1 = a0
    · simp only [h10, ↓reduceIte]
      refine Finset.sum_eq_zero fun a2 _ => Finset.sum_eq_zero fun a3 _ =>
        Finset.sum_eq_zero fun a4 _ => Finset.sum_eq_zero fun a5 _ =>
          if_neg (hni_of _ 0 1 (by decide) rfl)
    · simp only [h10, ↓reduceIte]
      refine Finset.sum_congr rfl fun a2 _ => ?_
      by_cases h2 : a2 = a0 ∨ a2 = a1
      · simp only [h2, ↓reduceIte]
        refine Finset.sum_eq_zero fun a3 _ => Finset.sum_eq_zero fun a4 _ =>
          Finset.sum_eq_zero fun a5 _ => ?_
        rcases h2 with rfl | rfl
        · exact if_neg (hni_of _ 0 2 (by decide) rfl)
        · exact if_neg (hni_of _ 1 2 (by decide) rfl)
      · simp only [h2, ↓reduceIte]
        refine Finset.sum_congr rfl fun a3 _ => ?_
        by_cases h3 : a3 = a0 ∨ a3 = a1 ∨ a3 = a2
        · simp only [h3, ↓reduceIte]
          refine Finset.sum_eq_zero fun a4 _ => Finset.sum_eq_zero fun a5 _ => ?_
          rcases h3 with rfl | rfl | rfl
          · exact if_neg (hni_of _ 0 3 (by decide) rfl)
          · exact if_neg (hni_of _ 1 3 (by decide) rfl)
          · exact if_neg (hni_of _ 2 3 (by decide) rfl)
        · simp only [h3, ↓reduceIte]
          refine Finset.sum_congr rfl fun a4 _ => ?_
          by_cases h4 : a4 = a0 ∨ a4 = a1 ∨ a4 = a2 ∨ a4 = a3
          · simp only [h4, ↓reduceIte]
            refine Finset.sum_eq_zero fun a5 _ => ?_
            rcases h4 with rfl | rfl | rfl | rfl
            · exact if_neg (hni_of _ 0 4 (by decide) rfl)
            · exact if_neg (hni_of _ 1 4 (by decide) rfl)
            · exact if_neg (hni_of _ 2 4 (by decide) rfl)
            · exact if_neg (hni_of _ 3 4 (by decide) rfl)
          · simp only [h4, ↓reduceIte]
            refine Finset.sum_congr rfl fun a5 _ => ?_
            by_cases h5 : a5 = a0 ∨ a5 = a1 ∨ a5 = a2 ∨ a5 = a3 ∨ a5 = a4
            · simp only [h5, ↓reduceIte]
              rcases h5 with rfl | rfl | rfl | rfl | rfl
              · exact if_neg (hni_of _ 0 5 (by decide) rfl)
              · exact if_neg (hni_of _ 1 5 (by decide) rfl)
              · exact if_neg (hni_of _ 2 5 (by decide) rfl)
              · exact if_neg (hni_of _ 3 5 (by decide) rfl)
              · exact if_neg (hni_of _ 4 5 (by decide) rfl)
            · simp only [h5, ↓reduceIte]
              have hinj : Function.Injective (e (a0, a1, a2, a3, a4, a5)) := by
                intro i j hij
                push Not at h2 h3 h4 h5
                fin_cases i <;> fin_cases j
                all_goals
                  first
                  | rfl
                  | (exfalso
                     dsimp only [e, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
                     first
                     | exact h10 hij | exact h10 hij.symm
                     | exact h2.1 hij | exact h2.1 hij.symm | exact h2.2 hij | exact h2.2 hij.symm
                     | exact h3.1 hij | exact h3.1 hij.symm | exact h3.2.1 hij | exact h3.2.1 hij.symm
                     | exact h3.2.2 hij | exact h3.2.2 hij.symm
                     | exact h4.1 hij | exact h4.1 hij.symm | exact h4.2.1 hij | exact h4.2.1 hij.symm
                     | exact h4.2.2.1 hij | exact h4.2.2.1 hij.symm | exact h4.2.2.2 hij | exact h4.2.2.2 hij.symm
                     | exact h5.1 hij | exact h5.1 hij.symm | exact h5.2.1 hij | exact h5.2.1 hij.symm
                     | exact h5.2.2.1 hij | exact h5.2.2.1 hij.symm | exact h5.2.2.2.1 hij | exact h5.2.2.2.1 hij.symm
                     | exact h5.2.2.2.2 hij | exact h5.2.2.2.2 hij.symm)
              rw [if_pos hinj]; rfl
  rw [h1]
  have ha5 : ∀ a0 a1 a2 a3 a4 : Fin 6,
      a1 ≠ a0 → a2 ≠ a0 → a2 ≠ a1 → a3 ≠ a0 → a3 ≠ a1 → a3 ≠ a2 →
      a4 ≠ a0 → a4 ≠ a1 → a4 ≠ a2 → a4 ≠ a3 →
      (∑ a5 : Fin 6, if a5 = a0 ∨ a5 = a1 ∨ a5 = a2 ∨ a5 = a3 ∨ a5 = a4 then 0 else
        f a0.val a1.val a2.val a3.val a4.val a5.val) =
      f a0.val a1.val a2.val a3.val a4.val (15 - a0.val - a1.val - a2.val - a3.val - a4.val) := by
    intro a0 a1 a2 a3 a4 h10 h20 h21 h30 h31 h32 h40 h41 h42 h43
    let T : Finset (Fin 6) := {a0, a1, a2, a3, a4}
    have hTcard : T.card = 5 := by
      simp [T, Finset.card_insert_of_notMem, h10.symm, h20.symm, h30.symm, h40.symm,
        h21.symm, h31.symm, h41.symm, h32.symm, h42.symm, h43.symm]
    have hcompl : (Finset.univ \ T).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
      rw [Finset.card_univ, Fintype.card_fin, hTcard] at hadd
      omega
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcompl
    have hc_val : c.val = 15 - a0.val - a1.val - a2.val - a3.val - a4.val := by
      have hu : T ∪ (Finset.univ \ T) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      have hdisjT : Disjoint T (Finset.univ \ T) := Finset.disjoint_sdiff
      have := Finset.sum_union hdisjT (f := fun y : Fin 6 => y.val)
      rw [hu, hc, Finset.sum_singleton] at this
      have h15 : ∑ y : Fin 6, y.val = 15 := by decide
      dsimp only [T] at this
      rw [Finset.sum_insert (by simp [h10.symm, h20.symm, h30.symm, h40.symm]),
          Finset.sum_insert (by simp [h21.symm, h31.symm, h41.symm]),
          Finset.sum_insert (by simp [h32.symm, h42.symm]),
          Finset.sum_insert (by simp [h43.symm]),
          Finset.sum_singleton] at this
      omega
    have hite : ∀ x : Fin 6,
        (if x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 then (0 : Int) else f a0.val a1.val a2.val a3.val a4.val x.val) =
        if x = c then f a0.val a1.val a2.val a3.val a4.val c.val else 0 := by
      intro x
      have hmem : x ∈ Finset.univ \ T ↔ x = c := by rw [hc, mem_singleton]
      rw [mem_sdiff] at hmem
      by_cases hx : x ∈ T
      · have hxc : x ≠ c := fun h => (hmem.mpr h).2 hx
        have hdisj : x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by simpa [T] using hx
        rw [if_pos hdisj, if_neg hxc]
      · have hxc : x = c := hmem.mp ⟨mem_univ x, hx⟩
        have hdisj : ¬ (x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4) := by simpa [T] using hx
        rw [if_neg hdisj, if_pos hxc, hxc]
    simp only [hite, Finset.sum_ite_eq', mem_univ, ↓reduceIte, hc_val]
  unfold sumPerms6
  simp_rw [sum6_eq_fin_sum]
  refine Finset.sum_congr rfl fun a0 _ => Finset.sum_congr rfl fun a1 _ => ?_
  by_cases h10 : a1 = a0
  · simp [h10]
  · have h10b : (a1.val == a0.val) = false := beq_eq_false_iff_ne.mpr fun h => h10 (Fin.ext h)
    simp only [h10, h10b, Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    by_cases h2 : a2 = a0 ∨ a2 = a1
    · have h2b : (a2.val == a0.val || a2.val == a1.val) = true := by rcases h2 with rfl | rfl <;> simp
      simp [h2, h2b]
    · push Not at h2
      have h2b : (a2.val == a0.val || a2.val == a1.val) = false := by
        simp [Fin.ext_iff] at h2; simp [h2.1, h2.2]
      have h2n : ¬ (a2 = a0 ∨ a2 = a1) := by tauto
      simp only [h2n, h2b, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sum_congr rfl fun a3 _ => ?_
      by_cases h3 : a3 = a0 ∨ a3 = a1 ∨ a3 = a2
      · have h3b : (a3.val == a0.val || a3.val == a1.val || a3.val == a2.val) = true := by
          rcases h3 with rfl | rfl | rfl <;> simp
        simp [h3, h3b]
      · push Not at h3
        have h3b : (a3.val == a0.val || a3.val == a1.val || a3.val == a2.val) = false := by
          simp [Fin.ext_iff] at h3; simp [h3.1, h3.2.1, h3.2.2]
        have h3n : ¬ (a3 = a0 ∨ a3 = a1 ∨ a3 = a2) := by tauto
        simp only [h3n, h3b, Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun a4 _ => ?_
        by_cases h4 : a4 = a0 ∨ a4 = a1 ∨ a4 = a2 ∨ a4 = a3
        · have h4b : (a4.val == a0.val || a4.val == a1.val || a4.val == a2.val || a4.val == a3.val) = true := by
            rcases h4 with rfl | rfl | rfl | rfl <;> simp
          simp [h4, h4b]
        · push Not at h4
          have h4b : (a4.val == a0.val || a4.val == a1.val || a4.val == a2.val || a4.val == a3.val) = false := by
            simp [Fin.ext_iff] at h4; simp [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
          have h4n : ¬ (a4 = a0 ∨ a4 = a1 ∨ a4 = a2 ∨ a4 = a3) := by tauto
          simp only [h4n, h4b, Bool.false_eq_true, ↓reduceIte]
          exact (ha5 a0 a1 a2 a3 a4 h10 h2.1 h2.2 h3.1 h3.2.1 h3.2.2 h4.1 h4.2.1 h4.2.2.1 h4.2.2.2).symm

/- ## Section 4: Classification of ALL Triangle-Free `SimpleGraph (Fin 6)` into 38 Basis Classes -/

lemma maskEdgeCount_congr (m₁ m₂ : Nat) (π : Equiv.Perm (Fin 6))
    (h : ∀ i j : Fin 6, maskAdj m₁ i.val j.val = maskAdj m₂ (π i).val (π j).val) :
    maskEdgeCount m₁ = maskEdgeCount m₂ := by
  have htwo : ∀ m : Nat,
      2 * maskEdgeCount m = ∑ i : Fin 6, ∑ j : Fin 6, maskEdgeBit m i.val j.val := by
    intro m
    unfold maskEdgeCount
    simp only [Fin.sum_univ_six, maskEdgeBit, pairBit6, pow2_15,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    omega
  have hb : ∀ i j : Fin 6, maskEdgeBit m₁ i.val j.val = maskEdgeBit m₂ (π i).val (π j).val := by
    intro i j
    have h1 := h i j
    unfold maskAdj at h1
    have hlt1 : maskEdgeBit m₁ i.val j.val ≤ 1 := by
      unfold maskEdgeBit
      split_ifs
      · omega
      · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hlt2 : maskEdgeBit m₂ (π i).val (π j).val ≤ 1 := by
      unfold maskEdgeBit
      split_ifs
      · omega
      · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    by_cases he : maskEdgeBit m₁ i.val j.val = 1
    · have : (maskEdgeBit m₂ (π i).val (π j).val == 1) = true := by rw [← h1, he]; rfl
      have : maskEdgeBit m₂ (π i).val (π j).val = 1 := of_decide_eq_true (by simpa using this)
      omega
    · have h0 : maskEdgeBit m₁ i.val j.val = 0 := by omega
      have : (maskEdgeBit m₂ (π i).val (π j).val == 1) = false := by rw [← h1, h0]; rfl
      have : maskEdgeBit m₂ (π i).val (π j).val ≠ 1 := by simpa using this
      omega
  have hsum : (∑ i : Fin 6, ∑ j : Fin 6, maskEdgeBit m₁ i.val j.val) =
      ∑ i : Fin 6, ∑ j : Fin 6, maskEdgeBit m₂ i.val j.val := by
    simp_rw [hb]
    exact Fintype.sum_equiv π _ _ fun _ => Fintype.sum_equiv π _ _ fun _ => rfl
  have e1 := htwo m₁
  have e2 := htwo m₂
  omega

lemma exists_maxDeg_normalForm (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (htf : H.CliqueFree 3) :
    ∃ (π : Equiv.Perm (Fin 6)) (d : Fin 6),
      (∀ v : Fin 6, (H.comap π).degree v ≤ d.val) ∧
      (∀ j : Fin 6, j ≠ 0 → ((H.comap π).Adj 0 j ↔ j.val ≤ d.val)) ∧
      (∀ i j : Fin 6, 1 ≤ i.val → i.val ≤ d.val → 1 ≤ j.val → j.val ≤ d.val → ¬ (H.comap π).Adj i j) := by
  classical
  obtain ⟨v0, -, hv0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 6)) (fun v => H.degree v) Finset.univ_nonempty
  let N : Finset (Fin 6) := H.neighborFinset v0
  have hv0N : v0 ∉ N := by simp [N, SimpleGraph.mem_neighborFinset]
  have hd_lt : N.card < 6 := by
    have hsub : N ⊆ (Finset.univ : Finset (Fin 6)).erase v0 :=
      fun x hx => mem_erase.mpr ⟨fun h => hv0N (h ▸ hx), mem_univ x⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ v0), Finset.card_univ, Fintype.card_fin] at this
    omega
  let d : Fin 6 := ⟨N.card, hd_lt⟩
  let R : Finset (Fin 6) := (Finset.univ.erase v0) \ N
  have hRcard : R.card = 5 - d.val := by
    have hsub : N ⊆ Finset.univ.erase v0 :=
      fun x hx => mem_erase.mpr ⟨fun h => hv0N (h ▸ hx), mem_univ x⟩
    have hadd : R.card + N.card = (Finset.univ.erase v0).card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_erase_of_mem (mem_univ v0), Finset.card_univ, Fintype.card_fin] at hadd
    change R.card = 5 - N.card
    omega
  let eN : Fin d.val ≃ N := (N.equivFinOfCardEq rfl).symm
  let eR : Fin (5 - d.val) ≃ R := (R.equivFinOfCardEq hRcard).symm
  let f : Fin 6 → Fin 6 := fun i =>
    if hi0 : i.val = 0 then v0
    else if hid : i.val ≤ d.val then (eN ⟨i.val - 1, by omega⟩).1
    else (eR ⟨i.val - d.val - 1, by omega⟩).1
  have hfinj : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · exfalso; simp only [ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab with hbd
      · exact hv0N (hab ▸ (eN ⟨b.val - 1, by omega⟩).2)
      · have hRmem := (eR ⟨b.val - d.val - 1, by omega⟩).2; rw [← hab] at hRmem; simp [R] at hRmem
    · exfalso; simp only [ha0, hb0, ↓reduceDIte] at hab
      split_ifs at hab with had
      · exact hv0N (hab.symm ▸ (eN ⟨a.val - 1, by omega⟩).2)
      · have hRmem := (eR ⟨a.val - d.val - 1, by omega⟩).2; rw [hab] at hRmem; simp [R] at hRmem
    · simp only [ha0, hb0, ↓reduceDIte] at hab
      by_cases had : a.val ≤ d.val <;> by_cases hbd : b.val ≤ d.val
      · simp only [had, hbd, ↓reduceDIte] at hab
        have hval := congrArg Fin.val (eN.injective (Subtype.ext hab)); dsimp at hval; exact Fin.ext (by omega)
      · exfalso; simp only [had, hbd, ↓reduceDIte] at hab
        have hNmem := (eN ⟨a.val - 1, by omega⟩).2
        have hRmem := (eR ⟨b.val - d.val - 1, by omega⟩).2; rw [← hab] at hRmem
        exact (Finset.mem_sdiff.mp hRmem).2 hNmem
      · exfalso; simp only [had, hbd, ↓reduceDIte] at hab
        have hNmem := (eN ⟨b.val - 1, by omega⟩).2
        have hRmem := (eR ⟨a.val - d.val - 1, by omega⟩).2; rw [hab] at hRmem
        exact (Finset.mem_sdiff.mp hRmem).2 hNmem
      · simp only [had, hbd, ↓reduceDIte] at hab
        have hval := congrArg Fin.val (eR.injective (Subtype.ext hab)); dsimp at hval; exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin 6) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hπ0 : π 0 = v0 := by simp [π, f]
  refine ⟨π, d, ?_, ?_, ?_⟩
  · intro v
    have hdeg : (H.comap π).degree v = H.degree (π v) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ => π w) ?_ ?_ ?_
      · intro w hw; simp [SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw
      · intro a _ b _ h; exact π.injective h
      · intro u hu; exact ⟨π.symm u, by simp [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu, by simp⟩
    rw [hdeg]
    have hle := hv0max (π v) (mem_univ _)
    rwa [← SimpleGraph.card_neighborFinset_eq_degree] at hle
  · intro j hj0
    have hj0' : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
    change H.Adj (π 0) (π j) ↔ j.val ≤ d.val
    rw [hπ0]
    by_cases hjd : j.val ≤ d.val
    · have hπj : π j = (eN ⟨j.val - 1, by omega⟩).1 := by
        simp only [π, Equiv.ofBijective_apply, f, hj0', hjd, ↓reduceDIte]
      rw [hπj]
      have hmem := (eN ⟨j.val - 1, by omega⟩).2
      simp only [N, SimpleGraph.mem_neighborFinset] at hmem
      simp [hmem, hjd]
    · have hπj : π j = (eR ⟨j.val - d.val - 1, by omega⟩).1 := by
        simp only [π, Equiv.ofBijective_apply, f, hj0', hjd, ↓reduceDIte]
      rw [hπj]
      have hnotN := (Finset.mem_sdiff.mp (eR ⟨j.val - d.val - 1, by omega⟩).2).2
      simp only [N, SimpleGraph.mem_neighborFinset] at hnotN
      simp [hnotN, hjd]
  · intro i j hi1 hid hj1 hjd hadj
    have hi0 : i.val ≠ 0 := by omega
    have hj0 : j.val ≠ 0 := by omega
    have hπi : π i = (eN ⟨i.val - 1, by omega⟩).1 := by
      simp only [π, Equiv.ofBijective_apply, f, hi0, hid, ↓reduceDIte]
    have hπj : π j = (eN ⟨j.val - 1, by omega⟩).1 := by
      simp only [π, Equiv.ofBijective_apply, f, hj0, hjd, ↓reduceDIte]
    have hmi : H.Adj v0 (π i) := by
      rw [hπi]; have hm := (eN ⟨i.val - 1, by omega⟩).2
      simp only [N, SimpleGraph.mem_neighborFinset] at hm; exact hm
    have hmj : H.Adj v0 (π j) := by
      rw [hπj]; have hm := (eN ⟨j.val - 1, by omega⟩).2
      simp only [N, SimpleGraph.mem_neighborFinset] at hm; exact hm
    exact htf {v0, π i, π j} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hmi, hmj, hadj⟩)

private lemma rmask_extract9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 : Nat)
    (h0 : c0 ≤ 1) (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1) (h4 : c4 ≤ 1)
    (h5 : c5 ≤ 1) (h6 : c6 ≤ 1) (h7 : c7 ≤ 1) (h8 : c8 ≤ 1) :
    let m := c0 + 2 * c1 + 4 * c2 + 8 * c3 + 16 * c4 + 32 * c5 + 64 * c6 + 128 * c7 + 256 * c8
    (m / 1) % 2 = c0 ∧ (m / 2) % 2 = c1 ∧ (m / 4) % 2 = c2 ∧ (m / 8) % 2 = c3 ∧
    (m / 16) % 2 = c4 ∧ (m / 32) % 2 = c5 ∧ (m / 64) % 2 = c6 ∧ (m / 128) % 2 = c7 ∧
    (m / 256) % 2 = c8 := by
  intro m; dsimp only [m]; omega

private lemma ite_beq_one_add (c acc w : Nat) (hc : c ≤ 1) :
    (if (c == 1) = true then acc + w else acc) = acc + w * c := by
  by_cases h : c = 1
  · subst h; simp
  · have h0 : c = 0 := by omega
    subst h0; simp

theorem exists_basis38_iso (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (htf : H.CliqueFree 3) :
    ∃ (h : Fin 38) (σ : Equiv.Perm (Fin 6)),
      ∀ i j : Fin 6, maskAdj (adjMask6 H) i.val j.val = maskAdj (basisMask h) (σ i).val (σ j).val := by
  classical
  obtain ⟨π, d0, hdeg, h0adj, hind⟩ := exists_maxDeg_normalForm H htf
  set d : Nat := d0.val with hd_eq
  have hd_lt : d < 6 := d0.isLt
  let H' : SimpleGraph (Fin 6) := H.comap π
  have htf' : H'.CliqueFree 3 := cliqueFree_comap_equiv H π htf
  let eb' (i j : Fin 6) : Nat := if H'.Adj i j then 1 else 0
  have heb' : ∀ i j : Fin 6, eb' i j ≤ 1 := fun _ _ => by dsimp [eb']; split_ifs <;> omega
  let rmaskOf (k : Nat) : Nat := ((remPairsOf k).zipIdx).foldl (fun acc ⟨(i, j), b⟩ =>
    if hi : i < 6 then if hj : j < 6 then
      acc + pow2_15 b * eb' ⟨i, hi⟩ ⟨j, hj⟩
    else acc else acc) 0
  have hrmask_lt : rmaskOf d < 2 ^ (remPairsOf d).length := by
    have := heb' 1 3; have := heb' 1 4; have := heb' 1 5; have := heb' 2 3
    have := heb' 2 4; have := heb' 2 5; have := heb' 3 4; have := heb' 3 5; have := heb' 4 5
    interval_cases d
    · change 0 < 1; omega
    · change 0 + 1 * eb' 2 3 + 2 * eb' 2 4 + 4 * eb' 2 5 + 8 * eb' 3 4 + 16 * eb' 3 5 + 32 * eb' 4 5 < 64; omega
    · change 0 + 1 * eb' 1 3 + 2 * eb' 1 4 + 4 * eb' 1 5 + 8 * eb' 2 3 + 16 * eb' 2 4 + 32 * eb' 2 5 + 64 * eb' 3 4 + 128 * eb' 3 5 + 256 * eb' 4 5 < 512; omega
    · change 0 + 1 * eb' 1 4 + 2 * eb' 1 5 + 4 * eb' 2 4 + 8 * eb' 2 5 + 16 * eb' 3 4 + 32 * eb' 3 5 + 64 * eb' 4 5 < 128; omega
    · change 0 + 1 * eb' 1 5 + 2 * eb' 2 5 + 4 * eb' 3 5 + 8 * eb' 4 5 < 16; omega
    · change 0 < 1; omega
  have hnorm_eq_adjMask : normMask d (rmaskOf d) = adjMask6 H' := by
    have hd1_no : d = 1 → ∀ k : Fin 6, 2 ≤ k.val → ¬ H'.Adj 1 k := by
      intro hd1 k hk hadj
      have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by omega)
      have h10 : H'.Adj 1 0 := h01.symm
      have h2 : 2 ≤ H'.degree 1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hsub : ({0, k} : Finset (Fin 6)) ⊆ H'.neighborFinset 1 := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, h10, hadj]
        have hne : (0 : Fin 6) ≠ k := fun h => by subst h; omega
        calc 2 = ({0, k} : Finset (Fin 6)).card := (Finset.card_pair hne).symm
          _ ≤ (H'.neighborFinset 1).card := Finset.card_le_card hsub
      have h1le : H'.degree 1 ≤ d := hdeg 1
      omega
    have hd0_no : d = 0 → ∀ a b : Fin 6, ¬ H'.Adj a b := by
      intro hd0 a b hadj
      have hpos : 1 ≤ H'.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, by simp [SimpleGraph.mem_neighborFinset, hadj]⟩
      have hale : H'.degree a ≤ d := hdeg a
      omega
    have heb_eq : ∀ i j : Fin 6, (if H'.Adj i j then (1 : Nat) else 0) = eb' i j := fun _ _ => rfl
    interval_cases d
    · have hno := hd0_no rfl
      simp [normMask, rmaskOf, remPairsOf, adjMask6, hno]
    · have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by decide)
      have h02 : ¬ H'.Adj 0 2 := fun h => by have := (h0adj 2 (by decide)).mp h; omega
      have h03 : ¬ H'.Adj 0 3 := fun h => by have := (h0adj 3 (by decide)).mp h; omega
      have h04 : ¬ H'.Adj 0 4 := fun h => by have := (h0adj 4 (by decide)).mp h; omega
      have h05 : ¬ H'.Adj 0 5 := fun h => by have := (h0adj 5 (by decide)).mp h; omega
      have h12 : ¬ H'.Adj 1 2 := hd1_no rfl 2 (by decide)
      have h13 : ¬ H'.Adj 1 3 := hd1_no rfl 3 (by decide)
      have h14 : ¬ H'.Adj 1 4 := hd1_no rfl 4 (by decide)
      have h15 : ¬ H'.Adj 1 5 := hd1_no rfl 5 (by decide)
      have hrm : rmaskOf 1 = eb' 2 3 + 2 * eb' 2 4 + 4 * eb' 2 5 + 8 * eb' 3 4 + 16 * eb' 3 5 + 32 * eb' 4 5 + 64 * 0 + 128 * 0 + 256 * 0 := by
        change 0 + 1 * eb' 2 3 + 2 * eb' 2 4 + 4 * eb' 2 5 + 8 * eb' 3 4 + 16 * eb' 3 5 + 32 * eb' 4 5 = _
        ring
      have hb := rmask_extract9 (eb' 2 3) (eb' 2 4) (eb' 2 5) (eb' 3 4) (eb' 3 5) (eb' 4 5) 0 0 0
        (heb' 2 3) (heb' 2 4) (heb' 2 5) (heb' 3 4) (heb' 3 5) (heb' 4 5) (by omega) (by omega) (by omega)
      rw [← hrm] at hb
      simp only [normMask, remPairsOf, List.zipIdx, List.foldl_cons, List.foldl_nil, pairBit6, pow2_15,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1]
      rw [ite_beq_one_add _ _ _ (heb' 2 3), ite_beq_one_add _ _ _ (heb' 2 4), ite_beq_one_add _ _ _ (heb' 2 5),
          ite_beq_one_add _ _ _ (heb' 3 4), ite_beq_one_add _ _ _ (heb' 3 5), ite_beq_one_add _ _ _ (heb' 4 5)]
      unfold adjMask6; simp only [h01, h02, h03, h04, h05, h12, h13, h14, h15, ↓reduceIte, heb_eq]; norm_num
    · have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by decide)
      have h02 : H'.Adj 0 2 := (h0adj 2 (by decide)).mpr (by decide)
      have h03 : ¬ H'.Adj 0 3 := fun h => by have := (h0adj 3 (by decide)).mp h; omega
      have h04 : ¬ H'.Adj 0 4 := fun h => by have := (h0adj 4 (by decide)).mp h; omega
      have h05 : ¬ H'.Adj 0 5 := fun h => by have := (h0adj 5 (by decide)).mp h; omega
      have h12 : ¬ H'.Adj 1 2 := hind 1 2 (by decide) (by decide) (by decide) (by decide)
      have hrm : rmaskOf 2 = eb' 1 3 + 2 * eb' 1 4 + 4 * eb' 1 5 + 8 * eb' 2 3 + 16 * eb' 2 4 + 32 * eb' 2 5 + 64 * eb' 3 4 + 128 * eb' 3 5 + 256 * eb' 4 5 := by
        change 0 + 1 * eb' 1 3 + 2 * eb' 1 4 + 4 * eb' 1 5 + 8 * eb' 2 3 + 16 * eb' 2 4 + 32 * eb' 2 5 + 64 * eb' 3 4 + 128 * eb' 3 5 + 256 * eb' 4 5 = _
        ring
      have hb := rmask_extract9 (eb' 1 3) (eb' 1 4) (eb' 1 5) (eb' 2 3) (eb' 2 4) (eb' 2 5) (eb' 3 4) (eb' 3 5) (eb' 4 5)
        (heb' 1 3) (heb' 1 4) (heb' 1 5) (heb' 2 3) (heb' 2 4) (heb' 2 5) (heb' 3 4) (heb' 3 5) (heb' 4 5)
      rw [← hrm] at hb
      simp only [normMask, remPairsOf, List.zipIdx, List.foldl_cons, List.foldl_nil, pairBit6, pow2_15,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2]
      rw [ite_beq_one_add _ _ _ (heb' 1 3), ite_beq_one_add _ _ _ (heb' 1 4), ite_beq_one_add _ _ _ (heb' 1 5),
          ite_beq_one_add _ _ _ (heb' 2 3), ite_beq_one_add _ _ _ (heb' 2 4), ite_beq_one_add _ _ _ (heb' 2 5),
          ite_beq_one_add _ _ _ (heb' 3 4), ite_beq_one_add _ _ _ (heb' 3 5), ite_beq_one_add _ _ _ (heb' 4 5)]
      unfold adjMask6; simp only [h01, h02, h03, h04, h05, h12, ↓reduceIte, heb_eq]; norm_num
    · have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by decide)
      have h02 : H'.Adj 0 2 := (h0adj 2 (by decide)).mpr (by decide)
      have h03 : H'.Adj 0 3 := (h0adj 3 (by decide)).mpr (by decide)
      have h04 : ¬ H'.Adj 0 4 := fun h => by have := (h0adj 4 (by decide)).mp h; omega
      have h05 : ¬ H'.Adj 0 5 := fun h => by have := (h0adj 5 (by decide)).mp h; omega
      have h12 : ¬ H'.Adj 1 2 := hind 1 2 (by decide) (by decide) (by decide) (by decide)
      have h13 : ¬ H'.Adj 1 3 := hind 1 3 (by decide) (by decide) (by decide) (by decide)
      have h23 : ¬ H'.Adj 2 3 := hind 2 3 (by decide) (by decide) (by decide) (by decide)
      have hrm : rmaskOf 3 = eb' 1 4 + 2 * eb' 1 5 + 4 * eb' 2 4 + 8 * eb' 2 5 + 16 * eb' 3 4 + 32 * eb' 3 5 + 64 * eb' 4 5 + 128 * 0 + 256 * 0 := by
        change 0 + 1 * eb' 1 4 + 2 * eb' 1 5 + 4 * eb' 2 4 + 8 * eb' 2 5 + 16 * eb' 3 4 + 32 * eb' 3 5 + 64 * eb' 4 5 = _
        ring
      have hb := rmask_extract9 (eb' 1 4) (eb' 1 5) (eb' 2 4) (eb' 2 5) (eb' 3 4) (eb' 3 5) (eb' 4 5) 0 0
        (heb' 1 4) (heb' 1 5) (heb' 2 4) (heb' 2 5) (heb' 3 4) (heb' 3 5) (heb' 4 5) (by omega) (by omega)
      rw [← hrm] at hb
      simp only [normMask, remPairsOf, List.zipIdx, List.foldl_cons, List.foldl_nil, pairBit6, pow2_15,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1]
      rw [ite_beq_one_add _ _ _ (heb' 1 4), ite_beq_one_add _ _ _ (heb' 1 5), ite_beq_one_add _ _ _ (heb' 2 4),
          ite_beq_one_add _ _ _ (heb' 2 5), ite_beq_one_add _ _ _ (heb' 3 4), ite_beq_one_add _ _ _ (heb' 3 5),
          ite_beq_one_add _ _ _ (heb' 4 5)]
      unfold adjMask6; simp only [h01, h02, h03, h04, h05, h12, h13, h23, ↓reduceIte, heb_eq]; norm_num
    · have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by decide)
      have h02 : H'.Adj 0 2 := (h0adj 2 (by decide)).mpr (by decide)
      have h03 : H'.Adj 0 3 := (h0adj 3 (by decide)).mpr (by decide)
      have h04 : H'.Adj 0 4 := (h0adj 4 (by decide)).mpr (by decide)
      have h05 : ¬ H'.Adj 0 5 := fun h => by have := (h0adj 5 (by decide)).mp h; omega
      have h12 : ¬ H'.Adj 1 2 := hind 1 2 (by decide) (by decide) (by decide) (by decide)
      have h13 : ¬ H'.Adj 1 3 := hind 1 3 (by decide) (by decide) (by decide) (by decide)
      have h14 : ¬ H'.Adj 1 4 := hind 1 4 (by decide) (by decide) (by decide) (by decide)
      have h23 : ¬ H'.Adj 2 3 := hind 2 3 (by decide) (by decide) (by decide) (by decide)
      have h24 : ¬ H'.Adj 2 4 := hind 2 4 (by decide) (by decide) (by decide) (by decide)
      have h34 : ¬ H'.Adj 3 4 := hind 3 4 (by decide) (by decide) (by decide) (by decide)
      have hrm : rmaskOf 4 = eb' 1 5 + 2 * eb' 2 5 + 4 * eb' 3 5 + 8 * eb' 4 5 + 16 * 0 + 32 * 0 + 64 * 0 + 128 * 0 + 256 * 0 := by
        change 0 + 1 * eb' 1 5 + 2 * eb' 2 5 + 4 * eb' 3 5 + 8 * eb' 4 5 = _
        ring
      have hb := rmask_extract9 (eb' 1 5) (eb' 2 5) (eb' 3 5) (eb' 4 5) 0 0 0 0 0
        (heb' 1 5) (heb' 2 5) (heb' 3 5) (heb' 4 5) (by omega) (by omega) (by omega) (by omega) (by omega)
      rw [← hrm] at hb
      simp only [normMask, remPairsOf, List.zipIdx, List.foldl_cons, List.foldl_nil, pairBit6, pow2_15,
        hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1]
      rw [ite_beq_one_add _ _ _ (heb' 1 5), ite_beq_one_add _ _ _ (heb' 2 5),
          ite_beq_one_add _ _ _ (heb' 3 5), ite_beq_one_add _ _ _ (heb' 4 5)]
      unfold adjMask6; simp only [h01, h02, h03, h04, h05, h12, h13, h14, h23, h24, h34, ↓reduceIte, heb_eq]; norm_num
    · have h01 : H'.Adj 0 1 := (h0adj 1 (by decide)).mpr (by decide)
      have h02 : H'.Adj 0 2 := (h0adj 2 (by decide)).mpr (by decide)
      have h03 : H'.Adj 0 3 := (h0adj 3 (by decide)).mpr (by decide)
      have h04 : H'.Adj 0 4 := (h0adj 4 (by decide)).mpr (by decide)
      have h05 : H'.Adj 0 5 := (h0adj 5 (by decide)).mpr (by decide)
      have h12 : ¬ H'.Adj 1 2 := hind 1 2 (by decide) (by decide) (by decide) (by decide)
      have h13 : ¬ H'.Adj 1 3 := hind 1 3 (by decide) (by decide) (by decide) (by decide)
      have h14 : ¬ H'.Adj 1 4 := hind 1 4 (by decide) (by decide) (by decide) (by decide)
      have h15 : ¬ H'.Adj 1 5 := hind 1 5 (by decide) (by decide) (by decide) (by decide)
      have h23 : ¬ H'.Adj 2 3 := hind 2 3 (by decide) (by decide) (by decide) (by decide)
      have h24 : ¬ H'.Adj 2 4 := hind 2 4 (by decide) (by decide) (by decide) (by decide)
      have h25 : ¬ H'.Adj 2 5 := hind 2 5 (by decide) (by decide) (by decide) (by decide)
      have h34 : ¬ H'.Adj 3 4 := hind 3 4 (by decide) (by decide) (by decide) (by decide)
      have h35 : ¬ H'.Adj 3 5 := hind 3 5 (by decide) (by decide) (by decide) (by decide)
      have h45 : ¬ H'.Adj 4 5 := hind 4 5 (by decide) (by decide) (by decide) (by decide)
      simp [normMask, rmaskOf, remPairsOf, adjMask6, h01, h02, h03, h04, h05,
        h12, h13, h14, h15, h23, h24, h25, h34, h35, h45]
  let rmask : Nat := rmaskOf d
  have hnorm_eq : ∀ i j : Fin 6, maskAdj (normMask d rmask) i.val j.val = decide (H'.Adj i j) := by
    intro i j; rw [show normMask d rmask = adjMask6 H' from hnorm_eq_adjMask, maskAdj_adjMask6]
  let m := normMask d rmask
  have hmTF : maskIsTF m = true := by
    unfold maskIsTF
    rw [List.all_eq_true]; intro i hi
    rw [List.all_eq_true]; intro j hj
    have hi6 : i < 6 := List.mem_range.mp hi
    have hj6 : j < 6 := List.mem_range.mp hj
    by_cases hcond : i < j ∧ maskAdj m i j = true
    · simp only [decide_eq_true hcond.1, hcond.2, Bool.and_self, ↓reduceIte, List.all_eq_true]
      intro k hk
      have hk6 : k < 6 := List.mem_range.mp hk
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_contra hnot; push Not at hnot
      have hik_b : maskAdj m i k = true := Bool.eq_true_of_not_eq_false hnot.1.2
      have hjk_b : maskAdj m j k = true := Bool.eq_true_of_not_eq_false hnot.2
      have hij : H'.Adj ⟨i, hi6⟩ ⟨j, hj6⟩ := of_decide_eq_true (hnorm_eq ⟨i, hi6⟩ ⟨j, hj6⟩ ▸ hcond.2)
      have hik : H'.Adj ⟨i, hi6⟩ ⟨k, hk6⟩ := of_decide_eq_true (hnorm_eq ⟨i, hi6⟩ ⟨k, hk6⟩ ▸ hik_b)
      have hjk : H'.Adj ⟨j, hj6⟩ ⟨k, hk6⟩ := of_decide_eq_true (hnorm_eq ⟨j, hj6⟩ ⟨k, hk6⟩ ▸ hjk_b)
      exact htf' {⟨i, hi6⟩, ⟨j, hj6⟩, ⟨k, hk6⟩} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hij, hik, hjk⟩)
    · have hf : (decide (i < j) && maskAdj m i j) = false := by
        by_cases hij : i < j
        · have hmij : maskAdj m i j = false := Bool.eq_false_iff.mpr fun h => hcond ⟨hij, h⟩
          simp [hij, hmij]
        · simp [hij]
      rw [hf]; simp
  have hmDeg : (List.range 6).all (fun v => decide (maskDeg m v ≤ d)) = true := by
    rw [List.all_eq_true]; intro v hv
    have hv6 : v < 6 := List.mem_range.mp hv
    rw [decide_eq_true_eq]
    have heq : maskDeg m v = H'.degree ⟨v, hv6⟩ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      unfold maskDeg
      rw [show m = adjMask6 H' from hnorm_eq_adjMask]
      have hb (k : Fin 6) : maskEdgeBit (adjMask6 H') v k.val = if H'.Adj ⟨v, hv6⟩ k then 1 else 0 :=
        maskEdgeBit_adjMask6 H' ⟨v, hv6⟩ k
      have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2
      have hb3 := hb 3; have hb4 := hb 4; have hb5 := hb 5
      change maskEdgeBit (adjMask6 H') v (0 : Fin 6).val + maskEdgeBit (adjMask6 H') v (1 : Fin 6).val +
        maskEdgeBit (adjMask6 H') v (2 : Fin 6).val + maskEdgeBit (adjMask6 H') v (3 : Fin 6).val +
        maskEdgeBit (adjMask6 H') v (4 : Fin 6).val + maskEdgeBit (adjMask6 H') v (5 : Fin 6).val = _
      rw [hb0, hb1, hb2, hb3, hb4, hb5]
      rw [Finset.card_eq_sum_ones]
      have hfilt : H'.neighborFinset ⟨v, hv6⟩ =
          Finset.univ.filter (fun u : Fin 6 => H'.Adj ⟨v, hv6⟩ u) := by
        ext u; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, Finset.sum_filter, Fin.sum_univ_six]
    rw [heq]; exact hdeg ⟨v, hv6⟩
  have hchk : checkNormEntry d rmask = true := by
    change checkNormEntry d (rmaskOf d) = true
    interval_cases d
    · exact checkNormPow2_spec 0 0 0 checkNorm_d0 (rmaskOf 0) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
    · exact checkNormPow2_spec 1 0 6 checkNorm_d1 (rmaskOf 1) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
    · exact checkNormPow2_spec 2 0 9 checkNorm_d2 (rmaskOf 2) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
    · exact checkNormPow2_spec 3 0 7 checkNorm_d3 (rmaskOf 3) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
    · exact checkNormPow2_spec 4 0 4 checkNorm_d4 (rmaskOf 4) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
    · exact checkNormPow2_spec 5 0 0 checkNorm_d5 (rmaskOf 5) (Nat.zero_le _) (by simpa [remPairsOf] using hrmask_lt)
  unfold checkNormEntry at hchk
  have hcond : (maskIsTF m && (List.range 6).all (fun v => decide (maskDeg m v ≤ d))) = true := by
    rw [hmTF, hmDeg]; rfl
  simp only [m] at hcond
  simp only [hcond, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hh38, hperm⟩, hadj_eq⟩
  let entry := normLookup d rmask
  let h : Fin 38 := ⟨entry / 46656, hh38⟩
  let pcode := entry % 46656
  have hsurj : Function.Surjective (decodePerm pcode) := by
    intro y
    unfold isPermCode at hperm
    have hy := List.all_eq_true.mp hperm y.val (List.mem_range.mpr y.isLt)
    rcases List.any_eq_true.mp hy with ⟨x, hx, hxy⟩
    refine ⟨⟨x, List.mem_range.mp hx⟩, Fin.ext ?_⟩
    simpa [decodePerm] using hxy
  let pEquiv : Equiv.Perm (Fin 6) := Equiv.ofBijective (decodePerm pcode)
    (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨h, π.symm.trans pEquiv, ?_⟩
  intro i j
  rw [maskAdj_adjMask6 H i j]
  have h1 : H.Adj i j ↔ H'.Adj (π.symm i) (π.symm j) := by simp [H', SimpleGraph.comap_adj]
  rw [show decide (H.Adj i j) = decide (H'.Adj (π.symm i) (π.symm j)) from by simp [h1]]
  rw [← hnorm_eq (π.symm i) (π.symm j)]
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp hadj_eq (π.symm i).val (List.mem_range.mpr (π.symm i).isLt))
    (π.symm j).val (List.mem_range.mpr (π.symm j).isLt)
  simpa [basisMask, h, pEquiv, decodePerm, entry, pcode] using h2

/- ## Section 5: Generic SOS / Weighted-SOS / Linear Nonnegativity & 6-Tuple Edge Count -/

theorem factor_sos_nonneg {R E : Type*} [Fintype R] [Fintype E]
    (cond : R → Prop) [DecidablePred cond] (w : R → E → Int) :
    (0 : Int) ≤ ∑ p : R × E × E, if cond p.1 then w p.1 p.2.1 * w p.1 p.2.2 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hc : cond r
  · simp only [hc, ↓reduceIte]
    have hsq : (∑ e₁ : E, ∑ e₂ : E, w r e₁ * w r e₂) = (∑ e : E, w r e) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => by rw [Finset.mul_sum]
    rw [hsq]; exact sq_nonneg _
  · simp [hc]

theorem weighted_factor_sos_nonneg {V R E : Type*} [Fintype V] [Fintype R] [Fintype E]
    (cond : R → Prop) [DecidablePred cond]
    (W : R → V → Int) (hW : ∀ r, cond r → (0 : Int) ≤ ∑ u : V, W r u)
    (w : R → E → Int) :
    (0 : Int) ≤ ∑ p : R × V × E × E,
      if cond p.1 then W p.1 p.2.1 * (w p.1 p.2.2.1 * w p.1 p.2.2.2) else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  by_cases hc : cond r
  · simp only [hc, ↓reduceIte]
    have hinner : ∀ u : V, (∑ e₁ : E, ∑ e₂ : E, W r u * (w r e₁ * w r e₂)) =
        W r u * (∑ e : E, w r e) ^ 2 := by
      intro u
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => by rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul]
    exact mul_nonneg (hW r hc) (sq_nonneg _)
  · simp [hc]

theorem weighted_lin_nonneg {V R E : Type*} [Fintype V] [Fintype R] [Fintype E]
    (cond : R → Prop) [DecidablePred cond]
    (W : R → V → Int) (hW : ∀ r, cond r → (0 : Int) ≤ ∑ u : V, W r u)
    (lam : R → E → Int) (hlam : ∀ r e, (0 : Int) ≤ lam r e) :
    (0 : Int) ≤ ∑ p : R × V × E, if cond p.1 then W p.1 p.2.1 * lam p.1 p.2.2 else 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun r _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hc : cond r
  · simp only [hc, ↓reduceIte]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_nonneg (hW r hc) (Finset.sum_nonneg fun e _ => hlam r e)
  · simp [hc]

/-- Exact with-replacement 6-tuple edge-count identity:
    `∑ z : Fin 6 → V, e(G.comap z) = 15 * |V|^4 * (2 * e(G))`. -/
theorem sum_maskEdgeCount_comap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ z : Fin 6 → V, (maskEdgeCount (adjMask6 (G.comap z)) : ℚ)) =
      15 * (Fintype.card V : ℚ) ^ 4 * (2 * (G.edgeSet.ncard : ℚ)) := by
  simp_rw [maskEdgeCount_adjMask6, SimpleGraph.comap_adj]
  rw [Finset.sum_comm]
  have hswap :
      (∑ i : Fin 6, ∑ z : Fin 6 → V, ∑ j : Fin 6, if i < j ∧ G.Adj (z i) (z j) then (1 : ℚ) else 0) =
      ∑ i : Fin 6, ∑ j : Fin 6, ∑ z : Fin 6 → V, if i < j ∧ G.Adj (z i) (z j) then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap]
  have hpair : ∀ i j : Fin 6, i < j →
      (∑ z : Fin 6 → V, if G.Adj (z i) (z j) then (1 : ℚ) else 0) =
        (Fintype.card V : ℚ) ^ 4 * (2 * (G.edgeSet.ncard : ℚ)) := by
    intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    let R : Finset (Fin 6) := (Finset.univ.erase i).erase j
    have hRcard : R.card = 4 := by
      have hj : j ∈ (Finset.univ : Finset (Fin 6)).erase i := mem_erase.mpr ⟨hne.symm, mem_univ j⟩
      rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
    let eqv : (V × V × (R → V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨u, v, rest⟩ k =>
          if hk1 : k = i then u
          else if hk2 : k = j then v
          else rest ⟨k, mem_erase.mpr ⟨hk2, mem_erase.mpr ⟨hk1, mem_univ k⟩⟩⟩
        invFun := fun z => (z i, z j, fun k => z k.1)
        left_inv := fun ⟨u, v, rest⟩ => by
          ext
          · simp
          · simp [hne.symm]
          · rename_i k
            have hk := k.2
            have hkj : k.1 ≠ j := (mem_erase.mp hk).1
            have hki : k.1 ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
            simp [hki, hkj]
        right_inv := fun z => by
          ext k
          by_cases hk1 : k = i
          · subst hk1; simp
          · by_cases hk2 : k = j
            · subst hk2; simp [hk1]
            · simp [hk1, hk2] }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    have hconst : ∀ u v : V,
        (∑ _rest : R → V, if G.Adj (eqv (u, v, _rest) i) (eqv (u, v, _rest) j) then (1 : ℚ) else 0) =
        (Fintype.card V : ℚ) ^ 4 * (if G.Adj u v then (1 : ℚ) else 0) := by
      intro u v
      have hval : ∀ rest : R → V, eqv (u, v, rest) i = u ∧ eqv (u, v, rest) j = v :=
        fun rest => by simp [eqv, hne.symm]
      simp_rw [fun rest => (hval rest).1, fun rest => (hval rest).2]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hRcard, nsmul_eq_mul]
      push_cast; ring
    simp_rw [hconst, ← Finset.mul_sum]
    have hdir : (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℚ) else 0) = 2 * (G.edgeSet.ncard : ℚ) := by
      have h2 := two_mul_edgeSet_ncard G
      have h2q : (2 : ℚ) * (G.edgeSet.ncard : ℚ) = (dirEdges G Finset.univ : ℚ) := by exact_mod_cast h2
      rw [h2q]; unfold dirEdges; push_cast
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter, Nat.cast_sum]; simp
    rw [hdir]
  have hcond : ∀ i j : Fin 6,
      (∑ z : Fin 6 → V, if i < j ∧ G.Adj (z i) (z j) then (1 : ℚ) else 0) =
      if i < j then (Fintype.card V : ℚ) ^ 4 * (2 * (G.edgeSet.ncard : ℚ)) else 0 := by
    intro i j; by_cases hij : i < j
    · simp only [hij, true_and, ↓reduceIte]; exact hpair i j hij
    · simp [hij]
  simp_rw [hcond]
  have hcnt15_nat : (∑ i : Fin 6, ∑ j : Fin 6, if i < j then (1 : ℕ) else 0) = 15 := by decide
  have hcnt15 : (∑ i : Fin 6, ∑ j : Fin 6, if i < j then (1 : ℚ) else 0) = 15 := by
    have : ((∑ i : Fin 6, ∑ j : Fin 6, if i < j then (1 : ℕ) else 0 : ℕ) : ℚ) = 15 := by
      exact_mod_cast hcnt15_nat
    simpa [Nat.cast_sum] using this
  have hfac : (∑ i : Fin 6, ∑ j : Fin 6,
      if i < j then (Fintype.card V : ℚ) ^ 4 * (2 * (G.edgeSet.ncard : ℚ)) else 0) =
      (∑ i : Fin 6, ∑ j : Fin 6, if i < j then (1 : ℚ) else 0) *
        ((Fintype.card V : ℚ) ^ 4 * (2 * (G.edgeSet.ncard : ℚ))) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hfac, hcnt15]; ring

end E128Fin6Engine


/-
# End-to-End Kernel-Verified Flag-SDP Proof: Case B ∧ Δ ≤ 2/5 → e(G)/n² ≤ 171/1000

Verified from an exact integer factor-PSD certificate.
Proves the EXACT finite-`n` theorem (ZERO `O(1/n)` overlap error, ALL `n : ℕ`)
plugged directly into `E128Fin6Engine` + `E128FlagBridge` + `E128Core`.
-/

namespace E128CaseB

open Finset E128Core E128FlagBridge E128Fin6Engine

/- ## Section 1: Compressed Exact Rational Certificate (8 PSD Blocks, Total Rank 14) -/

private def w_SOS_0_3_r0 : Nat → Int
  | 0 => -4652
  | 1 => -1379
  | 2 => 5281
  | _ => 0

private def w_SOS_2_0_4_r0 : Nat → Int
  | 1 => 7285
  | 3 => -22540
  | 4 => -7285
  | 7 => 4836
  | 12 => 22540
  | 13 => -4836
  | 17 => 10428
  | 20 => -10428
  | _ => 0

private def w_SOS_2_0_4_r1 : Nat → Int
  | 0 => 74
  | 1 => 9062
  | 3 => -362
  | 4 => 9062
  | 5 => 14698
  | 6 => -12137
  | 7 => 16150
  | 12 => -362
  | 13 => 16150
  | 15 => 32641
  | 16 => -5482
  | 17 => -237
  | 20 => -237
  | 21 => -23876
  | 22 => -43934
  | _ => 0

private def w_SOS_2_1_4_r0 : Nat → Int
  | 0 => -147
  | 1 => 20
  | 3 => 20
  | 4 => 20
  | 6 => -89
  | 12 => 20
  | 16 => 119
  | 17 => 94
  | 20 => 94
  | 22 => -38
  | _ => 0

private def w_SOS_2_1_4_r1 : Nat → Int
  | 0 => -5851
  | 1 => 11114
  | 3 => 9888
  | 4 => 11114
  | 6 => 3145
  | 12 => 9888
  | 16 => -5718
  | 17 => -7904
  | 20 => -7904
  | 22 => -20068
  | _ => 0

private def w_SOS_2_1_4_r2 : Nat → Int
  | 1 => -17662
  | 3 => 27410
  | 4 => 17662
  | 12 => -27410
  | 17 => -16300
  | 20 => 16300
  | _ => 0

private def w_SOS_4_1_5_r0 : Nat → Int
  | 2 => -9566
  | 3 => -3969
  | 4 => 9566
  | 5 => 3969
  | 10 => -3969
  | 12 => 3969
  | _ => 0

private def w_SOS_4_1_5_r1 : Nat → Int
  | 1 => 11438
  | 3 => -5199
  | 5 => -5199
  | 7 => 3398
  | 8 => -11438
  | 10 => 5199
  | 12 => 5199
  | 14 => -3398
  | _ => 0

private def w_SOS_4_4_5_r0 : Nat → Int
  | 2 => 21139
  | 8 => -21139
  | _ => 0

private def w_SOS_4_4_5_r1 : Nat → Int
  | 1 => 21139
  | 4 => -21139
  | _ => 0

private def w_SOS_4_5_5_r0 : Nat → Int
  | 1 => 33438
  | 2 => -34607
  | 3 => -28384
  | 4 => -34607
  | 6 => -9873
  | 8 => 33438
  | 12 => -28384
  | _ => 0

private def w_SOS_4_5_5_r1 : Nat → Int
  | 1 => -43520
  | 2 => -50046
  | 3 => -50977
  | 4 => 50046
  | 8 => 43520
  | 12 => 50977
  | _ => 0

private def w_Q_cb_r0 : Nat → Int
  | 1 => -12418
  | 2 => 12418
  | _ => 0

private def w_Q_deg_r0 : Nat → Int
  | 0 => 5583
  | 1 => 14065
  | 3 => -50682
  | 4 => -15019
  | 5 => 2344
  | _ => 0

private def lam_cb_pat : Nat → Int
  | 7 => 2
  | 35 => 155436
  | 39 => 3
  | 49 => 155436
  | 56 => 2
  | 60 => 3
  | 130 => 9432
  | 144 => 9432
  | 148 => 4590
  | 162 => 4590
  | 163 => 454926
  | 177 => 454926
  | 179 => 1035210
  | 198 => 12048
  | 240 => 12048
  | 241 => 768102
  | 404 => 97548
  | 418 => 97548
  | 419 => 768102
  | _ => 0

private def lam_deg_pat : Nat → Int
  | 126 => 536416
  | 300 => 289488
  | _ => 0

private def key03 (e01 e02 e12 : Nat) : Nat := e01 + e02 + e12

private def key22 (e02 e03 e12 e13 e23 : Nat) : Nat :=
  let a := e02 + 2 * e03 + 4 * e12 + 8 * e13 + 16 * e23
  let b := e03 + 2 * e02 + 4 * e13 + 8 * e12 + 16 * e23
  if a ≤ b then a else b

private def key12 (e01 e02 e12 : Nat) : Nat :=
  let a := e01 + 2 * e02 + 4 * e12
  let b := e02 + 2 * e01 + 4 * e12
  if a ≤ b then a else b

private def rawTotalInt (m p0 p1 p2 p3 p4 p5 : Nat) : Int :=
  let e01 := maskEdgeBit m p0 p1
  let e02 := maskEdgeBit m p0 p2
  let e03 := maskEdgeBit m p0 p3
  let e04 := maskEdgeBit m p0 p4
  let e05 := maskEdgeBit m p0 p5
  let e12 := maskEdgeBit m p1 p2
  let e13 := maskEdgeBit m p1 p3
  let e14 := maskEdgeBit m p1 p4
  let e15 := maskEdgeBit m p1 p5
  let e23 := maskEdgeBit m p2 p3
  let e24 := maskEdgeBit m p2 p4
  let e25 := maskEdgeBit m p2 p5
  let e34 := maskEdgeBit m p3 p4
  let e35 := maskEdgeBit m p3 p5
  let e45 := maskEdgeBit m p4 p5
  let t03 : Int := 10 * (w_SOS_0_3_r0 (key03 e01 e02 e12) * w_SOS_0_3_r0 (key03 e34 e35 e45))
  let k22_1 := key22 e02 e03 e12 e13 e23
  let k22_2 := key22 e04 e05 e14 e15 e45
  let t2 : Int :=
    if e01 == 0 then
      let wcb : Int := if e02 == 1 || e12 == 1 then -1 else 1
      let mcb := e03 + 2 * e04 + 4 * e05 + 8 * e13 + 16 * e14 + 32 * e15 + 64 * e34 + 128 * e35 + 256 * e45
      10 * (w_SOS_2_0_4_r0 (k22_1) * w_SOS_2_0_4_r0 (k22_2) + w_SOS_2_0_4_r1 (k22_1) * w_SOS_2_0_4_r1 (k22_2)) +
      5 * wcb * (w_Q_cb_r0 (e03 + 2 * e13) * w_Q_cb_r0 (e04 + 2 * e14)) +
      50000 * wcb * lam_cb_pat mcb
    else
      10 * (w_SOS_2_1_4_r0 (k22_1) * w_SOS_2_1_4_r0 (k22_2) + w_SOS_2_1_4_r1 (k22_1) * w_SOS_2_1_4_r1 (k22_2) + w_SOS_2_1_4_r2 (k22_1) * w_SOS_2_1_4_r2 (k22_2))
  let r4 := e01 + 2 * e02 + 4 * e03 + 8 * e12 + 16 * e13 + 32 * e23
  let c4_1 := e04 + 2 * e14 + 4 * e24 + 8 * e34
  let c4_2 := e05 + 2 * e15 + 4 * e25 + 8 * e35
  let t4 : Int := 10 * ((if r4 == 4 then w_SOS_4_1_5_r0 (c4_1) * w_SOS_4_1_5_r0 (c4_2) + w_SOS_4_1_5_r1 (c4_1) * w_SOS_4_1_5_r1 (c4_2) else 0) + (if r4 == 18 then w_SOS_4_4_5_r0 (c4_1) * w_SOS_4_4_5_r0 (c4_2) + w_SOS_4_4_5_r1 (c4_1) * w_SOS_4_4_5_r1 (c4_2) else 0) + (if r4 == 22 then w_SOS_4_5_5_r0 (c4_1) * w_SOS_4_5_5_r0 (c4_2) + w_SOS_4_5_5_r1 (c4_1) * w_SOS_4_5_5_r1 (c4_2) else 0))
  let wdeg : Int := if e01 == 1 then -3 else 2
  let tdeg : Int :=
    2 * wdeg * (w_Q_deg_r0 (key12 e02 e03 e23) * w_Q_deg_r0 (key12 e04 e05 e45)) +
    20000 * wdeg * lam_deg_pat (e02 + 2 * e03 + 4 * e04 + 8 * e05 + 16 * e23 + 32 * e24 + 64 * e25 + 128 * e34 + 256 * e35 + 512 * e45)
  t03 + t2 + t4 + tdeg

private def basisSlackOK (h : Nat) : Bool :=
  let m := basisMaskNat h
  sumPerms6Fast (rawTotalInt m) ≤ (480000000 : Int) * (513 - 100 * (maskEdgeCount m : Int))

private lemma basisSlack_ok_0 : basisSlackOK 0 = true := by decide
private lemma basisSlack_ok_1 : basisSlackOK 1 = true := by decide
private lemma basisSlack_ok_2 : basisSlackOK 2 = true := by decide
private lemma basisSlack_ok_3 : basisSlackOK 3 = true := by decide
private lemma basisSlack_ok_4 : basisSlackOK 4 = true := by decide
private lemma basisSlack_ok_5 : basisSlackOK 5 = true := by decide
private lemma basisSlack_ok_6 : basisSlackOK 6 = true := by decide
private lemma basisSlack_ok_7 : basisSlackOK 7 = true := by decide
private lemma basisSlack_ok_8 : basisSlackOK 8 = true := by decide
private lemma basisSlack_ok_9 : basisSlackOK 9 = true := by decide
private lemma basisSlack_ok_10 : basisSlackOK 10 = true := by decide
private lemma basisSlack_ok_11 : basisSlackOK 11 = true := by decide
private lemma basisSlack_ok_12 : basisSlackOK 12 = true := by decide
private lemma basisSlack_ok_13 : basisSlackOK 13 = true := by decide
private lemma basisSlack_ok_14 : basisSlackOK 14 = true := by decide
private lemma basisSlack_ok_15 : basisSlackOK 15 = true := by decide
private lemma basisSlack_ok_16 : basisSlackOK 16 = true := by decide
private lemma basisSlack_ok_17 : basisSlackOK 17 = true := by decide
private lemma basisSlack_ok_18 : basisSlackOK 18 = true := by decide
private lemma basisSlack_ok_19 : basisSlackOK 19 = true := by decide
private lemma basisSlack_ok_20 : basisSlackOK 20 = true := by decide
private lemma basisSlack_ok_21 : basisSlackOK 21 = true := by decide
private lemma basisSlack_ok_22 : basisSlackOK 22 = true := by decide
private lemma basisSlack_ok_23 : basisSlackOK 23 = true := by decide
private lemma basisSlack_ok_24 : basisSlackOK 24 = true := by decide
private lemma basisSlack_ok_25 : basisSlackOK 25 = true := by decide
private lemma basisSlack_ok_26 : basisSlackOK 26 = true := by decide
private lemma basisSlack_ok_27 : basisSlackOK 27 = true := by decide
private lemma basisSlack_ok_28 : basisSlackOK 28 = true := by decide
private lemma basisSlack_ok_29 : basisSlackOK 29 = true := by decide
private lemma basisSlack_ok_30 : basisSlackOK 30 = true := by decide
private lemma basisSlack_ok_31 : basisSlackOK 31 = true := by decide
private lemma basisSlack_ok_32 : basisSlackOK 32 = true := by decide
private lemma basisSlack_ok_33 : basisSlackOK 33 = true := by decide
private lemma basisSlack_ok_34 : basisSlackOK 34 = true := by decide
private lemma basisSlack_ok_35 : basisSlackOK 35 = true := by decide
private lemma basisSlack_ok_36 : basisSlackOK 36 = true := by decide
private lemma basisSlack_ok_37 : basisSlackOK 37 = true := by decide

lemma basisSlackOK_all (h : Fin 38) : basisSlackOK h.val = true := by
  fin_cases h
  · exact basisSlack_ok_0
  · exact basisSlack_ok_1
  · exact basisSlack_ok_2
  · exact basisSlack_ok_3
  · exact basisSlack_ok_4
  · exact basisSlack_ok_5
  · exact basisSlack_ok_6
  · exact basisSlack_ok_7
  · exact basisSlack_ok_8
  · exact basisSlack_ok_9
  · exact basisSlack_ok_10
  · exact basisSlack_ok_11
  · exact basisSlack_ok_12
  · exact basisSlack_ok_13
  · exact basisSlack_ok_14
  · exact basisSlack_ok_15
  · exact basisSlack_ok_16
  · exact basisSlack_ok_17
  · exact basisSlack_ok_18
  · exact basisSlack_ok_19
  · exact basisSlack_ok_20
  · exact basisSlack_ok_21
  · exact basisSlack_ok_22
  · exact basisSlack_ok_23
  · exact basisSlack_ok_24
  · exact basisSlack_ok_25
  · exact basisSlack_ok_26
  · exact basisSlack_ok_27
  · exact basisSlack_ok_28
  · exact basisSlack_ok_29
  · exact basisSlack_ok_30
  · exact basisSlack_ok_31
  · exact basisSlack_ok_32
  · exact basisSlack_ok_33
  · exact basisSlack_ok_34
  · exact basisSlack_ok_35
  · exact basisSlack_ok_36
  · exact basisSlack_ok_37

/- ## Section 2: Pointwise Certificate Bound on ALL Triangle-Free `SimpleGraph (Fin 6)` -/

lemma rawTotalInt_congr (m₁ m₂ : Nat) (p : Fin 6 → Fin 6)
    (h : ∀ i j : Fin 6, maskAdj m₁ i.val j.val = maskAdj m₂ (p i).val (p j).val)
    (a0 a1 a2 a3 a4 a5 : Fin 6) :
    rawTotalInt m₁ a0.val a1.val a2.val a3.val a4.val a5.val =
      rawTotalInt m₂ (p a0).val (p a1).val (p a2).val (p a3).val (p a4).val (p a5).val := by
  have hb : ∀ i j : Fin 6, maskEdgeBit m₁ i.val j.val = maskEdgeBit m₂ (p i).val (p j).val := by
    intro i j
    have h1 := h i j; unfold maskAdj at h1
    have hlt1 : maskEdgeBit m₁ i.val j.val ≤ 1 := by
      unfold maskEdgeBit
      split_ifs
      · omega
      · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    have hlt2 : maskEdgeBit m₂ (p i).val (p j).val ≤ 1 := by
      unfold maskEdgeBit
      split_ifs
      · omega
      · exact Nat.lt_succ_iff.mp (Nat.mod_lt _ (by decide))
    by_cases he : maskEdgeBit m₁ i.val j.val = 1
    · have : (maskEdgeBit m₂ (p i).val (p j).val == 1) = true := by rw [← h1, he]; rfl
      have : maskEdgeBit m₂ (p i).val (p j).val = 1 := of_decide_eq_true (by simpa using this)
      omega
    · have h0 : maskEdgeBit m₁ i.val j.val = 0 := by omega
      have : (maskEdgeBit m₂ (p i).val (p j).val == 1) = false := by rw [← h1, h0]; rfl
      have : maskEdgeBit m₂ (p i).val (p j).val ≠ 1 := by simpa using this
      omega
  unfold rawTotalInt
  simp only [hb]

theorem pointwise_bound_all_tf6 (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj]
    (htf : H.CliqueFree 3) :
    sumPerms6 (rawTotalInt (adjMask6 H)) ≤
      (480000000 : Int) * (513 - 100 * (maskEdgeCount (adjMask6 H) : Int)) := by
  obtain ⟨h, σ, hiso⟩ := exists_basis38_iso H htf
  have hsum_eq : sumPerms6 (rawTotalInt (adjMask6 H)) = sumPerms6 (rawTotalInt (basisMask h)) := by
    rw [sumPerms6_eq_fin_sum, sumPerms6_eq_fin_sum]
    have hpt : ∀ π : Equiv.Perm (Fin 6),
        rawTotalInt (adjMask6 H) (π 0).val (π 1).val (π 2).val (π 3).val (π 4).val (π 5).val =
        rawTotalInt (basisMask h) ((π.trans σ) 0).val ((π.trans σ) 1).val ((π.trans σ) 2).val
          ((π.trans σ) 3).val ((π.trans σ) 4).val ((π.trans σ) 5).val :=
      fun π => rawTotalInt_congr (adjMask6 H) (basisMask h) σ hiso (π 0) (π 1) (π 2) (π 3) (π 4) (π 5)
    simp_rw [hpt]
    exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ (fun _ => rfl)
  have hec_eq : maskEdgeCount (adjMask6 H) = maskEdgeCount (basisMask h) :=
    maskEdgeCount_congr (adjMask6 H) (basisMask h) σ hiso
  rw [hsum_eq, hec_eq, ← sumPerms6Fast_eq_sumPerms6]
  have hok := basisSlackOK_all h
  unfold basisSlackOK at hok
  exact of_decide_eq_true hok

/- ## Section 3: Exact Finite-`n` Graph-Side SOS Nonnegativity & Main Theorem -/

private lemma lam_cb_pat_nonneg (k : Nat) : (0 : Int) ≤ lam_cb_pat k := by
  unfold lam_cb_pat; split <;> omega

private lemma lam_deg_pat_nonneg (k : Nat) : (0 : Int) ≤ lam_deg_pat k := by
  unfold lam_deg_pat; split <;> omega

theorem sum_rawTotalInt_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u : V, 5 * G.degree u ≤ 2 * Fintype.card V)
    (hcaseB : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 * (Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card ≤ Fintype.card V) :
    (0 : Int) ≤ ∑ z : Fin 6 → V, rawTotalInt (adjMask6 (G.comap z)) 0 1 2 3 4 5 := by
  let eb (u v : V) : Nat := if G.Adj u v then 1 else 0
  have heb : ∀ (z : Fin 6 → V) (i j : Fin 6),
      maskEdgeBit (adjMask6 (G.comap z)) i.val j.val = eb (z i) (z j) :=
    fun z i j => maskEdgeBit_adjMask6 (G.comap z) i j
  have hWdeg : ∀ u : V, (0 : Int) ≤ ∑ w : V, (if eb u w = 1 then (-3 : Int) else 2) := by
    intro u
    have hpt : ∀ w : V, (if eb u w = 1 then (-3 : Int) else 2) =
        2 - if G.Adj u w then (5 : Int) else 0 := by
      intro w; by_cases h : G.Adj u w <;> simp [eb, h]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hdeg_eq : (∑ w : V, if G.Adj u w then (5 : Int) else 0) = 5 * (G.degree u : Int) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (G.Adj u)).card = G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hcard]; ring
    rw [hdeg_eq]; have hd := hdeg u; omega
  have hWcb : ∀ uv : V × V, eb uv.1 uv.2 = 0 →
      (0 : Int) ≤ ∑ w : V, (if eb uv.1 w = 1 ∨ eb uv.2 w = 1 then (-1 : Int) else 1) := by
    intro ⟨u, v⟩ h0
    have hne : ¬ G.Adj u v := by by_contra hadj; simp [eb, hadj] at h0
    have hpt : ∀ w : V, (if eb u w = 1 ∨ eb v w = 1 then (-1 : Int) else 1) =
        1 - if G.Adj u w ∨ G.Adj v w then (2 : Int) else 0 := by
      intro w; by_cases h1 : G.Adj u w <;> by_cases h2 : G.Adj v w <;> simp [eb, h1, h2]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hcnt : (∑ w : V, if G.Adj u w ∨ G.Adj v w then (2 : Int) else 0) =
        2 * ((Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card : Int) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hcnt]
    by_cases huv : u = v
    · subst huv
      have hfilt : Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj u w) = G.neighborFinset u := by
        ext w; simp [SimpleGraph.mem_neighborFinset]
      rw [hfilt, SimpleGraph.card_neighborFinset_eq_degree]; have hd := hdeg u; omega
    · have hcb := hcaseB u v huv hne; omega
  let t03 (z : Fin 6 → V) : Int :=
    w_SOS_0_3_r0 (key03 (eb (z 0) (z 1)) (eb (z 0) (z 2)) (eb (z 1) (z 2))) *
    w_SOS_0_3_r0 (key03 (eb (z 3) (z 4)) (eb (z 3) (z 5)) (eb (z 4) (z 5)))
  let t204 (wf : Nat → Int) (z : Fin 6 → V) : Int :=
    if eb (z 0) (z 1) = 0 then
      wf (key22 (eb (z 0) (z 2)) (eb (z 0) (z 3)) (eb (z 1) (z 2)) (eb (z 1) (z 3)) (eb (z 2) (z 3))) *
      wf (key22 (eb (z 0) (z 4)) (eb (z 0) (z 5)) (eb (z 1) (z 4)) (eb (z 1) (z 5)) (eb (z 4) (z 5)))
    else 0
  let t214 (wf : Nat → Int) (z : Fin 6 → V) : Int :=
    if eb (z 0) (z 1) ≠ 0 then
      wf (key22 (eb (z 0) (z 2)) (eb (z 0) (z 3)) (eb (z 1) (z 2)) (eb (z 1) (z 3)) (eb (z 2) (z 3))) *
      wf (key22 (eb (z 0) (z 4)) (eb (z 0) (z 5)) (eb (z 1) (z 4)) (eb (z 1) (z 5)) (eb (z 4) (z 5)))
    else 0
  let t4 (want : Nat) (wf : Nat → Int) (z : Fin 6 → V) : Int :=
    if eb (z 0) (z 1) + 2 * eb (z 0) (z 2) + 4 * eb (z 0) (z 3) +
        8 * eb (z 1) (z 2) + 16 * eb (z 1) (z 3) + 32 * eb (z 2) (z 3) = want then
      wf (eb (z 0) (z 4) + 2 * eb (z 1) (z 4) + 4 * eb (z 2) (z 4) + 8 * eb (z 3) (z 4)) *
      wf (eb (z 0) (z 5) + 2 * eb (z 1) (z 5) + 4 * eb (z 2) (z 5) + 8 * eb (z 3) (z 5))
    else 0
  let tQcb (z : Fin 6 → V) : Int :=
    if eb (z 0) (z 1) = 0 then
      (if eb (z 0) (z 2) = 1 ∨ eb (z 1) (z 2) = 1 then (-1 : Int) else 1) *
      (w_Q_cb_r0 (eb (z 0) (z 3) + 2 * eb (z 1) (z 3)) *
       w_Q_cb_r0 (eb (z 0) (z 4) + 2 * eb (z 1) (z 4)))
    else 0
  let tLcb (z : Fin 6 → V) : Int :=
    if eb (z 0) (z 1) = 0 then
      (if eb (z 0) (z 2) = 1 ∨ eb (z 1) (z 2) = 1 then (-1 : Int) else 1) *
      lam_cb_pat (eb (z 0) (z 3) + 2 * eb (z 0) (z 4) + 4 * eb (z 0) (z 5) +
        8 * eb (z 1) (z 3) + 16 * eb (z 1) (z 4) + 32 * eb (z 1) (z 5) +
        64 * eb (z 3) (z 4) + 128 * eb (z 3) (z 5) + 256 * eb (z 4) (z 5))
    else 0
  let tQdeg (z : Fin 6 → V) : Int :=
    (if eb (z 0) (z 1) = 1 then (-3 : Int) else 2) *
    (w_Q_deg_r0 (key12 (eb (z 0) (z 2)) (eb (z 0) (z 3)) (eb (z 2) (z 3))) *
     w_Q_deg_r0 (key12 (eb (z 0) (z 4)) (eb (z 0) (z 5)) (eb (z 4) (z 5))))
  let tLdeg (z : Fin 6 → V) : Int :=
    (if eb (z 0) (z 1) = 1 then (-3 : Int) else 2) *
    lam_deg_pat (eb (z 0) (z 2) + 2 * eb (z 0) (z 3) + 4 * eb (z 0) (z 4) + 8 * eb (z 0) (z 5) +
      16 * eb (z 2) (z 3) + 32 * eb (z 2) (z 4) + 64 * eb (z 2) (z 5) +
      128 * eb (z 3) (z 4) + 256 * eb (z 3) (z 5) + 512 * eb (z 4) (z 5))
  have hS03 : (0 : Int) ≤ ∑ z : Fin 6 → V, t03 z := by
    let eqv : (Unit × (V × V × V) × (V × V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨(), (a, b, c), (d, e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => ((), (z 0, z 1, z 2), (z 3, z 4, z 5))
        left_inv := fun ⟨(), (_, _, _), (_, _, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact factor_sos_nonneg (R := Unit) (E := V × V × V) (fun _ => True)
      (fun _ ⟨a, b, c⟩ => w_SOS_0_3_r0 (key03 (eb a b) (eb a c) (eb b c)))
  have hS204 : ∀ wf, (0 : Int) ≤ ∑ z : Fin 6 → V, t204 wf z := by
    intro wf
    let eqv : ((V × V) × (V × V) × (V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨(a, b), (c, d), (e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => ((z 0, z 1), (z 2, z 3), (z 4, z 5))
        left_inv := fun ⟨(_, _), (_, _), (_, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact factor_sos_nonneg (R := V × V) (E := V × V) (fun ab => eb ab.1 ab.2 = 0)
      (fun ab cd => wf (key22 (eb ab.1 cd.1) (eb ab.1 cd.2) (eb ab.2 cd.1) (eb ab.2 cd.2) (eb cd.1 cd.2)))
  have hS214 : ∀ wf, (0 : Int) ≤ ∑ z : Fin 6 → V, t214 wf z := by
    intro wf
    let eqv : ((V × V) × (V × V) × (V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨(a, b), (c, d), (e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => ((z 0, z 1), (z 2, z 3), (z 4, z 5))
        left_inv := fun ⟨(_, _), (_, _), (_, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact factor_sos_nonneg (R := V × V) (E := V × V) (fun ab => eb ab.1 ab.2 ≠ 0)
      (fun ab cd => wf (key22 (eb ab.1 cd.1) (eb ab.1 cd.2) (eb ab.2 cd.1) (eb ab.2 cd.2) (eb cd.1 cd.2)))
  have hS4 : ∀ want wf, (0 : Int) ≤ ∑ z : Fin 6 → V, t4 want wf z := by
    intro want wf
    let eqv : ((V × V × V × V) × V × V) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨(a, b, c, d), e, f⟩ => ![a, b, c, d, e, f]
        invFun := fun z => ((z 0, z 1, z 2, z 3), z 4, z 5)
        left_inv := fun ⟨(_, _, _, _), _, _⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact factor_sos_nonneg (R := V × V × V × V) (E := V)
      (fun r => eb r.1 r.2.1 + 2 * eb r.1 r.2.2.1 + 4 * eb r.1 r.2.2.2 +
        8 * eb r.2.1 r.2.2.1 + 16 * eb r.2.1 r.2.2.2 + 32 * eb r.2.2.1 r.2.2.2 = want)
      (fun r u => wf (eb r.1 u + 2 * eb r.2.1 u + 4 * eb r.2.2.1 u + 8 * eb r.2.2.2 u))
  have hQcb : (0 : Int) ≤ ∑ z : Fin 6 → V, tQcb z := by
    let eqv : (V × ((V × V) × V × V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨f, (a, b), c, d, e⟩ => ![a, b, c, d, e, f]
        invFun := fun z => (z 5, (z 0, z 1), z 2, z 3, z 4)
        left_inv := fun ⟨_, (_, _), _, _, _⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun _ _ => ?_
    exact weighted_factor_sos_nonneg (V := V) (R := V × V) (E := V)
      (fun ab => eb ab.1 ab.2 = 0)
      (fun ab u => if eb ab.1 u = 1 ∨ eb ab.2 u = 1 then (-1 : Int) else 1)
      hWcb (fun ab x => w_Q_cb_r0 (eb ab.1 x + 2 * eb ab.2 x))
  have hLcb : (0 : Int) ≤ ∑ z : Fin 6 → V, tLcb z := by
    let eqv : ((V × V) × V × (V × V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨(a, b), c, (d, e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => ((z 0, z 1), z 2, (z 3, z 4, z 5))
        left_inv := fun ⟨(_, _), _, (_, _, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact weighted_lin_nonneg (V := V) (R := V × V) (E := V × V × V)
      (fun ab => eb ab.1 ab.2 = 0)
      (fun ab u => if eb ab.1 u = 1 ∨ eb ab.2 u = 1 then (-1 : Int) else 1)
      hWcb
      (fun ab def_ => lam_cb_pat (eb ab.1 def_.1 + 2 * eb ab.1 def_.2.1 + 4 * eb ab.1 def_.2.2 +
        8 * eb ab.2 def_.1 + 16 * eb ab.2 def_.2.1 + 32 * eb ab.2 def_.2.2 +
        64 * eb def_.1 def_.2.1 + 128 * eb def_.1 def_.2.2 + 256 * eb def_.2.1 def_.2.2))
      (fun _ _ => lam_cb_pat_nonneg _)
  have hQdeg : (0 : Int) ≤ ∑ z : Fin 6 → V, tQdeg z := by
    let eqv : (V × V × (V × V) × (V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨a, b, (c, d), (e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => (z 0, z 1, (z 2, z 3), (z 4, z 5))
        left_inv := fun ⟨_, _, (_, _), (_, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact weighted_factor_sos_nonneg (V := V) (R := V) (E := V × V) (fun _ => True)
      (fun a b => if eb a b = 1 then (-3 : Int) else 2)
      (fun a _ => hWdeg a)
      (fun a cd => w_Q_deg_r0 (key12 (eb a cd.1) (eb a cd.2) (eb cd.1 cd.2)))
  have hLdeg : (0 : Int) ≤ ∑ z : Fin 6 → V, tLdeg z := by
    let eqv : (V × V × (V × V × V × V)) ≃ (Fin 6 → V) :=
      { toFun := fun ⟨a, b, (c, d, e, f)⟩ => ![a, b, c, d, e, f]
        invFun := fun z => (z 0, z 1, (z 2, z 3, z 4, z 5))
        left_inv := fun ⟨_, _, (_, _, _, _)⟩ => rfl
        right_inv := fun z => by ext i; fin_cases i <;> rfl }
    rw [← Fintype.sum_equiv eqv _ _ (fun _ => rfl)]
    exact weighted_lin_nonneg (V := V) (R := V) (E := V × V × V × V) (fun _ => True)
      (fun a b => if eb a b = 1 then (-3 : Int) else 2)
      (fun a _ => hWdeg a)
      (fun a cdef => lam_deg_pat (eb a cdef.1 + 2 * eb a cdef.2.1 + 4 * eb a cdef.2.2.1 + 8 * eb a cdef.2.2.2 +
        16 * eb cdef.1 cdef.2.1 + 32 * eb cdef.1 cdef.2.2.1 + 64 * eb cdef.1 cdef.2.2.2 +
        128 * eb cdef.2.1 cdef.2.2.1 + 256 * eb cdef.2.1 cdef.2.2.2 + 512 * eb cdef.2.2.1 cdef.2.2.2))
      (fun _ _ => lam_deg_pat_nonneg _)
  have hpt : ∀ z : Fin 6 → V,
      rawTotalInt (adjMask6 (G.comap z)) 0 1 2 3 4 5 =
      10 * t03 z +
      10 * t204 w_SOS_2_0_4_r0 z + 10 * t204 w_SOS_2_0_4_r1 z +
      5 * tQcb z + 50000 * tLcb z +
      10 * t214 w_SOS_2_1_4_r0 z + 10 * t214 w_SOS_2_1_4_r1 z + 10 * t214 w_SOS_2_1_4_r2 z +
      10 * t4 4 w_SOS_4_1_5_r0 z + 10 * t4 4 w_SOS_4_1_5_r1 z +
      10 * t4 18 w_SOS_4_4_5_r0 z + 10 * t4 18 w_SOS_4_4_5_r1 z +
      10 * t4 22 w_SOS_4_5_5_r0 z + 10 * t4 22 w_SOS_4_5_5_r1 z +
      2 * tQdeg z + 20000 * tLdeg z := by
    intro z
    have h01 := heb z 0 1; have h02 := heb z 0 2; have h03 := heb z 0 3; have h04 := heb z 0 4; have h05 := heb z 0 5
    have h12 := heb z 1 2; have h13 := heb z 1 3; have h14 := heb z 1 4; have h15 := heb z 1 5
    have h23 := heb z 2 3; have h24 := heb z 2 4; have h25 := heb z 2 5
    have h34 := heb z 3 4; have h35 := heb z 3 5; have h45 := heb z 4 5
    dsimp only [rawTotalInt, t03, t204, t214, t4, tQcb, tLcb, tQdeg, tLdeg]
    rw [show maskEdgeBit (adjMask6 (G.comap z)) 0 1 = eb (z 0) (z 1) from h01,
        show maskEdgeBit (adjMask6 (G.comap z)) 0 2 = eb (z 0) (z 2) from h02,
        show maskEdgeBit (adjMask6 (G.comap z)) 0 3 = eb (z 0) (z 3) from h03,
        show maskEdgeBit (adjMask6 (G.comap z)) 0 4 = eb (z 0) (z 4) from h04,
        show maskEdgeBit (adjMask6 (G.comap z)) 0 5 = eb (z 0) (z 5) from h05,
        show maskEdgeBit (adjMask6 (G.comap z)) 1 2 = eb (z 1) (z 2) from h12,
        show maskEdgeBit (adjMask6 (G.comap z)) 1 3 = eb (z 1) (z 3) from h13,
        show maskEdgeBit (adjMask6 (G.comap z)) 1 4 = eb (z 1) (z 4) from h14,
        show maskEdgeBit (adjMask6 (G.comap z)) 1 5 = eb (z 1) (z 5) from h15,
        show maskEdgeBit (adjMask6 (G.comap z)) 2 3 = eb (z 2) (z 3) from h23,
        show maskEdgeBit (adjMask6 (G.comap z)) 2 4 = eb (z 2) (z 4) from h24,
        show maskEdgeBit (adjMask6 (G.comap z)) 2 5 = eb (z 2) (z 5) from h25,
        show maskEdgeBit (adjMask6 (G.comap z)) 3 4 = eb (z 3) (z 4) from h34,
        show maskEdgeBit (adjMask6 (G.comap z)) 3 5 = eb (z 3) (z 5) from h35,
        show maskEdgeBit (adjMask6 (G.comap z)) 4 5 = eb (z 4) (z 5) from h45]
    have hite_add : ∀ (P : Prop) [Decidable P] (a b : Int),
        (if P then a + b else 0) = (if P then a else 0) + (if P then b else 0) :=
      fun P _ a b => by split_ifs <;> ring
    simp only [Bool.or_eq_true, beq_iff_eq, hite_add]
    by_cases h01z : eb (z 0) (z 1) = 0
    · have h01n : ¬ (eb (z 0) (z 1) ≠ 0) := not_not.mpr h01z
      simp only [if_pos h01z, if_neg h01n]; ring
    · simp only [if_neg h01z, if_pos (show eb (z 0) (z 1) ≠ 0 from h01z)]; ring
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith [hS03, hS204 w_SOS_2_0_4_r0, hS204 w_SOS_2_0_4_r1, hQcb, hLcb,
    hS214 w_SOS_2_1_4_r0, hS214 w_SOS_2_1_4_r1, hS214 w_SOS_2_1_4_r2,
    hS4 4 w_SOS_4_1_5_r0, hS4 4 w_SOS_4_1_5_r1,
    hS4 18 w_SOS_4_4_5_r0, hS4 18 w_SOS_4_4_5_r1,
    hS4 22 w_SOS_4_5_5_r0, hS4 22 w_SOS_4_5_5_r1,
    hQdeg, hLdeg]

/-- **END-TO-END KERNEL-VERIFIED FLAG-SDP THEOREM (ALL FINITE `n : ℕ`, ZERO `O(1/n)` ERROR):**
    Every finite triangle-free graph `G` satisfying `Case B` (`|N(u) ∪ N(v)| ≤ n/2` for all
    non-edges `u ≁ v`) and `DegCap` (`d(u) ≤ (2/5) n` for all `u`) satisfies
    `1000 * e(G) ≤ 171 * n²` (i.e., `e(G) / n² ≤ 171 / 1000`). -/
theorem caseB_degCap_edge_density_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (htf : G.CliqueFree 3)
    (hdeg : ∀ u : V, 5 * G.degree u ≤ 2 * Fintype.card V)
    (hcaseB : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 * (Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card ≤ Fintype.card V) :
    1000 * G.edgeSet.ncard ≤ 171 * Fintype.card V ^ 2 := by
  by_cases hn0 : Fintype.card V = 0
  · have hEmp : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hempty : G.edgeSet = ∅ := by
      ext e; exact Sym2.ind (fun a _ => (hEmp.false a).elim) e
    rw [hempty, Set.ncard_empty]; omega
  have hnpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hn0
  have hupper :
      (∑ z : Fin 6 → V, sumPerms6 (rawTotalInt (adjMask6 (G.comap z)))) ≤
      ∑ z : Fin 6 → V, (480000000 : Int) * (513 - 100 * (maskEdgeCount (adjMask6 (G.comap z)) : Int)) :=
    Finset.sum_le_sum fun z _ =>
      pointwise_bound_all_tf6 (G.comap z) (pullback_cliqueFree G htf z)
  have hlower : (0 : Int) ≤ ∑ z : Fin 6 → V, sumPerms6 (rawTotalInt (adjMask6 (G.comap z))) := by
    simp_rw [sumPerms6_eq_fin_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun π _ => ?_
    have hperm_eq :
        (∑ z : Fin 6 → V, rawTotalInt (adjMask6 (G.comap z))
          (π 0).val (π 1).val (π 2).val (π 3).val (π 4).val (π 5).val) =
        ∑ z : Fin 6 → V, rawTotalInt (adjMask6 (G.comap z)) 0 1 2 3 4 5 := by
      let eπ : (Fin 6 → V) ≃ (Fin 6 → V) := Equiv.arrowCongr π.symm (Equiv.refl V)
      refine Fintype.sum_equiv eπ _ _ fun z => ?_
      have hiso : ∀ i j : Fin 6,
          maskAdj (adjMask6 (G.comap (eπ z))) i.val j.val =
            maskAdj (adjMask6 (G.comap z)) (π i).val (π j).val := by
        intro i j
        rw [maskAdj_adjMask6, maskAdj_adjMask6]
        simp [eπ, Equiv.arrowCongr]
      exact (rawTotalInt_congr (adjMask6 (G.comap (eπ z))) (adjMask6 (G.comap z)) π hiso 0 1 2 3 4 5).symm
    rw [hperm_eq]
    exact sum_rawTotalInt_nonneg G hdeg hcaseB
  have hcomb : (0 : Int) ≤ ∑ z : Fin 6 → V, (480000000 : Int) * (513 - 100 * (maskEdgeCount (adjMask6 (G.comap z)) : Int)) :=
    le_trans hlower hupper
  rw [← Finset.mul_sum] at hcomb
  have hsum_nonneg : (0 : Int) ≤ ∑ z : Fin 6 → V, (513 - 100 * (maskEdgeCount (adjMask6 (G.comap z)) : Int)) := by
    have hpos : (0 : Int) < 480000000 := by decide
    nlinarith
  have hsum_q : (0 : ℚ) ≤ ∑ z : Fin 6 → V, ((513 : ℚ) - 100 * (maskEdgeCount (adjMask6 (G.comap z)) : ℚ)) := by
    exact_mod_cast hsum_nonneg
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, sum_maskEdgeCount_comap G] at hsum_q
  have hn4_pos : (0 : ℚ) < (Fintype.card V : ℚ) ^ 4 := by positivity
  have hfinal_q : (1000 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ 171 * (Fintype.card V : ℚ) ^ 2 := by
    have h1 : (3000 : ℚ) * (G.edgeSet.ncard : ℚ) * (Fintype.card V : ℚ) ^ 4 ≤
        513 * (Fintype.card V : ℚ) ^ 2 * (Fintype.card V : ℚ) ^ 4 := by
      have : ((Fintype.card V ^ 6 : ℕ) : ℚ) = (Fintype.card V : ℚ) ^ 2 * (Fintype.card V : ℚ) ^ 4 := by
        push_cast; ring
      linarith
    have h2 : (3000 : ℚ) * (G.edgeSet.ncard : ℚ) ≤ 513 * (Fintype.card V : ℚ) ^ 2 :=
      le_of_mul_le_mul_right h1 hn4_pos
    linarith
  exact_mod_cast hfinal_q

end E128CaseB


namespace DegCap
open Finset
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

/-- Directed edge count in a union of a disjoint independent set I and a set S. -/
lemma sum_adj_union_indep {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I S : Finset V}
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∑ u ∈ I ∪ S, #((I ∪ S).filter (G.Adj u)) =
      2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((I ∪ S).filter (G.Adj u)) = #(I.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hII : ∑ u ∈ I, #(I.filter (G.Adj u)) = 0 := by
    apply Finset.sum_eq_zero
    intro u hu
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hv
    exact hI u hu v hv
  have hIS : ∑ u ∈ I, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(I.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

/-- Number of r-subsets of R containing a fixed element w ∈ R. -/
lemma card_powersetCard_mem {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {w : V} (hw : w ∈ R) (hr : 1 ≤ r) :
    #((R.powersetCard r).filter (w ∈ ·)) = (#R - 1).choose (r - 1) := by
  have hbij : #((R.powersetCard r).filter (w ∈ ·)) = #((R.erase w).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun S _ => S.erase w) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨Finset.erase_subset_erase w hS.1.1, by rw [Finset.card_erase_of_mem hS.2, hS.1.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, heq]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hwT : w ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert w T, ?_, Finset.erase_insert hwT⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, and_true]
      refine ⟨Finset.insert_subset hw (hT.1.trans (Finset.erase_subset _ _)), ?_⟩
      rw [Finset.card_insert_of_notMem hwT, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hw]

/-- Number of r-subsets of R containing two distinct fixed elements u, v ∈ R. -/
lemma card_powersetCard_mem_pair {V : Type} [DecidableEq V]
    (R : Finset V) {r : ℕ} {u v : V}
    (hu : u ∈ R) (hv : v ∈ R) (huv : u ≠ v) (hr : 2 ≤ r) :
    #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) = (#R - 2).choose (r - 2) := by
  have hv' : v ∈ R.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
  have hbij : #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
      #(((R.erase u).erase v).powersetCard (r - 2)) := by
    refine Finset.card_bij (fun S _ => (S.erase u).erase v) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      have hvS : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS.2.2⟩
      refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u hS.1.1), ?_⟩
      rw [Finset.card_erase_of_mem hvS, Finset.card_erase_of_mem hS.2.1, hS.1.2]
      omega
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter] at hS₁ hS₂
      have hv1 : v ∈ S₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₁.2.2⟩
      have hv2 : v ∈ S₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hS₂.2.2⟩
      have heq1 : S₁.erase u = S₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, heq]
      rw [← Finset.insert_erase hS₁.2.1, ← Finset.insert_erase hS₂.2.1, heq1]
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hvT : v ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have huT : u ∉ insert v T := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | h'
        · exact huv rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h')).2).1 rfl
      refine ⟨insert u (insert v T), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert, true_or, or_true, and_true]
        refine ⟨Finset.insert_subset hu (Finset.insert_subset hv
          (hT.1.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)))), ?_⟩
        rw [Finset.card_insert_of_notMem huT, Finset.card_insert_of_notMem hvT, hT.2]
        omega
      · rw [Finset.erase_insert huT, Finset.erase_insert hvT]
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu,
    show #R - 1 - 1 = #R - 2 by omega]

/-- Master exact averaging identity over all r-subsets S ⊆ R added to a disjoint independent set I. -/
lemma avg_indep_union_ge {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T ≤ 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) ≤
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hsum_le : (#R).choose r * T ≤
      ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard := by
    calc (#R).choose r * T
        = ∑ _S ∈ R.powersetCard r, T := by rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum hbound
  have hsum_eq : ∑ S ∈ R.powersetCard r, 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
      2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      (if 2 ≤ r then (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u))) else 0) := by
    have hstep : ∀ S ∈ R.powersetCard r,
        2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard =
        2 * (∑ w ∈ S, #(I.filter (G.Adj w))) + ∑ u ∈ S, #(S.filter (G.Adj u)) := by
      intro S hS
      rw [two_mul_induce_edgeSet_ncard]
      exact sum_adj_union_indep G (hdisj.mono_right (Finset.mem_powersetCard.mp hS).1) hI
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · have h1 : ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w)) =
          ∑ w ∈ R, #((R.powersetCard r).filter (w ∈ ·)) * #(I.filter (G.Adj w)) := by
        calc ∑ S ∈ R.powersetCard r, ∑ w ∈ S, #(I.filter (G.Adj w))
            = ∑ S ∈ R.powersetCard r, ∑ w ∈ R, if w ∈ S then #(I.filter (G.Adj w)) else 0 := by
              apply Finset.sum_congr rfl
              intro S hS
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
          _ = ∑ w ∈ R, ∑ S ∈ R.powersetCard r, if w ∈ S then #(I.filter (G.Adj w)) else 0 := Finset.sum_comm
          _ = _ := by
              apply Finset.sum_congr rfl
              intro w _
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      rw [h1, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      rw [card_powersetCard_mem R hw hr1]
    · by_cases hr2 : 2 ≤ r
      · rw [if_pos hr2]
        have h2 : ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u)) =
            ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) := by
          calc ∑ S ∈ R.powersetCard r, ∑ u ∈ S, #(S.filter (G.Adj u))
              = ∑ S ∈ R.powersetCard r, ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro S hS
                have hSR := (Finset.mem_powersetCard.mp hS).1
                calc ∑ u ∈ S, #(S.filter (G.Adj u))
                    = ∑ u ∈ R, if u ∈ S then #(S.filter (G.Adj u)) else 0 := by
                      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hSR]
                  _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), if u ∈ S ∧ v ∈ S then 1 else 0 := by
                      apply Finset.sum_congr rfl
                      intro u _
                      by_cases hu : u ∈ S
                      · simp only [hu, true_and, if_true, ← Finset.card_filter]
                        congr 1
                        ext v
                        simp only [Finset.mem_filter]
                        exact ⟨fun ⟨hv, hadj⟩ => ⟨⟨hSR hv, hadj⟩, hv⟩, fun ⟨⟨_, hadj⟩, hv⟩ => ⟨hv, hadj⟩⟩
                      · simp [hu]
            _ = ∑ u ∈ R, ∑ S ∈ R.powersetCard r, ∑ v ∈ R.filter (G.Adj u),
                  if u ∈ S ∧ v ∈ S then 1 else 0 := Finset.sum_comm
            _ = ∑ u ∈ R, ∑ v ∈ R.filter (G.Adj u), ∑ S ∈ R.powersetCard r,
                  if u ∈ S ∧ v ∈ S then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro u _
                exact Finset.sum_comm
            _ = _ := by
                apply Finset.sum_congr rfl
                intro u _
                apply Finset.sum_congr rfl
                intro v _
                rw [← Finset.card_filter]
        rw [h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u hu
        have hinner : ∑ v ∈ R.filter (G.Adj u), #((R.powersetCard r).filter (fun S => u ∈ S ∧ v ∈ S)) =
            ∑ _v ∈ R.filter (G.Adj u), (#R - 2).choose (r - 2) := by
          apply Finset.sum_congr rfl
          intro v hv
          have hv' := Finset.mem_filter.mp hv
          exact card_powersetCard_mem_pair R hu hv'.1 (G.ne_of_adj hv'.2) hr2
        rw [hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      · rw [if_neg hr2]
        have hr_eq : r = 1 := by omega
        apply Finset.sum_eq_zero
        intro S hS
        have hScard : #S = 1 := by rw [(Finset.mem_powersetCard.mp hS).2, hr_eq]
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hScard
        simp
  rw [hsum_eq] at hsum_le
  have hpos : 0 < (#R).choose r := Nat.choose_pos hrR
  have hc1 : (#R).choose r * r = #R * (#R - 1).choose (r - 1) := by
    have := Nat.add_one_mul_choose_eq (#R - 1) (r - 1)
    rw [show #R - 1 + 1 = #R by omega, show r - 1 + 1 = r by omega] at this
    linarith
  have hc2 : 2 ≤ r → (#R).choose r * r * (r - 1) = #R * (#R - 1) * (#R - 2).choose (r - 2) := by
    intro hr2
    have hstep1 : (#R - 1).choose (r - 1) * (r - 1) = (#R - 1) * (#R - 2).choose (r - 2) := by
      have := Nat.add_one_mul_choose_eq (#R - 2) (r - 2)
      rw [show #R - 2 + 1 = #R - 1 by omega, show r - 2 + 1 = r - 1 by omega] at this
      linarith
    calc (#R).choose r * r * (r - 1)
        = (#R * (#R - 1).choose (r - 1)) * (r - 1) := by rw [hc1]
      _ = #R * ((#R - 1).choose (r - 1) * (r - 1)) := by ring
      _ = #R * ((#R - 1) * (#R - 2).choose (r - 2)) := by rw [hstep1]
      _ = #R * (#R - 1) * (#R - 2).choose (r - 2) := by ring
  have hmul := Nat.mul_le_mul_left (#R * (#R - 1)) hsum_le
  by_cases hr2 : 2 ≤ r
  · rw [if_pos hr2] at hmul
    have hkey : (#R).choose r * (T * #R * (#R - 1)) ≤
        (#R).choose r * (2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose r * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose r * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (r - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
              (#R - 2).choose (r - 2) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (r - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            (#R * (#R - 1) * (#R - 2).choose (r - 2)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by ring
        _ = 2 * ((#R).choose r * r) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
            ((#R).choose r * r * (r - 1)) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by rw [← hc1, ← hc2 hr2]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hkey hpos
  · rw [if_neg hr2, add_zero] at hmul
    have hr_eq : r = 1 := by omega
    subst hr_eq
    have hkey : (#R).choose 1 * (T * #R * (#R - 1)) ≤
        (#R).choose 1 * (2 * 1 * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
          1 * (1 - 1) * (∑ u ∈ R, #(R.filter (G.Adj u)))) := by
      calc (#R).choose 1 * (T * #R * (#R - 1))
          = #R * (#R - 1) * ((#R).choose 1 * T) := by ring
        _ ≤ #R * (#R - 1) * (2 * (#R - 1).choose (1 - 1) * (∑ w ∈ R, #(I.filter (G.Adj w)))) := hmul
        _ = 2 * (#R * (#R - 1).choose (1 - 1)) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by ring
        _ = 2 * ((#R).choose 1 * 1) * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) := by rw [← hc1]
        _ = _ := by simp; ring
    exact Nat.le_of_mul_le_mul_left hkey hpos

/-- Strict version of the master averaging lemma. -/
lemma avg_indep_union_gt {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {I R : Finset V} {r T : ℕ}
    (hdisj : Disjoint I R)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hr1 : 1 ≤ r) (hrR : r ≤ #R) (hR2 : 2 ≤ #R)
    (hbound : ∀ S ∈ R.powersetCard r, T < 2 * (G.induce ((I ∪ S : Finset V) : Set V)).edgeSet.ncard) :
    T * #R * (#R - 1) <
      2 * r * (#R - 1) * (∑ w ∈ R, #(I.filter (G.Adj w))) +
      r * (r - 1) * (∑ u ∈ R, #(R.filter (G.Adj u))) := by
  have hge := avg_indep_union_ge G hdisj hI hr1 hrR hR2 (fun S hS => Nat.succ_le_of_lt (hbound S hS))
  have hpos : 0 < #R * (#R - 1) := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- In a triangle-free graph, no three pairwise adjacent vertices exist. -/
lemma not_adj_of_cliqueFree_three {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) :
    False := by
  classical
  have hne_ab : a ≠ b := G.ne_of_adj hab
  have hne_bc : b ≠ c := G.ne_of_adj hbc
  have hne_ac : a ≠ c := G.ne_of_adj hac
  apply hTF {a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first | exact (hxy rfl).elim | exact hab | exact hab.symm | exact hbc | exact hbc.symm | exact hac | exact hac.symm
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hne_bc]
    · simp [hne_ab, hne_ac]

/-- In a triangle-free graph, every neighborhood (filtered to any set) is an independent set. -/
lemma filter_adj_indep {V : Type} {G : SimpleGraph V} [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3) (A : Finset V) (v : V) :
    ∀ x ∈ A.filter (G.Adj v), ∀ y ∈ A.filter (G.Adj v), ¬ G.Adj x y := by
  intro x hx y hy hxy
  exact not_adj_of_cliqueFree_three hTF (Finset.mem_filter.mp hx).2 hxy (Finset.mem_filter.mp hy).2

/-- Theorem A (Master α < 2n/5 theorem): 12-line elementary all-finite-n proof of Razborov (2021). -/
theorem five_mul_indep_lt_two_mul_card {V : Type} [Fintype V] (G : SimpleGraph V)
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I₀ : Set V) (hI₀ : G.IsIndepSet I₀) :
    5 * I₀.ncard < 2 * Fintype.card V := by
  classical
  by_contra hge
  push Not at hge
  set n := Fintype.card V
  set k := n / 2
  have hk_cond : ∀ S : Finset V, #S = k → 50 * (G.induce (S : Set V)).edgeSet.ncard > n ^ 2 := by
    intro S hS
    apply hH (S : Set V)
    rw [Set.ncard_coe_finset, hS]
    omega
  -- Pick maximum independent Finset I
  let indepSets : Finset (Finset V) :=
    Finset.univ.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hI₀_mem : I₀.toFinset ∈ indepSets := by
    simp only [indepSets, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset]
    intro x hx y hy hadj
    exact hI₀ hx hy (G.ne_of_adj hadj) hadj
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image indepSets Finset.card ⟨I₀.toFinset, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := (Finset.mem_filter.mp hI_mem).2
  have hI_le : ∀ J : Finset V, (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) → #J ≤ #I := by
    intro J hJ
    exact hI_max J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ⟩)
  set α := #I
  have h5a : 2 * n ≤ 5 * α := by
    have hcard : I₀.ncard = #I₀.toFinset := Set.ncard_eq_toFinset_card' I₀
    have hle : #I₀.toFinset ≤ α := hI_max I₀.toFinset hI₀_mem
    omega
  -- Step 1: α < k (else k-subset of I has 0 edges)
  have hα_lt_k : α < k := by
    by_contra hka
    push Not at hka
    obtain ⟨S, hSI, hScard⟩ := Finset.exists_subset_card_eq hka
    have hpos := hk_cond S hScard
    have hzero : 2 * (G.induce (S : Set V)).edgeSet.ncard = 0 := by
      rw [two_mul_induce_edgeSet_ncard]
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hI u (hSI hu) v (hSI hv)
    omega
  set r := k - α
  have hr1 : 1 ≤ r := by omega
  have hα_pos : 0 < α := by omega
  -- Step 2: every k-subset has 2 * e > α * r
  have h_gt_ar : ∀ S : Finset V, #S = k → α * r < 2 * (G.induce (S : Set V)).edgeSet.ncard := by
    intro S hS
    have h50 := hk_cond S hS
    have h50ar : 50 * (α * r) ≤ 2 * n ^ 2 := by
      have h2r : 2 * r + 2 * α ≤ n := by omega
      have h1 : (0 : ℤ) ≤ (5 * (α : ℤ) - 2 * n) * (10 * α - n) :=
        mul_nonneg (by omega) (by omega)
      zify
      nlinarith
    omega
  -- Step 3: Partition V \ I into R₁ (high deg into I) and R₀ (low deg into I)
  let R₁ : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * #(I.filter (G.Adj v)))
  let R₀ : Finset V := (Finset.univ \ I).filter (fun v => 2 * #(I.filter (G.Adj v)) ≤ α)
  have hR₁_indep : ∀ u ∈ R₁, ∀ v ∈ R₁, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have hdisj : Disjoint (I.filter (G.Adj u)) (I.filter (G.Adj v)) := by
      rw [Finset.disjoint_left]
      intro x hxu hxv
      exact not_adj_of_cliqueFree_three hTF huv (Finset.mem_filter.mp hxv).2 (Finset.mem_filter.mp hxu).2
    have hunion : #(I.filter (G.Adj u)) + #(I.filter (G.Adj v)) ≤ #I := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    omega
  set m₁ := #R₁
  set m₀ := #R₀
  have hm₁_le : m₁ ≤ α := hI_le R₁ hR₁_indep
  have hdisj_IR₀ : Disjoint I R₀ := by
    rw [Finset.disjoint_left]
    intro x hx hx0
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx0).1).2 hx
  have hdisj_IR₁ : Disjoint I R₁ := by
    rw [Finset.disjoint_left]
    intro x hx hx1
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 hx
  have hdisj_R₁R₀ : Disjoint R₁ R₀ := by
    rw [Finset.disjoint_left]
    intro x hx1 hx0
    have h1 := (Finset.mem_filter.mp hx1).2
    have h0 := (Finset.mem_filter.mp hx0).2
    omega
  have hpart : α + m₁ + m₀ = n := by
    have hR : m₁ + m₀ = #(Finset.univ \ I) := by
      rw [← Finset.card_union_of_disjoint hdisj_R₁R₀]
      congr 1
      ext x
      simp only [R₁, R₀, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h : α < 2 * #(I.filter (G.Adj x))
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, by omega⟩
    have hsdiff : #(Finset.univ \ I) + α = n := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I), Finset.card_univ]
    omega
  set r₁ := k - m₁
  have hr_le_r₁ : r ≤ r₁ := by omega
  have hr_sum : r + r₁ ≤ m₀ := by omega
  have hm₀_ge_2r : 2 * r ≤ m₀ := by omega
  -- Step 4: Max independent subset J ⊆ R₀
  let indepR₀ : Finset (Finset V) :=
    R₀.powerset.filter (fun S => ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
  have hEmpty_R₀ : (∅ : Finset V) ∈ indepR₀ := by
    simp [indepR₀]
  obtain ⟨J, hJ_mem, hJ_max⟩ := Finset.exists_max_image indepR₀ Finset.card ⟨∅, hEmpty_R₀⟩
  have hJ_sub : J ⊆ R₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y := (Finset.mem_filter.mp hJ_mem).2
  set β := #J
  -- Case 1: r ≤ β
  by_cases hβ : r ≤ β
  · obtain ⟨S, hSJ, hScard⟩ := Finset.exists_subset_card_eq hβ
    have hSR₀ : S ⊆ R₀ := hSJ.trans hJ_sub
    have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy => hJ_indep x (hSJ hx) y (hSJ hy)
    have hcard_IS : #(I ∪ S) = k := by
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right hSR₀), hScard]
      omega
    have hgt := h_gt_ar (I ∪ S) hcard_IS
    rw [two_mul_induce_edgeSet_ncard, sum_adj_union_indep G (hdisj_IR₀.mono_right hSR₀) hI] at hgt
    have hSS : ∑ u ∈ S, #(S.filter (G.Adj u)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv
      exact hS_indep u hu v hv
    have hIS : 2 * ∑ w ∈ S, #(I.filter (G.Adj w)) ≤ r * α := by
      calc 2 * ∑ w ∈ S, #(I.filter (G.Adj w))
          = ∑ w ∈ S, 2 * #(I.filter (G.Adj w)) := Finset.mul_sum _ _ _
        _ ≤ ∑ _w ∈ S, α := Finset.sum_le_sum (fun w hw => (Finset.mem_filter.mp (hSR₀ hw)).2)
        _ = r * α := by rw [Finset.sum_const, hScard, smul_eq_mul]
    nlinarith
  -- Case 2: β < r
  · push Not at hβ
    -- Show 1 ≤ β (hence 2 ≤ r and 4 ≤ m₀)
    have hβ_pos : 1 ≤ β := by
      have hm₀_pos : 0 < #R₀ := by omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hm₀_pos
      have hw_mem : ({w} : Finset V) ∈ indepR₀ := by
        simp only [indepR₀, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff,
          Finset.mem_singleton]
        refine ⟨hw, ?_⟩
        rintro _ rfl _ rfl
        exact G.loopless.irrefl _
      have := hJ_max {w} hw_mem
      simpa using this
    have hr2 : 2 ≤ r := by omega
    have hm₀2 : 2 ≤ m₀ := by omega
    set e₁ := ∑ w ∈ R₀, #(I.filter (G.Adj w))
    set e₂ := ∑ w ∈ R₀, #(R₁.filter (G.Adj w))
    set d₀ := ∑ u ∈ R₀, #(R₀.filter (G.Adj u))
    -- (F1): e₁ + e₂ + d₀ ≤ m₀ * α
    have hF1 : e₁ + e₂ + d₀ ≤ m₀ * α := by
      have hsum : e₁ + e₂ + d₀ =
          ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w))) := by
        simp only [e₁, e₂, d₀, Finset.sum_add_distrib]
      rw [hsum]
      calc ∑ w ∈ R₀, (#(I.filter (G.Adj w)) + #(R₁.filter (G.Adj w)) + #(R₀.filter (G.Adj w)))
          ≤ ∑ _w ∈ R₀, α := by
            apply Finset.sum_le_sum
            intro w _
            have hd1 : Disjoint (I.filter (G.Adj w)) (R₁.filter (G.Adj w)) :=
              hdisj_IR₁.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
            have hd2 : Disjoint (I.filter (G.Adj w) ∪ R₁.filter (G.Adj w)) (R₀.filter (G.Adj w)) :=
              (Finset.disjoint_union_left.mpr ⟨hdisj_IR₀, hdisj_R₁R₀⟩).mono
                (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                (Finset.filter_subset _ _)
            rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
            have hsub : I.filter (G.Adj w) ∪ R₁.filter (G.Adj w) ∪ R₀.filter (G.Adj w) ⊆
                Finset.univ.filter (G.Adj w) := by
              intro x hx
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
              rcases hx with (⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩ <;> exact h
            exact (Finset.card_le_card hsub).trans (hI_le _ (filter_adj_indep hTF Finset.univ w))
        _ = m₀ * α := by rw [Finset.sum_const, smul_eq_mul]
    -- (F2): e₁ ≤ α * (r - 1)
    have hF2 : e₁ ≤ α * (r - 1) := by
      have hswap : e₁ = ∑ x ∈ I, #(R₀.filter (G.Adj x)) := by
        simp only [e₁, Finset.card_filter]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro w _
        simp [G.adj_comm]
      rw [hswap]
      calc ∑ x ∈ I, #(R₀.filter (G.Adj x))
          ≤ ∑ _x ∈ I, (r - 1) := by
            apply Finset.sum_le_sum
            intro x _
            have hmem : R₀.filter (G.Adj x) ∈ indepR₀ :=
              Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
                filter_adj_indep hTF R₀ x⟩
            have hle := hJ_max _ hmem
            omega
        _ = α * (r - 1) := by rw [Finset.sum_const, smul_eq_mul]
    -- (F3): averaging over r-subsets S ⊆ R₀ added to I
    have hF3_raw : α * r * m₀ * (m₀ - 1) < 2 * r * (m₀ - 1) * e₁ + r * (r - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_IR₀ hI hr1 (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (I ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_IR₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    have hF3 : α * m₀ * (m₀ - 1) < 2 * (m₀ - 1) * e₁ + (r - 1) * d₀ := by
      have hrpos : 0 < r := by omega
      nlinarith
    -- (F4): averaging over r₁-subsets S' ⊆ R₀ added to R₁
    have hF4 : α * r * m₀ * (m₀ - 1) < 2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ := by
      refine avg_indep_union_gt G hdisj_R₁R₀ hR₁_indep (by omega) (by omega) hm₀2 ?_
      intro S hS
      apply h_gt_ar (R₁ ∪ S)
      rw [Finset.card_union_of_disjoint (hdisj_R₁R₀.mono_right (Finset.mem_powersetCard.mp hS).1),
        (Finset.mem_powersetCard.mp hS).2]
      omega
    -- Exact integer cancellation ending in d² + (r+d)*s + 2r + 3d > 0
    have hfinal : False := by
      have hA : (0 : ℤ) < (α : ℤ) := Nat.cast_pos.mpr hα_pos
      have hR : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr2
      have hRR1 : (r : ℤ) ≤ (r₁ : ℤ) := Nat.cast_le.mpr hr_le_r₁
      have hsumR : (r : ℤ) + (r₁ : ℤ) ≤ (m₀ : ℤ) := by exact_mod_cast hr_sum
      have hD0 : (0 : ℤ) ≤ (d₀ : ℤ) := Nat.cast_nonneg d₀
      have h1z : (e₁ : ℤ) + (e₂ : ℤ) + (d₀ : ℤ) ≤ (m₀ : ℤ) * (α : ℤ) := by exact_mod_cast hF1
      have h2z : (e₁ : ℤ) ≤ (α : ℤ) * ((r : ℤ) - 1) := by
        have : (e₁ : ℤ) ≤ ((α * (r - 1) : ℕ) : ℤ) := Nat.cast_le.mpr hF2
        rw [Nat.cast_mul, Nat.cast_sub (by omega)] at this
        simpa using this
      have h3z : (α : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * ((m₀ : ℤ) - 1) * (e₁ : ℤ) + ((r : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * m₀ * (m₀ - 1) : ℕ) : ℤ) < ((2 * (m₀ - 1) * e₁ + (r - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF3
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r by omega)] at this
        simpa using this
      have h4z : (α : ℤ) * (r : ℤ) * (m₀ : ℤ) * ((m₀ : ℤ) - 1) <
          2 * (r₁ : ℤ) * ((m₀ : ℤ) - 1) * (e₂ : ℤ) + (r₁ : ℤ) * ((r₁ : ℤ) - 1) * (d₀ : ℤ) := by
        have : ((α * r * m₀ * (m₀ - 1) : ℕ) : ℤ) <
            ((2 * r₁ * (m₀ - 1) * e₂ + r₁ * (r₁ - 1) * d₀ : ℕ) : ℤ) :=
          Nat.cast_lt.mpr hF4
        push_cast [Nat.cast_sub (show 1 ≤ m₀ by omega), Nat.cast_sub (show 1 ≤ r₁ by omega)] at this
        simpa using this
      set A : ℤ := (α : ℤ)
      set M : ℤ := (m₀ : ℤ)
      set R : ℤ := (r : ℤ)
      set R1 : ℤ := (r₁ : ℤ)
      set E1 : ℤ := (e₁ : ℤ)
      set E2 : ℤ := (e₂ : ℤ)
      set D0 : ℤ := (d₀ : ℤ)
      have hM1 : 0 < M - 1 := by linarith
      have hMpos : 0 < M := by linarith
      have hR1pos : 0 < R1 := by linarith
      have hR1m : 0 < R - 1 := by linarith
      have hw1 : 0 < R1 * (M + R - 1) := mul_pos hR1pos (by linarith)
      have hc1 := mul_lt_mul_of_pos_left h3z hw1
      have hc2 := mul_lt_mul_of_pos_left h4z hR1m
      have hadd : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) <
          R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) := add_lt_add hc1 hc2
      have hnn1 : 0 ≤ 2 * (M - 1) * R1 * (R - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hR1m.le
      have hnn2 : 0 ≤ 2 * (M - 1) * R1 * M :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM1.le) hR1pos.le) hMpos.le
      have hnn3 : 0 ≤ (R - 1) * R1 * D0 :=
        mul_nonneg (mul_nonneg hR1m.le hR1pos.le) hD0
      have hterm1 : 2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) ≤
          2 * (M - 1) * R1 * (R - 1) * (M * A) := mul_le_mul_of_nonneg_left h1z hnn1
      have hterm2 : 2 * (M - 1) * R1 * M * E1 ≤ 2 * (M - 1) * R1 * M * (A * (R - 1)) :=
        mul_le_mul_of_nonneg_left h2z hnn2
      have hterm3 : (R - 1) * R1 * D0 * (R + R1 - M) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hnn3 (by linarith)
      have hrhs : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
          (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) ≤
          4 * A * M * (M - 1) * R1 * (R - 1) := by
        have hid : R1 * (M + R - 1) * (2 * (M - 1) * E1 + (R - 1) * D0) +
            (R - 1) * (2 * R1 * (M - 1) * E2 + R1 * (R1 - 1) * D0) =
            2 * (M - 1) * R1 * (R - 1) * (E1 + E2 + D0) +
            2 * (M - 1) * R1 * M * E1 +
            (R - 1) * R1 * D0 * (R + R1 - M) := by ring
        have hsum4 : 2 * (M - 1) * R1 * (R - 1) * (M * A) +
            2 * (M - 1) * R1 * M * (A * (R - 1)) = 4 * A * M * (M - 1) * R1 * (R - 1) := by ring
        linarith
      have hcore : 0 < R1 * (M - 3 * R + 3) + R * (R - 1) := by
        have hdecomp : R1 * (M - 3 * R + 3) + R * (R - 1) =
            (R1 - R) ^ 2 + R1 * (M - R - R1) + 2 * R + 3 * (R1 - R) := by ring
        have hnonneg1 : 0 ≤ (R1 - R) ^ 2 := sq_nonneg _
        have hnonneg2 : 0 ≤ R1 * (M - R - R1) := mul_nonneg hR1pos.le (by linarith)
        linarith
      have hlhs : 4 * A * M * (M - 1) * R1 * (R - 1) <
          R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) := by
        have hid2 : R1 * (M + R - 1) * (A * M * (M - 1)) + (R - 1) * (A * R * M * (M - 1)) -
            4 * A * M * (M - 1) * R1 * (R - 1) =
            (A * M * (M - 1)) * (R1 * (M - 3 * R + 3) + R * (R - 1)) := by ring
        have hpos_f : 0 < A * M * (M - 1) := mul_pos (mul_pos hA hMpos) hM1
        have := mul_pos hpos_f hcore
        linarith
      linarith
    exact hfinal

/-- Corollary A1: Every vertex has degree < 2n/5. -/

lemma five_mul_deg_le_two_mul_card {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : G.CliqueFree 3)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (u : V) : 5 * G.degree u ≤ 2 * Fintype.card V := by
  have hind : G.IsIndepSet (G.neighborSet u) := by
    intro a ha b hb _ hab
    exact not_adj_of_cliqueFree_three hTF ha hab hb
  have hlt := five_mul_indep_lt_two_mul_card G hTF hH (G.neighborSet u) hind
  have hcard : (G.neighborSet u).ncard = G.degree u := by
    classical
    rw [Set.ncard_eq_toFinset_card', ← SimpleGraph.card_neighborFinset_eq_degree]
    refine congrArg Finset.card ?_
    ext x
    simp [SimpleGraph.mem_neighborSet]
  rw [hcard] at hlt
  omega
end DegCap



/-- Case B with edge count `1000 * |E(G)| ≤ 171 * n²`: every distinct non-adjacent pair has
    neighborhood union of size at most `n / 2`. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 * (G.neighborSet u ∪ G.neighborSet v).ncard ≤ Fintype.card V) →
    1000 * G.edgeSet.ncard ≤ 171 * Fintype.card V ^ 2 →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

/-- Case A: some distinct non-adjacent pair has neighborhood union strictly larger than `n / 2`. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v ∧
      Fintype.card V < 2 * (G.neighborSet u ∪ G.neighborSet v).ncard) →
    (∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) →
    ¬ G.CliqueFree 3

/-- Case B with `171 * n² < 1000 * |E(G)|` is excluded unconditionally by the order-6
    flag-algebra certificate; the remaining cases are `H1` and `H2`. -/
theorem main : H1 → H2 → type_of% @Erdos128.erdos_128 := by
  intro h1 h2 V _ G hH hTF
  classical
  by_cases hcaseB : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      2 * (Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w)).card ≤ Fintype.card V
  · have hcaseB_set : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
        2 * (G.neighborSet u ∪ G.neighborSet v).ncard ≤ Fintype.card V := by
      intro u v hne hnadj
      have hEq : (G.neighborSet u ∪ G.neighborSet v) =
          ((Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w) : Finset V) : Set V) := by
        ext w
        simp [SimpleGraph.mem_neighborSet]
      rw [hEq, Set.ncard_coe_finset]
      exact hcaseB u v hne hnadj
    have hdeg : ∀ u : V, 5 * G.degree u ≤ 2 * Fintype.card V :=
      DegCap.five_mul_deg_le_two_mul_card G hTF hH
    have hle : 1000 * G.edgeSet.ncard ≤ 171 * Fintype.card V ^ 2 :=
      E128CaseB.caseB_degCap_edge_density_bound G hTF hdeg hcaseB
    exact h1 V G hcaseB_set hle hH hTF
  · push Not at hcaseB
    obtain ⟨u, v, hne, hnadj, hgt⟩ := hcaseB
    have hgt_set : Fintype.card V < 2 * (G.neighborSet u ∪ G.neighborSet v).ncard := by
      have hEq : (G.neighborSet u ∪ G.neighborSet v) =
          ((Finset.univ.filter (fun w => G.Adj u w ∨ G.Adj v w) : Finset V) : Set V) := by
        ext w
        simp [SimpleGraph.mem_neighborSet]
      rw [hEq, Set.ncard_coe_finset]
      exact hgt
    exact h2 V G ⟨u, v, hne, hnadj, hgt_set⟩ hH hTF

end OMA.R_Erdos128_erdos_128_R9

