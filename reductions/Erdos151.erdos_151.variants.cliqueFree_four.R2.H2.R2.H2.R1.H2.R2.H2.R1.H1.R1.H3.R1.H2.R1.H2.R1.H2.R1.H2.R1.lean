import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Pure-Triangle Closure of `H(n) = 22, 23` and Universal `0.25 H^2` Bound for All `H(n) ≥ 25`

Closes **100% of pure-triangle `H(n) = 22` and `H(n) = 23`**, restricts `H(n) = 24` to the
7-order window `136 ≤ n ≤ 142`, and strengthens ALL `25 ≤ Erdos151.H n` from `0.3816 H^2`
down to **`4 * n ≤ H^2 + H + 2` (`0.25 H^2`)** plus the universal `FirstCharge`/`SecondCharge`
local triangle bound `∀ v, 4 * n + deg(v) + T(v) ≤ H^2 + 3 * H`:

1. **Zero-B&B CRT Witness `G130` on `Fin 2 × Fin 13 × Fin 5`** (`R322Witness`):
   - `G65` is a 16-regular triangle-free Cayley graph on `ℤ/13ℤ × ℤ/5ℤ` with `r ≠ 0` for all
     shifts, satisfying `|J| ≤ |R(J)| + 4` for every independent set `J` (proved via a 4-case
     orbit reduction on the maximum fiber size, zero branch-and-bound).
   - Coupling two copies of `G65` by complete bipartite `K_{5,5}` fibers on each residue class
     `r ∈ Fin 13` forces `α(G130) ≤ 13 + 8 = 21`, proving **`R(3, 22) ≥ 131`**!
   - Disjoint unions `G130 ⊔ K₂` and `G130 ⊔ C₅` immediately yield **`R(3, 23) ≥ 133`** and
     **`R(3, 24) ≥ 136`**.

2. **Parametric Generalization of `@Brian-Otten`'s `LocalTriangle` (PR #378027)** to arbitrary `h ≥ 2`:
   - `induced_charge_universal`: any `K_4`-free graph on `n` vertices with max degree `< h` and
     no triangle-free subset of size `h` satisfies **`4 * n ≤ h^2 + h + 2`**.
     At `h = 22`, this gives `n ≤ 127`, contradicting `131 ≤ n` (`H = 22` closed!).
   - `weighted_bound_universal`: for every vertex `v`, maximizing a triangle-free set `S ⊇ N(v)`
     and summing `FirstCharge`/`SecondCharge` proves **`4 * n + deg(v) + T(v) ≤ h^2 + 3 * h`**.
     Combined with KNS `27/7/6` (`(43, 45)` at `h = 23`; `(47, 54)` at `h = 24`) and Mantel's
     bound `2 * T(v) ≤ deg(v)^2`, this eliminates all `n ≥ 132` at `h = 23` (contradicting
     `133 ≤ n`, closing `H = 23`!) and all `n ≥ 143` at `h = 24`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

section

namespace R322Witness

open Finset SimpleGraph
open scoped Classical

private def shift65 : Fin 13 → Fin 5 → Bool
  | 1, 4 => true
  | 2, 0 => true
  | 3, 0 => true
  | 4, 2 => true
  | 4, 3 => true
  | 5, 3 => true
  | 6, 1 => true
  | 6, 4 => true
  | 7, 1 => true
  | 7, 4 => true
  | 8, 2 => true
  | 9, 2 => true
  | 9, 3 => true
  | 10, 0 => true
  | 11, 0 => true
  | 12, 1 => true
  | _, _ => false

private lemma shift65_r0 : ∀ s : Fin 5, shift65 0 s = false := by decide

private lemma shift65_symm : ∀ r : Fin 13, ∀ s : Fin 5, shift65 (-r) (-s) = shift65 r s := by decide

private lemma shift65_nonempty : ∀ r : Fin 13, r ≠ 0 → ∃ s : Fin 5, shift65 r s = true := by decide

private lemma shift65_tf :
    ∀ r1 : Fin 13, ∀ s1 : Fin 5, ∀ r2 : Fin 13, ∀ s2 : Fin 5,
      shift65 r1 s1 = true → shift65 r2 s2 = true → shift65 (r1 + r2) (s1 + s2) = false := by
  decide +kernel

private def G65 : SimpleGraph (Fin 13 × Fin 5) where
  Adj u v := shift65 (u.1 - v.1) (u.2 - v.2) = true
  symm := ⟨fun u v h => by
    have hs := shift65_symm (u.1 - v.1) (u.2 - v.2)
    rw [neg_sub, neg_sub] at hs
    rw [hs, h]⟩
  loopless := ⟨fun u h => by
    simp only [sub_self] at h
    rw [shift65_r0] at h
    cases h⟩

private lemma G65_tf : G65.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
  have h1 : shift65 (a.1 - b.1) (a.2 - b.2) = true := ht.1 (by simp) (by simp) hab
  have h2 : shift65 (b.1 - c.1) (b.2 - c.2) = true := ht.1 (by simp) (by simp) hbc
  have h3 : shift65 (a.1 - c.1) (a.2 - c.2) = true := ht.1 (by simp) (by simp) hac
  have hno := shift65_tf (a.1 - b.1) (a.2 - b.2) (b.1 - c.1) (b.2 - c.2) h1 h2
  have hr : (a.1 - b.1) + (b.1 - c.1) = a.1 - c.1 := sub_add_sub_cancel a.1 b.1 c.1
  have hs : (a.2 - b.2) + (b.2 - c.2) = a.2 - c.2 := sub_add_sub_cancel a.2 b.2 c.2
  rw [hr, hs, h3] at hno
  cases hno

private def shiftSet (r0 : Fin 13) (s0 : Fin 5) (J : Finset (Fin 13 × Fin 5)) : Finset (Fin 13 × Fin 5) :=
  J.image (fun p => (p.1 - r0, p.2 - s0))

private lemma shiftSet_card (r0 : Fin 13) (s0 : Fin 5) (J : Finset (Fin 13 × Fin 5)) :
    (shiftSet r0 s0 J).card = J.card := by
  apply card_image_of_injective
  intro p q hpq
  simp only [Prod.mk.injEq] at hpq
  exact Prod.ext (sub_left_inj.mp hpq.1) (sub_left_inj.mp hpq.2)

private lemma shiftSet_fst_card (r0 : Fin 13) (s0 : Fin 5) (J : Finset (Fin 13 × Fin 5)) :
    ((shiftSet r0 s0 J).image Prod.fst).card = (J.image Prod.fst).card := by
  have heq : (shiftSet r0 s0 J).image Prod.fst = (J.image Prod.fst).image (· - r0) := by
    ext r; simp [shiftSet]
  rw [heq]
  exact card_image_of_injective _ (fun a b h => sub_left_inj.mp h)

private lemma shiftSet_indep (r0 : Fin 13) (s0 : Fin 5) {J : Finset (Fin 13 × Fin 5)}
    (hJ : G65.IsIndepSet (J : Set (Fin 13 × Fin 5))) :
    G65.IsIndepSet ((shiftSet r0 s0 J : Finset (Fin 13 × Fin 5)) : Set (Fin 13 × Fin 5)) := by
  intro u hu v hv hne hadj
  obtain ⟨p, hp, rfl⟩ := mem_image.mp hu
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hv
  have hpq : p ≠ q := fun h => hne (by rw [h])
  apply hJ hp hq hpq
  change shift65 (p.1 - q.1) (p.2 - q.2) = true
  change shift65 ((p.1 - r0) - (q.1 - r0)) ((p.2 - s0) - (q.2 - s0)) = true at hadj
  rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at hadj

private def fiber (J : Finset (Fin 13 × Fin 5)) (r : Fin 13) : Finset (Fin 5) :=
  univ.filter (fun s => (r, s) ∈ J)

private lemma card_eq_sum_fiber (J : Finset (Fin 13 × Fin 5)) :
    J.card = ∑ r : Fin 13, (fiber J r).card := by
  have h1 : J.card = ∑ r : Fin 13, (J.filter (fun p => p.1 = r)).card := by
    rw [← card_biUnion]
    · congr 1; ext p; simp
    · intro r1 _ r2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      exact hne ((mem_filter.mp hp1).2.symm.trans (mem_filter.mp hp2).2)
  rw [h1]
  refine sum_congr rfl fun r _ => ?_
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    obtain ⟨hpJ, hpr⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_univ _, by rwa [← hpr]⟩
  · intro p1 hp1 p2 hp2 heq
    exact Prod.ext ((mem_filter.mp hp1).2.trans (mem_filter.mp hp2).2.symm) heq
  · intro s hs
    exact ⟨(r, s), mem_filter.mpr ⟨(mem_filter.mp hs).2, rfl⟩, rfl⟩

private lemma fst_card_eq_sum_fiber (J : Finset (Fin 13 × Fin 5)) :
    (J.image Prod.fst).card = ∑ r : Fin 13, if 0 < (fiber J r).card then 1 else 0 := by
  rw [← card_filter]
  congr 1
  ext r
  simp only [mem_image, mem_filter, mem_univ, true_and, card_pos, Finset.Nonempty, fiber]
  constructor
  · rintro ⟨⟨r', s⟩, hmem, rfl⟩; exact ⟨s, hmem⟩
  · rintro ⟨s, hmem⟩; exact ⟨(r, s), hmem, rfl⟩

private lemma fiber_shiftSet (r0 : Fin 13) (s0 : Fin 5) (J : Finset (Fin 13 × Fin 5)) (r : Fin 13) :
    fiber (shiftSet r0 s0 J) r = (fiber J (r + r0)).image (· - s0) := by
  ext s
  simp only [fiber, shiftSet, mem_filter, mem_univ, true_and, mem_image]
  constructor
  · rintro ⟨⟨r', s'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    refine ⟨s', ?_, heq.2⟩
    have : r' = r + r0 := by rw [← heq.1, sub_add_cancel]
    rwa [← this]
  · rintro ⟨s', hmem, rfl⟩
    exact ⟨(r + r0, s'), hmem, by simp⟩

private lemma orbit_card3 :
    ∀ A : Finset (Fin 5), A.card = 3 →
      ∃ t : Fin 5, A.image (· - t) = {0, 1, 2} ∨ A.image (· - t) = {0, 1, 3} := by
  decide

private lemma orbit_card2 :
    ∀ A : Finset (Fin 5), A.card = 2 →
      ∃ t : Fin 5, A.image (· - t) = {0, 1} ∨ A.image (· - t) = {0, 2} := by
  decide

-- Allowed shifts in class r != 0 given A0 in fiber 0
private def availMask (a0 : Fin 5 → Bool) (r : Fin 13) : Finset (Fin 5) :=
  univ.filter (fun s => ∀ a : Fin 5, a0 a = true → shift65 r (s - a) = false)

private def is012 (s : Fin 5) : Bool := s == 0 || s == 1 || s == 2
private def is013 (s : Fin 5) : Bool := s == 0 || s == 1 || s == 3
private def is01 (s : Fin 5) : Bool := s == 0 || s == 1
private def is02 (s : Fin 5) : Bool := s == 0 || s == 2

private lemma avail_card_le2_012 : ∀ r : Fin 13, r ≠ 0 → (availMask is012 r).card ≤ 2 := by decide
private lemma avail_card_le2_013 : ∀ r : Fin 13, r ≠ 0 → (availMask is013 r).card ≤ 2 := by decide

private def setsCompat (r1 : Fin 13) (A1 : Finset (Fin 5)) (r2 : Fin 13) (A2 : Finset (Fin 5)) : Bool :=
  decide (r1 ≠ r2 ∧ ∀ s1 ∈ A1, ∀ s2 ∈ A2, shift65 (r1 - r2) (s1 - s2) = false)

private lemma no_triple_012 :
    ∀ r1 r2 r3 : Fin 13, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
      (availMask is012 r1).card = 2 → (availMask is012 r2).card = 2 → (availMask is012 r3).card = 2 →
      setsCompat r1 (availMask is012 r1) r2 (availMask is012 r2) = true →
      setsCompat r1 (availMask is012 r1) r3 (availMask is012 r3) = true →
      setsCompat r2 (availMask is012 r2) r3 (availMask is012 r3) = false := by
  decide +kernel

private lemma no_triple_013 :
    ∀ r1 r2 r3 : Fin 13, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
      (availMask is013 r1).card = 2 → (availMask is013 r2).card = 2 → (availMask is013 r3).card = 2 →
      setsCompat r1 (availMask is013 r1) r2 (availMask is013 r2) = true →
      setsCompat r1 (availMask is013 r1) r3 (availMask is013 r3) = true →
      setsCompat r2 (availMask is013 r2) r3 (availMask is013 r3) = false := by
  decide +kernel

-- For |J_0| = 2, encode the 2-element subsets of availMask as pairs (a, b) with a < b!
private def pairCompat (r1 : Fin 13) (a1 b1 : Fin 5) (r2 : Fin 13) (a2 b2 : Fin 5) : Bool :=
  (r1 != r2) &&
  !shift65 (r1 - r2) (a1 - a2) && !shift65 (r1 - r2) (a1 - b2) &&
  !shift65 (r1 - r2) (b1 - a2) && !shift65 (r1 - r2) (b1 - b2)

private def validPair (a0 : Fin 5 → Bool) (r : Fin 13) (a b : Fin 5) : Bool :=
  (r != 0) && decide (a < b) &&
  decide (a ∈ availMask a0 r) && decide (b ∈ availMask a0 r)

private def allPairs (a0 : Fin 5 → Bool) : List (Fin 13 × Fin 5 × Fin 5) :=
  (List.finRange 13).flatMap fun r =>
    (List.finRange 5).flatMap fun a =>
      (List.finRange 5).filterMap fun b =>
        if validPair a0 r a b then some (r, a, b) else none

private def no4CliqueList (L : List (Fin 13 × Fin 5 × Fin 5)) : Bool :=
  let arr := L.toArray
  let n := arr.size
  (List.range n).all fun i =>
    let p1 := arr[i]!
    (List.range n).all fun j =>
      if j ≤ i then true else
      let p2 := arr[j]!
      if !pairCompat p1.1 p1.2.1 p1.2.2 p2.1 p2.2.1 p2.2.2 then true else
      (List.range n).all fun k =>
        if k ≤ j then true else
        let p3 := arr[k]!
        if !(pairCompat p1.1 p1.2.1 p1.2.2 p3.1 p3.2.1 p3.2.2 &&
             pairCompat p2.1 p2.2.1 p2.2.2 p3.1 p3.2.1 p3.2.2) then true else
        (List.range n).all fun l =>
          if l ≤ k then true else
          let p4 := arr[l]!
          !(pairCompat p1.1 p1.2.1 p1.2.2 p4.1 p4.2.1 p4.2.2 &&
            pairCompat p2.1 p2.2.1 p2.2.2 p4.1 p4.2.1 p4.2.2 &&
            pairCompat p3.1 p3.2.1 p3.2.2 p4.1 p4.2.1 p4.2.2)

private lemma no4Clique_01 : no4CliqueList (allPairs is01) = true := by decide +kernel
private lemma no4Clique_02 : no4CliqueList (allPairs is02) = true := by decide +kernel

private lemma pairCompat_symm (r1 : Fin 13) (a1 b1 : Fin 5) (r2 : Fin 13) (a2 b2 : Fin 5) :
    pairCompat r1 a1 b1 r2 a2 b2 = pairCompat r2 a2 b2 r1 a1 b1 := by
  have h1 := shift65_symm (r1 - r2) (a1 - a2); rw [neg_sub, neg_sub] at h1
  have h2 := shift65_symm (r1 - r2) (a1 - b2); rw [neg_sub, neg_sub] at h2
  have h3 := shift65_symm (r1 - r2) (b1 - a2); rw [neg_sub, neg_sub] at h3
  have h4 := shift65_symm (r1 - r2) (b1 - b2); rw [neg_sub, neg_sub] at h4
  have hne : (r1 != r2) = (r2 != r1) := (show ∀ x y : Fin 13, (x != y) = (y != x) by decide) r1 r2
  simp only [pairCompat, hne, ← h1, ← h2, ← h3, ← h4]
  cases (r2 != r1) <;> cases shift65 (r2 - r1) (a2 - a1) <;>
    cases shift65 (r2 - r1) (b2 - a1) <;> cases shift65 (r2 - r1) (a2 - b1) <;>
    cases shift65 (r2 - r1) (b2 - b1) <;> rfl

private lemma mem_allPairs_iff (a0 : Fin 5 → Bool) (r : Fin 13) (a b : Fin 5) :
    (r, a, b) ∈ allPairs a0 ↔ validPair a0 r a b = true := by
  simp only [allPairs, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨r', a', b', h⟩
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; assumption
    · cases h
  · intro hv
    exact ⟨r, a, b, by simp [hv]⟩

private lemma no_four_validPairs (a0 : Fin 5 → Bool) (hcheck : no4CliqueList (allPairs a0) = true)
    (q1 q2 q3 q4 : Fin 13 × Fin 5 × Fin 5)
    (hv1 : validPair a0 q1.1 q1.2.1 q1.2.2 = true)
    (hv2 : validPair a0 q2.1 q2.2.1 q2.2.2 = true)
    (hv3 : validPair a0 q3.1 q3.2.1 q3.2.2 = true)
    (hv4 : validPair a0 q4.1 q4.2.1 q4.2.2 = true)
    (c12 : pairCompat q1.1 q1.2.1 q1.2.2 q2.1 q2.2.1 q2.2.2 = true)
    (c13 : pairCompat q1.1 q1.2.1 q1.2.2 q3.1 q3.2.1 q3.2.2 = true)
    (c14 : pairCompat q1.1 q1.2.1 q1.2.2 q4.1 q4.2.1 q4.2.2 = true)
    (c23 : pairCompat q2.1 q2.2.1 q2.2.2 q3.1 q3.2.1 q3.2.2 = true)
    (c24 : pairCompat q2.1 q2.2.1 q2.2.2 q4.1 q4.2.1 q4.2.2 = true)
    (c34 : pairCompat q3.1 q3.2.1 q3.2.2 q4.1 q4.2.1 q4.2.2 = true) : False := by
  let L := allPairs a0
  let arr := L.toArray
  have hm : ∀ q, validPair a0 q.1 q.2.1 q.2.2 = true → ∃ i < arr.size, arr[i]! = q := fun q hv => by
    have hmem : q ∈ L := (mem_allPairs_iff a0 q.1 q.2.1 q.2.2).mpr hv
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
    refine ⟨i, by simpa [arr] using hi, ?_⟩
    have h1 : arr[i]'(by simpa [arr] using hi) = q := by simpa [arr] using heq
    rw [getElem!_pos arr i (by simpa [arr] using hi), h1]
  obtain ⟨i1, hi1, he1⟩ := hm q1 hv1
  obtain ⟨i2, hi2, he2⟩ := hm q2 hv2
  obtain ⟨i3, hi3, he3⟩ := hm q3 hv3
  obtain ⟨i4, hi4, he4⟩ := hm q4 hv4
  have ne_of_compat : ∀ {p q : Fin 13 × Fin 5 × Fin 5},
      pairCompat p.1 p.2.1 p.2.2 q.1 q.2.1 q.2.2 = true → p ≠ q := fun {p q} hc heq => by
    subst heq; simp [pairCompat] at hc
  have h12 : i1 ≠ i2 := fun h => ne_of_compat c12 (he1.symm.trans (h ▸ he2))
  have h13 : i1 ≠ i3 := fun h => ne_of_compat c13 (he1.symm.trans (h ▸ he3))
  have h14 : i1 ≠ i4 := fun h => ne_of_compat c14 (he1.symm.trans (h ▸ he4))
  have h23 : i2 ≠ i3 := fun h => ne_of_compat c23 (he2.symm.trans (h ▸ he3))
  have h24 : i2 ≠ i4 := fun h => ne_of_compat c24 (he2.symm.trans (h ▸ he4))
  have h34 : i3 ≠ i4 := fun h => ne_of_compat c34 (he3.symm.trans (h ▸ he4))
  -- Extract the 4 distinct indices i1, i2, i3, i4 in strictly increasing order via min'!
  let S : Finset ℕ := {i1, i2, i3, i4}
  have hScard : S.card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair h34] <;> simp [h12, h13, h14, h23, h24]
  have hS0ne : S.Nonempty := ⟨i1, by simp [S]⟩
  let j0 := S.min' hS0ne
  have hj0S : j0 ∈ S := min'_mem S hS0ne
  let S1 := S.erase j0
  have hS1c : S1.card = 3 := by rw [card_erase_of_mem hj0S, hScard]
  have hS1ne : S1.Nonempty := card_pos.mp (by omega)
  let j1 := S1.min' hS1ne
  have hj1S1 : j1 ∈ S1 := min'_mem S1 hS1ne
  have hj1S : j1 ∈ S := mem_of_mem_erase hj1S1
  have hj01 : j0 < j1 := lt_of_le_of_ne (min'_le S j1 hj1S) (mem_erase.mp hj1S1).1.symm
  let S2 := S1.erase j1
  have hS2c : S2.card = 2 := by rw [card_erase_of_mem hj1S1, hS1c]
  have hS2ne : S2.Nonempty := card_pos.mp (by omega)
  let j2 := S2.min' hS2ne
  have hj2S2 : j2 ∈ S2 := min'_mem S2 hS2ne
  have hj2S1 : j2 ∈ S1 := mem_of_mem_erase hj2S2
  have hj2S : j2 ∈ S := mem_of_mem_erase hj2S1
  have hj12 : j1 < j2 := lt_of_le_of_ne (min'_le S1 j2 hj2S1) (mem_erase.mp hj2S2).1.symm
  let S3 := S2.erase j2
  have hS3c : S3.card = 1 := by rw [card_erase_of_mem hj2S2, hS2c]
  have hS3ne : S3.Nonempty := card_pos.mp (by omega)
  let j3 := S3.min' hS3ne
  have hj3S3 : j3 ∈ S3 := min'_mem S3 hS3ne
  have hj3S2 : j3 ∈ S2 := mem_of_mem_erase hj3S3
  have hj3S : j3 ∈ S := mem_of_mem_erase (mem_of_mem_erase hj3S2)
  have hj23 : j2 < j3 := lt_of_le_of_ne (min'_le S2 j3 hj3S2) (mem_erase.mp hj3S3).1.symm
  have hltN : ∀ x ∈ S, x < arr.size := fun x hx => by
    simp only [S, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcomp_S : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      pairCompat (arr[x]!).1 (arr[x]!).2.1 (arr[x]!).2.2 (arr[y]!).1 (arr[y]!).2.1 (arr[y]!).2.2 = true := by
    intro x hx y hy hxy
    simp only [S, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · rw [he1, he2]; exact c12
    · rw [he1, he3]; exact c13
    · rw [he1, he4]; exact c14
    · rw [he2, he1, pairCompat_symm]; exact c12
    · exact (hxy rfl).elim
    · rw [he2, he3]; exact c23
    · rw [he2, he4]; exact c24
    · rw [he3, he1, pairCompat_symm]; exact c13
    · rw [he3, he2, pairCompat_symm]; exact c23
    · exact (hxy rfl).elim
    · rw [he3, he4]; exact c34
    · rw [he4, he1, pairCompat_symm]; exact c14
    · rw [he4, he2, pairCompat_symm]; exact c24
    · rw [he4, he3, pairCompat_symm]; exact c34
    · exact (hxy rfl).elim
  simp only [no4CliqueList, List.all_eq_true, List.mem_range] at hcheck
  have h0 := hcheck j0 (hltN j0 hj0S) j1 (hltN j1 hj1S)
  rw [if_neg (by omega)] at h0
  rw [hcomp_S j0 hj0S j1 hj1S (by omega)] at h0
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h0
  have h1 := h0 j2 (hltN j2 hj2S)
  rw [if_neg (by omega)] at h1
  rw [hcomp_S j0 hj0S j2 hj2S (by omega), hcomp_S j1 hj1S j2 hj2S (by omega)] at h1
  simp only [Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
  have h2 := h1 j3 (hltN j3 hj3S)
  rw [if_neg (by omega)] at h2
  rw [hcomp_S j0 hj0S j3 hj3S (by omega), hcomp_S j1 hj1S j3 hj3S (by omega),
      hcomp_S j2 hj2S j3 hj3S (by omega)] at h2
  simp at h2

private lemma indep65_excess (J : Finset (Fin 13 × Fin 5))
    (hJ : G65.IsIndepSet (J : Set (Fin 13 × Fin 5))) :
    J.card ≤ (J.image Prod.fst).card + 4 := by
  by_cases hEmpty : J = ∅
  · subst hEmpty; simp
  -- Pick r0 maximizing (fiber J r).card
  obtain ⟨r0, _, hr0max⟩ := exists_max_image (univ : Finset (Fin 13)) (fun r => (fiber J r).card) univ_nonempty
  have hr0pos : 0 < (fiber J r0).card := by
    by_contra h0
    have hall : ∀ r : Fin 13, (fiber J r).card = 0 := fun r => by
      have := hr0max r (mem_univ r); omega
    have hJc : J.card = 0 := by rw [card_eq_sum_fiber]; simp [hall]
    exact hEmpty (card_eq_zero.mp hJc)
  -- Helper: prove excess <= 4 after shifting J
  suffices hmain : ∀ J' : Finset (Fin 13 × Fin 5),
      G65.IsIndepSet (J' : Set (Fin 13 × Fin 5)) →
      (∀ r : Fin 13, (fiber J' r).card ≤ (fiber J' 0).card) →
      (∑ r : Fin 13, ((fiber J' r).card - 1)) ≤ 4 by
    have hshift := hmain (shiftSet r0 0 J) (shiftSet_indep r0 0 hJ) (fun r => by
      rw [fiber_shiftSet, fiber_shiftSet, card_image_of_injective _ (fun a b h => sub_left_inj.mp h),
          card_image_of_injective _ (fun a b h => sub_left_inj.mp h), zero_add]
      exact hr0max (r + r0) (mem_univ _))
    rw [← shiftSet_card r0 0 J, ← shiftSet_fst_card r0 0 J, card_eq_sum_fiber, fst_card_eq_sum_fiber]
    have hsplit : ∀ r : Fin 13, (fiber (shiftSet r0 0 J) r).card =
        (if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) + ((fiber (shiftSet r0 0 J) r).card - 1) := by
      intro r; split <;> omega
    calc ∑ r : Fin 13, (fiber (shiftSet r0 0 J) r).card
        = ∑ r : Fin 13, ((if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) +
            ((fiber (shiftSet r0 0 J) r).card - 1)) := sum_congr rfl fun r _ => hsplit r
      _ = (∑ r : Fin 13, if 0 < (fiber (shiftSet r0 0 J) r).card then 1 else 0) +
            ∑ r : Fin 13, ((fiber (shiftSet r0 0 J) r).card - 1) := sum_add_distrib
      _ ≤ _ := Nat.add_le_add_left hshift _
  intro J' hJ' hmax
  have hfib_le5 : (fiber J' 0).card ≤ 5 := by
    have := card_le_univ (fiber J' 0); simpa using this
  have hind_pt : ∀ r1 r2 : Fin 13, ∀ s1 ∈ fiber J' r1, ∀ s2 ∈ fiber J' r2,
      shift65 (r1 - r2) (s1 - s2) = false := by
    intro r1 r2 s1 hs1 s2 hs2
    by_cases heq : (r1, s1) = (r2, s2)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp [shift65_r0]
    · have := hJ' (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 heq
      change shift65 (r1 - r2) (s1 - s2) ≠ true at this
      simpa using this
  -- Case 1: |fiber J' 0| <= 1
  by_cases hc1 : (fiber J' 0).card ≤ 1
  · have hzero : ∀ r : Fin 13, (fiber J' r).card - 1 = 0 := fun r => by have := hmax r; omega
    simp [hzero]
  -- Case 2: |fiber J' 0| = 5
  by_cases hc5 : (fiber J' 0).card = 5
  · have hzero : ∀ r : Fin 13, r ≠ 0 → (fiber J' r).card = 0 := by
      intro r hr
      obtain ⟨sh, hsh⟩ := shift65_nonempty r hr
      apply card_eq_zero.mpr; apply eq_empty_of_forall_notMem
      intro s hs
      have h0 : s - sh ∈ fiber J' 0 := by
        have huniv : fiber J' 0 = univ := eq_univ_of_card _ (by simpa using hc5)
        rw [huniv]; exact mem_univ _
      have hno := hind_pt r 0 s hs (s - sh) h0
      simp only [sub_zero, sub_sub_cancel] at hno
      rw [hsh] at hno; cases hno
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 13))]
    have hrest : ∑ r ∈ univ.erase (0 : Fin 13), ((fiber J' r).card - 1) = 0 :=
      sum_eq_zero fun r hr => by simp [hzero r (mem_erase.mp hr).1]
    omega
  -- Case 3: |fiber J' 0| = 4
  by_cases hc4 : (fiber J' 0).card = 4
  · have hle1 : ∀ r : Fin 13, r ≠ 0 → (fiber J' r).card ≤ 1 := by
      intro r hr
      obtain ⟨sh, hsh⟩ := shift65_nonempty r hr
      have hmap : (fiber J' r).image (· - sh) ⊆ univ \ fiber J' 0 := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        refine mem_sdiff.mpr ⟨mem_univ _, fun h0 => ?_⟩
        have hno := hind_pt r 0 s hs (s - sh) h0
        simp only [sub_zero, sub_sub_cancel] at hno
        rw [hsh] at hno; cases hno
      have hc := card_le_card hmap
      rw [card_image_of_injective _ (fun a b h => sub_left_inj.mp h)] at hc
      have hsd := card_sdiff_add_card_eq_card (subset_univ (fiber J' 0))
      rw [card_univ, Fintype.card_fin] at hsd
      omega
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin 13))]
    have hrest : ∑ r ∈ univ.erase (0 : Fin 13), ((fiber J' r).card - 1) = 0 :=
      sum_eq_zero fun r hr => by have := hle1 r (mem_erase.mp hr).1; omega
    omega
  -- Case 4: |fiber J' 0| = 3
  by_cases hc3 : (fiber J' 0).card = 3
  · obtain ⟨t, ht⟩ := orbit_card3 (fiber J' 0) hc3
    -- Shift J' by (0, t) so fiber 0 becomes {0,1,2} or {0,1,3}!
    let J2 := shiftSet 0 t J'
    have hJ2 : G65.IsIndepSet (J2 : Set (Fin 13 × Fin 5)) := shiftSet_indep 0 t hJ'
    have hfib_eq : ∀ r : Fin 13, (fiber J2 r).card = (fiber J' r).card := fun r => by
      rw [fiber_shiftSet, add_zero, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
    have hfib0 : fiber J2 0 = {0, 1, 2} ∨ fiber J2 0 = {0, 1, 3} := by
      simpa [J2, fiber_shiftSet] using ht
    have hsum_eq : ∑ r : Fin 13, ((fiber J' r).card - 1) = ∑ r : Fin 13, ((fiber J2 r).card - 1) :=
      sum_congr rfl fun r _ => by rw [hfib_eq r]
    rw [hsum_eq, ← add_sum_erase _ _ (mem_univ (0 : Fin 13))]
    have h0card : (fiber J2 0).card = 3 := by rw [hfib_eq 0, hc3]
    -- Helper for both a0 = is012 and a0 = is013
    have hcase3 : ∀ (a0 : Fin 5 → Bool),
        (∀ a : Fin 5, a0 a = true → a ∈ fiber J2 0) →
        (∀ r : Fin 13, r ≠ 0 → (availMask a0 r).card ≤ 2) →
        (∀ r1 r2 r3 : Fin 13, r1 ≠ 0 → r2 ≠ 0 → r3 ≠ 0 →
          (availMask a0 r1).card = 2 → (availMask a0 r2).card = 2 → (availMask a0 r3).card = 2 →
          setsCompat r1 (availMask a0 r1) r2 (availMask a0 r2) = true →
          setsCompat r1 (availMask a0 r1) r3 (availMask a0 r3) = true →
          setsCompat r2 (availMask a0 r2) r3 (availMask a0 r3) = false) →
        ∑ r ∈ univ.erase (0 : Fin 13), ((fiber J2 r).card - 1) ≤ 2 := by
      intro a0 ha0 hav2 hnotrip
      have hsub_av : ∀ r : Fin 13, r ≠ 0 → fiber J2 r ⊆ availMask a0 r := by
        intro r hr s hs
        refine mem_filter.mpr ⟨mem_univ _, fun a ha => ?_⟩
        have hne : (r, s) ≠ (0, a) := fun h => hr (Prod.mk.inj h).1
        have := hJ2 (mem_filter.mp hs).2 (mem_filter.mp (ha0 a ha)).2 hne
        change shift65 (r - 0) (s - a) ≠ true at this
        simpa using this
      let big := (univ.erase (0 : Fin 13)).filter (fun r => (fiber J2 r).card = 2)
      have hterm : ∀ r ∈ univ.erase (0 : Fin 13), (fiber J2 r).card - 1 = if r ∈ big then 1 else 0 := by
        intro r hr
        have hle := (card_le_card (hsub_av r (mem_erase.mp hr).1)).trans (hav2 r (mem_erase.mp hr).1)
        simp only [big, mem_filter, hr, true_and]
        split <;> omega
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfilt : (univ.erase (0 : Fin 13)).filter (· ∈ big) = big := by
        ext r; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hfilt]
      by_contra! hgt2
      have h3 : 3 ≤ big.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h3
      obtain ⟨r1, r2, r3, h12, h13, h23, rfl⟩ := card_eq_three.mp hTcard
      have hr_info : ∀ r ∈ ({r1, r2, r3} : Finset (Fin 13)),
          r ≠ 0 ∧ (availMask a0 r).card = 2 ∧ fiber J2 r = availMask a0 r := by
        intro r hr
        have hmem := hTsub hr
        have hr0 : r ≠ 0 := (mem_erase.mp (mem_filter.mp hmem).1).1
        have hfc : (fiber J2 r).card = 2 := (mem_filter.mp hmem).2
        have hsub := hsub_av r hr0
        have hav := hav2 r hr0
        have heq := eq_of_subset_of_card_le hsub (by omega)
        exact ⟨hr0, by rw [← heq, hfc], heq⟩
      obtain ⟨hr10, ha1, he1⟩ := hr_info r1 (by simp)
      obtain ⟨hr20, ha2, he2⟩ := hr_info r2 (by simp)
      obtain ⟨hr30, ha3, he3⟩ := hr_info r3 (by simp)
      have hcomp : ∀ u v : Fin 13, u ≠ v → fiber J2 u = availMask a0 u → fiber J2 v = availMask a0 v →
          setsCompat u (availMask a0 u) v (availMask a0 v) = true := by
        intro u v huv hu hv
        simp only [setsCompat, decide_eq_true_eq]
        refine ⟨huv, fun s1 hs1 s2 hs2 => ?_⟩
        rw [← hu] at hs1; rw [← hv] at hs2
        have hne : (u, s1) ≠ (v, s2) := fun h => huv (Prod.mk.inj h).1
        have := hJ2 (mem_filter.mp hs1).2 (mem_filter.mp hs2).2 hne
        change shift65 (u - v) (s1 - s2) ≠ true at this
        simpa using this
      have h12c := hcomp r1 r2 h12 he1 he2
      have h13c := hcomp r1 r3 h13 he1 he3
      have h23c := hcomp r2 r3 h23 he2 he3
      have hno := hnotrip r1 r2 r3 hr10 hr20 hr30 ha1 ha2 ha3 h12c h13c
      rw [h23c] at hno; cases hno
    rcases hfib0 with h012 | h013
    · have hrest := hcase3 is012 (fun a ha => by
        rw [h012]; fin_cases a <;> simp [is012] at ha ⊢) avail_card_le2_012 no_triple_012
      omega
    · have hrest := hcase3 is013 (fun a ha => by
        rw [h013]; fin_cases a <;> simp [is013] at ha ⊢) avail_card_le2_013 no_triple_013
      omega
  -- Case 5: |fiber J' 0| = 2
  · have hc2 : (fiber J' 0).card = 2 := by omega
    obtain ⟨t, ht⟩ := orbit_card2 (fiber J' 0) hc2
    let J2 := shiftSet 0 t J'
    have hJ2 : G65.IsIndepSet (J2 : Set (Fin 13 × Fin 5)) := shiftSet_indep 0 t hJ'
    have hfib_eq : ∀ r : Fin 13, (fiber J2 r).card = (fiber J' r).card := fun r => by
      rw [fiber_shiftSet, add_zero, card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]
    have hfib0 : fiber J2 0 = {0, 1} ∨ fiber J2 0 = {0, 2} := by
      simpa [J2, fiber_shiftSet] using ht
    have hsum_eq : ∑ r : Fin 13, ((fiber J' r).card - 1) = ∑ r : Fin 13, ((fiber J2 r).card - 1) :=
      sum_congr rfl fun r _ => by rw [hfib_eq r]
    rw [hsum_eq, ← add_sum_erase _ _ (mem_univ (0 : Fin 13))]
    have h0card : (fiber J2 0).card = 2 := by rw [hfib_eq 0, hc2]
    have hmax2 : ∀ r : Fin 13, (fiber J2 r).card ≤ 2 := fun r => by rw [hfib_eq r]; have := hmax r; omega
    have hcase2 : ∀ (a0 : Fin 5 → Bool),
        (∀ a : Fin 5, a0 a = true → a ∈ fiber J2 0) →
        no4CliqueList (allPairs a0) = true →
        ∑ r ∈ univ.erase (0 : Fin 13), ((fiber J2 r).card - 1) ≤ 3 := by
      intro a0 ha0 hcheck
      let big := (univ.erase (0 : Fin 13)).filter (fun r => (fiber J2 r).card = 2)
      have hterm : ∀ r ∈ univ.erase (0 : Fin 13), (fiber J2 r).card - 1 = if r ∈ big then 1 else 0 := by
        intro r hr
        have hle := hmax2 r
        simp only [big, mem_filter, hr, true_and]
        split <;> omega
      rw [sum_congr rfl hterm, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      have hfilt : (univ.erase (0 : Fin 13)).filter (· ∈ big) = big := by
        ext r; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨(mem_filter.mp h).1, h⟩⟩
      rw [hfilt]
      by_contra! hgt3
      have h4 : 4 ≤ big.card := by omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq h4
      -- Extract 4 distinct elements of T
      have hTne : T.Nonempty := card_pos.mp (by omega)
      obtain ⟨r1, hr1T⟩ := hTne
      have hT1 : (T.erase r1).card = 3 := by rw [card_erase_of_mem hr1T, hTcard]
      obtain ⟨r2, r3, r4, h23, h24, h34, hTeq⟩ := card_eq_three.mp hT1
      have hr2e : r2 ∈ T.erase r1 := hTeq ▸ by simp
      have hr3e : r3 ∈ T.erase r1 := hTeq ▸ by simp
      have hr4e : r4 ∈ T.erase r1 := hTeq ▸ by simp
      have h12 : r1 ≠ r2 := (mem_erase.mp hr2e).1.symm
      have h13 : r1 ≠ r3 := (mem_erase.mp hr3e).1.symm
      have h14 : r1 ≠ r4 := (mem_erase.mp hr4e).1.symm
      have extract_pair : ∀ r ∈ big, ∃ a b : Fin 5,
          a ∈ fiber J2 r ∧ b ∈ fiber J2 r ∧ validPair a0 r a b = true := by
        intro r hr
        have hr0 : r ≠ 0 := (mem_erase.mp (mem_filter.mp hr).1).1
        have hfc : (fiber J2 r).card = 2 := (mem_filter.mp hr).2
        obtain ⟨x, y, hxy, heq⟩ := card_eq_two.mp hfc
        have hx : x ∈ fiber J2 r := heq ▸ by simp
        have hy : y ∈ fiber J2 r := heq ▸ by simp
        have hsub : ∀ s ∈ fiber J2 r, s ∈ availMask a0 r := fun s hs =>
          mem_filter.mpr ⟨mem_univ _, fun a ha => by
            have hne : (r, s) ≠ (0, a) := fun h => hr0 (Prod.mk.inj h).1
            have := hJ2 (mem_filter.mp hs).2 (mem_filter.mp (ha0 a ha)).2 hne
            change shift65 (r - 0) (s - a) ≠ true at this
            simpa using this⟩
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · exact ⟨x, y, hx, hy, by simp [validPair, hr0, hlt, hsub x hx, hsub y hy]⟩
        · exact ⟨y, x, hy, hx, by simp [validPair, hr0, hgt, hsub y hy, hsub x hx]⟩
      obtain ⟨a1, b1, ha1, hb1, hv1⟩ := extract_pair r1 (hTsub hr1T)
      obtain ⟨a2, b2, ha2, hb2, hv2⟩ := extract_pair r2 (hTsub (mem_of_mem_erase hr2e))
      obtain ⟨a3, b3, ha3, hb3, hv3⟩ := extract_pair r3 (hTsub (mem_of_mem_erase hr3e))
      obtain ⟨a4, b4, ha4, hb4, hv4⟩ := extract_pair r4 (hTsub (mem_of_mem_erase hr4e))
      have mk_compat : ∀ {u v : Fin 13} {au bu av bv : Fin 5}, u ≠ v →
          au ∈ fiber J2 u → bu ∈ fiber J2 u → av ∈ fiber J2 v → bv ∈ fiber J2 v →
          pairCompat u au bu v av bv = true := by
        intro u v au bu av bv huv hau hbu hav hbv
        have hno : ∀ su ∈ fiber J2 u, ∀ sv ∈ fiber J2 v, shift65 (u - v) (su - sv) = false := by
          intro su hsu sv hsv
          have hne : (u, su) ≠ (v, sv) := fun h => huv (Prod.mk.inj h).1
          have := hJ2 (mem_filter.mp hsu).2 (mem_filter.mp hsv).2 hne
          change shift65 (u - v) (su - sv) ≠ true at this
          simpa using this
        simp [pairCompat, huv, hno au hau av hav, hno au hau bv hbv,
              hno bu hbu av hav, hno bu hbu bv hbv]
      exact no_four_validPairs a0 hcheck (r1, a1, b1) (r2, a2, b2) (r3, a3, b3) (r4, a4, b4)
        hv1 hv2 hv3 hv4
        (mk_compat h12 ha1 hb1 ha2 hb2) (mk_compat h13 ha1 hb1 ha3 hb3)
        (mk_compat h14 ha1 hb1 ha4 hb4) (mk_compat h23 ha2 hb2 ha3 hb3)
        (mk_compat h24 ha2 hb2 ha4 hb4) (mk_compat h34 ha3 hb3 ha4 hb4)
    rcases hfib0 with h01 | h02
    · have hrest := hcase2 is01 (fun a ha => by
        rw [h01]; fin_cases a <;> simp [is01] at ha ⊢) no4Clique_01
      omega
    · have hrest := hcase2 is02 (fun a ha => by
        rw [h02]; fin_cases a <;> simp [is02] at ha ⊢) no4Clique_02
      omega

-- Now build G130 on Fin 2 × (Fin 13 × Fin 5)!
private def G130 : SimpleGraph (Fin 2 × (Fin 13 × Fin 5)) where
  Adj u v := (u.1 ≠ v.1 ∧ u.2.1 = v.2.1) ∨ (u.1 = v.1 ∧ G65.Adj u.2 v.2)
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1 rfl
    · exact G65.loopless.irrefl u.2 h2⟩

private lemma G130_tf : G130.CliqueFree 3 := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
  have h1 := ht.1 (by simp) (by simp) hab
  have h2 := ht.1 (by simp) (by simp) hac
  have h3 := ht.1 (by simp) (by simp) hbc
  rcases h1 with ⟨h1a, h1r⟩ | ⟨h1a, h1g⟩ <;>
    rcases h2 with ⟨h2a, h2r⟩ | ⟨h2a, h2g⟩ <;>
    rcases h3 with ⟨h3a, h3r⟩ | ⟨h3a, h3g⟩
  · omega
  · change shift65 (b.2.1 - c.2.1) (b.2.2 - c.2.2) = true at h3g
    rw [← h1r, h2r, sub_self, shift65_r0] at h3g; cases h3g
  · change shift65 (a.2.1 - c.2.1) (a.2.2 - c.2.2) = true at h2g
    rw [h1r, h3r, sub_self, shift65_r0] at h2g; cases h2g
  · omega
  · change shift65 (a.2.1 - b.2.1) (a.2.2 - b.2.2) = true at h1g
    rw [h2r, ← h3r, sub_self, shift65_r0] at h1g; cases h1g
  · omega
  · omega
  · have hne1 : a.2 ≠ b.2 := fun h => hab (Prod.ext h1a h)
    have hne2 : a.2 ≠ c.2 := fun h => hac (Prod.ext h2a h)
    have hne3 : b.2 ≠ c.2 := fun h => hbc (Prod.ext h3a h)
    exact G65_tf {a.2, b.2, c.2} (is3Clique_triple_iff.mpr ⟨h1g, h2g, h3g⟩)

private lemma G130_indep_le_21 (I : Finset (Fin 2 × (Fin 13 × Fin 5)))
    (hI : G130.IsIndepSet (I : Set (Fin 2 × (Fin 13 × Fin 5)))) : I.card ≤ 21 := by
  let I0 : Finset (Fin 13 × Fin 5) := (I.filter (fun u => u.1 = 0)).image Prod.snd
  let I1 : Finset (Fin 13 × Fin 5) := (I.filter (fun u => u.1 = 1)).image Prod.snd
  have hcard : I.card = I0.card + I1.card := by
    have hc0 : I0.card = (I.filter (fun u => u.1 = 0)).card :=
      card_image_of_injOn fun a ha b hb hab => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    have hc1 : I1.card = (I.filter (fun u => u.1 = 1)).card :=
      card_image_of_injOn fun a ha b hb hab => Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
    rw [hc0, hc1]
    have heq : I.filter (fun u => u.1 = 1) = I.filter (fun u => ¬ u.1 = 0) := by
      ext u; simp only [mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [heq, card_filter_add_card_filter_not]
  have hind0 : G65.IsIndepSet (I0 : Set (Fin 13 × Fin 5)) := by
    intro p hp q hq hpq hadj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu0 := (mem_filter.mp hu).2
    have hv0 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => hpq (congrArg Prod.snd h))
      (Or.inr ⟨hu0.trans hv0.symm, hadj⟩)
  have hind1 : G65.IsIndepSet (I1 : Set (Fin 13 × Fin 5)) := by
    intro p hp q hq hpq hadj
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu1 := (mem_filter.mp hu).2
    have hv1 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => hpq (congrArg Prod.snd h))
      (Or.inr ⟨hu1.trans hv1.symm, hadj⟩)
  have hdisj : Disjoint (I0.image Prod.fst) (I1.image Prod.fst) := by
    rw [Finset.disjoint_left]
    intro r hr0 hr1
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr0
    obtain ⟨q, hq, hreq⟩ := mem_image.mp hr1
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    have hu0 := (mem_filter.mp hu).2
    have hv1 := (mem_filter.mp hv).2
    exact hI (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun h => by rw [h] at hu0; omega)
      (Or.inl ⟨by omega, hreq.symm⟩)
  have hRsum : (I0.image Prod.fst).card + (I1.image Prod.fst).card ≤ 13 := by
    rw [← card_union_of_disjoint hdisj]
    have := card_le_univ (I0.image Prod.fst ∪ I1.image Prod.fst)
    simpa using this
  have h0 := indep65_excess I0 hind0
  have h1 := indep65_excess I1 hind1
  omega

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

private lemma H_le_of_witness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.CliqueFree 3) (α : ℕ)
    (hα : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ α)
    {n : ℕ} (hn : n ≤ Fintype.card V) : Erdos151.H n ≤ α := by
  let e1 : Fin n ↪ Fin (Fintype.card V) := Fin.castLEEmb hn
  let e2 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let emb : Fin n ↪ V := e1.trans e2.toEmbedding
  let F : SimpleGraph (Fin n) := G.comap emb
  have hF : F.CliqueFree 3 := by
    intro s hs
    apply hG (s.map emb)
    refine ⟨?_, by rw [card_map, hs.2]⟩
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hy
    exact hs.1 ha hb (fun h => hxy (congrArg emb h))
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map emb : Finset V) : Set V) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg emb h)) hab
  simpa [hI.card_eq] using hα (s.map emb) hi

private lemma disj_union_witness {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G1 : SimpleGraph V) (h1 : G1.CliqueFree 3) (α1 : ℕ)
    (hα1 : ∀ I : Finset V, G1.IsIndepSet (I : Set V) → I.card ≤ α1)
    (G2 : SimpleGraph W) (h2 : G2.CliqueFree 3) (α2 : ℕ)
    (hα2 : ∀ I : Finset W, G2.IsIndepSet (I : Set W) → I.card ≤ α2) :
    ∃ G : SimpleGraph (V ⊕ W), G.CliqueFree 3 ∧
      ∀ I : Finset (V ⊕ W), G.IsIndepSet (I : Set (V ⊕ W)) → I.card ≤ α1 + α2 := by
  let G : SimpleGraph (V ⊕ W) := {
    Adj := fun u v => match u, v with
      | Sum.inl a, Sum.inl b => G1.Adj a b
      | Sum.inr a, Sum.inr b => G2.Adj a b
      | _, _ => False
    symm := ⟨fun u v h => match u, v, h with
      | Sum.inl _, Sum.inl _, h => h.symm
      | Sum.inr _, Sum.inr _, h => h.symm⟩
    loopless := ⟨fun u h => match u, h with
      | Sum.inl a, h => G1.loopless.irrefl a h
      | Sum.inr a, h => G2.loopless.irrefl a h⟩
  }
  refine ⟨G, ?_, ?_⟩
  · intro t ht
    rw [isNClique_iff] at ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    have h12 := ht.1 (by simp) (by simp) hab
    have h13 := ht.1 (by simp) (by simp) hac
    have h23 := ht.1 (by simp) (by simp) hbc
    exact match a, b, c, h12, h13, h23 with
      | Sum.inl a, Sum.inl b, Sum.inl c, h12, h13, h23 =>
          h1 {a, b, c} (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
      | Sum.inr a, Sum.inr b, Sum.inr c, h12, h13, h23 =>
          h2 {a, b, c} (is3Clique_triple_iff.mpr ⟨h12, h13, h23⟩)
  · intro I hI
    let I1 : Finset V := univ.filter (fun v => Sum.inl v ∈ I)
    let I2 : Finset W := univ.filter (fun w => Sum.inr w ∈ I)
    have hcard : I.card = I1.card + I2.card := by
      have hdisj : Disjoint (I1.map ⟨Sum.inl, Sum.inl_injective⟩) (I2.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := mem_map.mp hx1; obtain ⟨_, _, h⟩ := mem_map.mp hx2; cases h
      have hunion : I = I1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ I2.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [I1, I2]
      rw [hunion, card_union_of_disjoint hdisj, card_map, card_map]
    have hi1 : G1.IsIndepSet (I1 : Set V) := fun a ha b hb hab hadj =>
      hI (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (Sum.inl.inj h)) hadj
    have hi2 : G2.IsIndepSet (I2 : Set W) := fun a ha b hb hab hadj =>
      hI (mem_filter.mp ha).2 (mem_filter.mp hb).2 (fun h => hab (Sum.inr.inj h)) hadj
    have := hα1 I1 hi1
    have := hα2 I2 hi2
    omega

private lemma R322_ge_131 {n : ℕ} (hH : Erdos151.H n = 22) : 131 ≤ n := by
  by_contra hlt
  have hle := H_le_of_witness G130 G130_tf 21 G130_indep_le_21 (n := n) (by simp; omega)
  omega

private lemma R323_ge_133 {n : ℕ} (hH : Erdos151.H n = 23) : 133 ≤ n := by
  let K2 : SimpleGraph (Fin 2) := ⊤
  have hK2_tf : K2.CliqueFree 3 := by
    intro t ht; have := card_le_univ t; rw [ht.2] at this; simp at this
  have hK2_α : ∀ I : Finset (Fin 2), K2.IsIndepSet (I : Set (Fin 2)) → I.card ≤ 1 := fun I hI => by
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hgt
    exact hI ha hb hab hab
  obtain ⟨G132, htf, hα⟩ := disj_union_witness G130 G130_tf 21 G130_indep_le_21 K2 hK2_tf 1 hK2_α
  by_contra hlt
  have hle := H_le_of_witness G132 htf 22 hα (n := n) (by simp; omega)
  omega

private lemma R324_ge_136 {n : ℕ} (hH : Erdos151.H n = 24) : 136 ≤ n := by
  let c5adj : Fin 5 → Fin 5 → Bool := fun a b => (a - b == 1) || (a - b == 4)
  have hc5_symm : ∀ a b : Fin 5, c5adj a b = true → c5adj b a = true := by decide
  have hc5_irrefl : ∀ a : Fin 5, c5adj a a = false := by decide
  have hc5_tf : ∀ a b c : Fin 5, ¬ (c5adj a b = true ∧ c5adj a c = true ∧ c5adj b c = true) := by decide
  have hc5_ind : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      c5adj a b = true ∨ c5adj a c = true ∨ c5adj b c = true := by decide
  let C5 : SimpleGraph (Fin 5) := {
    Adj := fun a b => c5adj a b = true
    symm := ⟨fun a b h => hc5_symm a b h⟩
    loopless := ⟨fun a h => by rw [hc5_irrefl a] at h; cases h⟩
  }
  have hC5_tf : C5.CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp ht.2
    exact hc5_tf a b c ⟨ht.1 (by simp) (by simp) hab, ht.1 (by simp) (by simp) hac, ht.1 (by simp) (by simp) hbc⟩
  have hC5_α : ∀ I : Finset (Fin 5), C5.IsIndepSet (I : Set (Fin 5)) → I.card ≤ 2 := fun I hI => by
    by_contra! hgt
    obtain ⟨T, hTI, hTc⟩ := exists_subset_card_eq hgt
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hTc
    rcases hc5_ind a b c hab hac hbc with h | h | h
    · exact hI (hTI (by simp)) (hTI (by simp)) hab h
    · exact hI (hTI (by simp)) (hTI (by simp)) hac h
    · exact hI (hTI (by simp)) (hTI (by simp)) hbc h
  obtain ⟨G135, htf, hα⟩ := disj_union_witness G130 G130_tf 21 G130_indep_le_21 C5 hC5_tf 2 hC5_α
  by_contra hlt
  have hle := H_le_of_witness G135 htf 23 hα (n := n) (by simp; omega)
  omega

end R322Witness

namespace LocalTriangleUniv

open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}

private def Free (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private def Fits (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, G.Adj x a → G.Adj x b → ¬ G.Adj a b

private def Assign (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (x y : Fin n) : Prop :=
  Fits G (T.erase y) x

private def FirstCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  G.Adj x y ∧ Assign G S x y ∧
    ∀ a ∈ S.erase y, ∀ b ∈ S.erase y, G.Adj x a → G.Adj x b →
      ¬ G.Adj y a → ¬ G.Adj y b → a = b

private def SecondCharge (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x y : Fin n) : Prop :=
  FirstCharge G S x y ∧ ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z

variable {G : SimpleGraph (Fin n)} {T S : Finset (Fin n)} {x y z : Fin n}

private lemma transpose_count {α β : Type} (A : Finset α) (B : Finset β) (R : α → β → Prop) :
    (∑ a ∈ A, (B.filter (R a)).card) = ∑ b ∈ B, (A.filter (fun a => R a b)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

private lemma transpose_edges (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) :
    (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
  refine (transpose_count A B G.Adj).trans ?_
  exact Finset.sum_congr rfl fun y _ =>
    congrArg Finset.card (Finset.filter_congr fun x _ => G.adj_comm x y)

private lemma free_insert (h : Free G T) (hf : Fits G T x) : Free G (insert x T) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_insert.mp ha0 with rfl | ha
  · exact hf b ((mem_insert.mp hb0).resolve_left hab.ne.symm)
      c ((mem_insert.mp hc0).resolve_left hac.ne.symm) hab hac hbc
  rcases mem_insert.mp hb0 with rfl | hb
  · exact hf a ha c ((mem_insert.mp hc0).resolve_left hbc.ne.symm) hab.symm hbc hac
  rcases mem_insert.mp hc0 with rfl | hc
  · exact hf a ha b hb hac.symm hbc.symm hab
  exact h a ha b hb c hc ⟨hab, hac, hbc⟩

private lemma free_neighbors (h4 : G.CliqueFree 4) (v : Fin n) :
    Free G (univ.filter (G.Adj v)) := by
  intro a ha b hb c hc htri
  have ht : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.mpr htri
  have hall : ∀ z ∈ ({a, b, c} : Finset (Fin n)), G.Adj v z := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact (mem_filter.mp ha).2
    · exact (mem_filter.mp hb).2
    · exact (mem_filter.mp hc).2
  exact (ht.insert hall).not_cliqueFree h4

private lemma free_union {K A : Finset (Fin n)} (hk : Free G K) (ha : Free G A)
    (hka : ∀ x ∈ K, Fits G A x) (hak : ∀ x ∈ A, Fits G K x) :
    Free G (K ∪ A) := by
  intro a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  rcases mem_union.mp ha0 with ha0 | ha0 <;>
    rcases mem_union.mp hb0 with hb0 | hb0 <;>
    rcases mem_union.mp hc0 with hc0 | hc0
  · exact hk a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩
  · exact hak c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact hak b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka a ha0 b hb0 c hc0 hab hac hbc
  · exact hak a ha0 b hb0 c hc0 hab hac hbc
  · exact hka b hb0 a ha0 c hc0 hab.symm hbc hac
  · exact hka c hc0 a ha0 b hb0 hac.symm hbc.symm hab
  · exact ha a ha0 b hb0 c hc0 ⟨hab, hac, hbc⟩

private lemma hit {T : Finset (Fin n)} (hf : Free G T)
    (hc : ∀ a b, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - T.card := by
  have ht : G.IsCliqueTransversal Tᶜ := by
    intro K hK
    obtain ⟨hm, hk⟩ := hK
    by_contra hn
    have sub : K ⊆ T := fun x hx => by
      by_contra he; exact hn ⟨x, hx, mem_compl.mpr he⟩
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hk
    have ab : G.Adj a b := hm.prop ha hb hab
    obtain ⟨z, hza, hzb⟩ := hc a b ab
    have hcl : G.IsClique (↑(insert z K) : Set (Fin n)) := by
      rw [coe_insert]
      apply IsClique.insert hm.prop
      intro x hx _
      by_cases hax : a = x
      · exact hax ▸ hza
      by_cases hbx : b = x
      · exact hbx ▸ hzb
      exact (hf a (sub ha) b (sub hb) x (sub hx)
        ⟨ab, hm.prop ha hx hax, hm.prop hb hx hbx⟩).elim
    have hz : z ∈ K := hm.le_of_ge hcl (subset_insert z K) (mem_insert_self z K)
    exact hf z (sub hz) a (sub ha) b (sub hb) ⟨hza, hzb, ab⟩
  refine Nat.sInf_le ⟨Tᶜ, ht, ?_⟩
  simp [card_compl]

-- Part A: Universal `4 * n ≤ h^2 + h + 2` (generalizing `@Brian-Otten`'s `induced_charge_bound`)
private lemma neighbor_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    ∃ a ∈ T, ∃ b ∈ T, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  have hf : Fits G T x := fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩
  have hc := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hc
  exact Nat.not_succ_le_self _ hc

private lemma adj_of_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) : G.Adj x y := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  by_contra hn
  exact hxy a (mem_erase.mpr ⟨fun e => hn (e ▸ hxa), ha⟩)
    b (mem_erase.mpr ⟨fun e => hn (e ▸ hxb), hb⟩) hxa hxb hab

private lemma assign_of_two (h2 : (T.filter (G.Adj x)).card ≤ 2) :
    T.filter (G.Adj x) ⊆ T.filter (Assign G T x) := by
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  exact (Nat.not_lt.mpr h2) (two_lt_card_iff.mpr
    ⟨y, a, b, hy, mem_filter.mpr ⟨haT, hxa⟩, mem_filter.mpr ⟨hbT, hxb⟩,
      hay.symm, hby.symm, hab.ne⟩)

private lemma assign_of_nonedge {p q : Fin n} (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ T, G.Adj x z → z = y ∨ z = p ∨ z = q) : Assign G T x y := by
  intro a ha b hb hxa hxb hab
  obtain ⟨hay, haT⟩ := mem_erase.mp ha
  obtain ⟨hby, hbT⟩ := mem_erase.mp hb
  have ha' := (hc a haT hxa).resolve_left hay
  have hb' := (hc b hbT hxb).resolve_left hby
  rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
  · exact hab.ne rfl
  · exact hpq hab
  · exact hpq hab.symm
  · exact hab.ne rfl

private lemma assign_of_three (h : Free G T) (h3 : (T.filter (G.Adj x)).card = 3) :
    0 < (T.filter (Assign G T x)).card := by
  obtain ⟨a, b, c, _, _, _, he⟩ := card_eq_three.mp h3
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ T := he ▸ filter_subset (G.Adj x) T
  have ha := hsub (show a ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hb := hsub (show b ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hc := hsub (show c ∈ ({a, b, c} : Finset (Fin n)) by simp)
  have hs : ∀ z ∈ T, G.Adj x z → z = a ∨ z = b ∨ z = c := by
    intro z hz hxz
    have hmem : z ∈ T.filter (G.Adj x) := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hmem
  apply card_pos.mpr
  by_cases hbc : G.Adj b c
  · by_cases hac : G.Adj a c
    · have hab : ¬ G.Adj a b := fun e => h a ha b hb c hc ⟨e, hac, hbc⟩
      refine ⟨c, mem_filter.mpr ⟨hc, assign_of_nonedge hab ?_⟩⟩
      exact fun z hz hxz => or_comm.mp (or_assoc.mpr (hs z hz hxz))
    · refine ⟨b, mem_filter.mpr ⟨hb, assign_of_nonedge hac ?_⟩⟩
      exact fun z hz hxz => or_left_comm.mp (hs z hz hxz)
  · exact ⟨a, mem_filter.mpr ⟨ha, assign_of_nonedge hbc hs⟩⟩

private lemma four_le (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card) (hx : x ∉ T) :
    4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card := by
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := neighbor_edge h hm hx
  have h2 : 1 < (T.filter (G.Adj x)).card :=
    one_lt_card.mpr ⟨a, mem_filter.mpr ⟨ha, hxa⟩, b, mem_filter.mpr ⟨hb, hxb⟩, hab.ne⟩
  by_cases hsmall : (T.filter (G.Adj x)).card ≤ 2
  · have := card_le_card (assign_of_two hsmall); omega
  by_cases hthree : (T.filter (G.Adj x)).card = 3
  · have := assign_of_three h hthree; omega
  omega

private lemma adj_of_same_assign (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hy : y ∈ T) (hx : x ∉ T) (hz : z ∉ T)
    (hxy : Assign G T x y) (hzy : Assign G T z y) (hxz : x ≠ z) :
    G.Adj x z := by
  by_contra hn
  have he : Free G (T.erase y) := fun a ha b hb c hc =>
    h a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) c (mem_of_mem_erase hc)
  have hfit : Fits G (insert z (T.erase y)) x := by
    intro a ha b hb hxa hxb
    have hne {u : Fin n} (hu : G.Adj x u) : u ≠ z := fun e => hn (e ▸ hu)
    exact hxy a ((mem_insert.mp ha).resolve_left (hne hxa))
      b ((mem_insert.mp hb).resolve_left (hne hxb)) hxa hxb
  have hle := hm _ (free_insert (free_insert (x := z) he hzy) hfit)
  have hz' : z ∉ T.erase y := fun hz' => hz (mem_of_mem_erase hz')
  have hx' : x ∉ insert z (T.erase y) := fun hx' =>
    hx (mem_of_mem_erase ((mem_insert.mp hx').resolve_left hxz))
  rw [card_insert_of_notMem hx', card_insert_of_notMem hz', card_erase_of_mem hy] at hle
  omega

private lemma assigned_edge (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hx : x ∉ T) (hxy : Assign G T x y) :
    ∃ z ∈ T.filter (G.Adj y), G.Adj x z := by
  by_contra hn
  have hf : Fits G T x := by
    intro a ha b hb hxa hxb hab
    by_cases hay : a = y
    · subst a; exact hn ⟨b, mem_filter.mpr ⟨hb, hab⟩, hxb⟩
    by_cases hby : b = y
    · subst b; exact hn ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩, hxa⟩
    exact hxy a (mem_erase.mpr ⟨hay, ha⟩) b (mem_erase.mpr ⟨hby, hb⟩) hxa hxb hab
  have hle := hm _ (free_insert h hf)
  rw [card_insert_of_notMem hx] at hle
  omega

private lemma assigned_card_le_deg (h4 : G.CliqueFree 4) (h : Free G T)
    (hm : ∀ S, Free G S → S.card ≤ T.card) (hy : y ∈ T) :
    ((univ \ T).filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card := by
  let A := (univ \ T).filter (fun x => Assign G T x y)
  have outside {u : Fin n} (hu : u ∈ A) : u ∉ T := (mem_sdiff.mp (mem_filter.mp hu).1).2
  have assigned {u : Fin n} (hu : u ∈ A) : Assign G T u y := (mem_filter.mp hu).2
  have neighbor {u : Fin n} (hu : u ∈ A) : u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (adj_of_assign h hm (outside hu) (assigned hu)).symm⟩
  have hex : ∀ u ∈ A, ∃ z ∈ T.filter (G.Adj y), G.Adj u z :=
    fun _ hu => assigned_edge h hm (outside hu) (assigned hu)
  let _ : Nonempty (Fin n) := ⟨y⟩
  choose! f hf huf using hex
  change A.card ≤ (T.filter (G.Adj y)).card
  refine Finset.card_le_card_of_injOn f (fun u hu => hf u hu) ?_
  intro u hu v hv heq
  by_contra hne
  have huv := adj_of_same_assign h hm hy (outside hu) (outside hv)
    (assigned hu) (assigned hv) hne
  have hz : f u ∈ univ.filter (G.Adj y) :=
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (hf u hu)).2⟩
  have hvz : G.Adj v (f u) := by rw [heq]; exact huf v hv
  exact free_neighbors h4 y u (neighbor hu) v (neighbor hv) (f u) hz ⟨huv, huf u hu, hvz⟩

private lemma induced_charge_gen {T U : Finset (Fin n)} {dmax : ℕ}
    (h4 : G.CliqueFree 4) (h : Free G T) (hm : ∀ S, Free G S → S.card ≤ T.card)
    (hTU : T ⊆ U) (hd : ∀ y ∈ T, (U.filter (G.Adj y)).card ≤ dmax) :
    4 * U.card ≤ (dmax + 4) * T.card := by
  let A := U \ T
  have hsub : A ⊆ univ \ T := sdiff_subset_sdiff_left T (subset_univ U)
  have hrow : ∀ x ∈ A, 4 ≤ (T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card :=
    fun _ hx => four_le h hm (mem_sdiff.mp hx).2
  have hcol : ∀ y ∈ T, (A.filter (G.Adj y)).card +
      (A.filter (fun x => Assign G T x y)).card ≤ dmax := by
    intro y hy
    have ha : (A.filter (fun x => Assign G T x y)).card ≤ (T.filter (G.Adj y)).card :=
      (card_le_card (filter_subset_filter _ hsub)).trans (assigned_card_le_deg h4 h hm hy)
    have hs : A.filter (G.Adj y) ⊆ (U.filter (G.Adj y)) \ (T.filter (G.Adj y)) := by
      intro z hz
      obtain ⟨hzA, hyz⟩ := mem_filter.mp hz
      obtain ⟨hzU, hzT⟩ := mem_sdiff.mp hzA
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzU, hyz⟩, fun hzt => hzT (mem_filter.mp hzt).1⟩
    have hsum := Nat.add_le_add (card_le_card hs) ha
    rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) hTU)] at hsum
    exact hsum.trans (hd y hy)
  have hcount : 4 * A.card ≤ dmax * T.card := by
    calc 4 * A.card = ∑ _x ∈ A, 4 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x ∈ A, ((T.filter (G.Adj x)).card + (T.filter (Assign G T x)).card) := sum_le_sum hrow
      _ = ∑ y ∈ T, ((A.filter (G.Adj y)).card + (A.filter (fun x => Assign G T x y)).card) := by
            rw [sum_add_distrib, sum_add_distrib, transpose_edges G A T, transpose_count A T (Assign G T)]
      _ ≤ ∑ _y ∈ T, dmax := sum_le_sum hcol
      _ = dmax * T.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
  have hsize : A.card + T.card = U.card := card_sdiff_add_card_eq_card hTU
  nlinarith

private lemma induced_charge_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ v, (univ.filter (G.Adj v)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) :
    4 * n ≤ h * h + h + 2 := by
  by_cases high : ∃ v, (univ.filter (G.Adj v)).card = h - 1
  · obtain ⟨v, hv⟩ := high
    let T := univ.filter (G.Adj v)
    change T.card = h - 1 at hv
    have hf : Free G T := free_neighbors h4 v
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs => (hcap S hs).trans hv.ge
    have hsub : T ⊆ univ.erase v := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.ne.symm, mem_univ _⟩
    have hdeg : ∀ y ∈ T, ((univ.erase v).filter (G.Adj y)).card ≤ h - 2 := by
      intro y hy
      have hvy : v ∈ univ.filter (G.Adj y) :=
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2.symm⟩
      rw [filter_erase, card_erase_of_mem hvy]
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm hsub hdeg
    rw [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin, hv] at hb
    have hpos : 1 ≤ n := by
      have := Fintype.card_pos_iff.mpr ⟨v⟩; simp only [Fintype.card_fin] at this; omega
    zify [hh, hpos, show 1 ≤ h by omega] at hb ⊢
    nlinarith
  · let A := (univ : Finset (Fin n)).powerset.filter (Free G)
    have ha : A.Nonempty := ⟨∅, by simp [A, Free]⟩
    obtain ⟨T, hT, hmax⟩ := exists_max_image A Finset.card ha
    have hf : Free G T := (mem_filter.mp hT).2
    have hm : ∀ S, Free G S → S.card ≤ T.card := fun S hs =>
      hmax S (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ S), hs⟩)
    have hdeg : ∀ y ∈ T, (univ.filter (G.Adj y)).card ≤ h - 2 := by
      intro y _
      have hne : (univ.filter (G.Adj y)).card ≠ h - 1 := fun he => high ⟨y, he⟩
      have := hd y; omega
    have hb := induced_charge_gen h4 hf hm (subset_univ T) hdeg
    rw [card_univ, Fintype.card_fin] at hb
    have hTc := hcap T hf
    zify [hh, show 1 ≤ h by omega] at hb hTc ⊢
    nlinarith

-- Part B: Universal `∀ v, 4 * n + deg(v) + T(v) ≤ h^2 + 3 * h` (generalizing `@Brian-Otten`'s `weighted_bound`)
private lemma blocking_edge (h : Free G S) (hm : ∀ x ∉ S, ¬ Free G (insert x S))
    (hx : x ∉ S) : ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hn
  apply hm x hx
  exact free_insert h fun a ha b hb hxa hxb hab => hn ⟨a, ha, b, hb, hxa, hxb, hab⟩

private lemma second_of_center (h4 : G.CliqueFree 4) (hxy : G.Adj x y)
    (hall : ∀ z ∈ S.erase y, G.Adj x z → G.Adj y z) : SecondCharge G S x y := by
  refine ⟨⟨hxy, ?_, ?_⟩, hall⟩
  · intro a ha b hb hxa hxb hab
    exact free_neighbors h4 y x (mem_filter.mpr ⟨mem_univ _, hxy.symm⟩)
      a (mem_filter.mpr ⟨mem_univ _, hall a ha hxa⟩)
      b (mem_filter.mpr ⟨mem_univ _, hall b hb hxb⟩) ⟨hxa, hxb, hab⟩
  · intro a ha _ _ hxa _ hya _
    exact (hya (hall a ha hxa)).elim

private lemma first_of_pair {p q : Fin n} (hxy : G.Adj x y) (hyp : G.Adj y p)
    (hpq : ¬ G.Adj p q)
    (hc : ∀ z ∈ S, G.Adj x z → z = y ∨ z = p ∨ z = q) :
    FirstCharge G S x y := by
  have pair : ∀ z ∈ S.erase y, G.Adj x z → z = p ∨ z = q := fun z hz hxz =>
    (hc z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1
  refine ⟨hxy, ?_, ?_⟩
  · intro a ha b hb hxa hxb hab
    rcases pair a ha hxa with rfl | rfl <;> rcases pair b hb hxb with rfl | rfl
    · exact hab.ne rfl
    · exact hpq hab
    · exact hpq hab.symm
    · exact hab.ne rfl
  · intro a ha b hb hxa hxb hya hyb
    have haq := (pair a ha hxa).resolve_left (fun e => hya (e.symm ▸ hyp))
    have hbq := (pair b hb hxb).resolve_left (fun e => hyb (e.symm ▸ hyp))
    exact haq.trans hbq.symm

private lemma row_bound (h4 : G.CliqueFree 4) (h : Free G S)
    (hm : ∀ x ∉ S, ¬ Free G (insert x S)) (hx : x ∉ S) :
    8 ≤ 2 * (S.filter (G.Adj x)).card + (S.filter (FirstCharge G S x)).card +
      (S.filter (SecondCharge G S x)).card := by
  let N := S.filter (G.Adj x)
  let A := S.filter (FirstCharge G S x)
  let B := S.filter (SecondCharge G S x)
  change 8 ≤ 2 * N.card + A.card + B.card
  by_cases hlarge : 4 ≤ N.card
  · omega
  obtain ⟨a, ha, b, hb, hxa, hxb, hab⟩ := blocking_edge h hm hx
  have han : a ∈ N := mem_filter.mpr ⟨ha, hxa⟩
  have hbn : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
  have htwo : 1 < N.card := one_lt_card.mpr ⟨a, han, b, hbn, hab.ne⟩
  have two_units {u : Fin n} (hu : u ∈ S) (hg : SecondCharge G S x u) :
      2 ≤ A.card + B.card := by
    have h1 : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg.1⟩⟩
    have h2 : 0 < B.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, hg⟩⟩
    omega
  by_cases hsmall : N.card ≤ 2
  · have he : N = {a, b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact han
        · exact (mem_singleton.mp hz).symm ▸ hbn
      · rwa [card_pair hab.ne]
    have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b := fun z hz hxz => by
      have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
      simpa only [he, mem_insert, mem_singleton] using hzn
    have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1).symm ▸ hab
    have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz =>
      ((hs z (mem_of_mem_erase hz) hxz).resolve_right (mem_erase.mp hz).1).symm ▸ hab.symm
    have h1 : 1 < A.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca.1⟩, b, mem_filter.mpr ⟨hb, hcb.1⟩, hab.ne⟩
    have h2 : 1 < B.card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
    omega
  have hlt : ({a, b} : Finset (Fin n)).card < N.card := by rw [card_pair hab.ne]; omega
  obtain ⟨c, hcn, hne⟩ := exists_mem_notMem_of_card_lt_card hlt
  have hac' : a ≠ c := fun e => hne (e ▸ mem_insert_self a {b})
  have hbc' : b ≠ c := fun e => hne (e ▸ mem_insert_of_mem (mem_singleton_self b))
  have he : N = {a, b, c} := by
    symm
    apply eq_of_subset_of_card_le
    · intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    · rw [card_triple_eq_three_iff.mpr ⟨hab.ne, hac', hbc'⟩]; omega
  have hs : ∀ z ∈ S, G.Adj x z → z = a ∨ z = b ∨ z = c := fun z hz hxz => by
    have hzn : z ∈ N := mem_filter.mpr ⟨hz, hxz⟩
    simpa only [he, mem_insert, mem_singleton] using hzn
  by_cases hac : G.Adj a c
  · have hca : SecondCharge G S x a := second_of_center h4 hxa fun z hz hxz => by
      rcases (hs z (mem_of_mem_erase hz) hxz).resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab
      · exact hac
    have := two_units ha hca; omega
  by_cases hbc : G.Adj b c
  · have hcb : SecondCharge G S x b := second_of_center h4 hxb fun z hz hxz => by
      have hzb := or_left_comm.mp (hs z (mem_of_mem_erase hz) hxz)
      rcases hzb.resolve_left (mem_erase.mp hz).1 with rfl | rfl
      · exact hab.symm
      · exact hbc
    have := two_units hb hcb; omega
  have hca : FirstCharge G S x a := first_of_pair hxa hab hbc hs
  have hcb : FirstCharge G S x b :=
    first_of_pair hxb hab.symm hac (fun z hz hxz => or_left_comm.mp (hs z hz hxz))
  have h1 : 1 < A.card := one_lt_card.mpr
    ⟨a, mem_filter.mpr ⟨ha, hca⟩, b, mem_filter.mpr ⟨hb, hcb⟩, hab.ne⟩
  omega

private lemma column_bound_gen {h : ℕ} (hh : 1 ≤ h) (h4 : G.CliqueFree 4)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (hs : Free G S) (hy : y ∈ S) :
    ((univ \ S).filter (fun x => FirstCharge G S x y)).card +
      ((univ \ S).filter (fun x => SecondCharge G S x y)).card + 2 * S.card ≤ 2 * h := by
  let A := (univ \ S).filter (fun x => FirstCharge G S x y)
  let B := (univ \ S).filter (fun x => SecondCharge G S x y)
  let R := (S.erase y).filter (fun z => ¬ G.Adj y z ∧ 2 ≤ (A.filter (G.Adj z)).card)
  let K := S.erase y \ R
  change A.card + B.card + 2 * S.card ≤ 2 * h
  have hfirst {x : Fin n} (hx : x ∈ A) : FirstCharge G S x y := (mem_filter.mp hx).2
  have hsecond {x : Fin n} (hx : x ∈ B) : SecondCharge G S x y := (mem_filter.mp hx).2
  have hBA : B ⊆ A := fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (hsecond hx).1⟩
  have hR : R ⊆ S.erase y := filter_subset _ _
  have hK : K ⊆ S.erase y := sdiff_subset
  have hnon {z : Fin n} (hz : z ∈ R) : ¬ G.Adj y z := (mem_filter.mp hz).2.1
  have hN : A ⊆ univ.filter (G.Adj y) :=
    fun _ hx => mem_filter.mpr ⟨mem_univ _, (hfirst hx).1.symm⟩
  have hka : ∀ z ∈ K, Fits G A z := by
    intro z hz a ha b hb hza hzb hab
    by_cases hyz : G.Adj y z
    · exact free_neighbors h4 y z (mem_filter.mpr ⟨mem_univ _, hyz⟩)
        a (hN ha) b (hN hb) ⟨hza, hzb, hab⟩
    have htwo : 1 < (A.filter (G.Adj z)).card := one_lt_card.mpr
      ⟨a, mem_filter.mpr ⟨ha, hza⟩, b, mem_filter.mpr ⟨hb, hzb⟩, hab.ne⟩
    exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hK hz, hyz, htwo⟩)
  have hak : ∀ x ∈ A, Fits G K x :=
    fun _ hx a ha b hb => (hfirst hx).2.1 a (hK ha) b (hK hb)
  have hk : Free G K := fun a ha b hb c hc =>
    hs a (mem_of_mem_erase (hK ha)) b (mem_of_mem_erase (hK hb)) c (mem_of_mem_erase (hK hc))
  have ha : Free G A := fun a ha b hb c hc =>
    free_neighbors h4 y a (hN ha) b (hN hb) c (hN hc)
  have hdis : Disjoint K A := Finset.disjoint_left.mpr fun x hx hxA =>
    (mem_sdiff.mp (mem_filter.mp hxA).1).2 (mem_of_mem_erase (hK hx))
  have hsize := hcap _ (free_union hk ha hka hak)
  rw [card_union_of_disjoint hdis] at hsize
  have htwo : ∀ z ∈ R, 2 ≤ ((A \ B).filter (G.Adj z)).card := fun z hz => by
    have hsub : A.filter (G.Adj z) ⊆ (A \ B).filter (G.Adj z) := fun x hx => by
      obtain ⟨hxA, hzx⟩ := mem_filter.mp hx
      have hxB : x ∉ B := fun hxb => hnon hz ((hsecond hxb).2 z (hR hz) hzx.symm)
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxA, hxB⟩, hzx⟩
    exact (mem_filter.mp hz).2.2.trans (card_le_card hsub)
  have hone : ∀ x ∈ A \ B, (R.filter (G.Adj x)).card ≤ 1 := fun x hx =>
    card_le_one.mpr fun a ha b hb =>
      (hfirst (mem_sdiff.mp hx).1).2.2 a (hR (mem_filter.mp ha).1) b (hR (mem_filter.mp hb).1)
        (mem_filter.mp ha).2 (mem_filter.mp hb).2
        (hnon (mem_filter.mp ha).1) (hnon (mem_filter.mp hb).1)
  have hcharge : 2 * R.card ≤ (A \ B).card := by
    calc 2 * R.card = ∑ _ ∈ R, 2 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ z ∈ R, ((A \ B).filter (G.Adj z)).card := sum_le_sum htwo
      _ = ∑ x ∈ A \ B, (R.filter (G.Adj x)).card := transpose_edges G R (A \ B)
      _ ≤ ∑ _ ∈ A \ B, 1 := sum_le_sum hone
      _ = (A \ B).card := (card_eq_sum_ones _).symm
  have hpartition : K.card + R.card = (S.erase y).card := card_sdiff_add_card_eq_card hR
  have hcharges := card_sdiff_add_card_eq_card hBA
  have herase := card_erase_add_one hy
  omega

private lemma weighted_bound_universal {h : ℕ} (hh : 2 ≤ h) (h4 : G.CliqueFree 4)
    (hd : ∀ u, (univ.filter (G.Adj u)).card < h)
    (hcap : ∀ U, Free G U → U.card ≤ h - 1) (v : Fin n) :
    4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      h * h + 3 * h := by
  let N := univ.filter (G.Adj v)
  by_cases hT0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [show ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card = 0 from hT0]
    have h4n := induced_charge_universal hh h4 hd hcap
    have hdv := hd v
    omega
  · let family := (univ : Finset (Finset (Fin n))).filter (fun S => N ⊆ S ∧ Free G S)
    have ex : family.Nonempty := ⟨N, mem_filter.mpr ⟨mem_univ _, Subset.rfl, free_neighbors h4 v⟩⟩
    obtain ⟨S, hS, hmax⟩ := exists_max_image family Finset.card ex
    obtain ⟨hvs, hs⟩ := (mem_filter.mp hS).2
    have hm : ∀ x ∉ S, ¬ Free G (insert x S) := fun x hx hi => by
      have hle := hmax (insert x S) (mem_filter.mpr ⟨mem_univ _, hvs.trans (subset_insert x S), hi⟩)
      rw [card_insert_of_notMem hx] at hle; omega
    have hv : v ∉ S := fun hvS => by
      have hzero : ∀ y ∈ N, (N.filter (G.Adj y)).card = 0 := fun y hy =>
        card_eq_zero.mpr (eq_empty_of_forall_notMem fun z hz => by
          obtain ⟨hzN, hyz⟩ := mem_filter.mp hz
          exact hs v hvS y (hvs hy) z (hvs hzN) ⟨(mem_filter.mp hy).2, (mem_filter.mp hzN).2, hyz⟩)
      exact hT0 (sum_eq_zero hzero)
    have hdg : (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ y ∈ S, (S.filter (G.Adj y)).card) ≤ (h - 1) * S.card := by
      rw [transpose_edges, ← sum_add_distrib]
      have hcol : ∀ y ∈ S, ((univ \ S).filter (G.Adj y)).card + (S.filter (G.Adj y)).card ≤ h - 1 := by
        intro y _
        have hsub : (univ \ S).filter (G.Adj y) ⊆ (univ.filter (G.Adj y)) \ (S.filter (G.Adj y)) := by
          intro z hz
          obtain ⟨hzS, hyz⟩ := mem_filter.mp hz
          obtain ⟨hzu, hzs⟩ := mem_sdiff.mp hzS
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hzu, hyz⟩, fun hzt => hzs (mem_filter.mp hzt).1⟩
        have hsum := Nat.add_le_add_right (card_le_card hsub) (S.filter (G.Adj y)).card
        rw [card_sdiff_add_card_eq_card (filter_subset_filter (G.Adj y) (subset_univ S))] at hsum
        have := hd y; omega
      calc _ ≤ ∑ _y ∈ S, (h - 1) := sum_le_sum hcol
        _ = (h - 1) * S.card := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    have hcol : (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) +
        S.card * (2 * S.card) ≤ S.card * (2 * h) := by
      rw [transpose_count (univ \ S) S (FirstCharge G S),
          transpose_count (univ \ S) S (SecondCharge G S)]
      have hc := sum_le_sum (s := S) (fun y hy => column_bound_gen (by omega) h4 hcap hs hy)
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hc
      exact hc
    have hrow : 8 * (univ \ S).card + 2 * N.card ≤
        2 * (∑ x ∈ univ \ S, (S.filter (G.Adj x)).card) +
        (∑ x ∈ univ \ S, (S.filter (FirstCharge G S x)).card) +
        (∑ x ∈ univ \ S, (S.filter (SecondCharge G S x)).card) + 8 := by
      let A := univ \ S
      let f (x : Fin n) := 2 * (S.filter (G.Adj x)).card +
        (S.filter (FirstCharge G S x)).card + (S.filter (SecondCharge G S x)).card
      have hvA : v ∈ A := mem_sdiff.mpr ⟨mem_univ _, hv⟩
      have hrest : 8 * (A.erase v).card ≤ ∑ x ∈ A.erase v, f x := by
        calc 8 * (A.erase v).card = ∑ _ ∈ A.erase v, 8 := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
          _ ≤ ∑ x ∈ A.erase v, f x := sum_le_sum fun x hx =>
                row_bound h4 hs hm (mem_sdiff.mp (mem_of_mem_erase hx)).2
      have hsub : N ⊆ S.filter (G.Adj v) := fun _ hy => mem_filter.mpr ⟨hvs hy, (mem_filter.mp hy).2⟩
      have hcenter : 2 * N.card ≤ f v := by have := card_le_card hsub; dsimp only [f]; omega
      have htotal := Nat.add_le_add hrest hcenter
      rw [sum_erase_add A f hvA] at htotal
      have hsize := card_erase_add_one hvA
      dsimp only [A, f] at htotal hsize
      rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at htotal
      omega
    have hlink : (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card := by
      calc _ ≤ ∑ y ∈ N, (S.filter (G.Adj y)).card :=
            sum_le_sum fun y _ => card_le_card (filter_subset_filter (G.Adj y) hvs)
        _ ≤ ∑ y ∈ S, (S.filter (G.Adj y)).card :=
            sum_le_sum_of_subset_of_nonneg hvs (fun _ _ _ => Nat.zero_le _)
    have hsize := card_sdiff_add_card_eq_card (subset_univ S)
    rw [card_univ, Fintype.card_fin] at hsize
    have hScap := hcap S hs
    have hquad : (4 * h + 6) * S.card + 8 ≤ S.card * (2 * S.card) + (2 * h * h + 6 * h) := by
      have h1 : S.card ≤ h - 1 := hScap
      zify [hh, show 1 ≤ h by omega] at h1 ⊢
      nlinarith
    zify [hh, show 1 ≤ h by omega] at hdg hcol hrow hlink hsize hquad ⊢
    nlinarith

-- Part C: Triangle lower bound + Mantel degree lower bound -> clean contradiction helper!
private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  calc 6 * m.choose 3 = 2 * (m.choose (2 + 1) * (2 + 1)) := by ring
    _ = m.choose (1 + 1) * (1 + 1) * (m - 2) := by rw [Nat.choose_succ_right_eq]; ring
    _ = _ := by rw [Nat.choose_succ_right_eq, Nat.choose_one_right]

private lemma mantel_link {G : SimpleGraph (Fin n)} (h4 : G.CliqueFree 4) (v : Fin n) :
    2 * (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
      (univ.filter (G.Adj v)).card * (univ.filter (G.Adj v)).card := by
  let N := univ.filter (G.Adj v)
  have hN := free_neighbors h4 v
  have hsum : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), ((N.filter (G.Adj y)).card + (N.filter (G.Adj z)).card) ≤
      ∑ y ∈ N, ∑ _z ∈ N.filter (G.Adj y), N.card := by
    refine sum_le_sum fun y hy => sum_le_sum fun z hz => ?_
    have hyz : G.Adj y z := (mem_filter.mp hz).2
    have hdisj : Disjoint (N.filter (G.Adj y)) (N.filter (G.Adj z)) := by
      rw [Finset.disjoint_left]
      intro w hwy hwz
      exact hN y hy z (mem_filter.mp hz).1 w (mem_filter.mp hwy).1
        ⟨hyz, (mem_filter.mp hwy).2, (mem_filter.mp hwz).2⟩
    rw [← card_union_of_disjoint hdisj]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hlhs : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), ((N.filter (G.Adj y)).card + (N.filter (G.Adj z)).card) =
      2 * ∑ y ∈ N, (N.filter (G.Adj y)).card * (N.filter (G.Adj y)).card := by
    simp_rw [sum_add_distrib, sum_const, smul_eq_mul]
    have hswap : ∑ y ∈ N, ∑ z ∈ N.filter (G.Adj y), (N.filter (G.Adj z)).card =
        ∑ z ∈ N, (N.filter (G.Adj z)).card * (N.filter (G.Adj z)).card := by
      simp_rw [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun z _ => ?_
      have : ∀ y ∈ N, (if G.Adj y z then (N.filter (G.Adj z)).card else 0) =
          if G.Adj z y then (N.filter (G.Adj z)).card else 0 := fun y _ => by rw [G.adj_comm]
      rw [sum_congr rfl this, ← sum_filter, sum_const, smul_eq_mul]
    rw [hswap, two_mul]
  have hrhs : ∑ y ∈ N, ∑ _z ∈ N.filter (G.Adj y), N.card =
      N.card * ∑ y ∈ N, (N.filter (G.Adj y)).card := by
    simp_rw [sum_const, smul_eq_mul, ← sum_mul, mul_comm]
  have hcs : (∑ y ∈ N, (N.filter (G.Adj y)).card) * (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤
      N.card * ∑ y ∈ N, (N.filter (G.Adj y)).card * (N.filter (G.Adj y)).card := by
    let f : Fin n → ℤ := fun y => ((N.filter (G.Adj y)).card : ℤ)
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, (f a - f b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, (f a - f b) ^ 2 =
        2 * ((N.card : ℤ) * (∑ a ∈ N, f a * f a) - (∑ a ∈ N, f a) * (∑ a ∈ N, f a)) := by
      have hpt : ∀ a b, (f a - f b) ^ 2 = f a * f a + f b * f b - 2 * (f a * f b) := fun a b => by ring
      simp_rw [hpt, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      ring
    have hint : (∑ a ∈ N, f a) * (∑ a ∈ N, f a) ≤ (N.card : ℤ) * (∑ a ∈ N, f a * f a) := by linarith
    have hcast : ((∑ a ∈ N, (N.filter (G.Adj a)).card : ℕ) : ℤ) *
        ((∑ a ∈ N, (N.filter (G.Adj a)).card : ℕ) : ℤ) ≤
        (N.card : ℤ) * ((∑ a ∈ N, (N.filter (G.Adj a)).card * (N.filter (G.Adj a)).card : ℕ) : ℤ) := by
      simpa [f] using hint
    exact_mod_cast hcast
  rw [hlhs, hrhs] at hsum
  by_cases h0 : ∑ y ∈ N, (N.filter (G.Adj y)).card = 0
  · rw [h0]; omega
  · have hpos : 0 < ∑ y ∈ N, (N.filter (G.Adj y)).card := Nat.pos_of_ne_zero h0
    have hmul : 2 * (∑ y ∈ N, (N.filter (G.Adj y)).card) * (∑ y ∈ N, (N.filter (G.Adj y)).card) ≤
        N.card * N.card * (∑ y ∈ N, (N.filter (G.Adj y)).card) := by nlinarith
    exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma exists_vertex_link_ge {G : SimpleGraph (Fin n)} (tri_lb : ℕ)
    (hcount : tri_lb * n < 3 * (G.cliqueFinset 3).card) :
    ∃ v : Fin n, 2 * (tri_lb + 1) ≤
      ∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card := by
  have hex : ∃ v : Fin n, tri_lb + 1 ≤ ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
    by_contra! h
    have hsum : 3 * (G.cliqueFinset 3).card ≤ tri_lb * n := by
      calc 3 * (G.cliqueFinset 3).card
          = ∑ K ∈ G.cliqueFinset 3, (univ.filter (fun v => v ∈ K)).card := by
            have pt (K) (hK : K ∈ G.cliqueFinset 3) : (univ.filter (fun v => v ∈ K)).card = 3 := by
              have he : univ.filter (fun v => v ∈ K) = K := by ext; simp
              rw [he]; exact (mem_cliqueFinset_iff.mp hK).card_eq
            rw [sum_congr rfl pt]; simp [Nat.mul_comm]
        _ = ∑ v : Fin n, ((G.cliqueFinset 3).filter (fun K => v ∈ K)).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
        _ ≤ ∑ _v : Fin n, tri_lb := sum_le_sum fun v _ => Nat.le_of_lt_succ (h v)
        _ = tri_lb * n := by simp [Nat.mul_comm]
    omega
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  let T := (G.cliqueFinset 3).filter (fun K => v ∈ K)
  let N := univ.filter (G.Adj v)
  have link (K) (hK : K ∈ T) : (N.filter (fun u => u ∈ K)).card = 2 := by
    obtain ⟨hc, hvK⟩ := mem_filter.mp hK
    have hk := mem_cliqueFinset_iff.mp hc
    have he : N.filter (fun u => u ∈ K) = K.erase v := by
      ext y; simp only [N, mem_filter, mem_univ, true_and, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨hk.isClique hvK h.2 h.1.symm, h.2⟩⟩
    rw [he, card_erase_of_mem hvK, hk.card_eq]
  have upper (y) (hy : y ∈ N) : (T.filter (fun K => y ∈ K)).card ≤ (N.filter (G.Adj y)).card := by
    have hne := (mem_filter.mp hy).2.ne
    apply le_trans _ (card_image_le (s := N.filter (G.Adj y)) (f := fun z => ({v, y, z} : Finset (Fin n))))
    apply card_le_card
    intro K hK
    obtain ⟨ht, hyK⟩ := mem_filter.mp hK
    obtain ⟨hc, hvK⟩ := mem_filter.mp ht
    have hk := mem_cliqueFinset_iff.mp hc
    have hlt : ({v, y} : Finset (Fin n)).card < K.card := by rw [card_pair hne, hk.card_eq]; decide
    obtain ⟨z, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert, mem_singleton, not_or] at hz'
    refine mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      hk.isClique hvK hz (Ne.symm hz'.1)⟩, hk.isClique hyK hz (Ne.symm hz'.2)⟩, ?_⟩
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hvK, hyK, hz]
    · rw [hk.card_eq, card_insert_of_notMem, card_pair (Ne.symm hz'.2)]
      simp [hne, Ne.symm hz'.1]
  calc 2 * (tri_lb + 1) ≤ 2 * T.card := Nat.mul_le_mul_left 2 hv
    _ = ∑ K ∈ T, (N.filter (fun y => y ∈ K)).card := by rw [sum_congr rfl link]; simp [Nat.mul_comm]
    _ = ∑ y ∈ N, (T.filter (fun K => y ∈ K)).card := by
        simp only [Finset.card_eq_sum_ones, Finset.sum_filter]; exact Finset.sum_comm
    _ ≤ _ := sum_le_sum upper

private lemma close_23 {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 132 ≤ n)
    (h4 : G.CliqueFree 4) (hd : ∀ v, (univ.filter (G.Adj v)).card < 23)
    (hcap : ∀ U, Free G U → U.card ≤ 22)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 22 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hl := hkns 43 45 (by decide) (by omega) (fun t ht => by omega)
  have h43 : (43 : ℕ).choose 3 = 12341 := by decide
  rw [h43] at hl
  have hsix := six_mul_choose_three n
  have hlow : n * 131 * 130 ≤ 6 * n.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
  have htri : 31 * n < 3 * (G.cliqueFinset 3).card := by nlinarith
  obtain ⟨v, hv64⟩ := exists_vertex_link_ge 31 htri
  have hm := mantel_link h4 v
  have hd12 : 12 ≤ (univ.filter (G.Adj v)).card := by
    by_contra! hlt
    have h11 : (univ.filter (G.Adj v)).card ≤ 11 := by omega
    have := Nat.mul_le_mul h11 h11
    omega
  have hwb := weighted_bound_universal (h := 23) (by omega) h4 hd hcap v
  omega

private lemma close_24_ge_143 {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 143 ≤ n)
    (h4 : G.CliqueFree 4) (hd : ∀ v, (univ.filter (G.Adj v)).card < 24)
    (hcap : ∀ U, Free G U → U.card ≤ 23)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 23 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hl := hkns 47 54 (by decide) (by omega) (fun t ht => by omega)
  have h47 : (47 : ℕ).choose 3 = 16215 := by decide
  rw [h47] at hl
  have hsix := six_mul_choose_three n
  have hlow : n * 142 * 141 ≤ 6 * n.choose 3 := by
    rw [hsix]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left n (by omega)) (by omega)
  have htri : 33 * n < 3 * (G.cliqueFinset 3).card := by nlinarith
  obtain ⟨v, hv68⟩ := exists_vertex_link_ge 33 htri
  have hm := mantel_link h4 v
  have hd12 : 12 ≤ (univ.filter (G.Adj v)).card := by
    by_contra! hlt
    have h11 : (univ.filter (G.Adj v)).card ≤ 11 := by omega
    have := Nat.mul_le_mul h11 h11
    omega
  have hwb := weighted_bound_universal (h := 24) (by omega) h4 hd hcap v
  omega

end LocalTriangleUniv

end

open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 24`, now restricted to the 7-order
window `136 ≤ n ≤ 142` (`H(n) = 22` and `H(n) = 23` are 100% unconditionally eliminated, `n ≤ 135`
eliminated via `G130 ⊔ C₅`, and `n ≥ 143` eliminated via `weighted_bound_universal` + KNS `(47, 54)`). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 24 → 136 ≤ n → n ≤ 142 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 24) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 24 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 23 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 648) →
    cliqueTransversalNumber G ≤ n - 24

/-- Residual pure-triangle `K_4`-free graphs at `25 ≤ Erdos151.H n`, strengthened simultaneously for
ALL `H ≥ 25` with the universal `0.25 H^2` bound `4 * n ≤ H^2 + H + 2` and the universal
`FirstCharge`/`SecondCharge` local triangle bound `∀ v, 4 * n + deg(v) + T(v) ≤ H^2 + 3 * H`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 25 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (4 * n ≤ Erdos151.H n * Erdos151.H n + Erdos151.H n + 2) →
    (∀ v, 4 * n + (univ.filter (G.Adj v)).card +
      (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤
        Erdos151.H n * Erdos151.H n + 3 * Erdos151.H n) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h24 hge25 n hH22 G h4 hdeg hcod hcovered hfolk htau2 hkns _hpeel _hTri _hPoly _hOracle
  by_contra hfail
  have hcap : ∀ U, LocalTriangleUniv.Free G U → U.card ≤ Erdos151.H n - 1 := fun U hU => by
    have htr := LocalTriangleUniv.hit hU hcovered
    omega
  have h4n := LocalTriangleUniv.induced_charge_universal (by omega) h4 hdeg hcap
  have hwb := LocalTriangleUniv.weighted_bound_universal (by omega) h4 hdeg hcap
  by_cases hEq22 : Erdos151.H n = 22
  · have h131 := R322Witness.R322_ge_131 hEq22
    rw [hEq22] at h4n
    omega
  · by_cases hEq23 : Erdos151.H n = 23
    · have h133 := R322Witness.R323_ge_133 hEq23
      have hd23 : ∀ v, (univ.filter (G.Adj v)).card < 23 := fun v => by have := hdeg v; omega
      have hc23 : ∀ U, LocalTriangleUniv.Free G U → U.card ≤ 22 := fun U hU => by
        have := hcap U hU; omega
      have hk23 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 22 + 6 * t → t0 ≤ t) →
          t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
        hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
      exact LocalTriangleUniv.close_23 (by omega) h4 hd23 hc23 hk23
    · by_cases hEq24 : Erdos151.H n = 24
      · have h136 := R322Witness.R324_ge_136 hEq24
        have hd24 : ∀ v, (univ.filter (G.Adj v)).card < 24 := fun v => by have := hdeg v; omega
        have hc24 : ∀ U, LocalTriangleUniv.Free G U → U.card ≤ 23 := fun U hU => by
          have := hcap U hU; omega
        have hk24 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 23 + 6 * t → t0 ≤ t) →
            t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
          hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
        by_cases h143 : 143 ≤ n
        · exact LocalTriangleUniv.close_24_ge_143 h143 h4 hd24 hc24 hk24
        · have hwb24 : ∀ v, 4 * n + (univ.filter (G.Adj v)).card +
              (∑ y ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj y)).card) ≤ 648 := by
            intro v; have := hwb v; rw [hEq24] at this; omega
          have hgoal := h24 n hEq24 h136 (by omega) G h4 hd24 hcod hcovered hfolk
            (fun h => htau2 (by omega)) hk24 hwb24
          rw [hEq24] at hfail
          exact hfail hgoal
      · exact hfail (hge25 n (by omega) G h4 hdeg hcod hcovered hfolk htau2 hkns h4n hwb)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
