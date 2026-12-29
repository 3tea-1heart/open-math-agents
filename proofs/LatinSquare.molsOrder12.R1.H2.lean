import OMAReductions.R_LatinSquare_molsOrder12_R1
import Mathlib

/-!
# Proof of `LatinSquare.molsOrder12.R1.H2`

Deficiency-3 spoke completion for 8 MOLS of order 12:
Let `P = Fin 12 × Fin 12` be the 144 cells, and define the missing-line graph `NAdj p q`
holding when `p ≠ q` and `p, q` share no row, column, or symbol in any of the 8 MOLS `L a`.
Then `NAdj` is a strongly regular graph `SRG(144, 33, 12, 6)`, and common transversals of `L`
correspond bijectively to 12-cliques in `NAdj`.

1. Every point `x ∉ C` outside a 12-clique `C` has exactly 2 neighbors in `C` (the 10 net
   lines through `x` meet `C` in 10 distinct points).
2. Any two distinct 12-cliques share at most 1 point (`λ = 12` forces `≥ 10` if `≥ 2`, while
   `μ = 6` forces `≤ 6`).
3. If two distinct 12-cliques `C₁, C₂` meet at `p`, then `{p} ∪ (N(p) \ (C₁ ∪ C₂))` is a
   third 12-clique through `p`, and these three cliques partition `N(p)` (so no fourth 12-clique
   contains `p`).
4. Letting `S` be the 12-clique of `σ` and `A ⊆ S` the regular points of `S` (`t = |A| ≥ 7`),
   partition `P \ S = Q₂ ⊔ Q₁ ⊔ Q₀` by number of neighbors in `A` (`|Q₂| = t(t-1)`,
   `|Q₁| = 2t(12-t)`, `|Q₀| = (12-t)(11-t)`). Every `q ∈ Q₂` determines a unique `S`-disjoint
   12-clique `W_q`. No `W_q` meets `Q₁` (else the third clique through `x ∈ W_q ∩ Q₁` would
   make the non-`A` neighbor of `x` in `S` regular), forcing `|W_q ∩ Q₂| = t` and
   `|W_q ∩ Q₀| = 12 - t`. Moreover, distinct `W_q` are disjoint on `Q₂` and on `Q₀` (else a
   third clique through `x ∈ Q₀` would meet `S` in 2 points). Thus `(t - 1)(12 - t) ≤ (12 - t)(11 - t)`,
   which forces `t = 12` since `t ≥ 7`.
5. At `t = 12`, `{S} ∪ {W_q}` is a partition of `P` into 12 pairwise disjoint 12-cliques,
   defining a 9th Latin square orthogonal to all 8 squares of `L`.
-/

namespace OMA.P_LatinSquare_molsOrder12_R1_H2

open Finset

abbrev Pt := Fin 12 × Fin 12

/-- The 10 net line coordinates: 0 = row, 1 = column, 2..9 = symbol in `L (i - 2)`. -/
def lineCoord (L : Fin 8 → LatinSquare 12) (k : Fin 10) (p : Pt) : Fin 12 :=
  if h0 : k.val = 0 then p.1
  else if h1 : k.val = 1 then p.2
  else (L ⟨k.val - 2, by omega⟩).mat p.1 p.2

/-- Non-collinearity relation in the 10-net (Bruck missing-line graph `SRG(144, 33, 12, 6)`). -/
def NAdj (L : Fin 8 → LatinSquare 12) (p q : Pt) : Prop :=
  ∀ k : Fin 10, lineCoord L k p ≠ lineCoord L k q

instance (L : Fin 8 → LatinSquare 12) : DecidableRel (NAdj L) := by
  intro p q
  unfold NAdj
  infer_instance

lemma nadj_irrefl (L : Fin 8 → LatinSquare 12) (p : Pt) : ¬ NAdj L p p := by
  intro h
  exact h ⟨0, by decide⟩ rfl

lemma nadj_symm (L : Fin 8 → LatinSquare 12) {p q : Pt} (h : NAdj L p q) : NAdj L q p :=
  fun k hk => h k hk.symm

lemma nadj_ne (L : Fin 8 → LatinSquare 12) {p q : Pt} (h : NAdj L p q) : p ≠ q := by
  rintro rfl
  exact nadj_irrefl L p h

/-- Two distinct net coordinates determine a unique point in `Fin 12 × Fin 12`. -/
lemma lineCoord_pair_bijective (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {i j : Fin 10} (hij : i ≠ j) :
    Function.Bijective (fun p : Pt => (lineCoord L i p, lineCoord L j p)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro p q hpq
  have hi : lineCoord L i p = lineCoord L i q := congrArg Prod.fst hpq
  have hj : lineCoord L j p = lineCoord L j q := congrArg Prod.snd hpq
  have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
  by_cases hi0 : i.val = 0
  · have hr : p.1 = q.1 := by simpa [lineCoord, hi0] using hi
    by_cases hj1 : j.val = 1
    · have hc : p.2 = q.2 := by simpa [lineCoord, hj1] using hj
      exact Prod.ext hr hc
    · have hj0 : j.val ≠ 0 := by omega
      have hm : (L ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
          (L ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
        simpa [lineCoord, hj0, hj1] using hj
      rw [hr] at hm
      exact Prod.ext hr ((L ⟨j.val - 2, by omega⟩).row_injective q.1 hm)
  · by_cases hi1 : i.val = 1
    · have hc : p.2 = q.2 := by simpa [lineCoord, hi0, hi1] using hi
      by_cases hj0 : j.val = 0
      · have hr : p.1 = q.1 := by simpa [lineCoord, hj0] using hj
        exact Prod.ext hr hc
      · have hj1 : j.val ≠ 1 := by omega
        have hm : (L ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
            (L ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
          simpa [lineCoord, hj0, hj1] using hj
        rw [hc] at hm
        exact Prod.ext ((L ⟨j.val - 2, by omega⟩).col_injective q.2 hm) hc
    · by_cases hj0 : j.val = 0
      · have hr : p.1 = q.1 := by simpa [lineCoord, hj0] using hj
        have hm : (L ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
            (L ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
          simpa [lineCoord, hi0, hi1] using hi
        rw [hr] at hm
        exact Prod.ext hr ((L ⟨i.val - 2, by omega⟩).row_injective q.1 hm)
      · by_cases hj1 : j.val = 1
        · have hc : p.2 = q.2 := by simpa [lineCoord, hj0, hj1] using hj
          have hm : (L ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
              (L ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [lineCoord, hi0, hi1] using hi
          rw [hc] at hm
          exact Prod.ext ((L ⟨i.val - 2, by omega⟩).col_injective q.2 hm) hc
        · have hm1 : (L ⟨i.val - 2, by omega⟩).mat p.1 p.2 =
              (L ⟨i.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [lineCoord, hi0, hi1] using hi
          have hm2 : (L ⟨j.val - 2, by omega⟩).mat p.1 p.2 =
              (L ⟨j.val - 2, by omega⟩).mat q.1 q.2 := by
            simpa [lineCoord, hj0, hj1] using hj
          have hne : (⟨i.val - 2, by omega⟩ : Fin 8) ≠ ⟨j.val - 2, by omega⟩ := by
            intro h
            have := congrArg Fin.val h
            dsimp only at this
            omega
          exact hL hne (Prod.ext hm1 hm2)

/-- Each net line through `p` has cardinality 12. -/
lemma line_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    (k : Fin 10) (v : Fin 12) :
    (univ.filter fun x : Pt => lineCoord L k x = v).card = 12 := by
  let k' : Fin 10 := if k.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hne : k ≠ k' := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hk0 : k.val = 0
    · simp [k', hk0] at hv
    · simp [k', hk0] at hv
  have hbij := lineCoord_pair_bijective L hL hne
  have hcard : (univ.filter fun x : Pt => lineCoord L k x = v).card = (univ : Finset (Fin 12)).card := by
    refine Finset.card_bij (fun x _ => lineCoord L k' x) ?_ ?_ ?_
    · intro x _; exact mem_univ _
    · intro x hx y hy hxy
      simp only [mem_filter, mem_univ, true_and] at hx hy
      exact hbij.1 (Prod.ext (hx.trans hy.symm) hxy)
    · intro w _
      obtain ⟨x, hx⟩ := hbij.2 (v, w)
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst hx⟩, congrArg Prod.snd hx⟩
  simpa using hcard

/-- The set of points collinear with `p` (excluding `p`). -/
def collin (L : Fin 8 → LatinSquare 12) (p : Pt) : Finset Pt :=
  (univ.erase p).filter fun x => ∃ k : Fin 10, lineCoord L k x = lineCoord L k p

/-- The set of `NAdj`-neighbors of `p`. -/
noncomputable def nbrs (L : Fin 8 → LatinSquare 12) (p : Pt) : Finset Pt :=
  Classical.choose (show ∃ s : Finset Pt, ∀ x, x ∈ s ↔ NAdj L p x from
    ⟨univ.filter fun x => NAdj L p x, fun _ => by simp⟩)

lemma mem_nbrs {L : Fin 8 → LatinSquare 12} {p x : Pt} :
    x ∈ nbrs L p ↔ NAdj L p x :=
  Classical.choose_spec (show ∃ s : Finset Pt, ∀ x, x ∈ s ↔ NAdj L p x from
    ⟨univ.filter fun x => NAdj L p x, fun _ => by simp⟩) x

lemma nbrs_disj_collin (L : Fin 8 → LatinSquare 12) (p : Pt) :
    Disjoint (nbrs L p) (collin L p) := by
  rw [Finset.disjoint_left]
  intro x hx hc
  rw [mem_nbrs] at hx
  simp only [collin, mem_filter, mem_erase] at hc
  obtain ⟨_, k, hk⟩ := hc
  exact hx k hk.symm

lemma nbrs_union_collin (L : Fin 8 → LatinSquare 12) (p : Pt) :
    nbrs L p ∪ collin L p = univ.erase p := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with hN | hC
    · exact mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp hN)).symm, mem_univ _⟩
    · exact (mem_filter.mp hC).1
  · intro hx
    have hxp : x ≠ p := (mem_erase.mp hx).1
    by_cases hex : ∃ k : Fin 10, lineCoord L k x = lineCoord L k p
    · exact mem_union_right _ (mem_filter.mpr ⟨hx, hex⟩)
    · push Not at hex
      exact mem_union_left _ (mem_nbrs.mpr fun k hk => hex k hk.symm)

lemma collin_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L) (p : Pt) :
    (collin L p).card = 110 := by
  have heq : collin L p =
      (univ : Finset (Fin 10)).biUnion (fun k => (univ.filter fun x => lineCoord L k x = lineCoord L k p).erase p) := by
    ext x
    simp only [collin, mem_filter, mem_erase, mem_univ, and_true, mem_biUnion, true_and]
    constructor
    · rintro ⟨hxp, k, hk⟩; exact ⟨k, hxp, hk⟩
    · rintro ⟨k, hxp, hk⟩; exact ⟨hxp, k, hk⟩
  rw [heq, Finset.card_biUnion]
  · have hterm : ∀ k ∈ (univ : Finset (Fin 10)),
        ((univ.filter fun x : Pt => lineCoord L k x = lineCoord L k p).erase p).card = 11 := by
      intro k _
      have hp_mem : p ∈ univ.filter fun x : Pt => lineCoord L k x = lineCoord L k p :=
        mem_filter.mpr ⟨mem_univ _, rfl⟩
      rw [Finset.card_erase_of_mem hp_mem, line_card L hL]
    rw [Finset.sum_congr rfl hterm]
    simp
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hxi hxj
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hxi hxj
    have hEq := (lineCoord_pair_bijective L hL hij).1 (Prod.ext hxi.2 hxj.2)
    exact hxi.1 hEq

/-- Every vertex in `NAdj` has degree 33. -/
lemma nbrs_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L) (p : Pt) :
    (nbrs L p).card = 33 := by
  have hu := congrArg Finset.card (nbrs_union_collin L p)
  rw [Finset.card_union_of_disjoint (nbrs_disj_collin L p), collin_card L hL p,
    Finset.card_erase_of_mem (mem_univ p)] at hu
  have h144 : (univ : Finset Pt).card = 144 := by simp [Pt]
  omega

/-- Common `NAdj`-neighbors of two adjacent vertices (`λ = 12`). -/
lemma common_adj_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {p q : Pt} (hpq : NAdj L p q) :
    (nbrs L p ∩ nbrs L q).card = 12 := by
  have hne : p ≠ q := nadj_ne L hpq
  let U : Finset Pt := (univ.erase p).erase q
  have hUcard : U.card = 142 := by
    have hq : q ∈ univ.erase p := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (mem_univ p)]
    have h144 : (univ : Finset Pt).card = 144 := by simp [Pt]
    omega
  have hp_not_cq : p ∉ collin L q := by
    simp only [collin, mem_filter, mem_erase, not_and]
    intro _ ⟨k, hk⟩
    exact hpq k hk
  have hq_not_cp : q ∉ collin L p := by
    simp only [collin, mem_filter, mem_erase, not_and]
    intro _ ⟨k, hk⟩
    exact hpq k hk.symm
  have hcp_sub : collin L p ⊆ U := by
    intro x hx
    have hxp : x ≠ p := (mem_erase.mp (mem_filter.mp hx).1).1
    have hxq : x ≠ q := fun h => hq_not_cp (h ▸ hx)
    exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, mem_univ _⟩⟩
  have hcq_sub : collin L q ⊆ U := by
    intro x hx
    have hxq : x ≠ q := (mem_erase.mp (mem_filter.mp hx).1).1
    have hxp : x ≠ p := fun h => hp_not_cq (h ▸ hx)
    exact mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, mem_univ _⟩⟩
  have hpart : (nbrs L p ∩ nbrs L q) ∪ (collin L p ∪ collin L q) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hN | hC
      · rcases mem_inter.mp hN with ⟨hp', hq'⟩
        exact mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp hq')).symm,
          mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp hp')).symm, mem_univ _⟩⟩
      · rcases mem_union.mp hC with hcp | hcq
        · exact hcp_sub hcp
        · exact hcq_sub hcq
    · intro hx
      have hxq : x ≠ q := (mem_erase.mp hx).1
      have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
      by_cases h1 : ∃ k, lineCoord L k x = lineCoord L k p
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_univ _⟩, h1⟩))
      · by_cases h2 : ∃ k, lineCoord L k x = lineCoord L k q
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hxq, mem_univ _⟩, h2⟩))
        · push Not at h1 h2
          exact mem_union_left _ (mem_inter.mpr
            ⟨mem_nbrs.mpr fun k hk => h1 k hk.symm, mem_nbrs.mpr fun k hk => h2 k hk.symm⟩)
  have hdisj : Disjoint (nbrs L p ∩ nbrs L q) (collin L p ∪ collin L q) := by
    rw [Finset.disjoint_left]
    intro x hx hu
    rcases mem_inter.mp hx with ⟨hxp, hxq⟩
    rcases mem_union.mp hu with hcp | hcq
    · exact Finset.disjoint_left.mp (nbrs_disj_collin L p) hxp hcp
    · exact Finset.disjoint_left.mp (nbrs_disj_collin L q) hxq hcq
  have hinter : (collin L p ∩ collin L q).card = 90 := by
    let pairs := (univ : Finset (Fin 10 × Fin 10)).filter fun ij => ij.1 ≠ ij.2
    have hpairs : pairs.card = 90 := by decide
    rw [← hpairs]
    refine Finset.card_bij
      (fun x hx =>
        let h1 := (mem_filter.mp (mem_inter.mp hx).1).2
        let h2 := (mem_filter.mp (mem_inter.mp hx).2).2
        (Classical.choose h1, Classical.choose h2))
      ?_ ?_ ?_
    · intro x hx
      have h1 := (mem_filter.mp (mem_inter.mp hx).1).2
      have h2 := (mem_filter.mp (mem_inter.mp hx).2).2
      simp only [pairs, mem_filter, mem_univ, true_and]
      intro heq
      have h1s := Classical.choose_spec h1
      have h2s := Classical.choose_spec h2
      rw [← heq] at h2s
      exact hpq (Classical.choose h1) (h1s.symm.trans h2s)
    · intro x hx y hy hxy
      have h1x := Classical.choose_spec (mem_filter.mp (mem_inter.mp hx).1).2
      have h2x := Classical.choose_spec (mem_filter.mp (mem_inter.mp hx).2).2
      have h1y := Classical.choose_spec (mem_filter.mp (mem_inter.mp hy).1).2
      have h2y := Classical.choose_spec (mem_filter.mp (mem_inter.mp hy).2).2
      have hi : Classical.choose (mem_filter.mp (mem_inter.mp hx).1).2 =
          Classical.choose (mem_filter.mp (mem_inter.mp hy).1).2 := congrArg Prod.fst hxy
      have hj : Classical.choose (mem_filter.mp (mem_inter.mp hx).2).2 =
          Classical.choose (mem_filter.mp (mem_inter.mp hy).2).2 := congrArg Prod.snd hxy
      have hij : Classical.choose (mem_filter.mp (mem_inter.mp hx).1).2 ≠
          Classical.choose (mem_filter.mp (mem_inter.mp hx).2).2 := by
        intro heq
        rw [← heq] at h2x
        exact hpq _ (h1x.symm.trans h2x)
      rw [← hi] at h1y
      rw [← hj] at h2y
      exact (lineCoord_pair_bijective L hL hij).1 (Prod.ext (h1x.trans h1y.symm) (h2x.trans h2y.symm))
    · intro ij hij
      simp only [pairs, mem_filter, mem_univ, true_and] at hij
      obtain ⟨x, hx⟩ := (lineCoord_pair_bijective L hL hij).2
        (lineCoord L ij.1 p, lineCoord L ij.2 q)
      have hx1 : lineCoord L ij.1 x = lineCoord L ij.1 p := congrArg Prod.fst hx
      have hx2 : lineCoord L ij.2 x = lineCoord L ij.2 q := congrArg Prod.snd hx
      have hxp : x ≠ p := by
        rintro rfl
        exact hpq ij.2 hx2
      have hxq : x ≠ q := by
        rintro rfl
        exact hpq ij.1 hx1.symm
      have hxmem : x ∈ collin L p ∩ collin L q := by
        rw [mem_inter]
        exact ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_univ _⟩, ⟨ij.1, hx1⟩⟩,
               mem_filter.mpr ⟨mem_erase.mpr ⟨hxq, mem_univ _⟩, ⟨ij.2, hx2⟩⟩⟩
      refine ⟨x, hxmem, ?_⟩
      have h1s := Classical.choose_spec (mem_filter.mp (mem_inter.mp hxmem).1).2
      have h2s := Classical.choose_spec (mem_filter.mp (mem_inter.mp hxmem).2).2
      have hc1 : Classical.choose (mem_filter.mp (mem_inter.mp hxmem).1).2 = ij.1 := by
        by_contra hne'
        exact hxp ((lineCoord_pair_bijective L hL hne').1 (Prod.ext h1s hx1))
      have hc2 : Classical.choose (mem_filter.mp (mem_inter.mp hxmem).2).2 = ij.2 := by
        by_contra hne'
        exact hxq ((lineCoord_pair_bijective L hL hne').1 (Prod.ext h2s hx2))
      exact Prod.ext hc1 hc2
  have h1 := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, hUcard] at h1
  have h2 := Finset.card_union_add_card_inter (collin L p) (collin L q)
  rw [collin_card L hL p, collin_card L hL q, hinter] at h2
  omega

/-- Common `NAdj`-neighbors of two distinct non-adjacent vertices (`μ = 6`). -/
lemma common_nonadj_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {p q : Pt} (hne : p ≠ q) (hnot : ¬ NAdj L p q) :
    (nbrs L p ∩ nbrs L q).card = 6 := by
  have hex : ∃ k₀ : Fin 10, lineCoord L k₀ p = lineCoord L k₀ q := by
    unfold NAdj at hnot
    push Not at hnot
    exact hnot
  obtain ⟨k₀, hk₀⟩ := hex
  have hk₀_uniq : ∀ k : Fin 10, lineCoord L k p = lineCoord L k q → k = k₀ := by
    intro k hk
    by_contra hne'
    exact hne ((lineCoord_pair_bijective L hL hne').1 (Prod.ext hk hk₀))
  let U : Finset Pt := (univ.erase p).erase q
  have hUcard : U.card = 142 := by
    have hq : q ∈ univ.erase p := mem_erase.mpr ⟨hne.symm, mem_univ _⟩
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem (mem_univ p)]
    have h144 : (univ : Finset Pt).card = 144 := by simp [Pt]
    omega
  let Ap : Finset Pt := (collin L p).erase q
  let Aq : Finset Pt := (collin L q).erase p
  have hq_cp : q ∈ collin L p :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hne.symm, mem_univ _⟩, ⟨k₀, hk₀.symm⟩⟩
  have hp_cq : p ∈ collin L q :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩, ⟨k₀, hk₀⟩⟩
  have hAp_card : Ap.card = 109 := by
    rw [Finset.card_erase_of_mem hq_cp, collin_card L hL p]
  have hAq_card : Aq.card = 109 := by
    rw [Finset.card_erase_of_mem hp_cq, collin_card L hL q]
  have hpart : (nbrs L p ∩ nbrs L q) ∪ (Ap ∪ Aq) = U := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hN | hC
      · rcases mem_inter.mp hN with ⟨hp', hq'⟩
        exact mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp hq')).symm,
          mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp hp')).symm, mem_univ _⟩⟩
      · rcases mem_union.mp hC with hcp | hcq
        · exact mem_erase.mpr ⟨(mem_erase.mp hcp).1,
            mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp (mem_erase.mp hcp).2).1).1, mem_univ _⟩⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp (mem_erase.mp hcq).2).1).1,
            mem_erase.mpr ⟨(mem_erase.mp hcq).1, mem_univ _⟩⟩
    · intro hx
      have hxq : x ≠ q := (mem_erase.mp hx).1
      have hxp : x ≠ p := (mem_erase.mp (mem_erase.mp hx).2).1
      by_cases h1 : ∃ k, lineCoord L k x = lineCoord L k p
      · exact mem_union_right _ (mem_union_left _
          (mem_erase.mpr ⟨hxq, mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_univ _⟩, h1⟩⟩))
      · by_cases h2 : ∃ k, lineCoord L k x = lineCoord L k q
        · exact mem_union_right _ (mem_union_right _
            (mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_erase.mpr ⟨hxq, mem_univ _⟩, h2⟩⟩))
        · push Not at h1 h2
          exact mem_union_left _ (mem_inter.mpr
            ⟨mem_nbrs.mpr fun k hk => h1 k hk.symm, mem_nbrs.mpr fun k hk => h2 k hk.symm⟩)
  have hdisj : Disjoint (nbrs L p ∩ nbrs L q) (Ap ∪ Aq) := by
    rw [Finset.disjoint_left]
    intro x hx hu
    rcases mem_inter.mp hx with ⟨hxp, hxq⟩
    rcases mem_union.mp hu with hcp | hcq
    · exact Finset.disjoint_left.mp (nbrs_disj_collin L p) hxp (mem_erase.mp hcp).2
    · exact Finset.disjoint_left.mp (nbrs_disj_collin L q) hxq (mem_erase.mp hcq).2
  -- Split Ap ∩ Aq into the common line (10 pts) and off-line intersections (9 * 8 = 72 pts)
  let onLine : Finset Pt := U.filter fun x => lineCoord L k₀ x = lineCoord L k₀ p
  let offLine : Finset Pt := (Ap ∩ Aq).filter fun x => lineCoord L k₀ x ≠ lineCoord L k₀ p
  have hon_sub : onLine ⊆ Ap ∩ Aq := by
    intro x hx
    simp only [onLine, U, mem_filter, mem_erase, mem_univ, and_true] at hx
    obtain ⟨⟨hxq, hxp⟩, hkx⟩ := hx
    rw [mem_inter]
    exact ⟨mem_erase.mpr ⟨hxq, mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_univ _⟩, ⟨k₀, hkx⟩⟩⟩,
           mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_erase.mpr ⟨hxq, mem_univ _⟩, ⟨k₀, hkx.trans hk₀⟩⟩⟩⟩
  have hsplit : onLine ∪ offLine = Ap ∩ Aq := by
    ext x
    simp only [mem_union, onLine, offLine, mem_filter]
    constructor
    · rintro (h | h)
      · exact hon_sub (by simpa [onLine, mem_filter] using h)
      · exact h.1
    · intro hx
      by_cases hk : lineCoord L k₀ x = lineCoord L k₀ p
      · left
        have hxq : x ≠ q := (mem_erase.mp (mem_inter.mp hx).1).1
        have hxp : x ≠ p := (mem_erase.mp (mem_inter.mp hx).2).1
        exact ⟨mem_erase.mpr ⟨hxq, mem_erase.mpr ⟨hxp, mem_univ _⟩⟩, hk⟩
      · exact Or.inr ⟨hx, hk⟩
  have hsplit_disj : Disjoint onLine offLine := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (mem_filter.mp hx2).2 (mem_filter.mp hx1).2
  have hon_card : onLine.card = 10 := by
    have heq : onLine = ((univ.filter fun x : Pt => lineCoord L k₀ x = lineCoord L k₀ p).erase p).erase q := by
      ext x
      simp only [onLine, U, mem_filter, mem_erase, mem_univ, and_true, true_and]
      tauto
    rw [heq]
    have hp_in : p ∈ univ.filter fun x : Pt => lineCoord L k₀ x = lineCoord L k₀ p :=
      mem_filter.mpr ⟨mem_univ _, rfl⟩
    have hq_in : q ∈ (univ.filter fun x : Pt => lineCoord L k₀ x = lineCoord L k₀ p).erase p :=
      mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, hk₀.symm⟩⟩
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp_in, line_card L hL]
  have hoff_card : offLine.card = 72 := by
    let pairs := (univ : Finset (Fin 10 × Fin 10)).filter fun ij =>
      ij.1 ≠ k₀ ∧ ij.2 ≠ k₀ ∧ ij.1 ≠ ij.2
    have hpairs : pairs.card = 72 := by
      have heq : pairs = ((univ.erase k₀) ×ˢ (univ.erase k₀)).filter fun ij => ij.1 ≠ ij.2 := by
        ext ⟨i, j⟩
        simp only [pairs, mem_filter, mem_univ, true_and, mem_product, mem_erase]
        tauto
      rw [heq]
      have hcard_er : (univ.erase k₀ : Finset (Fin 10)).card = 9 := by
        rw [Finset.card_erase_of_mem (mem_univ k₀)]; decide
      have hdiag : (((univ.erase k₀) ×ˢ (univ.erase k₀)).filter fun ij => ij.1 = ij.2).card = 9 := by
        rw [← hcard_er]
        refine Finset.card_bij (fun ij _ => ij.1) ?_ ?_ ?_
        · intro ij hij; exact (mem_product.mp (mem_filter.mp hij).1).1
        · intro a ha b hb hab
          have ha2 := (mem_filter.mp ha).2
          have hb2 := (mem_filter.mp hb).2
          exact Prod.ext hab (ha2.symm.trans (hab.trans hb2))
        · intro i hi
          exact ⟨(i, i), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩
      let S0 := (univ.erase k₀) ×ˢ (univ.erase k₀)
      have hpartS : (S0.filter fun ij => ij.1 ≠ ij.2) ∪ (S0.filter fun ij => ij.1 = ij.2) = S0 := by
        ext ij; simp only [mem_union, mem_filter]; tauto
      have hdisjS : Disjoint (S0.filter fun ij => ij.1 ≠ ij.2) (S0.filter fun ij => ij.1 = ij.2) := by
        rw [Finset.disjoint_left]; intro ij h1 h2; exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
      have htot := congrArg Finset.card hpartS
      rw [Finset.card_union_of_disjoint hdisjS, hdiag, Finset.card_product, hcard_er] at htot
      dsimp only [S0] at htot
      omega
    rw [← hpairs]
    refine Finset.card_bij
      (fun x hx =>
        let h1 := (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).1).2).2
        let h2 := (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).2).2).2
        (Classical.choose h1, Classical.choose h2))
      ?_ ?_ ?_
    · intro x hx
      have hne0 : lineCoord L k₀ x ≠ lineCoord L k₀ p := (mem_filter.mp hx).2
      have h1 := (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).1).2).2
      have h2 := (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).2).2).2
      have h1s := Classical.choose_spec h1
      have h2s := Classical.choose_spec h2
      simp only [pairs, mem_filter, mem_univ, true_and]
      have hc1 : Classical.choose h1 ≠ k₀ := fun heq => hne0 (heq ▸ h1s)
      have hc2 : Classical.choose h2 ≠ k₀ := fun heq => hne0 ((heq ▸ h2s).trans hk₀.symm)
      have hc12 : Classical.choose h1 ≠ Classical.choose h2 := by
        intro heq
        rw [← heq] at h2s
        exact hc1 (hk₀_uniq _ (h1s.symm.trans h2s))
      exact ⟨hc1, hc2, hc12⟩
    · intro x hx y hy hxy
      have h1x := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).1).2).2
      have h2x := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).2).2).2
      have h1y := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hy).1).1).2).2
      have h2y := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hy).1).2).2).2
      have hi : Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).1).2).2 =
          Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hy).1).1).2).2 :=
        congrArg Prod.fst hxy
      have hj : Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).2).2).2 =
          Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hy).1).2).2).2 :=
        congrArg Prod.snd hxy
      have hne0x : lineCoord L k₀ x ≠ lineCoord L k₀ p := (mem_filter.mp hx).2
      have hij : Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).1).2).2 ≠
          Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hx).1).2).2).2 := by
        intro heq
        rw [← heq] at h2x
        have hEq := hk₀_uniq _ (h1x.symm.trans h2x)
        exact hne0x (hEq ▸ h1x)
      rw [← hi] at h1y
      rw [← hj] at h2y
      exact (lineCoord_pair_bijective L hL hij).1 (Prod.ext (h1x.trans h1y.symm) (h2x.trans h2y.symm))
    · intro ij hij
      simp only [pairs, mem_filter, mem_univ, true_and] at hij
      obtain ⟨hi0, hj0, hij'⟩ := hij
      obtain ⟨x, hx⟩ := (lineCoord_pair_bijective L hL hij').2
        (lineCoord L ij.1 p, lineCoord L ij.2 q)
      have hx1 : lineCoord L ij.1 x = lineCoord L ij.1 p := congrArg Prod.fst hx
      have hx2 : lineCoord L ij.2 x = lineCoord L ij.2 q := congrArg Prod.snd hx
      have hxp : x ≠ p := by
        rintro rfl
        exact hj0 (hk₀_uniq ij.2 hx2)
      have hxq : x ≠ q := by
        rintro rfl
        exact hi0 (hk₀_uniq ij.1 hx1.symm)
      have hx0 : lineCoord L k₀ x ≠ lineCoord L k₀ p := by
        intro h0
        exact hxp ((lineCoord_pair_bijective L hL hi0).1 (Prod.ext hx1 h0))
      have hxmem : x ∈ offLine := by
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_, ?_⟩, hx0⟩
        · exact mem_erase.mpr ⟨hxq, mem_filter.mpr ⟨mem_erase.mpr ⟨hxp, mem_univ _⟩, ⟨ij.1, hx1⟩⟩⟩
        · exact mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_erase.mpr ⟨hxq, mem_univ _⟩, ⟨ij.2, hx2⟩⟩⟩
      refine ⟨x, hxmem, ?_⟩
      have h1s := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hxmem).1).1).2).2
      have h2s := Classical.choose_spec
        (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hxmem).1).2).2).2
      have hc1 : Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hxmem).1).1).2).2 = ij.1 := by
        by_contra hne'
        exact hxp ((lineCoord_pair_bijective L hL hne').1 (Prod.ext h1s hx1))
      have hc2 : Classical.choose
          (mem_filter.mp (mem_erase.mp (mem_inter.mp (mem_filter.mp hxmem).1).2).2).2 = ij.2 := by
        by_contra hne'
        exact hxq ((lineCoord_pair_bijective L hL hne').1 (Prod.ext h2s hx2))
      exact Prod.ext hc1 hc2
  have hinter : (Ap ∩ Aq).card = 82 := by
    rw [← hsplit, Finset.card_union_of_disjoint hsplit_disj, hon_card, hoff_card]
  have h1 := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, hUcard] at h1
  have h2 := Finset.card_union_add_card_inter Ap Aq
  rw [hAp_card, hAq_card, hinter] at h2
  omega

/-- A 12-clique in `NAdj L`. -/
def Is12Clique (L : Fin 8 → LatinSquare 12) (C : Finset Pt) : Prop :=
  C.card = 12 ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → NAdj L p q

/-- The 12-clique associated to a common transversal `σ`. -/
noncomputable def transClique (σ : Fin 12 → Fin 12) : Finset Pt :=
  Classical.choose (show ∃ s : Finset Pt, ∀ p : Pt, p ∈ s ↔ p.2 = σ p.1 from
    ⟨univ.image fun r : Fin 12 => (r, σ r), fun p => by
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => by rw [← hr], fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩⟩)

lemma mem_transClique {σ : Fin 12 → Fin 12} {p : Pt} :
    p ∈ transClique σ ↔ p.2 = σ p.1 :=
  Classical.choose_spec (show ∃ s : Finset Pt, ∀ p : Pt, p ∈ s ↔ p.2 = σ p.1 from
    ⟨univ.image fun r : Fin 12 => (r, σ r), fun p => by
      simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨r, hr⟩ => by rw [← hr], fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩⟩) p

lemma transClique_is12Clique (L : Fin 8 → LatinSquare 12) (σ : Fin 12 → Fin 12)
    (hσ : ∀ a : Fin 8, IsTransversal (L a) σ) :
    Is12Clique L (transClique σ) := by
  refine ⟨?_, ?_⟩
  · have heq : transClique σ = univ.image fun r : Fin 12 => (r, σ r) := by
      ext p
      simp only [mem_transClique, mem_image, mem_univ, true_and]
      exact ⟨fun h => ⟨p.1, Prod.ext rfl h.symm⟩, fun ⟨r, hr⟩ => by rw [← hr]⟩
    rw [heq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  · intro p hp q hq hpq k hk
    have hp2 : p.2 = σ p.1 := mem_transClique.mp hp
    have hq2 : q.2 = σ q.1 := mem_transClique.mp hq
    have hr : p.1 ≠ q.1 := fun h => hpq (Prod.ext h (hp2.trans (by rw [h, hq2])))
    by_cases hk0 : k.val = 0
    · simp only [lineCoord, hk0, ↓reduceDIte] at hk
      exact hr hk
    · by_cases hk1 : k.val = 1
      · simp only [lineCoord, hk1, ↓reduceDIte] at hk
        rw [hp2, hq2] at hk
        exact hr ((hσ ⟨0, by decide⟩).1 hk)
      · simp only [lineCoord, hk0, hk1, ↓reduceDIte] at hk
        rw [hp2, hq2] at hk
        exact hr ((hσ ⟨k.val - 2, by omega⟩).2 hk)

lemma transClique_ne {σ τ : Fin 12 → Fin 12} (h : τ ≠ σ) :
    transClique τ ≠ transClique σ := by
  intro heq
  apply h
  funext r
  have hmem : (r, τ r) ∈ transClique σ := heq ▸ mem_transClique.mpr rfl
  exact mem_transClique.mp hmem

/-- Every net line coordinate maps a 12-clique bijectively onto `Fin 12`. -/
lemma clique_lineCoord_surj (L : Fin 8 → LatinSquare 12) {C : Finset Pt}
    (hC : Is12Clique L C) (k : Fin 10) (v : Fin 12) :
    ∃! p, p ∈ C ∧ lineCoord L k p = v := by
  have hinj : Set.InjOn (lineCoord L k) (C : Set Pt) := by
    intro p hp q hq hpq
    by_contra hne
    exact hC.2 p hp q hq hne k hpq
  have himg : C.image (lineCoord L k) = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hC.1]
    simp
  have hmem : v ∈ C.image (lineCoord L k) := himg ▸ mem_univ v
  obtain ⟨p, hp, hpv⟩ := mem_image.mp hmem
  refine ⟨p, ⟨hp, hpv⟩, ?_⟩
  rintro q ⟨hq, hqv⟩
  exact hinj hq hp (hqv.trans hpv.symm)

/-- Every point outside a 12-clique `C` has exactly 2 `NAdj`-neighbors inside `C`. -/
lemma clique_ext_nbrs_card (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {C : Finset Pt} (hC : Is12Clique L C) {x : Pt} (hx : x ∉ C) :
    (nbrs L x ∩ C).card = 2 := by
  let hit : Fin 10 → Pt := fun k => Classical.choose (clique_lineCoord_surj L hC k (lineCoord L k x))
  have hhit_mem (k : Fin 10) : hit k ∈ C :=
    (Classical.choose_spec (clique_lineCoord_surj L hC k (lineCoord L k x))).1.1
  have hhit_eq (k : Fin 10) : lineCoord L k (hit k) = lineCoord L k x :=
    (Classical.choose_spec (clique_lineCoord_surj L hC k (lineCoord L k x))).1.2
  have hhit_inj : Function.Injective hit := by
    intro i j hij
    by_contra hne
    have h1 := hhit_eq i
    have h2 : lineCoord L j (hit i) = lineCoord L j x := hij ▸ hhit_eq j
    have hEq := (lineCoord_pair_bijective L hL hne).1 (Prod.ext h1 h2)
    exact hx (hEq ▸ hhit_mem i)
  have hcol_eq : C \ (nbrs L x ∩ C) = univ.image hit := by
    ext p
    simp only [mem_sdiff, mem_inter, mem_nbrs, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hpC, hnot⟩
      have hna : ¬ NAdj L x p := fun h => hnot ⟨h, hpC⟩
      unfold NAdj at hna
      push Not at hna
      obtain ⟨k, hk⟩ := hna
      refine ⟨k, ?_⟩
      exact (Classical.choose_spec (clique_lineCoord_surj L hC k (lineCoord L k x))).2 p
        ⟨hpC, hk.symm⟩ |>.symm
    · rintro ⟨k, rfl⟩
      refine ⟨hhit_mem k, fun h => h.1 k (hhit_eq k).symm⟩
  have hsub : nbrs L x ∩ C ⊆ C := inter_subset_right
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [hcol_eq, Finset.card_image_of_injective _ hhit_inj, hC.1] at hsum
  simp only [Finset.card_univ, Fintype.card_fin] at hsum
  omega

/-- Any two distinct 12-cliques share at most one point. -/
lemma clique_inter_le_one (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {C₁ C₂ : Finset Pt} (h₁ : Is12Clique L C₁) (h₂ : Is12Clique L C₂) (hne : C₁ ≠ C₂) :
    (C₁ ∩ C₂).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
  have hadj : NAdj L p q := h₁.2 p (mem_inter.mp hp).1 q (mem_inter.mp hq).1 hpq
  have hsub1 : (C₁ ∪ C₂) \ {p, q} ⊆ nbrs L p ∩ nbrs L q := by
    intro z hz
    simp only [mem_sdiff, mem_union, mem_insert, mem_singleton, not_or] at hz
    rw [mem_inter, mem_nbrs, mem_nbrs]
    rcases hz.1 with hz1 | hz2
    · exact ⟨h₁.2 p (mem_inter.mp hp).1 z hz1 (Ne.symm hz.2.1),
             h₁.2 q (mem_inter.mp hq).1 z hz1 (Ne.symm hz.2.2)⟩
    · exact ⟨h₂.2 p (mem_inter.mp hp).2 z hz2 (Ne.symm hz.2.1),
             h₂.2 q (mem_inter.mp hq).2 z hz2 (Ne.symm hz.2.2)⟩
  have hpq_sub : ({p, q} : Finset Pt) ⊆ C₁ ∪ C₂ := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_union_left _ (mem_inter.mp hp).1
    · exact mem_union_left _ (mem_inter.mp hq).1
  have hle12 := (Finset.card_le_card hsub1).trans (le_of_eq (common_adj_card L hL hadj))
  have hsdiff := Finset.card_sdiff_add_card_eq_card hpq_sub
  rw [Finset.card_pair hpq] at hsdiff
  have hu := Finset.card_union_add_card_inter C₁ C₂
  rw [h₁.1, h₂.1] at hu
  have hge10 : 10 ≤ (C₁ ∩ C₂).card := by omega
  -- Upper bound ≤ 6 via two points in the same row
  have hex : ∃ x ∈ C₁, x ∉ C₂ := by
    by_contra hall
    push Not at hall
    have heq : C₁ = C₂ := Finset.eq_of_subset_of_card_le hall (by rw [h₁.1, h₂.1])
    exact hne heq
  obtain ⟨x, hx1, hx2⟩ := hex
  obtain ⟨y, ⟨hy2, hyrow⟩, _⟩ := clique_lineCoord_surj L h₂ ⟨0, by decide⟩ (lineCoord L ⟨0, by decide⟩ x)
  have hxy : x ≠ y := fun h => hx2 (h ▸ hy2)
  have hnot_adj : ¬ NAdj L x y := fun h => h ⟨0, by decide⟩ hyrow.symm
  have hy1 : y ∉ C₁ := fun hy1 => hnot_adj (h₁.2 x hx1 y hy1 hxy)
  have hsub2 : C₁ ∩ C₂ ⊆ nbrs L x ∩ nbrs L y := by
    intro z hz
    rcases mem_inter.mp hz with ⟨hz1, hz2⟩
    have hzx : x ≠ z := fun h => hx2 (h ▸ hz2)
    have hzy : y ≠ z := fun h => hy1 (h ▸ hz1)
    rw [mem_inter, mem_nbrs, mem_nbrs]
    exact ⟨h₁.2 x hx1 z hz1 hzx, h₂.2 y hy2 z hz2 hzy⟩
  have hle6 := (Finset.card_le_card hsub2).trans (le_of_eq (common_nonadj_card L hL hxy hnot_adj))
  omega

/-- The third 12-clique through `p` determined by two distinct 12-cliques `C₁, C₂` containing `p`. -/
noncomputable def thirdClique (L : Fin 8 → LatinSquare 12) (p : Pt) (C₁ C₂ : Finset Pt) : Finset Pt :=
  insert p ((nbrs L p \ C₁) \ C₂)

lemma thirdClique_spec (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {p : Pt} {C₁ C₂ : Finset Pt} (h₁ : Is12Clique L C₁) (h₂ : Is12Clique L C₂)
    (hne : C₁ ≠ C₂) (hp1 : p ∈ C₁) (hp2 : p ∈ C₂) :
    Is12Clique L (thirdClique L p C₁ C₂) ∧ p ∈ thirdClique L p C₁ C₂ ∧
      thirdClique L p C₁ C₂ ≠ C₁ ∧ thirdClique L p C₁ C₂ ≠ C₂ ∧
      (C₁.erase p) ∪ (C₂.erase p) ∪ ((thirdClique L p C₁ C₂).erase p) = nbrs L p := by
  set C₃ := thirdClique L p C₁ C₂
  have hinter : C₁ ∩ C₂ = {p} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz; exact mem_singleton.mpr (by
        by_contra hzp
        have h2 := Finset.one_lt_card.mpr ⟨p, mem_inter.mpr ⟨hp1, hp2⟩, z, hz, Ne.symm hzp⟩
        have hle := clique_inter_le_one L hL h₁ h₂ hne
        omega)
    · rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨p, mem_inter.mpr ⟨hp1, hp2⟩⟩
  have hsub1 : C₁.erase p ⊆ nbrs L p := fun z hz =>
    mem_nbrs.mpr (h₁.2 p hp1 z (mem_erase.mp hz).2 (Ne.symm (mem_erase.mp hz).1))
  have hsub2 : C₂.erase p ⊆ nbrs L p := fun z hz =>
    mem_nbrs.mpr (h₂.2 p hp2 z (mem_erase.mp hz).2 (Ne.symm (mem_erase.mp hz).1))
  have hdisj12 : Disjoint (C₁.erase p) (C₂.erase p) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzm : z ∈ C₁ ∩ C₂ := mem_inter.mpr ⟨(mem_erase.mp hz1).2, (mem_erase.mp hz2).2⟩
    rw [hinter, mem_singleton] at hzm
    exact (mem_erase.mp hz1).1 hzm
  let W : Finset Pt := (nbrs L p \ C₁) \ C₂
  have hpW : p ∉ W := fun hp => nadj_irrefl L p (mem_nbrs.mp (mem_sdiff.mp (mem_sdiff.mp hp).1).1)
  have hW_eq : W = nbrs L p \ (C₁.erase p ∪ C₂.erase p) := by
    ext z
    simp only [W, mem_sdiff, mem_union, mem_erase, not_or]
    constructor
    · rintro ⟨⟨hzN, hz1⟩, hz2⟩
      exact ⟨hzN, fun h => hz1 h.2, fun h => hz2 h.2⟩
    · rintro ⟨hzN, hz1, hz2⟩
      have hzp : z ≠ p := (nadj_ne L (mem_nbrs.mp hzN)).symm
      exact ⟨⟨hzN, fun h => hz1 ⟨hzp, h⟩⟩, fun h => hz2 ⟨hzp, h⟩⟩
  have hW_card : W.card = 11 := by
    rw [hW_eq]
    have hu_sub : C₁.erase p ∪ C₂.erase p ⊆ nbrs L p := union_subset hsub1 hsub2
    have hs := Finset.card_sdiff_add_card_eq_card hu_sub
    rw [Finset.card_union_of_disjoint hdisj12, Finset.card_erase_of_mem hp1,
      Finset.card_erase_of_mem hp2, h₁.1, h₂.1, nbrs_card L hL p] at hs
    omega
  have hC3_er : C₃.erase p = W := Finset.erase_insert hpW
  have hC3_card : C₃.card = 12 := by
    show (insert p W).card = 12
    rw [Finset.card_insert_of_notMem hpW, hW_card]
  have hW_clique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → NAdj L x y := by
    intro x hx
    have hxN : x ∈ nbrs L p := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hx1 : x ∉ C₁ := (mem_sdiff.mp (mem_sdiff.mp hx).1).2
    have hx2 : x ∉ C₂ := (mem_sdiff.mp hx).2
    have hxp : NAdj L p x := mem_nbrs.mp hxN
    have hpx : p ∈ nbrs L x := mem_nbrs.mpr (nadj_symm L hxp)
    have hxc1 : (nbrs L x ∩ C₁.erase p).card = 1 := by
      have heq : nbrs L x ∩ C₁.erase p = (nbrs L x ∩ C₁).erase p := by
        ext z; simp only [mem_inter, mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (mem_inter.mpr ⟨hpx, hp1⟩), clique_ext_nbrs_card L hL h₁ hx1]
    have hxc2 : (nbrs L x ∩ C₂.erase p).card = 1 := by
      have heq : nbrs L x ∩ C₂.erase p = (nbrs L x ∩ C₂).erase p := by
        ext z; simp only [mem_inter, mem_erase]; tauto
      rw [heq, Finset.card_erase_of_mem (mem_inter.mpr ⟨hpx, hp2⟩), clique_ext_nbrs_card L hL h₂ hx2]
    have hpartN : (C₁.erase p ∪ C₂.erase p) ∪ W = nbrs L p := by
      rw [hW_eq]
      exact Finset.union_sdiff_of_subset (union_subset hsub1 hsub2)
    have hdisjW : Disjoint (C₁.erase p ∪ C₂.erase p) W := by
      rw [hW_eq]; exact disjoint_sdiff
    have hdecomp : nbrs L x ∩ nbrs L p =
        (nbrs L x ∩ C₁.erase p) ∪ (nbrs L x ∩ C₂.erase p) ∪ (nbrs L x ∩ W) := by
      rw [← hpartN, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have hcardW : (nbrs L x ∩ W).card = 10 := by
      have htot := common_adj_card L hL (nadj_symm L hxp)
      rw [hdecomp, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint] at htot
      · rw [hxc1, hxc2] at htot; omega
      · exact hdisj12.mono inter_subset_right inter_subset_right
      · exact hdisjW.mono (union_subset (inter_subset_right.trans subset_union_left)
          (inter_subset_right.trans subset_union_right)) inter_subset_right
    have hsubW : nbrs L x ∩ W ⊆ W.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨(nadj_ne L (mem_nbrs.mp (mem_inter.mp hz).1)).symm,
        (mem_inter.mp hz).2⟩
    have heqW : nbrs L x ∩ W = W.erase x :=
      Finset.eq_of_subset_of_card_le hsubW (by rw [Finset.card_erase_of_mem hx, hW_card, hcardW])
    intro y hy hxy
    have hyin : y ∈ nbrs L x ∩ W := heqW ▸ mem_erase.mpr ⟨hxy.symm, hy⟩
    exact mem_nbrs.mp (mem_inter.mp hyin).1
  have hC3_cl : Is12Clique L C₃ := by
    refine ⟨hC3_card, fun x hx y hy hxy => ?_⟩
    simp only [C₃, thirdClique, mem_insert] at hx hy
    rcases hx with rfl | hxW <;> rcases hy with rfl | hyW
    · exact (hxy rfl).elim
    · exact mem_nbrs.mp (mem_sdiff.mp (mem_sdiff.mp hyW).1).1
    · exact nadj_symm L (mem_nbrs.mp (mem_sdiff.mp (mem_sdiff.mp hxW).1).1)
    · exact hW_clique x hxW y hyW hxy
  have hWne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ := hWne
  have hne1 : C₃ ≠ C₁ := fun heq =>
    (mem_sdiff.mp (mem_sdiff.mp hw0).1).2 (heq ▸ mem_insert_of_mem hw0)
  have hne2 : C₃ ≠ C₂ := fun heq =>
    (mem_sdiff.mp hw0).2 (heq ▸ mem_insert_of_mem hw0)
  have hpart : (C₁.erase p) ∪ (C₂.erase p) ∪ (C₃.erase p) = nbrs L p := by
    rw [hC3_er, hW_eq]
    exact Finset.union_sdiff_of_subset (union_subset hsub1 hsub2)
  exact ⟨hC3_cl, mem_insert_self p W, hne1, hne2, hpart⟩

/-- At most three 12-cliques pass through `p`: any clique through `p` equals `C₁`, `C₂`, or `thirdClique`. -/
lemma clique_through_mem_three (L : Fin 8 → LatinSquare 12) (hL : LatinSquare.MutuallyOrthogonal L)
    {p : Pt} {C₁ C₂ C : Finset Pt}
    (h₁ : Is12Clique L C₁) (h₂ : Is12Clique L C₂) (hC : Is12Clique L C)
    (hne : C₁ ≠ C₂) (hp1 : p ∈ C₁) (hp2 : p ∈ C₂) (hpC : p ∈ C) :
    C = C₁ ∨ C = C₂ ∨ C = thirdClique L p C₁ C₂ := by
  by_contra hall
  push Not at hall
  obtain ⟨hnc1, hnc2, hnc3⟩ := hall
  obtain ⟨h₃, hp3, _, _, hpart⟩ := thirdClique_spec L hL h₁ h₂ hne hp1 hp2
  have hex : (C.erase p).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hpC, hC.1]; omega)
  obtain ⟨x, hx⟩ := hex
  have hxN : x ∈ nbrs L p := mem_nbrs.mpr (hC.2 p hpC x (mem_erase.mp hx).2 (Ne.symm (mem_erase.mp hx).1))
  rw [← hpart, mem_union, mem_union] at hxN
  have hbad : ∀ {D : Finset Pt}, Is12Clique L D → C ≠ D → p ∈ D → x ∉ D.erase p := by
    intro D hD hneD hpD hxD
    have hcard := clique_inter_le_one L hL hC hD hneD
    have htwo : 1 < (C ∩ D).card := Finset.one_lt_card.mpr
      ⟨p, mem_inter.mpr ⟨hpC, hpD⟩, x, mem_inter.mpr ⟨(mem_erase.mp hx).2, (mem_erase.mp hxD).2⟩,
       Ne.symm (mem_erase.mp hx).1⟩
    omega
  rcases hxN with (h | h) | h
  · exact hbad h₁ hnc1 hp1 h
  · exact hbad h₂ hnc2 hp2 h
  · exact hbad h₃ hnc3 hp3 h

/-- Main proof of `LatinSquare.molsOrder12.R1.H2`. -/
theorem main_proof : OMA.R_LatinSquare_molsOrder12_R1.H2 := by
  intro L σ R hL hσ hR hspokes
  let S : Finset Pt := transClique σ
  have hS : Is12Clique L S := transClique_is12Clique L σ hσ
  let _ : DecidablePred (fun p : Pt => ∃ T : Finset Pt, Is12Clique L T ∧ T ≠ S ∧ p ∈ T) :=
    Classical.decPred _
  let A : Finset Pt := S.filter fun p => ∃ T : Finset Pt, Is12Clique L T ∧ T ≠ S ∧ p ∈ T
  have hAS : A ⊆ S := filter_subset _ _
  set t : ℕ := A.card with ht_def
  -- Show t ≥ 7 from R.card = 7
  have ht_ge7 : 7 ≤ t := by
    have hsub : R.image (fun r => (r, σ r)) ⊆ A := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hp
      obtain ⟨τ, hne, hτr, hτ⟩ := hspokes r hr
      refine mem_filter.mpr ⟨mem_transClique.mpr rfl, transClique τ,
        transClique_is12Clique L τ hτ, transClique_ne hne, ?_⟩
      exact mem_transClique.mpr hτr.symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), hR] at hcard
    exact hcard
  have ht_le12 : t ≤ 12 := (Finset.card_le_card hAS).trans (le_of_eq hS.1)
  -- For each p ∈ A, pick the two spoke cliques T_p and U_p
  let spoke1 (p : Pt) : Finset Pt :=
    if h : p ∈ A then Classical.choose (mem_filter.mp h).2 else ∅
  let spoke2 (p : Pt) : Finset Pt :=
    thirdClique L p S (spoke1 p)
  have hspoke1 {p : Pt} (hp : p ∈ A) :
      Is12Clique L (spoke1 p) ∧ spoke1 p ≠ S ∧ p ∈ spoke1 p := by
    dsimp only [spoke1]
    rw [dif_pos hp]
    exact Classical.choose_spec (mem_filter.mp hp).2
  have hspoke2 {p : Pt} (hp : p ∈ A) :
      Is12Clique L (spoke2 p) ∧ p ∈ spoke2 p ∧ spoke2 p ≠ S ∧ spoke2 p ≠ spoke1 p ∧
      (S.erase p) ∪ ((spoke1 p).erase p) ∪ ((spoke2 p).erase p) = nbrs L p := by
    dsimp only [spoke2]
    obtain ⟨hT, hne, hpT⟩ := hspoke1 hp
    exact thirdClique_spec L hL hS hT hne.symm (hAS hp) hpT
  have hspoke_inter_S {p : Pt} (hp : p ∈ A) {C : Finset Pt}
      (hC : Is12Clique L C) (hne : C ≠ S) (hpC : p ∈ C) : C ∩ S = {p} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rw [mem_singleton]
      by_contra hzp
      have hgt := Finset.one_lt_card.mpr ⟨p, mem_inter.mpr ⟨hpC, hAS hp⟩, z, hz, Ne.symm hzp⟩
      have hle := clique_inter_le_one L hL hC hS hne
      omega
    · rw [Finset.card_singleton]
      exact Finset.card_pos.mpr ⟨p, mem_inter.mpr ⟨hpC, hAS hp⟩⟩
  -- For p ∈ A and q ∉ S with NAdj p q, q lies in spoke1 p or spoke2 p
  have hex_spoke {p q : Pt} (hp : p ∈ A) (hqS : q ∉ S) (hadj : NAdj L p q) :
      ∃ C : Finset Pt, Is12Clique L C ∧ C ≠ S ∧ p ∈ C ∧ q ∈ C := by
    obtain ⟨h2, hp2, hne2, _, hpart⟩ := hspoke2 hp
    obtain ⟨h1, hne1, hp1⟩ := hspoke1 hp
    have hqN : q ∈ nbrs L p := mem_nbrs.mpr hadj
    rw [← hpart, mem_union, mem_union] at hqN
    rcases hqN with (h | h) | h
    · exact (hqS (mem_erase.mp h).2).elim
    · exact ⟨spoke1 p, h1, hne1, hp1, (mem_erase.mp h).2⟩
    · exact ⟨spoke2 p, h2, hne2, hp2, (mem_erase.mp h).2⟩
  -- Partition P \ S into Q2, Q1, Q0 by dA(q) = |nbrs q ∩ A|
  let E : Finset Pt := univ \ S
  have hE_card : E.card = 132 := by
    have hs := Finset.card_sdiff_add_card_eq_card (subset_univ S)
    rw [hS.1] at hs
    have h144 : (univ : Finset Pt).card = 144 := by simp [Pt]
    dsimp only [E]
    omega
  let dA (q : Pt) : ℕ := (nbrs L q ∩ A).card
  have hdA_le2 {q : Pt} (hq : q ∈ E) : dA q ≤ 2 := by
    have hqS : q ∉ S := (mem_sdiff.mp hq).2
    exact (Finset.card_le_card (inter_subset_inter_left hAS)).trans
      (le_of_eq (clique_ext_nbrs_card L hL hS hqS))
  let Q2 : Finset Pt := E.filter fun q => dA q = 2
  let Q1 : Finset Pt := E.filter fun q => dA q = 1
  let Q0 : Finset Pt := E.filter fun q => dA q = 0
  -- First moment: sum_{q ∈ E} dA q = 22 * t
  have hsum1 : ∑ q ∈ E, dA q = 22 * t := by
    have hswap : ∑ q ∈ E, dA q = ∑ p ∈ A, (nbrs L p ∩ E).card := by
      simp only [dA, Finset.card_eq_sum_ones]
      calc
        ∑ q ∈ E, ∑ p ∈ nbrs L q ∩ A, 1
            = ∑ q ∈ E, ∑ p ∈ A, if NAdj L q p then 1 else 0 := by
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p; simp [mem_inter, mem_nbrs, and_comm]
        _ = ∑ p ∈ A, ∑ q ∈ E, if NAdj L p q then 1 else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
              by_cases h : NAdj L q p
              · rw [if_pos h, if_pos (nadj_symm L h)]
              · rw [if_neg h, if_neg (fun h' => h (nadj_symm L h'))]
        _ = ∑ p ∈ A, ∑ q ∈ nbrs L p ∩ E, 1 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext q; simp [mem_inter, mem_nbrs, and_comm]
    rw [hswap]
    have hterm : ∀ p ∈ A, (nbrs L p ∩ E).card = 22 := by
      intro p hp
      have hpS : p ∈ S := hAS hp
      have hsub : S.erase p ⊆ nbrs L p := fun z hz =>
        mem_nbrs.mpr (hS.2 p hpS z (mem_erase.mp hz).2 (Ne.symm (mem_erase.mp hz).1))
      have heq : nbrs L p ∩ E = nbrs L p \ S.erase p := by
        ext z
        simp only [E, mem_inter, mem_sdiff, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨hzN, hzS⟩; exact ⟨hzN, fun h => hzS h.2⟩
        · rintro ⟨hzN, hne⟩
          have hzp : z ≠ p := (nadj_ne L (mem_nbrs.mp hzN)).symm
          exact ⟨hzN, fun hzS => hne ⟨hzp, hzS⟩⟩
      rw [heq]
      have hs := Finset.card_sdiff_add_card_eq_card hsub
      rw [Finset.card_erase_of_mem hpS, hS.1, nbrs_card L hL p] at hs
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, ht_def, Nat.mul_comm]
  -- Second moment: sum_{q ∈ E} dA q * (dA q - 1) = 2 * t * (t - 1)
  have hsum2 : ∑ q ∈ E, dA q * (dA q - 1) = 2 * (t * (t - 1)) := by
    have hpair (q : Pt) : dA q * (dA q - 1) =
        ∑ p1 ∈ A, ∑ p2 ∈ A.erase p1, if NAdj L q p1 ∧ NAdj L q p2 then 1 else 0 := by
      have hl : ∑ p1 ∈ nbrs L q ∩ A, ((nbrs L q ∩ A).erase p1).card = dA q * (dA q - 1) := by
        have ht : ∀ p1 ∈ nbrs L q ∩ A, ((nbrs L q ∩ A).erase p1).card = dA q - 1 :=
          fun p1 hp1 => Finset.card_erase_of_mem hp1
        rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul]
      rw [← hl]
      calc
        ∑ p1 ∈ nbrs L q ∩ A, ((nbrs L q ∩ A).erase p1).card
            = ∑ p1 ∈ A, if NAdj L q p1 then ((nbrs L q ∩ A).erase p1).card else 0 := by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ => rfl)
              ext p1; simp [mem_inter, mem_nbrs, and_comm]
        _ = ∑ p1 ∈ A, ∑ p2 ∈ A.erase p1, if NAdj L q p1 ∧ NAdj L q p2 then 1 else 0 := by
              refine Finset.sum_congr rfl fun p1 _ => ?_
              by_cases h1 : NAdj L q p1
              · rw [if_pos h1]
                simp only [h1, true_and, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
                congr 1
                ext p2; simp only [mem_erase, mem_inter, mem_filter, mem_nbrs]; tauto
              · rw [if_neg h1]
                simp [h1]
    rw [Finset.sum_congr rfl (fun q _ => hpair q), Finset.sum_comm]
    have hinner : ∀ p1 ∈ A,
        (∑ q ∈ E, ∑ p2 ∈ A.erase p1, if NAdj L q p1 ∧ NAdj L q p2 then 1 else 0) = 2 * (t - 1) := by
      intro p1 hp1
      rw [Finset.sum_comm]
      have hterm2 : ∀ p2 ∈ A.erase p1,
          (∑ q ∈ E, if NAdj L q p1 ∧ NAdj L q p2 then 1 else 0) = 2 := by
        intro p2 hp2
        have hp2A : p2 ∈ A := (mem_erase.mp hp2).2
        have hne12 : p1 ≠ p2 := (mem_erase.mp hp2).1.symm
        have hadj12 : NAdj L p1 p2 := hS.2 p1 (hAS hp1) p2 (hAS hp2A) hne12
        have heq : (E.filter fun q => NAdj L q p1 ∧ NAdj L q p2) =
            (nbrs L p1 ∩ nbrs L p2) \ ((S.erase p1).erase p2) := by
          ext q
          simp only [E, mem_filter, mem_sdiff, mem_univ, true_and, mem_inter, mem_nbrs, mem_erase]
          constructor
          · rintro ⟨hqS, h1, h2⟩
            exact ⟨⟨nadj_symm L h1, nadj_symm L h2⟩, fun h => hqS h.2.2⟩
          · rintro ⟨⟨h1, h2⟩, hnot⟩
            have hq1 : q ≠ p1 := (nadj_ne L h1).symm
            have hq2 : q ≠ p2 := (nadj_ne L h2).symm
            exact ⟨fun hqS => hnot ⟨hq2, hq1, hqS⟩, nadj_symm L h1, nadj_symm L h2⟩
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one, heq]
        have hsubS : (S.erase p1).erase p2 ⊆ nbrs L p1 ∩ nbrs L p2 := by
          intro z hz
          simp only [mem_erase] at hz
          rw [mem_inter, mem_nbrs, mem_nbrs]
          exact ⟨hS.2 p1 (hAS hp1) z hz.2.2 (Ne.symm hz.2.1),
                 hS.2 p2 (hAS hp2A) z hz.2.2 (Ne.symm hz.1)⟩
        have hs := Finset.card_sdiff_add_card_eq_card hsubS
        have hp2in : p2 ∈ S.erase p1 := mem_erase.mpr ⟨hne12.symm, hAS hp2A⟩
        rw [Finset.card_erase_of_mem hp2in, Finset.card_erase_of_mem (hAS hp1), hS.1,
          common_adj_card L hL hadj12] at hs
        omega
      rw [Finset.sum_congr rfl hterm2, Finset.sum_const, smul_eq_mul,
        Finset.card_erase_of_mem hp1, ht_def, Nat.mul_comm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ht_def]
    ring
  -- Deduce exact cardinalities of Q2, Q1, Q0
  have hQ2_card : Q2.card = t * (t - 1) := by
    have h2 : ∑ q ∈ E, dA q * (dA q - 1) = 2 * Q2.card := by
      have hterm : ∀ q ∈ E, dA q * (dA q - 1) = if dA q = 2 then 2 else 0 := by
        intro q hq
        have hle := hdA_le2 hq
        interval_cases (dA q) <;> decide
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    omega
  have hQ1_card : Q1.card = 2 * t * (12 - t) := by
    have h1 : ∑ q ∈ E, dA q = 2 * Q2.card + Q1.card := by
      have hterm : ∀ q ∈ E, dA q = (if dA q = 2 then 2 else 0) + (if dA q = 1 then 1 else 0) := by
        intro q hq
        have hle := hdA_le2 hq
        interval_cases (dA q) <;> decide
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, mul_one, Nat.mul_comm]
    have ht1 : t * (t - 1) + t = t * t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        rw [hk]
        simp
        ring
    have h12 : 2 * (t * (t - 1)) + 2 * t * (12 - t) = 22 * t := by
      have h12' : (12 - t) + t = 12 := by omega
      nlinarith
    omega
  have hQ0_card : Q0.card = (12 - t) * (11 - t) := by
    have hpartE : Q2 ∪ Q1 ∪ Q0 = E := by
      ext q
      simp only [Q2, Q1, Q0, mem_union, mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hq
        have hle := hdA_le2 hq
        interval_cases h : dA q
        · exact Or.inr ⟨hq, rfl⟩
        · exact Or.inl (Or.inr ⟨hq, rfl⟩)
        · exact Or.inl (Or.inl ⟨hq, rfl⟩)
    have hd21 : Disjoint Q2 Q1 := by
      rw [Finset.disjoint_left]; intro q h2 h1
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h1).2; omega
    have hd210 : Disjoint (Q2 ∪ Q1) Q0 := by
      rw [Finset.disjoint_left]; intro q h21 h0
      have c := (mem_filter.mp h0).2
      rcases mem_union.mp h21 with h2 | h1
      · have a := (mem_filter.mp h2).2; omega
      · have b := (mem_filter.mp h1).2; omega
    have hc := congrArg Finset.card hpartE
    rw [Finset.card_union_of_disjoint hd210, Finset.card_union_of_disjoint hd21,
      hE_card, hQ2_card, hQ1_card] at hc
    have hrel : t * (t - 1) + 2 * t * (12 - t) + (12 - t) * (11 - t) = 132 := by
      have : t = 7 ∨ t = 8 ∨ t = 9 ∨ t = 10 ∨ t = 11 ∨ t = 12 := by omega
      rcases this with h | h | h | h | h | h <;> rw [h]
    omega
  -- Construct the unique S-disjoint 12-clique W_q for each q ∈ Q2
  have hex_Wq : ∀ q ∈ Q2, ∃ W : Finset Pt, Is12Clique L W ∧ q ∈ W ∧ Disjoint W S ∧
      ∀ W' : Finset Pt, Is12Clique L W' → q ∈ W' → Disjoint W' S → W' = W := by
    intro q hq
    have hqE : q ∈ E := (mem_filter.mp hq).1
    have hqS : q ∉ S := (mem_sdiff.mp hqE).2
    have hd2 : (nbrs L q ∩ A).card = 2 := (mem_filter.mp hq).2
    obtain ⟨p1, hp1m, p2, hp2m, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < (nbrs L q ∩ A).card)
    have hp1A : p1 ∈ A := (mem_inter.mp hp1m).2
    have hp2A : p2 ∈ A := (mem_inter.mp hp2m).2
    have hadj1 : NAdj L p1 q := nadj_symm L (mem_nbrs.mp (mem_inter.mp hp1m).1)
    have hadj2 : NAdj L p2 q := nadj_symm L (mem_nbrs.mp (mem_inter.mp hp2m).1)
    obtain ⟨C1, hC1, hC1S, hp1C1, hqC1⟩ := hex_spoke hp1A hqS hadj1
    obtain ⟨C2, hC2, hC2S, hp2C2, hqC2⟩ := hex_spoke hp2A hqS hadj2
    have hC12 : C1 ≠ C2 := by
      intro heq
      have h1 := hspoke_inter_S hp1A hC1 hC1S hp1C1
      have h2 := hspoke_inter_S hp2A hC2 hC2S hp2C2
      rw [heq] at h1
      have : p1 = p2 := mem_singleton.mp (h2 ▸ h1.symm ▸ mem_singleton_self p1)
      exact hne12 this
    let W := thirdClique L q C1 C2
    obtain ⟨hW, hqW, hWC1, hWC2, _⟩ := thirdClique_spec L hL hC1 hC2 hC12 hqC1 hqC2
    have hdisjWS : Disjoint W S := by
      rw [Finset.disjoint_left]
      intro s hsW hsS
      have hsq : s ≠ q := fun h => hqS (h ▸ hsS)
      have hsN : s ∈ nbrs L q := mem_nbrs.mpr (hW.2 q hqW s hsW hsq.symm)
      have hsW' : s ∈ (nbrs L q \ C1) \ C2 := (mem_insert.mp hsW).resolve_left hsq
      have hs1 : s ≠ p1 := fun h => (mem_sdiff.mp (mem_sdiff.mp hsW').1).2 (h ▸ hp1C1)
      have hs2 : s ≠ p2 := fun h => (mem_sdiff.mp hsW').2 (h ▸ hp2C2)
      have hsub3 : ({p1, p2, s} : Finset Pt) ⊆ nbrs L q ∩ S := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact mem_inter.mpr ⟨(mem_inter.mp hp1m).1, hAS hp1A⟩
        · exact mem_inter.mpr ⟨(mem_inter.mp hp2m).1, hAS hp2A⟩
        · exact mem_inter.mpr ⟨hsN, hsS⟩
      have h3 : ({p1, p2, s} : Finset Pt).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hs2.symm]
        simp [hne12, hs1.symm]
      have hle2 := (Finset.card_le_card hsub3).trans (le_of_eq (clique_ext_nbrs_card L hL hS hqS))
      omega
    refine ⟨W, hW, hqW, hdisjWS, ?_⟩
    intro W' hW' hqW' hdisjW'S
    rcases clique_through_mem_three L hL hC1 hC2 hW' hC12 hqC1 hqC2 hqW' with rfl | rfl | rfl
    · exact (Finset.disjoint_left.mp hdisjW'S hp1C1 (hAS hp1A)).elim
    · exact (Finset.disjoint_left.mp hdisjW'S hp2C2 (hAS hp2A)).elim
    · rfl
  let Wf (q : Pt) : Finset Pt :=
    if h : q ∈ Q2 then Classical.choose (hex_Wq q h) else ∅
  have hWf_spec {q : Pt} (hq : q ∈ Q2) :
      Is12Clique L (Wf q) ∧ q ∈ Wf q ∧ Disjoint (Wf q) S ∧
      ∀ W' : Finset Pt, Is12Clique L W' → q ∈ W' → Disjoint W' S → W' = Wf q := by
    dsimp only [Wf]
    rw [dif_pos hq]
    exact Classical.choose_spec (hex_Wq q hq)
  -- Killer Lemma: every S-disjoint 12-clique W is disjoint from Q1
  have hdisj_Q1 : ∀ {W : Finset Pt}, Is12Clique L W → Disjoint W S → Disjoint W Q1 := by
    intro W hW hWS
    rw [Finset.disjoint_left]
    intro x hxW hxQ1
    have hxE : x ∈ E := (mem_filter.mp hxQ1).1
    have hxS : x ∉ S := (mem_sdiff.mp hxE).2
    have hd1 : (nbrs L x ∩ A).card = 1 := (mem_filter.mp hxQ1).2
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hd1
    have hpm : p ∈ nbrs L x ∩ A := hp ▸ mem_singleton_self p
    have hpA : p ∈ A := (mem_inter.mp hpm).2
    have hadjpx : NAdj L p x := nadj_symm L (mem_nbrs.mp (mem_inter.mp hpm).1)
    obtain ⟨C, hC, hCS, hpC, hxC⟩ := hex_spoke hpA hxS hadjpx
    have hWC : W ≠ C := fun heq => Finset.disjoint_left.mp hWS (heq ▸ hpC) (hAS hpA)
    -- Find the second neighbor s of x in S (outside A)
    have hcardS : (nbrs L x ∩ S).card = 2 := clique_ext_nbrs_card L hL hS hxS
    have hpmS : p ∈ nbrs L x ∩ S := mem_inter.mpr ⟨(mem_inter.mp hpm).1, hAS hpA⟩
    have hex_s : ((nbrs L x ∩ S).erase p).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hpmS, hcardS]; omega)
    obtain ⟨s, hs⟩ := hex_s
    have hsp : s ≠ p := (mem_erase.mp hs).1
    have hsN : s ∈ nbrs L x := (mem_inter.mp (mem_erase.mp hs).2).1
    have hsS : s ∈ S := (mem_inter.mp (mem_erase.mp hs).2).2
    have hsNotA : s ∉ A := by
      intro hsA
      have hsm : s ∈ nbrs L x ∩ A := mem_inter.mpr ⟨hsN, hsA⟩
      rw [hp, mem_singleton] at hsm
      exact hsp hsm
    -- Third clique C' through x contains s, making s regular (contradiction!)
    let C' := thirdClique L x W C
    obtain ⟨hC', hxC', _, _, _⟩ := thirdClique_spec L hL hW hC hWC hxW hxC
    have hsNotW : s ∉ W := fun h => Finset.disjoint_left.mp hWS h hsS
    have hsNotC : s ∉ C := by
      intro hsC
      have hsm : s ∈ C ∩ S := mem_inter.mpr ⟨hsC, hsS⟩
      rw [hspoke_inter_S hpA hC hCS hpC, mem_singleton] at hsm
      exact hsp hsm
    have hsC' : s ∈ C' :=
      mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hsN, hsNotW⟩, hsNotC⟩)
    have hC'S : C' ≠ S := fun heq => hxS (heq ▸ hxC')
    exact hsNotA (mem_filter.mpr ⟨hsS, C', hC', hC'S, hsC'⟩)
  -- For every S-disjoint 12-clique W: |W ∩ Q2| = t and |W ∩ Q0| = 12 - t
  have hW_counts : ∀ {W : Finset Pt}, Is12Clique L W → Disjoint W S →
      (W ∩ Q2).card = t ∧ (W ∩ Q0).card = 12 - t := by
    intro W hW hWS
    have hW_sub_E : W ⊆ E := fun x hx =>
      mem_sdiff.mpr ⟨mem_univ _, fun hxS => Finset.disjoint_left.mp hWS hx hxS⟩
    have hsumW : ∑ x ∈ W, dA x = 2 * t := by
      calc
        ∑ x ∈ W, dA x = ∑ x ∈ W, ∑ p ∈ A, if NAdj L x p then 1 else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [dA, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext p; simp [mem_inter, mem_nbrs, and_comm]
        _ = ∑ p ∈ A, ∑ x ∈ W, if NAdj L p x then 1 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h : NAdj L x p
          · rw [if_pos h, if_pos (nadj_symm L h)]
          · rw [if_neg h, if_neg (fun h' => h (nadj_symm L h'))]
        _ = ∑ p ∈ A, (nbrs L p ∩ W).card := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1; ext x; simp [mem_inter, mem_nbrs, and_comm]
        _ = ∑ _p ∈ A, 2 := by
          refine Finset.sum_congr rfl fun p hp => ?_
          exact clique_ext_nbrs_card L hL hW (fun hpW => Finset.disjoint_left.mp hWS hpW (hAS hp))
        _ = 2 * t := by rw [Finset.sum_const, smul_eq_mul, ht_def, Nat.mul_comm]
    have hdisjQ1 := hdisj_Q1 hW hWS
    have hWQ2 : ∑ x ∈ W, dA x = 2 * (W ∩ Q2).card := by
      have hterm : ∀ x ∈ W, dA x = if x ∈ Q2 then 2 else 0 := by
        intro x hx
        have hxE : x ∈ E := hW_sub_E hx
        have hle := hdA_le2 hxE
        have hne1 : dA x ≠ 1 := fun h1 =>
          Finset.disjoint_left.mp hdisjQ1 hx (mem_filter.mpr ⟨hxE, h1⟩)
        by_cases h2 : dA x = 2
        · have hxq2 : x ∈ Q2 := mem_filter.mpr ⟨hxE, h2⟩
          rw [h2, if_pos hxq2]
        · have h0 : dA x = 0 := by omega
          have hxq2 : x ∉ Q2 := fun h => h2 (mem_filter.mp h).2
          rw [h0, if_neg hxq2]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      congr 1
    have h2card : (W ∩ Q2).card = t := by omega
    have hWpart : (W ∩ Q2) ∪ (W ∩ Q0) = W := by
      ext x
      simp only [mem_union, mem_inter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hxW
        have hxE : x ∈ E := hW_sub_E hxW
        have hle := hdA_le2 hxE
        have hne1 : dA x ≠ 1 := fun h1 =>
          Finset.disjoint_left.mp hdisjQ1 hxW (mem_filter.mpr ⟨hxE, h1⟩)
        by_cases h2 : dA x = 2
        · exact Or.inl ⟨hxW, mem_filter.mpr ⟨hxE, h2⟩⟩
        · exact Or.inr ⟨hxW, mem_filter.mpr ⟨hxE, by omega⟩⟩
    have hWdisj : Disjoint (W ∩ Q2) (W ∩ Q0) := by
      rw [Finset.disjoint_left]
      intro x h2 h0
      have a := (mem_filter.mp (mem_inter.mp h2).2).2
      have b := (mem_filter.mp (mem_inter.mp h0).2).2
      omega
    have hc := congrArg Finset.card hWpart
    rw [Finset.card_union_of_disjoint hWdisj, hW.1, h2card] at hc
    exact ⟨h2card, by omega⟩
  -- Distinct cliques in 𝒲 = Q2.image Wf are pairwise disjoint
  let 𝒲 : Finset (Finset Pt) := Q2.image Wf
  have h𝒲_mem : ∀ W ∈ 𝒲, Is12Clique L W ∧ Disjoint W S := by
    intro W hW
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hW
    obtain ⟨h1, _, h3, _⟩ := hWf_spec hq
    exact ⟨h1, h3⟩
  have h𝒲_disj : ∀ W₁ ∈ 𝒲, ∀ W₂ ∈ 𝒲, W₁ ≠ W₂ → Disjoint W₁ W₂ := by
    intro W₁ hW₁ W₂ hW₂ hne
    obtain ⟨h1, h1S⟩ := h𝒲_mem W₁ hW₁
    obtain ⟨h2, h2S⟩ := h𝒲_mem W₂ hW₂
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hxS : x ∉ S := fun h => Finset.disjoint_left.mp h1S hx1 h
    have hxE : x ∈ E := mem_sdiff.mpr ⟨mem_univ _, hxS⟩
    have hle := hdA_le2 hxE
    have hne1 : dA x ≠ 1 := fun h =>
      Finset.disjoint_left.mp (hdisj_Q1 h1 h1S) hx1 (mem_filter.mpr ⟨hxE, h⟩)
    by_cases hd2 : dA x = 2
    · have hxQ2 : x ∈ Q2 := mem_filter.mpr ⟨hxE, hd2⟩
      obtain ⟨_, _, _, huniq⟩ := hWf_spec hxQ2
      exact hne ((huniq W₁ h1 hx1 h1S).trans (huniq W₂ h2 hx2 h2S).symm)
    · -- x ∈ Q0: third clique through x contains BOTH neighbors of x in S (contradiction!)
      let W₃ := thirdClique L x W₁ W₂
      obtain ⟨h3, hx3, _, _, _⟩ := thirdClique_spec L hL h1 h2 hne hx1 hx2
      have hW3S : W₃ ≠ S := fun heq => hxS (heq ▸ hx3)
      have hsub3 : nbrs L x ∩ S ⊆ W₃ ∩ S := by
        intro s hs
        rcases mem_inter.mp hs with ⟨hsN, hsS⟩
        have hs1 : s ∉ W₁ := fun h => Finset.disjoint_left.mp h1S h hsS
        have hs2 : s ∉ W₂ := fun h => Finset.disjoint_left.mp h2S h hsS
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hsN, hs1⟩, hs2⟩), hsS⟩
      have hle1 := clique_inter_le_one L hL h3 hS hW3S
      have hge2 := Finset.card_le_card hsub3
      rw [clique_ext_nbrs_card L hL hS hxS] at hge2
      dsimp only [W₃] at hge2
      omega
  -- Compute |𝒲| = t - 1 via the Q2 partition
  have hQ2_part : 𝒲.biUnion (fun W => W ∩ Q2) = Q2 := by
    ext q
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨_, _, _, hq⟩; exact hq
    · intro hq
      exact ⟨Wf q, mem_image.mpr ⟨q, hq, rfl⟩, (hWf_spec hq).2.1, hq⟩
  have h𝒲_card : 𝒲.card = t - 1 := by
    have hc := congrArg Finset.card hQ2_part
    rw [Finset.card_biUnion] at hc
    · have htW : ∀ W ∈ 𝒲, (W ∩ Q2).card = t := fun W hW =>
        (hW_counts (h𝒲_mem W hW).1 (h𝒲_mem W hW).2).1
      rw [Finset.sum_congr rfl htW, Finset.sum_const, smul_eq_mul, hQ2_card] at hc
      have hpos : 0 < t := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hc, Nat.mul_comm])
    · intro W₁ hW₁ W₂ hW₂ hne
      exact (h𝒲_disj W₁ hW₁ W₂ hW₂ hne).mono inter_subset_left inter_subset_left
  -- Count Q0-intersections: (t - 1) * (12 - t) ≤ (12 - t) * (11 - t) forces t = 12!
  have hQ0_sub : 𝒲.biUnion (fun W => W ∩ Q0) ⊆ Q0 := by
    intro x hx
    obtain ⟨_, _, hx'⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp hx').2
  have hQ0_ineq : (t - 1) * (12 - t) ≤ (12 - t) * (11 - t) := by
    have hle := Finset.card_le_card hQ0_sub
    rw [Finset.card_biUnion, hQ0_card] at hle
    · have htW : ∀ W ∈ 𝒲, (W ∩ Q0).card = 12 - t := fun W hW =>
        (hW_counts (h𝒲_mem W hW).1 (h𝒲_mem W hW).2).2
      rw [Finset.sum_congr rfl htW, Finset.sum_const, smul_eq_mul, h𝒲_card] at hle
      exact hle
    · intro W₁ hW₁ W₂ hW₂ hne
      exact (h𝒲_disj W₁ hW₁ W₂ hW₂ hne).mono inter_subset_left inter_subset_left
  have ht12 : t = 12 := by
    by_contra hlt
    have hpos : 0 < 12 - t := by omega
    have hcancel : t - 1 ≤ 11 - t :=
      Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hQ0_ineq) hpos
    omega
  -- At t = 12, ℱ = insert S 𝒲 partitions Fin 12 × Fin 12 into 12 pairwise disjoint 12-cliques!
  let ℱ : Finset (Finset Pt) := insert S 𝒲
  have hS_not_𝒲 : S ∉ 𝒲 := by
    intro hSmem
    have hd := (h𝒲_mem S hSmem).2
    have hneS : S.Nonempty := Finset.card_pos.mp (by rw [hS.1]; decide)
    obtain ⟨p, hp⟩ := hneS
    exact Finset.disjoint_left.mp hd hp hp
  have hℱ_card : ℱ.card = 12 := by
    rw [Finset.card_insert_of_notMem hS_not_𝒲, h𝒲_card, ht12]
  have hℱ_clique : ∀ C ∈ ℱ, Is12Clique L C := by
    intro C hC
    rcases mem_insert.mp hC with rfl | hW
    · exact hS
    · exact (h𝒲_mem C hW).1
  have hℱ_disj : ∀ C₁ ∈ ℱ, ∀ C₂ ∈ ℱ, C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne
    rcases mem_insert.mp h1 with rfl | h1W <;> rcases mem_insert.mp h2 with rfl | h2W
    · exact (hne rfl).elim
    · exact (h𝒲_mem C₂ h2W).2.symm
    · exact (h𝒲_mem C₁ h1W).2
    · exact h𝒲_disj C₁ h1W C₂ h2W hne
  have hℱ_cover : ℱ.biUnion id = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion]
    · have htC : ∀ C ∈ ℱ, C.card = 12 := fun C hC => (hℱ_clique C hC).1
      dsimp only [id]
      rw [Finset.sum_congr rfl htC, Finset.sum_const, smul_eq_mul, hℱ_card]
      simp [Pt]
    · exact hℱ_disj
  -- Index the 12 cliques by Fin 12 and define the 9th Latin square M
  let e : Fin 12 ≃ ℱ := (Fintype.equivFinOfCardEq (by simp [hℱ_card])).symm
  have hex_unique (p : Pt) : ∃! s : Fin 12, p ∈ (e s).val := by
    have hpm : p ∈ ℱ.biUnion id := hℱ_cover ▸ mem_univ p
    obtain ⟨C, hC, hpC⟩ := mem_biUnion.mp hpm
    refine ⟨e.symm ⟨C, hC⟩, by simpa using hpC, ?_⟩
    intro s hs
    apply e.injective
    apply Subtype.ext
    by_contra hne
    have hd := hℱ_disj (e s).val (e s).property C hC (by simpa using hne)
    exact Finset.disjoint_left.mp hd hs hpC
  let Mmat : Matrix (Fin 12) (Fin 12) (Fin 12) :=
    Matrix.of fun r c => Classical.choose (hex_unique (r, c))
  have hMmat_mem (p : Pt) : p ∈ (e (Mmat p.1 p.2)).val :=
    (Classical.choose_spec (hex_unique p)).1
  have hMmat_nadj {p q : Pt} (hM : Mmat p.1 p.2 = Mmat q.1 q.2) (hne : p ≠ q) :
      NAdj L p q := by
    have hp := hMmat_mem p
    have hq := hMmat_mem q
    rw [← hM] at hq
    exact (hℱ_clique (e (Mmat p.1 p.2)).val (e (Mmat p.1 p.2)).property).2 p hp q hq hne
  let M : LatinSquare 12 := {
    mat := Mmat
    row_injective := fun r c1 c2 h => by
      by_contra hne
      have hadj := hMmat_nadj (p := (r, c1)) (q := (r, c2)) h (fun he => hne (congrArg Prod.snd he))
      exact hadj ⟨0, by decide⟩ rfl
    col_injective := fun c r1 r2 h => by
      by_contra hne
      have hadj := hMmat_nadj (p := (r1, c)) (q := (r2, c)) h (fun he => hne (congrArg Prod.fst he))
      exact hadj ⟨1, by decide⟩ rfl
  }
  have horth_M (a : Fin 8) : LatinSquare.Orthogonal (L a) M := by
    intro p q hpq
    by_contra hne
    have hLa : (L a).mat p.1 p.2 = (L a).mat q.1 q.2 := congrArg Prod.fst hpq
    have hM : Mmat p.1 p.2 = Mmat q.1 q.2 := congrArg Prod.snd hpq
    have hadj := hMmat_nadj hM hne
    have hcoord := hadj ⟨a.val + 2, by omega⟩
    have ha0 : a.val + 2 ≠ 0 := by omega
    have ha1 : a.val + 2 ≠ 1 := by omega
    simp only [lineCoord, ha0, ha1, ↓reduceDIte] at hcoord
    have heq : (⟨a.val + 2 - 2, by omega⟩ : Fin 8) = a := Fin.ext (by dsimp only; omega)
    rw [heq] at hcoord
    exact hcoord hLa
  let L9 : Fin 9 → LatinSquare 12 := fun i =>
    if h : i.val < 8 then L ⟨i.val, h⟩ else M
  refine ⟨L9, ?_⟩
  intro i j hij
  by_cases hi : i.val < 8 <;> by_cases hj : j.val < 8
  · simp only [L9, hi, hj, ↓reduceDIte]
    exact hL (fun he => hij (Fin.ext (congrArg (Fin.val : Fin 8 → ℕ) he)))
  · simp only [L9, hi, hj, ↓reduceDIte]
    exact horth_M ⟨i.val, hi⟩
  · simp only [L9, hi, hj, ↓reduceDIte]
    intro p q hpq
    exact horth_M ⟨j.val, hj⟩ (Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq))
  · exfalso
    exact hij (Fin.ext (by omega))

end OMA.P_LatinSquare_molsOrder12_R1_H2

theorem OMA.solution : OMA.R_LatinSquare_molsOrder12_R1.H2 :=
  OMA.P_LatinSquare_molsOrder12_R1_H2.main_proof
