import OMAReductions.R_Erdos103_erdos_103_R3_H2_R1

-- Step Erdos103.erdos_103.R3.H2.R1.H2
-- Credit: @amp2600

/-
Compare two objective values differing by one switch i. This recovers
the sum of the projections of the other switches onto v i, up to a fixed
affine transformation. Each nonzero projection adds at least one possible
subset sum. Hence if there are r objective values, each vector is
nonorthogonal to at most r² vectors, counting itself.
-/

open Finset EuclideanGeometry
open scoped Classical Topology RealInnerProductSpace

namespace SwitchValues

private theorem growth {I : Type} [DecidableEq I] (f : I → ℝ)
    (s : Finset I) (hn : ∀ i ∈ s, f i ≠ 0) :
    s.card + 1 ≤ (s.powerset.image (fun t => ∑ i ∈ t, f i)).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let sums (a : Finset I) := a.powerset.image (fun t => ∑ j ∈ t, f j)
    have sub : sums s ⊆ sums (insert i s) :=
      image_subset_image (powerset_mono.mpr (subset_insert _ _))
    have add {x} (h : x ∈ sums s) : f i + x ∈ sums (insert i s) := by
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      have ht' := mem_powerset.mp ht
      exact mem_image.mpr ⟨insert i t,mem_powerset.mpr (insert_subset_insert i ht'),
        sum_insert (fun h => hi (ht' h))⟩
    have nd : (sums s).Nonempty :=
      ⟨_,mem_image.mpr ⟨∅,mem_powerset.mpr (empty_subset _),rfl⟩⟩
    have lt : (sums s).card < (sums (insert i s)).card := by
      apply card_lt_card
      apply (ssubset_iff_of_subset sub).mpr
      rcases lt_or_gt_of_ne (hn i (mem_insert_self _ _)) with h | h
      · refine ⟨_,add (min'_mem _ nd),fun hh => ?_⟩
        have := min'_le _ _ hh
        linarith
      · refine ⟨_,add (max'_mem _ nd),fun hh => ?_⟩
        have := le_max' _ _ hh
        linarith
    rw [card_insert_of_notMem hi]
    exact Nat.succ_le_of_lt (lt_of_le_of_lt
      (ih fun j hj => hn j (mem_insert_of_mem hj)) lt)

private theorem planar (x y z : ℝ²) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : ⟪y,x⟫ = 0) (hxz : ⟪z,x⟫ = 0) (hyz : ⟪z,y⟫ = 0) : False := by
  have h : LinearIndependent ℝ ![x,y,z] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i <;> simp [hx,hy,hz]
    · have h1 := (real_inner_comm y x).trans hxy
      have h2 := (real_inner_comm z x).trans hxz
      have h3 := (real_inner_comm z y).trans hyz
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
  have := h.fintype_card_le_finrank
  simp at this

end SwitchValues
open SwitchValues

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R3_H2_R1.H2 := by
  intro m
  let k := 2 * (m * m) + 1
  refine ⟨k, ?_⟩
  intro v hv c z
  let F (s : Finset (Fin k)) := (∑ i ∈ s, c i) - ‖z + ∑ i ∈ s, v i‖ ^ 2
  let V := univ.image F
  have mem (s) : F s ∈ V := mem_image_of_mem _ (mem_univ s)
  let N (i : Fin k) := univ.filter fun j => ⟪v j,v i⟫ ≠ 0
  have deg (i : Fin k) : (N i).card ≤ V.card * V.card := by
    let a := (N i).erase i
    let f (j : Fin k) := ⟪v j,v i⟫
    have self : i ∈ N i := by
      exact mem_filter.mpr ⟨mem_univ _,by
        rw [real_inner_self_eq_norm_sq]
        exact pow_ne_zero _ (norm_ne_zero_iff.mpr (hv i))⟩
    have hg := growth f a (fun j hj => (mem_filter.mp (mem_erase.mp hj).2).2)
    let g (p : ℝ × ℝ) := (c i - ‖v i‖^2 - p.1 + p.2)/2 - ⟪z,v i⟫
    have sub : a.powerset.image (fun t => ∑ j ∈ t, f j) ⊆ (V ×ˢ V).image g := by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hy
      have hi : i ∉ t := fun h => (mem_erase.mp (mem_powerset.mp ht h)).1 rfl
      refine mem_image.mpr ⟨(F (insert i t), F t),mem_product.mpr ⟨mem _,mem _⟩,?_⟩
      change (c i - ‖v i‖^2 - F (insert i t) + F t)/2 - ⟪z,v i⟫ = ∑ j ∈ t, ⟪v j,v i⟫
      unfold F
      rw [sum_insert hi,sum_insert hi,add_comm (v i),← add_assoc z,
        norm_add_sq_real (z + ∑ j ∈ t, v j),inner_add_left,sum_inner]
      ring
    rw [← card_erase_add_one self, ← card_product]
    exact hg.trans ((card_le_card sub).trans card_image_le)
  have lots : m ≤ V.card := by
    by_contra! h
    have small : V.card * V.card ≤ m * m := Nat.mul_le_mul h.le h.le
    let i : Fin k := ⟨0,by unfold k; omega⟩
    obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
      (show (N i).card < (univ : Finset (Fin k)).card by
        rw [card_univ,Fintype.card_fin]
        have := deg i
        unfold k at *
        omega)
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
      (show (N i ∪ N j).card < (univ : Finset (Fin k)).card by
        rw [card_univ,Fintype.card_fin]
        have := (card_union_le (N i) (N j)).trans (Nat.add_le_add (deg i) (deg j))
        unfold k at *
        omega)
    exact planar _ _ _ (hv i) (hv j) (hv l)
      (Classical.byContradiction fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩))
      (Classical.byContradiction fun h => hl (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
      (Classical.byContradiction fun h => hl (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card V by simpa using lots)
  choose S _ eq using fun j => mem_image.mp (e j).property
  refine ⟨S,fun i j h => e.injective (Subtype.ext ?_)⟩
  exact (eq i).symm.trans ((show F (S i) = F (S j) from h).trans (eq j))
