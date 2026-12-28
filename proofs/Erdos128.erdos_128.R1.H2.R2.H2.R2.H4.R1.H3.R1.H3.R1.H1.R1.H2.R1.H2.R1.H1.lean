import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.Order.Chebyshev

/-! Count degree contributions along oriented edges and exclude neighbor rectangles. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c m
  dsimp only
  intro hTF hmax
  let d (x : V) := (G.neighborSet x).ncard
  let s (i : Fin 4) := (c.colorClass i).ncard
  let F (i : Fin 4) := univ.filter fun x : V => c x = i
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  let b (x : V) (i : Fin 4) := #((F i).filter (G.Adj x))
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  have hF (i : Fin 4) : #(F i) = s i := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, SimpleGraph.Coloring.colorClass]
  have splitColors (f : V → ℕ) : (∑ x, f x) = ∑ i, ∑ x ∈ F i, f x :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) f).symm
  have degreeEq (x : V) : d x = G.degree x := by
    unfold d
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree]
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    rw [degreeEq, SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : (∑ j, p i j) = ∑ x ∈ F i, d x := by
    unfold p
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (splitColors (a x)).symm.trans (degreeSum x)
  have dartSum : (∑ z : G.Dart, d z.fst) = ∑ x, d x^2 := by
    rw [← sum_fiberwise_of_maps_to (g := fun z : G.Dart => z.fst)
      (s := univ) (t := univ) (by simp)]
    apply sum_congr rfl
    intro x _
    calc
      (∑ z ∈ univ.filter (fun z : G.Dart => z.fst = x), d z.fst) =
          ∑ z ∈ univ.filter (fun z : G.Dart => z.fst = x), d x := by
        exact sum_congr rfl fun z hz => congrArg d (mem_filter.mp hz).2
      _ = d x^2 := by
        rw [sum_const, Nat.nsmul_eq_mul, G.dart_fst_fiber_card_eq_degree, ← degreeEq, pow_two]
  let reverse : G.Dart ≃ G.Dart :=
    ⟨SimpleGraph.Dart.symm, SimpleGraph.Dart.symm,
      SimpleGraph.Dart.symm_symm, SimpleGraph.Dart.symm_symm⟩
  have dartOther : (∑ z : G.Dart, d z.snd) = ∑ x, d x^2 :=
    (reverse.sum_comp fun z => d z.fst).trans dartSum
  have dartBound : (∑ z : G.Dart, (d z.fst+d z.snd)) ≤ ∑ _ : G.Dart, m :=
    sum_le_sum fun z _ => hmax z.fst z.snd z.adj
  rw [sum_add_distrib, dartSum, dartOther, sum_const, Nat.nsmul_eq_mul, card_univ,
    G.dart_card_eq_twice_card_edges, ← Set.ncard_coe_finset, G.coe_edgeFinset,
    mul_assoc, mul_comm G.edgeSet.ncard m] at dartBound
  change (∑ x, d x^2) ≤ m*G.edgeSet.ncard ∧
    (∑ x, d x^2) = ∑ i, M i ∧
    (∀ i, (∑ j, p i j)^2 ≤ s i*M i) ∧
    (∀ x i j, p i j+b x i*b x j ≤ s i*s j)
  refine ⟨by omega, splitColors (fun x => d x^2), ?_, ?_⟩
  · intro i
    rw [row, ← hF]
    exact sq_sum_le_card_mul_sum_sq
  · intro x i j
    have point (y z : V) : a y z+a x y*a x z ≤ 1 := by
      by_cases hy : G.Adj x y
      · by_cases hz : G.Adj x z
        · have h : ¬G.Adj y z := fun he =>
            hTF {x,y,z} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hy,hz,he⟩)
          simp [a, hy, hz, h]
        · by_cases h : G.Adj y z <;> simp [a, hz, h]
      · by_cases h : G.Adj y z <;> simp [a, hy, h]
    have hb (k : Fin 4) : b x k = ∑ y ∈ F k, a x y := card_filter _ _
    unfold p
    rw [hb i, hb j, sum_mul]
    simp_rw [mul_sum, ← sum_add_distrib]
    calc
      (∑ y ∈ F i, ∑ z ∈ F j, (a y z+a x y*a x z))
          ≤ ∑ _ ∈ F i, ∑ _ ∈ F j, (1 : ℕ) :=
        sum_le_sum fun y _ => sum_le_sum fun z _ => point y z
      _ = s i*s j := by simp [hF]
