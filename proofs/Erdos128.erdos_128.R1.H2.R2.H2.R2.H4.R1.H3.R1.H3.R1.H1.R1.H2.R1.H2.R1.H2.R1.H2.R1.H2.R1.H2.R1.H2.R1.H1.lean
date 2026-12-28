import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the degree interval inequality within each color class. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c L K
  dsimp only
  intro interval
  let d (x : V) := (G.neighborSet x).ncard
  let s (i : Fin 4) := (c.colorClass i).ncard
  let F (i : Fin 4) := univ.filter fun x : V => c x = i
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  let q (i : Fin 4) := ∑ j, p i j
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  have hF (j : Fin 4) : #(F j) = s j := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, SimpleGraph.Coloring.colorClass]
  have splitColors (f : V → ℕ) : (∑ x, f x) = ∑ k, ∑ x ∈ F k, f x :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) f).symm
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold d
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (j : Fin 4) : q j = ∑ y ∈ F j,d y := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun y _ => (splitColors (a y)).symm.trans (degreeSum y)
  have upper (i : Fin 4) (x : V) (hx : x ∈ F i) : d x ≤ K i := by
    have hxi : c x = i := (mem_filter.mp hx).2
    simpa only [hxi] using (interval x).2
  constructor
  · intro i
    change M i + L*K i*s i ≤ (L+K i)*q i
    have point (x : V) (hx : x ∈ F i) : d x^2 + L*K i ≤ (L+K i)*d x := by
      have hlo : L ≤ d x := (interval x).1
      have hhi := upper i x hx
      zify at hlo hhi ⊢
      nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)]
    have summed := sum_le_sum (s := F i) point
    simpa only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, hF, mul_comm (s i),
      ← mul_sum, ← row, M] using summed
  · change (∑ x, d x^3) ≤ ∑ i, K i*M i
    rw [splitColors]
    apply sum_le_sum
    intro i _
    unfold M
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    calc
      d x^3 = d x*d x^2 := by ring
      _ ≤ K i*d x^2 := Nat.mul_le_mul_right _ (upper i x hx)
