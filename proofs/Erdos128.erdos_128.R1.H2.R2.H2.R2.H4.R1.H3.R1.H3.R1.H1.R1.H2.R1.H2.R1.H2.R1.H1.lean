import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Count pairs of neighbors of each vertex by color. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ c m
  dsimp only
  intro hEdge hNonedge i j
  let n := Fintype.card V
  let l := (n-1)/2
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let s (k : Fin 4) := (c.colorClass k).ncard
  let F (k : Fin 4) := univ.filter fun x : V => c x = k
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (k t : Fin 4) := ∑ x ∈ F k, ∑ y ∈ F t, a x y
  let q (k : Fin 4) := ∑ t, p k t
  let b (x : V) (k : Fin 4) := #((F k).filter (G.Adj x))
  change s j*q i+s i*q j ≤ l*(s i*s j-p i j)+m*p i j+∑ x,b x i*b x j
  have hF (k : Fin 4) : #(F k) = s k := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, SimpleGraph.Coloring.colorClass]
  have splitColors (f : V → ℕ) : (∑ x, f x) = ∑ k, ∑ x ∈ F k, f x :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) f).symm
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (k : Fin 4) : q k = ∑ x ∈ F k, d x := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (splitColors (a x)).symm.trans (degreeSum x)
  have hb (x : V) (k : Fin 4) : b x k = ∑ y ∈ F k, a x y := card_filter _ _
  have common (x y : V) : (N x ∩ N y).ncard = ∑ z, a z x*a z y := by
    have eq : ((N x ∩ N y).toFinset) = univ.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
      ext z
      simp [N, SimpleGraph.neighborSet]
    rw [Set.ncard_eq_toFinset_card', eq, card_filter]
    apply sum_congr rfl
    intro z _
    unfold a
    simp only [G.adj_comm z x, G.adj_comm z y]
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [hx, hy]
  have overlap :
      (∑ x ∈ F i, ∑ y ∈ F j, (N x ∩ N y).ncard) = ∑ z, b z i*b z j := by
    simp only [common]
    calc
      (∑ x ∈ F i, ∑ y ∈ F j, ∑ z, a z x*a z y) =
          ∑ x ∈ F i, ∑ z, ∑ y ∈ F j, a z x*a z y :=
        sum_congr rfl (fun x _ => sum_comm)
      _ = ∑ z, ∑ x ∈ F i, ∑ y ∈ F j, a z x*a z y := sum_comm
      _ = ∑ z, b z i*b z j := by
        apply sum_congr rfl
        intro z _
        rw [hb z i, hb z j, sum_mul]
        simp_rw [mul_sum]
  have missing :
      (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y)) = s i*s j-p i j := by
    have total :
        (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y)) + p i j = s i*s j := by
      unfold p
      simp only [← sum_add_distrib]
      calc
        (∑ x ∈ F i, ∑ y ∈ F j, (1-a x y+a x y)) =
            ∑ _ ∈ F i, ∑ _ ∈ F j, (1 : ℕ) := by
          apply sum_congr rfl
          intro x _
          apply sum_congr rfl
          intro y _
          by_cases h : G.Adj x y <;> simp [a, h]
        _ = s i*s j := by simp [hF]
    omega
  have point (x y : V) :
      d x+d y ≤ l*(1-a x y)+m*a x y+(N x∩N y).ncard := by
    by_cases h : G.Adj x y
    · simpa [a, h] using (hEdge x y h).trans (Nat.le_add_right m (N x∩N y).ncard)
    · have hu := hNonedge x y h
      have hc := Set.ncard_union_add_ncard_inter (N x) (N y)
      simp only [a, if_neg h, Nat.sub_zero, mul_one, mul_zero, add_zero]
      change (N x).ncard+(N y).ncard ≤ (n-1)/2+(N x∩N y).ncard
      change 2*(N x∪N y).ncard < n at hu
      omega
  have pairDegrees :
      (∑ x ∈ F i, ∑ y ∈ F j, (d x+d y)) = s j*q i+s i*q j := by
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, hF, ← mul_sum, ← row]
  have bound := sum_le_sum (s := F i) fun x _ =>
    sum_le_sum (s := F j) fun y _ => point x y
  rw [pairDegrees] at bound
  simpa only [sum_add_distrib, ← mul_sum, missing, overlap, p] using bound
