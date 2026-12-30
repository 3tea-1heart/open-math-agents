import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Sum the endpoint deficits with each vertex weighted by its cross-degree. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A B C r T s t
  dsimp only
  intro hTF hs ht
  let w (x : V) := (A.filter (G.Adj x)).card
  let u (x : V) := s - w x
  let v (y : V) := t - w y
  let L := s + t - A.card
  let b (x : V) := (C.filter (G.Adj x)).card
  let c (y : V) := (B.filter (G.Adj y)).card
  let m := B.sup b
  let k := C.sup c
  change T + (∑ x ∈ B, u x) ≤ r*s at hs
  change T + (∑ y ∈ C, v y) ≤ r*t at ht
  change L*(∑ x ∈ B, b x) + (m+k)*T ≤ r*(m*s+k*t)
  have edgeCost (x y : V) (hxy : G.Adj x y) : L ≤ u x + v y := by
    have h := OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.crossDegree_add_le G hTF A hxy
    change w x + w y ≤ A.card at h
    dsimp [L, u, v]
    omega
  have countWeighted (X Y : Finset V) (p : V → V → Prop)
      (weight : V → ℕ) :
      (∑ x ∈ X, ∑ y ∈ Y, if p x y then weight x else 0) =
        ∑ x ∈ X, (Y.filter (p x)).card * weight x := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp
  have hSum : L*(∑ x ∈ B, b x) ≤
      ∑ x ∈ B, ∑ y ∈ C, if G.Adj x y then u x + v y else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [← Finset.sum_filter]
    calc
      _ = ∑ y ∈ C.filter (G.Adj x), L := by simp [b, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y hy => edgeCost x y (Finset.mem_filter.mp hy).2
  have hCharge :
      (∑ x ∈ B, ∑ y ∈ C, if G.Adj x y then u x + v y else 0) =
        (∑ x ∈ B, b x * u x) + ∑ y ∈ C, c y * v y := by
    have splitCost (x y : V) :
        (if G.Adj x y then u x + v y else 0) =
          (if G.Adj x y then u x else 0) + (if G.Adj x y then v y else 0) := by
      split <;> simp_all
    simp_rw [splitCost, Finset.sum_add_distrib]
    rw [countWeighted B C G.Adj u]
    congr 1
    rw [Finset.sum_comm]
    rw [← countWeighted C B G.Adj v]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    exact if_congr (G.adj_comm x y) rfl rfl
  have hb : (∑ x ∈ B, b x * u x) ≤ m * (∑ x ∈ B, u x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x hx => Nat.mul_le_mul_right _ (Finset.le_sup (f := b) hx)
  have hc : (∑ y ∈ C, c y * v y) ≤ k * (∑ y ∈ C, v y) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy => Nat.mul_le_mul_right _ (Finset.le_sup (f := c) hy)
  calc
    _ ≤ m*(T + ∑ x ∈ B, u x) + k*(T + ∑ y ∈ C, v y) := by
      rw [hCharge] at hSum
      rw [Nat.mul_add, Nat.mul_add, Nat.add_mul]
      omega
    _ ≤ m*(r*s) + k*(r*t) :=
      Nat.add_le_add (Nat.mul_le_mul_left m hs) (Nat.mul_le_mul_left k ht)
    _ = _ := by ring
