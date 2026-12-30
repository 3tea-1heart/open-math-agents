import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count neighborhood unions separately on the diagonal, on edges and on distinct nonedges. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro hpair S
  let n := Fintype.card V
  let l := (n - 1) / 2
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let q := ∑ x ∈ S, d x
  let k (x y : V) := (N x ∩ N y).ncard
  let b (x z : V) : ℕ := if G.Adj x z then 1 else 0
  let U (x y : V) := (N x ∪ N y).ncard
  let B (z : V) := (S.filter fun x => G.Adj x z).card
  change 2*S.card*q + l*(∑ x ∈ S, B x) ≤
    l*(S.card*(S.card-1)) + q + (∑ z, B z^2) + 2*(∑ x ∈ S, B x*d x)
  have inter (x y : V) : k x y = ∑ z, b x z * b y z := by
    rw [show k x y = (N x ∩ N y).ncard from rfl, Set.ncard_eq_toFinset_card']
    have h : (N x ∩ N y).toFinset = univ.filter (fun z => G.Adj x z ∧ G.Adj y z) := by
      ext z
      simp [N]
    rw [h, card_filter]
    apply sum_congr rfl
    intro z _
    by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;> simp [b, hx, hy]
  have count : (∑ x ∈ S, ∑ y ∈ S, k x y) =
      ∑ z, B z^2 := by
    simp only [inter, sum_comm (s := S) (t := univ)]
    apply sum_congr rfl
    intro z _
    simp only [B, card_filter, pow_two, b, sum_mul_sum]
  have total : (∑ x ∈ S, ∑ y ∈ S, U x y) + (∑ x ∈ S, ∑ y ∈ S, k x y) =
      2*S.card*q := by
    simp only [← sum_add_distrib]
    change (∑ x ∈ S, ∑ y ∈ S, ((N x ∪ N y).ncard + (N x ∩ N y).ncard)) = _
    have row (x : V) :
        (∑ y ∈ S, ((N x ∪ N y).ncard + (N x ∩ N y).ncard)) = S.card*d x + q := by
      calc
        _ = ∑ y ∈ S, (d x + d y) :=
          sum_congr rfl (fun y _ => Set.ncard_union_add_ncard_inter (N x) (N y))
        _ = _ := by simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, q]
    simp only [row, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum]
    change S.card*q + S.card*q = _
    ring
  have col (z : V) : (∑ x ∈ S, b x z) = B z := (card_filter _ _).symm
  have row (x : V) : (∑ y ∈ S, b x y) = B x := by
    rw [← col]
    apply sum_congr rfl
    intro y _
    simp only [b, G.adj_comm x y]
  have point (x y : V) :
      U x y + l*b x y ≤ (if x = y then d x else l) + b x y*(d x+d y) := by
    by_cases hxy : G.Adj x y
    · have hne := hxy.ne
      have h := Set.ncard_union_add_ncard_inter (N x) (N y)
      change U x y + k x y = d x + d y at h
      simp only [b, if_pos hxy, if_neg hne, mul_one, one_mul]
      omega
    · by_cases hne : x = y
      · subst y
        simp [U, d, b]
      · have h := hpair x y hxy
        change 2*U x y < n at h
        have hu : U x y ≤ l := by dsimp [l]; omega
        simpa [b, hxy, hne] using hu
  have diagonal :
      (∑ x ∈ S, ∑ y ∈ S, if x = y then d x else l) = l*(S.card*(S.card-1)) + q := by
    have inner (x : V) (hx : x ∈ S) :
        (∑ y ∈ S, if x = y then d x else l) = l*(S.card-1) + d x := by
      rw [← sum_erase_add _ _ hx, if_pos rfl]
      congr 1
      calc
        _ = ∑ _y ∈ S.erase x, l := by
          apply sum_congr rfl
          intro y hy
          exact if_neg (mem_erase.mp hy).1.symm
        _ = _ := by simp [card_erase_of_mem hx, Nat.mul_comm]
    rw [sum_congr rfl inner]
    simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, q]
    congr 1
    ring
  have edges : (∑ x ∈ S, ∑ y ∈ S, b x y*(d x+d y)) = 2*(∑ x ∈ S, B x*d x) := by
    simp only [mul_add, sum_add_distrib]
    rw [sum_comm (s := S) (t := S) (f := fun x y => b x y*d y)]
    simp only [← sum_mul, row, col, two_mul]
  have summed := sum_le_sum (s := S) fun x _ => sum_le_sum (s := S) fun y _ => point x y
  simp only [sum_add_distrib, ← mul_sum, row] at summed
  have bound :
      (∑ x ∈ S, ∑ y ∈ S, U x y) + l*(∑ x ∈ S, B x) ≤
        (∑ x ∈ S, ∑ y ∈ S, if x = y then d x else l) +
        (∑ x ∈ S, ∑ y ∈ S, b x y*(d x+d y)) := summed
  rw [diagonal, edges] at bound
  rw [count] at total
  omega
