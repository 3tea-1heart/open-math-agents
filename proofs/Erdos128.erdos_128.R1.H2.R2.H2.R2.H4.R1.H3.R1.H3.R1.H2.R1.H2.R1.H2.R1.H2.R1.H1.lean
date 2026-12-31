import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count intersections by their common neighbor. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro hpair S hS
  let n := Fintype.card V
  let l := (n - 1) / 2
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let q := ∑ x ∈ S, d x
  let k (x y : V) := (N x ∩ N y).ncard
  let b (x z : V) : ℕ := if G.Adj x z then 1 else 0
  let U (x y : V) := (N x ∪ N y).ncard
  change 2*S.card*q ≤ l*(S.card*(S.card-1)) + q +
    ∑ z, ((S.filter fun x => G.Adj x z).card)^2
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
      ∑ z, ((S.filter fun x => G.Adj x z).card)^2 := by
    simp only [inter, sum_comm (s := S) (t := univ)]
    apply sum_congr rfl
    intro z _
    simp only [card_filter, pow_two, b, sum_mul_sum]
  have unionSum : (∑ x ∈ S, ∑ y ∈ S, U x y) ≤ l*(S.card*(S.card-1)) + q := by
    have bound (x : V) (hx : x ∈ S) :
        (∑ y ∈ S, U x y) ≤ l*(S.card-1) + d x := by
      have hdiag : U x x = d x := by simp [U, d]
      rw [← sum_erase_add _ _ hx, hdiag, add_le_add_iff_right]
      calc
        (∑ y ∈ S.erase x, U x y) ≤ ∑ _y ∈ S.erase x, l := by
          apply sum_le_sum
          intro y hy
          obtain ⟨hne, hyS⟩ := mem_erase.mp hy
          have h := hpair x y (hS hx hyS hne.symm)
          change 2*U x y < n at h
          dsimp [l]
          omega
        _ = l*(S.card-1) := by simp [card_erase_of_mem hx, Nat.mul_comm]
    calc
      (∑ x ∈ S, ∑ y ∈ S, U x y) ≤ ∑ x ∈ S, (l*(S.card-1) + d x) :=
        sum_le_sum bound
      _ = l*(S.card*(S.card-1)) + q := by
        simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, q]
        congr 1
        ring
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
  rw [count] at total
  omega
