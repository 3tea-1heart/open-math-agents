import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Count incidences by endpoints and bound the pairs of neighbors of each vertex. -/

open scoped BigOperators Finset
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro htf A B hbound
  let d (x : V) := (G.neighborSet x).ncard
  let m (T : Finset V) (z : V) := (T.filter fun x => G.Adj x z).card
  have hsym (T : Finset V) (x : V) : (T.filter (G.Adj x)).card = m T x := by
    congr 1
    ext y
    simp only [Finset.mem_filter, G.adj_comm x y]
  have hdegree (x : V) : ((univ : Finset V).filter (G.Adj x)).card = d x := by
    classical
    rw [show d x = (G.neighborSet x).toFinset.card from Set.ncard_eq_toFinset_card' _]
    congr 1
    ext y
    simp
  have hsum (T : Finset V) : (∑ z, m T z) = ∑ x ∈ T, d x := by
    simp only [m, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.card_filter, hdegree]
  have hlinear :
      (∑ z, (m A z * B.card + A.card * m B z)) =
        B.card * (∑ x ∈ A, d x) + A.card * (∑ y ∈ B, d y) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hsum, hsum]
    rw [Nat.mul_comm _ B.card]
  have hweight (T : Finset V) (x : V) :
      (∑ _y ∈ T.filter (G.Adj x), d x) = d x * m T x := by
    rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, hsym, Nat.mul_comm]
  have hedge :
      (∑ x ∈ A, ∑ y ∈ B.filter (G.Adj x), (d x + d y)) =
        (∑ x ∈ A, d x * m B x) + (∑ y ∈ B, d y * m A y) := by
    simp only [Finset.sum_add_distrib, hweight]
    congr 1
    calc
      _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then d y else 0 := by
        simp only [Finset.sum_filter]
      _ = ∑ y ∈ B, ∑ x ∈ A, if G.Adj x y then d y else 0 := Finset.sum_comm
      _ = ∑ y ∈ B, d y * m A y := by
        apply Finset.sum_congr rfl
        intro y _
        simp only [G.adj_comm _ y, ← Finset.sum_filter, hweight]
  constructor
  · have hm (T : Finset V) (z : V) : m T z = (T.filter fun x => G.Adj x z).card := rfl
    have hd (x : V) : d x = (G.neighborSet x).ncard := rfl
    simpa only [← hm, ← hd, hsym, hlinear, hedge, Nat.add_assoc] using hbound
  · intro z
    have hrow (x : V) : m B x + (if G.Adj x z then m B z else 0) ≤ B.card := by
      by_cases hx : G.Adj x z
      · have hd : Disjoint (B.filter fun y => G.Adj y x) (B.filter fun y => G.Adj y z) := by
          rw [Finset.disjoint_left]
          intro y hyx hyz
          exact not_adj_of_cliqueFree_three htf ((Finset.mem_filter.mp hyx).2) hx
            ((Finset.mem_filter.mp hyz).2)
        rw [if_pos hx]
        change (B.filter fun y => G.Adj y x).card + (B.filter fun y => G.Adj y z).card ≤ B.card
        rw [← Finset.card_union_of_disjoint hd]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      · simpa only [if_neg hx, add_zero, m] using Finset.card_filter_le B (fun y => G.Adj y x)
    calc
      m A z * m B z + (∑ x ∈ A, m B x) =
          ∑ x ∈ A, (m B x + if G.Adj x z then m B z else 0) := by
        rw [Nat.add_comm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ ∑ _x ∈ A, B.card := Finset.sum_le_sum (fun x _ => hrow x)
      _ = A.card * B.card := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
