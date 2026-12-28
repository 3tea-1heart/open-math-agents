import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1


/-! Expand the complement counts and account for the degrees on exceptional pairs. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro htf A B hbound
  let n := Fintype.card V
  let d (x : V) := (G.neighborSet x).ncard
  let a (z : V) := (A.filter fun x => G.Adj x z).card
  let b (z : V) := (B.filter fun y => G.Adj y z).card
  let a' (z : V) := (A.filter fun x => ¬ G.Adj x z).card
  let b' (z : V) := (B.filter fun y => ¬ G.Adj y z).card
  let edges (x : V) := B.filter (G.Adj x)

  -- Count all pairs of vertices in A and B at each z.
  have hsplit (z : V) :
      a' z * b' z + (a z * B.card + A.card * b z) =
        A.card * B.card + a z * b z := by
    have ha : a z + a' z = A.card := card_filter_add_card_filter_not _
    have hb : b z + b' z = B.card := card_filter_add_card_filter_not _
    rw [← ha, ← hb]
    ring
  have hcounts :
      (∑ z, a' z * b' z) + (∑ z, (a z * B.card + A.card * b z)) =
        n * (A.card * B.card) + ∑ z, a z * b z := by
    simp only [← Finset.sum_add_distrib,
      ← show (∑ _z : V, A.card * B.card) = n * (A.card * B.card) by
        simp [n]]
    exact Finset.sum_congr rfl fun z _ => hsplit z

  -- The neighborhoods of an adjacent pair are disjoint.
  have hdegree (x y : V) (hxy : G.Adj x y) : d x + d y ≤ n := by
    have hd : Disjoint (G.neighborSet x) (G.neighborSet y) := by
      rw [Set.disjoint_left]
      intro z hx hy
      exact not_adj_of_cliqueFree_three htf hxy hy hx
    rw [← Set.ncard_union_eq hd]
    simpa [n] using
      (Set.ncard_le_ncard (Set.subset_univ (G.neighborSet x ∪ G.neighborSet y)))

  have hdiag :
      (∑ x ∈ A ∩ B, (n - d x)) + (∑ x ∈ A ∩ B, d x) =
        n * (A ∩ B).card := by
    rw [← Finset.sum_add_distrib, ← show (∑ _x ∈ A ∩ B, n) = n * (A ∩ B).card by simp [Nat.mul_comm n]]
    apply Finset.sum_congr rfl
    intro x _
    have hx : d x ≤ n := by
      simpa [n] using Set.ncard_le_ncard (Set.subset_univ (G.neighborSet x))
    omega

  have hedges :
      (∑ x ∈ A, ∑ y ∈ edges x, (n - d x - d y)) +
        (∑ x ∈ A, ∑ y ∈ edges x, (d x + d y)) =
        n * ∑ x ∈ A, (edges x).card := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib, ← show (∑ _y ∈ edges x, n) = n * (edges x).card by simp [Nat.mul_comm n]]
    apply Finset.sum_congr rfl
    intro y hy
    have hxy : G.Adj x y := (Finset.mem_filter.mp hy).2
    have := hdegree x y hxy
    omega

  change A.card * B.card * (n / 2 + 1) + (∑ x ∈ A ∩ B, (n - d x)) +
    (∑ x ∈ A, ∑ y ∈ edges x, (n - d x - d y)) ≤
    (∑ z, a' z * b' z) + ((A ∩ B).card + ∑ x ∈ A, (edges x).card) * (n / 2 + 1) at hbound
  change A.card * B.card * (n / 2 + 1) +
    n * ((A ∩ B).card + ∑ x ∈ A, (edges x).card) +
    (∑ z, (a z * B.card + A.card * b z)) ≤
      n * (A.card * B.card) + (∑ z, a z * b z) +
      ((A ∩ B).card + ∑ x ∈ A, (edges x).card) * (n / 2 + 1) +
      (∑ x ∈ A ∩ B, d x) + (∑ x ∈ A, ∑ y ∈ edges x, (d x + d y))
  simp only [Nat.mul_add] at hbound ⊢
  omega
