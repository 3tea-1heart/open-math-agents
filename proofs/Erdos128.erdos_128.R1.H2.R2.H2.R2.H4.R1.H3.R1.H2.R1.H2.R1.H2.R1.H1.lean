import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-! Count common nonneighbors with exact contributions from equal and adjacent pairs. -/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (not_adj_of_cliqueFree_three)

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _
  dsimp only
  intro htf hpair A B
  let n := Fintype.card V
  let k := n / 2 + 1
  let d (x : V) := (G.neighborSet x).ncard
  let m (x z : V) : ℕ := if ¬ G.Adj x z then 1 else 0
  let common (x y : V) := ∑ z, m x z * m y z
  change A.card * B.card * k + (∑ x ∈ A ∩ B, (n - d x)) +
      (∑ x ∈ A, ∑ y ∈ B.filter (G.Adj x), (n - d x - d y)) ≤
      (∑ z, (A.filter fun x => ¬ G.Adj x z).card * (B.filter fun y => ¬ G.Adj y z).card) +
      ((A ∩ B).card + ∑ x ∈ A, (B.filter (G.Adj x)).card) * k

  -- A pair contributes once for each vertex outside both neighborhoods.
  have hcommon (x y : V) :
      common x y = n - (G.neighborSet x ∪ G.neighborSet y).ncard := by
    let S := G.neighborSet x ∪ G.neighborSet y
    classical
    calc
      common x y = ∑ z : V, if z ∈ Sᶜ then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hx : G.Adj x z <;> by_cases hy : G.Adj y z <;>
          simp [m, S, SimpleGraph.mem_neighborSet, hx, hy]
      _ = (Sᶜ).ncard := by
        rw [← Finset.card_filter, Set.ncard_eq_toFinset_card']
        congr 1
        ext z
        simp
      _ = _ := by rw [Set.ncard_compl, Nat.card_eq_fintype_card]

  have hdiagonal (f : V → ℕ) :
      (∑ x ∈ A, ∑ y ∈ B, if y = x then f x else 0) = ∑ x ∈ A ∩ B, f x := by
    rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    simp

  have hcount :
      (∑ x ∈ A, ∑ y ∈ B, common x y) =
        ∑ z, (A.filter fun x => ¬ G.Adj x z).card *
        (B.filter fun y => ¬ G.Adj y z).card := by
    calc
      _ = ∑ x ∈ A, ∑ z, ∑ y ∈ B, m x z * m y z := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ z, ∑ x ∈ A, ∑ y ∈ B, m x z * m y z := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro z _
        simp only [Finset.card_filter, ← Finset.mul_sum, ← Finset.sum_mul, m]

  -- Endpoints of an edge cannot share a neighbor in a triangle-free graph.
  have hedge (x y : V) (hxy : G.Adj x y) : common x y = n - d x - d y := by
    have hd : Disjoint (G.neighborSet x) (G.neighborSet y) := by
      rw [Set.disjoint_left]
      intro z hx hy
      exact not_adj_of_cliqueFree_three htf hxy hy hx
    rw [hcommon, Set.ncard_union_eq hd, ← Nat.sub_sub]

  have hbound :
      (∑ x ∈ A, ∑ y ∈ B, (k + (if y = x then n - d x else 0) +
        (if G.Adj x y then n - d x - d y else 0))) ≤
      ∑ x ∈ A, ∑ y ∈ B, (common x y + (if y = x then k else 0) +
        (if G.Adj x y then k else 0)) := by
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    by_cases heq : y = x
    · subst y
      rw [hcommon]
      simpa [Set.union_self, d] using (Nat.add_comm k (n - d x)).le
    · by_cases hxy : G.Adj x y
      · simpa [heq, hxy, hedge x y hxy] using (Nat.add_comm k (n - d x - d y)).le
      · have h := hpair x y hxy
        rw [hcommon]
        simp only [heq, hxy, if_false, add_zero]
        dsimp only [k]
        omega
  -- The sum of the constant contribution k on edges is their count times k.
  have hedgeCount : (∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then k else 0) =
      (∑ x ∈ A, (B.filter (G.Adj x)).card) * k := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  simp only [Finset.sum_add_distrib, hdiagonal, hcount, hedgeCount, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id] at hbound
  simpa only [Finset.sum_filter, Nat.mul_assoc, Nat.add_mul, Nat.add_assoc] using hbound
