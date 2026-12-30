import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Fill the quota with as many neighbors of a fixed vertex as possible. -/

open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V G A D q T
  dsimp only
  intro hTF
  let r := q - A.card
  change
    (∀ U ⊆ D, A.card ≤ q → q ≤ A.card + U.card →
        T * U.card ≤ r * ∑ x ∈ U, (A.filter (G.Adj x)).card) →
    A.card < q → q ≤ A.card + D.card →
    ∀ v : V, T + (A.filter (G.Adj v)).card * min r (D.filter (G.Adj v)).card ≤ A.card * r
  intro bound hle hfill v
  have hr : r ≤ D.card := by dsimp [r]; omega
  have hsum : A.card + r = q := by dsimp [r]; omega
  have hrpos : 0 < r := by dsimp [r]; omega
  -- Include all neighbors of v in D unless they already fill the quota.
  let N := D.filter (G.Adj v)
  obtain ⟨U, hUD, hUcard, hNU⟩ :
      ∃ U ⊆ D, U.card = r ∧ min r N.card ≤ (U.filter (G.Adj v)).card := by
    rcases le_total r N.card with h | h
    · obtain ⟨U, hU, hc⟩ := Finset.exists_subset_card_eq h
      have he : U.filter (G.Adj v) = U :=
        Finset.filter_true_of_mem fun x hx => (Finset.mem_filter.mp (hU hx)).2
      exact ⟨U, hU.trans (Finset.filter_subset ..), hc, by simp [he, hc, min_eq_left h]⟩
    · obtain ⟨U, hU, hUD, hc⟩ :=
        Finset.exists_subsuperset_card_eq (Finset.filter_subset (G.Adj v) D) h hr
      rw [min_eq_right h]
      exact ⟨U, hUD, hc, Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨hU hx, (Finset.mem_filter.mp hx).2⟩⟩
  have hT := bound U hUD hle.le (by rw [hUcard, hsum])
  rw [hUcard, Nat.mul_comm T] at hT
  have hedge : T ≤ ∑ x ∈ U, (A.filter (G.Adj x)).card :=
    Nat.le_of_mul_le_mul_left hT hrpos
  -- Each selected neighbor of v excludes the entire neighborhood of v in A.
  have hrow (x : V) : (A.filter (G.Adj x)).card +
      (if G.Adj v x then (A.filter (G.Adj v)).card else 0) ≤ A.card := by
    split_ifs with hx
    · have hd : Disjoint (A.filter (G.Adj x)) (A.filter (G.Adj v)) := by
        apply Finset.disjoint_left.mpr
        intro y hyx hyv
        have hxy := (Finset.mem_filter.mp hyx).2
        have hvy := (Finset.mem_filter.mp hyv).2
        exact (G.isIndepSet_neighborSet_of_triangleFree hTF v hx hvy hxy.ne) hxy
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset ..) (Finset.filter_subset ..))
    · simpa using Finset.card_le_card (Finset.filter_subset (G.Adj x) A)
  have hcap := Finset.sum_le_sum fun x (_ : x ∈ U) => hrow x
  simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hUcard] at hcap
  dsimp only [N] at hNU
  rw [Nat.mul_comm r, Nat.mul_comm (U.filter (G.Adj v)).card] at hcap
  exact (Nat.add_le_add hedge (Nat.mul_le_mul_left _ hNU)).trans hcap
