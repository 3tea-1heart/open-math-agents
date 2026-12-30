import OMAReductions.R_oeis_a094870_R1_H2_R1_H1_R1

-- Step oeis-a094870.R1.H2.R1.H1.R1.H1
-- Source: https://oeis.org/A094870 and the displacement reduction of @Zihanbubu
-- Credit: @Falcury

open Finset

/-- The earliest of k positions with output above m pays at least k.
Iterating gives the sharp triangular bound, attained for g constant m+1
on the final k positions. -/
private lemma overflow_cost (g : ℕ → ℕ) (m : ℕ) (S : Finset ℕ)
    (h : ∀ j ∈ S, j < m ∧ m < g j) :
    S.card * (S.card + 1) ≤ 2 * ∑ j ∈ S, (g j - (j+1)) := by
  induction S using Finset.induction_on_min with
  | empty => simp
  | insert a S hmin ih =>
    have ha := h a (mem_insert_self _ _)
    have ht (j) (hj : j ∈ S) := h j (mem_insert_of_mem hj)
    have hn : a ∉ S := fun hmem => lt_irrefl a (hmin a hmem)
    have sub : S ⊆ Ico (a+1) m := fun j hj =>
      mem_Ico.mpr ⟨hmin j hj, (ht j hj).1⟩
    have hc := card_le_card sub
    rw [Nat.card_Ico] at hc
    have charge : S.card + 1 ≤ g a - (a+1) := by omega
    rw [card_insert_of_notMem hn, sum_insert hn]
    nlinarith [ih ht]

theorem OMA.solution : OMA.R_oeis_a094870_R1_H2_R1_H1_R1.H1 := by
  intro g m
  let S := (range m).filter fun j => m < g j
  have h := overflow_cost g m S fun j hj =>
    ⟨mem_range.mp (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
  have hle : (∑ j ∈ S, (g j - (j+1))) ≤ ∑ j ∈ range m, (g j - (j+1)) :=
    sum_le_sum_of_subset (filter_subset _ _)
  change S.card ^ 2 ≤ _
  nlinarith
