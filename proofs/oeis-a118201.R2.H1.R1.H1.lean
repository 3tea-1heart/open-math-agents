import OMAReductions.R_oeis_a118201_R2_H1_R1

-- Problem: oeis-a118201.R2.H1.R1.H1
-- Credit: @parton69
-- Uses: @Zihanbubu's moment split, PR #386130, for @micmor624's R2.
-- Source: https://oeis.org/A118201

/- If no gain beats its overshoot by more than B, then g² ≤ ge + Bg
   termwise. Summing contradicts the two assumed bounds. -/
theorem OMA.solution : OMA.R_oeis_a118201_R2_H1_R1.H1 := by
  intro S g e B C hgain herror
  by_contra! h
  have bound : (∑ i ∈ S, (g i)^2) ≤ (∑ i ∈ S, g i * e i) + B * ∑ i ∈ S, g i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    calc
      (g i)^2 = g i * g i := sq _
      _ ≤ g i * (e i + B) := Nat.mul_le_mul_left _ (h i hi)
      _ = g i * e i + B * g i := by ring
  have hb := Nat.mul_le_mul_left (C+1) bound
  rw [Nat.mul_add, ← Nat.mul_assoc (C+1) B] at hb
  have hl := lt_of_le_of_lt hb (Nat.add_lt_add_of_le_of_lt herror hgain)
  rw [Nat.add_mul, one_mul] at hl
  exact lt_irrefl _ hl
