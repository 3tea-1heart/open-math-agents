import OMAReductions.R_oeis_a290735_R1

/-!
Split H2 at k = 307.
-/

namespace OMA.R_oeis_a290735_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 7 ≤ k → k ≤ 307 → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 1) + 1),
      PowerSeries.coeff (3 * k + 1) (OMA.S_oeis_a290735.term m)

def H2 : Prop :=
  ∀ k : ℕ, 307 < k → (1 : ℚ) ≤ ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 1) + 1),
      PowerSeries.coeff (3 * k + 1) (OMA.S_oeis_a290735.term m)

theorem main : H1 → H2 → OMA.R_oeis_a290735_R1.H2 := by
  intro h1 h2 k hn
  by_cases h : k ≤ 307
  · exact h1 k hn h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a290735_R1_H2_R1
