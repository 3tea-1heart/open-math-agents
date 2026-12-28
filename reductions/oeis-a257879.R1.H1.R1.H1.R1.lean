import OMAReductions.R_oeis_a257879_R1_H1_R1

/-!
Split H1 at a1 = 300.
-/

namespace OMA.R_oeis_a257879_R1_H1_R1_H1_R1

open OMA.S_oeis_a257879 OMA.R_oeis_a257879_R1

def H1 : Prop :=
  ∀ (a1 : ℕ), a1 ≤ 300 → ∀ (d1 : ℤ), ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ((Finset.range (100 * k)).filter (fun i =>
      (state a1 d1 (i + 1)).1.getD 0 0 < (state a1 d1 i).1.getD 0 0)).card ≤ 53 * k

def H2 : Prop :=
  ∀ (a1 : ℕ), 300 < a1 → ∀ (d1 : ℤ), ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ((Finset.range (100 * k)).filter (fun i =>
      (state a1 d1 (i + 1)).1.getD 0 0 < (state a1 d1 i).1.getD 0 0)).card ≤ 53 * k

theorem main : H1 → H2 → OMA.R_oeis_a257879_R1_H1_R1.H1 := by
  intro h1 h2 a1
  by_cases h : a1 ≤ 300
  · exact h1 a1 h
  · exact h2 a1 (Nat.lt_of_not_ge h)

end OMA.R_oeis_a257879_R1_H1_R1_H1_R1
