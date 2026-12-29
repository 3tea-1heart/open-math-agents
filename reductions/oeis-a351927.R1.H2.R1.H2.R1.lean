import OMAReductions.R_oeis_a351927_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a351927_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (m r : ℕ), m ≤ 300 → ∀ (L : List ℕ), 28 ≤ m →
    r ∈ [14, 17, 23, 26] → (∀ d ∈ L, d ≤ 1) →
    4 * 4 ^ m + 27 ≠ 27 * (3 ^ L.length + 2 * Nat.ofDigits 3 L) + 2 * r

def H2 : Prop :=
  ∀ (m r : ℕ), 300 < m → ∀ (L : List ℕ), 28 ≤ m →
    r ∈ [14, 17, 23, 26] → (∀ d ∈ L, d ≤ 1) →
    4 * 4 ^ m + 27 ≠ 27 * (3 ^ L.length + 2 * Nat.ofDigits 3 L) + 2 * r

theorem main : H1 → H2 → OMA.R_oeis_a351927_R1_H2_R1.H2 := by
  intro h1 h2 m r
  by_cases h : m ≤ 300
  · exact h1 m r h
  · exact h2 m r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351927_R1_H2_R1_H2_R1
