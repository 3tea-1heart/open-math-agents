import OMAReductions.R_oeis_a366724_R1_H2_R1

/-!
Bisect H1 at v = 150.
-/

namespace OMA.R_oeis_a366724_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ v x d : ℕ, v ≤ 150 → 2 ≤ v → 1 ≤ d → ¬ ∀ i ≤ v + 1, ∃ k o : ℕ, 2 ≤ k ∧
    24 * ((x + i * d + 1 : ℕ) : ℤ) =
      ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) + 24 * (o : ℤ) ∧
    ((o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k))

def H2 : Prop :=
  ∀ v x d : ℕ, 150 < v → v ≤ 300 → 2 ≤ v → 1 ≤ d → ¬ ∀ i ≤ v + 1, ∃ k o : ℕ, 2 ≤ k ∧
    24 * ((x + i * d + 1 : ℕ) : ℤ) =
      ((k : ℤ) - 1) * ((k : ℤ) ^ 3 + 3 * (k : ℤ) ^ 2 - 10 * k + 72) + 24 * (o : ℤ) ∧
    ((o = 0 ∧ v = k) ∨
      (∃ j r w : ℕ, 1 ≤ j ∧ j < k ∧ r < j ∧ j + w ≤ k ∧
        o = 1 + (∑ s ∈ Finset.range j, s * (k + 1 - s)) + r * (k + 1 - j) + w ∧ v = j + w) ∨
      ((o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 1 ∨
        o = (∑ s ∈ Finset.range k, s * (k + 1 - s)) + 2) ∧ v = k))

theorem main : H1 → H2 → OMA.R_oeis_a366724_R1_H2_R1.H1 := by
  intro h1 h2 v x d hhi
  by_cases h : v ≤ 150
  · exact h1 v x d h
  · exact h2 v x d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a366724_R1_H2_R1_H1_R1
