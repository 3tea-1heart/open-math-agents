import OMAReductions.R_oeis_a400000_R1_H2_R1

/-!
Split H2 at a 0 = 300.
-/

namespace OMA.R_oeis_a400000_R1_H2_R1_H2_R1

open Filter Classical

def H1 : Prop :=
  ∀ a : ℕ → ℕ, a 0 ≤ 300 → (∀ n : ℕ, IsLeast
      {h : ℕ | ((Finset.range n).filter (fun i =>
        ∀ j : ℕ, i < j → j < n →
          (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
            (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ h}
      (a n)) →
    (∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n) →
    ∀ m : ℕ, ∃ Φ : ℕ → ℕ, ∀ k : ℕ,
      2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k

def H2 : Prop :=
  ∀ a : ℕ → ℕ, 300 < a 0 → (∀ n : ℕ, IsLeast
      {h : ℕ | ((Finset.range n).filter (fun i =>
        ∀ j : ℕ, i < j → j < n →
          (a j : ℤ) * ((n : ℤ) - (i : ℤ)) ≤
            (a i : ℤ) * ((n : ℤ) - (j : ℤ)) + (h : ℤ) * ((j : ℤ) - (i : ℤ)))).card ≤ h}
      (a n)) →
    (∀ᶠ n : ℕ in Filter.atTop, (∑ k ∈ Finset.range n, a k : ℕ) ≤ 4 * n) →
    ∀ m : ℕ, ∃ Φ : ℕ → ℕ, ∀ k : ℕ,
      2 * (m + 1) * a k + Φ (k + 1) ≤ (6 * (m + 1) + 1) + Φ k

theorem main : H1 → H2 → OMA.R_oeis_a400000_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a 0 ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a400000_R1_H2_R1_H2_R1
