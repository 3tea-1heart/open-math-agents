import OMAReductions.R_oeis_a334353_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a334353_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k B : ℕ, 300 < k → k ≤ 600 → 0 < k → ∃ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2)

def H2 : Prop :=
  ∀ k B : ℕ, 600 < k → 0 < k → ∃ F : ℕ → Finset ℕ,
    (∀ i, ∀ p ∈ F i, p.Prime ∧ B < p) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (∀ i : ℕ, ∀ f : ℕ → ℕ, ∃ S : Finset ℕ, S ⊆ F i ∧ ∃ u v : ℕ, 0 < v ∧
      (∏ p ∈ F i, (p+1)^(f p)) * u^k = (∏ p ∈ S, (p+1)) * v^k) ∧
    (∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((@Finset.filter ℕ (fun p => p.Prime ∧ ∀ i, p ∉ F i) (fun _ => Classical.propDecidable _) (Finset.range X)).card)^2 *
        (Nat.log 2 X)^3 ≤ X^2)

theorem main : H1 → H2 → OMA.R_oeis_a334353_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k B hlo
  by_cases h : k ≤ 600
  · exact h1 k B hlo h
  · exact h2 k B (Nat.lt_of_not_ge h)

end OMA.R_oeis_a334353_R1_H2_R1_H2_R1_H2_R1
