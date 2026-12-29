import OMAReductions.R_oeis_a110700_R1

namespace OMA.R_oeis_a110700_R1_H1_R1

open scoped Classical

/-- Initial Hamming weight `n = 25` (`24 < n ≤ 25`): `2^27 - 1 - 2^1 - 2^16 = 134152189 ∈ C₂` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 24 < n → n ≤ 25 →
    let C₂ := ((Finset.range (n + 2)).powersetCard 2).image
      (fun holes ↦ 2 ^ (n + 2) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    let C₃ := ((Finset.range (n + 3)).powersetCard 3).image
      (fun holes ↦ 2 ^ (n + 3) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    (∀ q ∈ C₂, ¬ q.Prime) →
    n * n.sqrt ≤ (C₃.filter (fun q ↦ 64 ≤ q ∧ q < (2 * q.minFac) ^ 2)).card

/-- Remaining Hamming weights `25 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 25 < n →
    let C₂ := ((Finset.range (n + 2)).powersetCard 2).image
      (fun holes ↦ 2 ^ (n + 2) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    let C₃ := ((Finset.range (n + 3)).powersetCard 3).image
      (fun holes ↦ 2 ^ (n + 3) - 1 - ∑ j ∈ holes, (2 : ℕ) ^ j)
    (∀ q ∈ C₂, ¬ q.Prime) →
    n * n.sqrt ≤ (C₃.filter (fun q ↦ 64 ≤ q ∧ q < (2 * q.minFac) ^ 2)).card

theorem main : H1 → H2 → OMA.R_oeis_a110700_R1.H1 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 25
  · exact h1 n hgt hle
  · exact h2 n (by omega)

end OMA.R_oeis_a110700_R1_H1_R1
