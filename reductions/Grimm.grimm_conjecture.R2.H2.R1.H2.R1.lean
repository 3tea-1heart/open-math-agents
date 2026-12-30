import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n k : ℕ), n ≤ 300 → ∀ (T : Finset (Fin k)), 8 ≤ n → 4 ≤ k →
    (∀ i : Fin k, (n + i.val).Composite) → 4 ≤ T.card →
    (∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k) →
    (∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) →
    (∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val) ∧
      n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card + 1 ≠ T.card

def H2 : Prop :=
  ∀ (n k : ℕ), 300 < n → ∀ (T : Finset (Fin k)), 8 ≤ n → 4 ≤ k →
    (∀ i : Fin k, (n + i.val).Composite) → 4 ≤ T.card →
    (∀ p ∈ T.biUnion (fun i => (n + i.val).primeFactors), p < k) →
    (∀ i ∈ T, ∀ p ∈ (n + i.val).primeFactors,
      ∃ j ∈ T.erase i, p ∣ Nat.dist i.val j.val) →
    (∃ i ∈ T, n + i.val ∣ (T.erase i).lcm (fun j => Nat.dist i.val j.val) ∧
      n + i.val ≤ (T.erase i).lcm (fun j => Nat.dist i.val j.val)) →
    (T.biUnion (fun i => (n + i.val).primeFactors)).card + 1 ≠ T.card

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases h : n ≤ 300
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h)

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H2_R1
