import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2

/-!
Split H2 at q 0 = 300.
-/

namespace OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ q : ℕ → ℕ, q 0 ≤ 300 → (q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
    15 * (q (n-1) + q (n-2)) ≤ 30 * q n + 7 * n

def H2 : Prop :=
  ∀ q : ℕ → ℕ, 300 < q 0 → (q 1 = 1 ∧ q 2 = 1 ∧ ∀ n : ℕ, 2 < n → q n =
    if 0 < q (n-1) ∧ q (n-1) < n ∧ 0 < q (n-2) ∧ q (n-2) < n then
      q (n - q (n-1)) + q (n - q (n-2)) else 0) →
    ∀ n, 10 ≤ n → (∀ j, 0 < j → j ≤ n → 0 < q j ∧ q j ≤ j) →
    15 * (q (n-1) + q (n-2)) ≤ 30 * q n + 7 * n

theorem main : H1 → H2 → OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2.H2 := by
  intro h1 h2 q
  by_cases h : q 0 ≤ 300
  · exact h1 q h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R2_H2_R1
