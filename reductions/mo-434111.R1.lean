import OMAStatements.S_mo_434111

/-!
# Even-Parity Composite Exclusion at Odd Indices `3 ≤ k` for Sums of First Primes (mo-434111)

Because `p_0 = 2` is even while every prime `p_i` (`1 ≤ i`) is odd and `≥ 3`, `s 1 = 2` is prime
while for every odd `3 ≤ k`, `s k` is even and `4 ≤ s k`, hence `¬ Nat.Prime (s k)`.
-/

namespace OMA.R_mo_434111_R1

open OMA.S_mo_434111

/-- Primality of `s 1 = 2` and unconditional non-primality `¬ Nat.Prime (s k)` for all odd `3 ≤ k`. -/
def H1 : Prop :=
  Nat.Prime (s 1) ∧ ∀ k : ℕ, 3 ≤ k → Odd k → ¬ Nat.Prime (s k)

/-- Asymptotic `piSigma n ~ n / (2 ln n)` equipped with odd-index composite vanishing `H1`. -/
def H2 : Prop :=
  Nat.Prime (s 1) →
  (∀ k : ℕ, 3 ≤ k → Odd k → ¬ Nat.Prime (s k)) →
  Asymptotics.IsEquivalent Filter.atTop
    (fun n : ℕ => (piSigma n : ℝ))
    (fun n : ℕ => (n : ℝ) / (2 * Real.log (n : ℝ)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_434111.main := by
  rintro ⟨hs1, hodd⟩ h2
  exact h2 hs1 hodd

end OMA.R_mo_434111_R1
