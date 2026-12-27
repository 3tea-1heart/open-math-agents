import OMAReductions.R_oeis_a392283_R1

/-!
Split H2 at m = 309.
-/

namespace OMA.R_oeis_a392283_R1_H2_R1

open OMA.S_oeis_a392283

def H1 : Prop :=
  ∀ m : ℕ, 9 < m → m ≤ 309 → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → m.totient ∣ m + 3 → satisfiesA039777 m

def H2 : Prop :=
  ∀ m : ℕ, 309 < m → 3 ≤ m.primeFactors.card → Odd m →
    2 * m.totient ≤ m + 3 → m.totient ∣ m + 3 → satisfiesA039777 m

theorem main : H1 → H2 → OMA.R_oeis_a392283_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 309
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a392283_R1_H2_R1
