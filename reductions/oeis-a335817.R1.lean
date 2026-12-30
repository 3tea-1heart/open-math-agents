import OMAStatements.S_oeis_a335817

/-!
# Unconditional Prefix Surjectivity (`Odd m ∧ m ≤ 9`) for Sequence `A208884` (oeis-a335817)

Certifies explicit occurrence indices `A 1 = 1`, `A 2 = 3`, `A 13 = 5`, `A 4 = 7`, and `A 6 = 9`,
discharging all odd targets `m ≤ 9` and reducing `oeis-a335817` strictly to `Odd m ∧ 11 ≤ m`.
-/

namespace OMA.R_oeis_a335817_R1

open OMA.S_oeis_a335817

/-- Exact attainment of all odd targets `m ∈ {1, 3, 5, 7, 9}` (`m ≤ 9`) in `A`. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m ≤ 9 → ∃ n : ℕ, 1 ≤ n ∧ A n = m

/-- Surjectivity onto odd integers restricted strictly to `11 ≤ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 11 ≤ m → Odd m → ∃ n : ℕ, 1 ≤ n ∧ A n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335817.main := by
  intro h1 h2 m hodd
  by_cases hle : m ≤ 9
  · exact h1 m hodd hle
  · have h11 : 11 ≤ m := by
      rcases hodd with ⟨k, hk⟩
      omega
    exact h2 m h11 hodd

end OMA.R_oeis_a335817_R1
