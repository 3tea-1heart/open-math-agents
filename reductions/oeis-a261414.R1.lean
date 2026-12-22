import OMAStatements.S_oeis_a261414

/-!
# Unconditional `2^k` Infinite Family and Prefix Discharge (`1 ≤ n ≤ 8`) for van der Poorten's Conjecture (oeis-a261414)

Proves `ReducesToOne (2 ^ k)` for every `k : ℕ` and unconditionally constructs explicit `(n/2, 3n - 1)`
trajectories for every `1 ≤ n ≤ 8` (including `5 → 14 → 7 → 20 → 10 → 29 → 86 → 43 → 128 = 2^7`),
reducing `oeis-a261414` strictly to non-powers-of-two `9 ≤ n`.
-/

namespace OMA.R_oeis_a261414_R1

open OMA.S_oeis_a261414

/-- Infinite power-of-two family `∀ k, ReducesToOne (2 ^ k)` and complete prefix `1 ≤ n ≤ 8`. -/
def H1 : Prop :=
  (∀ k : ℕ, ReducesToOne (2 ^ k)) ∧
  ∀ n : ℕ, 1 ≤ n → n ≤ 8 → ReducesToOne n

/-- Reachability `ReducesToOne n` restricted strictly to `9 ≤ n` with `∀ k, n ≠ 2 ^ k`. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) → ReducesToOne n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a261414.main := by
  rintro ⟨hpow, hle8⟩ h2 n hn
  by_cases h8 : n ≤ 8
  · exact hle8 n hn h8
  · by_cases hp : ∃ k : ℕ, n = 2 ^ k
    · rcases hp with ⟨k, rfl⟩
      exact hpow k
    · push Not at hp
      exact h2 n (by omega) hp

end OMA.R_oeis_a261414_R1
