-- corrects: mse-1697145
import Mathlib

/-!
# Finiteness of primes in sequences k · a^n + 1

Source: https://math.stackexchange.com/questions/1697145
Formalization: AI-generated, corrected version.
Credit: @Genbox (original statement); corrected version compiled and checked by @EternalNeww.

For a fixed odd natural number `k` and base `a ≥ 2`, consider the sequence `k · a^n + 1`.
The author conjectures that for every odd `k`, the sequence contains at most finitely many primes.

The statement on main only proves that a specific Selfridge arithmetic progression consists of
base-2 Sierpiński numbers (infinitely many `k` with no primes), a known result of Sierpiński.
-/

namespace OMA.S_mse_1697145_c2

theorem main : ∀ a : ℕ, 2 ≤ a → ∀ k : ℕ, Odd k →
    Set.Finite {n : ℕ | (k * a ^ n + 1).Prime} := by
  sorry

end OMA.S_mse_1697145_c2
