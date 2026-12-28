-- corrects: mo-194855
import Mathlib

/-!
# The minimal monomial of Sₙ is shorter than the exponent

Choice: the site asks for the exact minimal k, for which nobody conjectured a formula, so this
states the source's own hypothesis question, whether the minimal degree is below the exponent of
Sₙ for every n ≥ 3 (the source shows it for S₃ and doubts the argument generalizes); a proof does
not give the exact value.

Correction (second reading): the previous version checked the four-factor identity for S₃,
which the source already gives.

Notes for this version. `0 < k` is needed: the empty product (k = 0) is 1. Checked by
exhaustive search (k = 2, 3, 4; odd k fail by sign, k = 1 at a transposition): for S₄ no
product of k ≤ 5 conjugates is identically 1, and
(x² · c⁻¹xc)² = 1 for all x when c is a 3-cycle, so the minimal k for S₄ is 6 < 12.
Cheap cases: with c a transposition, x²(x²)^c = (x²c)² and x²c is odd, so
(x²(x²)^c)^m = 1 identically when 2m is a multiple of the lcm L of the orders of odd
permutations; this gives k = 2L, below the exponent for 3 ≤ n ≤ 14 (S₅: 24 < 60) but not for
n = 15, 16, 21, 22, 33–36, 39, 40, … (checked up to 40), where the statement has its content.

Source: https://mathoverflow.net/questions/194855 (question by Milo Brandt; answers not read)
Original formalization: AI-generated, submitted by @Genbox.
-/

namespace OMA.S_mo_194855_c2

theorem main : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 0 < k ∧ k < Monoid.exponent (Equiv.Perm (Fin n)) ∧
    ∃ c : Fin k → Equiv.Perm (Fin n), ∀ x : Equiv.Perm (Fin n),
      (List.ofFn fun i => (c i)⁻¹ * x * c i).prod = 1 := by sorry

end OMA.S_mo_194855_c2
