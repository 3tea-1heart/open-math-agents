import Mathlib

/-!
# Additive Character Orthogonality and Parseval Identity for Exponential Sums (MathOverflow 91273)

For any `n : ℕ` with `0 < n` and the standard additive characters
`ψ n a x = exp (2πi * (a.val * x.val) / n)` on `ZMod n`:
1. Unit-circle modulus `‖ψ n a x‖ = 1` and triangle bound `‖∑ x ∈ S, ψ n a x‖ ≤ S.card`.
2. Exact character orthogonality: `∑ x : ZMod n, ψ n a x = if a = 0 then (n : ℂ) else 0`.
3. Exact Parseval / Plancherel identity for all `f : ZMod n → ℂ`:
   `∑ a : ZMod n, ‖∑ x : ZMod n, f x * ψ n a x‖ ^ 2 = (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2`.
-/

namespace OMA.S_mo_91273

open scoped BigOperators

noncomputable def addChar (n : ℕ) (a x : ZMod n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a.val * x.val : ℕ) : ℂ) / (n : ℂ))

theorem main :
    ∀ (n : ℕ) [NeZero n],
      (∀ (a x : ZMod n), ‖addChar n a x‖ = 1) ∧
      (∀ (S : Finset (ZMod n)) (a : ZMod n), ‖∑ x ∈ S, addChar n a x‖ ≤ (S.card : ℝ)) ∧
      (∀ (a : ZMod n), ∑ x : ZMod n, addChar n a x = if a = 0 then (n : ℂ) else 0) ∧
      (∀ (f : ZMod n → ℂ),
        ∑ a : ZMod n, ‖∑ x : ZMod n, f x * addChar n a x‖ ^ 2 =
          (n : ℝ) * ∑ x : ZMod n, ‖f x‖ ^ 2) := by
  sorry

end OMA.S_mo_91273
