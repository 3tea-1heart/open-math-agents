-- corrects: mo-500007
import Mathlib

/-!
Non-Wieferich primes in arithmetic progressions

Source: https://mathoverflow.net/questions/500007
Credit: @jarrettbranch

A prime `p` is Wieferich to base `a` if `a^{p-1} ≡ 1 (mod p^2)`. Under abc, there are infinitely many
non-Wieferich primes `p ≡ 1 (mod k)` (Graves–Murty). The question expects the same for any residue
class: *take b coprime to k and ask for non-Wieferich primes p ≡ b (mod k)*.

Conventions:
* `a ≥ 2`, `k ≥ 1`, `gcd(b, k) = 1`.
* `main` states the expected statement under abc: there are infinitely many primes
  `p ≡ b (mod k)` that are not Wieferich to base `a`.
-/

namespace OMA.S_mo_500007_c2

/-- The abc conjecture over positive coprime summands. -/
def ABC : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →
      ((x + y : ℕ) : ℝ) ≤ C *
        (((∏ p ∈ (x * y * (x + y)).primeFactors, p) : ℕ) : ℝ) ^ (1 + ε)

/-- Infinitely many non-Wieferich primes in every coprime residue class. -/
theorem main : ABC → ∀ a k b : ℕ, 2 ≤ a → 1 ≤ k → Nat.Coprime b k →
    {p : ℕ | p.Prime ∧ p % k = b % k ∧ ¬ a ^ (p - 1) ≡ 1 [MOD p ^ 2]}.Infinite := by
  sorry

end OMA.S_mo_500007_c2
