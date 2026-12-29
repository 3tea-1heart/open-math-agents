import Mathlib.Init

namespace OMA.S_mo_186687

/-- Characterization of the prime-to-`p` kernel `K` in the finite cyclic prototype `ℤ / (p^a * m) ℤ`
    (with `p` coprime to `m`, `m > 0`):
    an element `x : Nat` maps to `0 mod d` under every homomorphism `ℤ / (p^a * m) ℤ → ℤ / d ℤ`
    to a finite cyclic group of order `d > 0` coprime to `p` (i.e., `∀ d > 0, gcd p d = 1 → d ∣ p^a * m → d ∣ x`)
    **if and only if** `m ∣ x`.
    Thus the prime-to-`p` quotient `(ℤ / (p^a * m) ℤ)^{(p)}` is canonically `ℤ / m ℤ`. -/
theorem main :
    ∀ (p a m x : Nat),
      0 < m →
      Nat.gcd p m = 1 →
      ((∀ d : Nat, 0 < d → Nat.gcd p d = 1 → d ∣ p ^ a * m → d ∣ x) ↔ m ∣ x) ∧
      (∀ d : Nat, 0 < d → Nat.gcd p d = 1 → d ∣ p ^ a * m → d ∣ m) := by
  sorry

end OMA.S_mo_186687
