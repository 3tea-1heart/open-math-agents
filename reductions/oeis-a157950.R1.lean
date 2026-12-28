import OMAStatements.S_oeis_a157950

/-!
# Modulo-`17` Sieve (`p^8 % 17 ≠ 16`) and Small-Prime Exclusion (`13 ≤ p`) for `p^8 + 2^8` Primes (oeis-a157950)

Since `2^8 = 256 ≡ 1 (mod 17)`, `17 ∣ p^8 + 2^8` whenever `p^8 ≡ 16 (mod 17)` (eliminating `p = 3, 5, 7, 11`
and half of all invertible residue classes modulo `17`), while `p = 2` yields `512`; thus every `p ∈ S`
satisfies `Odd p ∧ 13 ≤ p ∧ p ^ 8 % 17 ≠ 16`, reducing `Set.Infinite S` to unboundedness above `13`.
-/

namespace OMA.R_oeis_a157950_R1

open OMA.S_oeis_a157950

/-- Necessary conditions `Odd p ∧ 13 ≤ p ∧ p ^ 8 % 17 ≠ 16` on every `p ∈ S` and unboundedness reduction. -/
def H1 : Prop :=
  (∀ p ∈ S, Odd p ∧ 13 ≤ p ∧ p ^ 8 % 17 ≠ 16) ∧
  ((∀ M : ℕ, 13 ≤ M → ∃ p : ℕ, M < p ∧ Odd p ∧ p ^ 8 % 17 ≠ 16 ∧ p.Prime ∧ (p ^ 8 + 2 ^ 8).Prime) →
    Set.Infinite S)

/-- Existence of arbitrarily large odd primes `p > 13` (`p ^ 8 % 17 ≠ 16`) with `(p ^ 8 + 2 ^ 8).Prime`. -/
def H2 : Prop :=
  ∀ M : ℕ, 13 ≤ M → ∃ p : ℕ, M < p ∧ Odd p ∧ p ^ 8 % 17 ≠ 16 ∧ p.Prime ∧ (p ^ 8 + 2 ^ 8).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a157950.main := by
  rintro ⟨_, hinf⟩ h2
  exact hinf h2

end OMA.R_oeis_a157950_R1
