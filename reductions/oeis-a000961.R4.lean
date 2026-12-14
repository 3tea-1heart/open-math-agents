import OMAStatements.S_oeis_a000961

/-!
# Reduce oeis-a000961 by discharging m = 1 and separating prime powers from even and odd composites

Discharges the base case `m = 1` unconditionally, and splits `m ≥ 2` into the forward congruence
for prime powers (`H1`) and the failure of the congruence for even (`H2`) and odd (`H3`)
composite integers with at least two distinct prime factors.
-/

namespace OMA.R_oeis_a000961_R4

open OMA.S_oeis_a000961

/-- Forward direction: every prime power satisfies the totient power-sum congruence. -/
def H1 : Prop :=
  ∀ m : ℕ, IsPrimePow m →
    (∑ k ∈ Finset.range m, k ^ Nat.totient m) % m = Nat.totient m % m

/-- Reverse direction for even integers with at least two distinct prime factors. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Even m → ¬ IsPrimePow m →
    (∑ k ∈ Finset.range m, k ^ Nat.totient m) % m ≠ Nat.totient m % m

/-- Reverse direction for odd integers with at least two distinct prime factors. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → Odd m → ¬ IsPrimePow m →
    (∑ k ∈ Finset.range m, k ^ Nat.totient m) % m ≠ Nat.totient m % m

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a000961.main := by
  intro h1 h2 h3 m hm
  by_cases hm1 : m = 1
  · subst hm1
    simp [InA000961]
  · have hm2 : 2 ≤ m := by omega
    constructor
    · rintro (rfl | hpp)
      · exact absurd rfl hm1
      · exact h1 m hpp
    · intro hcong
      by_cases hpp : IsPrimePow m
      · exact Or.inr hpp
      · rcases Nat.even_or_odd m with hev | hodd
        · exact absurd hcong (h2 m hm2 hev hpp)
        · exact absurd hcong (h3 m hm2 hodd hpp)

end OMA.R_oeis_a000961_R4
