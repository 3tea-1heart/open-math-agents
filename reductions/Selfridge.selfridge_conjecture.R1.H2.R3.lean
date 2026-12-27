import OMAReductions.R_Selfridge_selfridge_conjecture_R1

/-!
# Split of `Selfridge.selfridge_conjecture.R1.H2` by Residue `p mod 4`

Separates `10000 < p` into `p % 4 = 1`, `p % 4 = 3`, and even `p` (`Even p`, where `2 ∣ p`
and `p > 2` prevents primality cleanly).
-/

namespace OMA.R_Selfridge_selfridge_conjecture_R1_H2_R3

/-- Selfridge's conjecture for `10000 < p` with `p % 4 = 1`. -/
def H1 : Prop :=
  ∀ p : ℕ, 10000 < p → p % 4 = 1 → Selfridge.IsSelfridge p → p.Prime

/-- Selfridge's conjecture for `10000 < p` with `p % 4 = 3`. -/
def H2 : Prop :=
  ∀ p : ℕ, 10000 < p → p % 4 = 3 → Selfridge.IsSelfridge p → p.Prime

/-- Selfridge's conjecture exclusion for even `10000 < p`. -/
def H3 : Prop :=
  ∀ p : ℕ, 10000 < p → Even p → ¬ Selfridge.IsSelfridge p

theorem main : H1 → H2 → H3 → OMA.R_Selfridge_selfridge_conjecture_R1.H2 := by
  intro h1 h2 h3 p hp hself
  rcases Nat.even_or_odd p with hev | hodd
  · exact absurd hself (h3 p hp hev)
  · obtain ⟨k, hk⟩ := hodd
    by_cases hmod : p % 4 = 1
    · exact h1 p hp hmod hself
    · exact h2 p hp (by omega) hself

end OMA.R_Selfridge_selfridge_conjecture_R1_H2_R3
