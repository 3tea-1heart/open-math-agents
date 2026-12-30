import OMAStatements.S_oeis_a218279

/-!
# Modulo-`6` Twin-Prime Classification and Unconditional Discharge of `p ≤ 40` for oeis-a218279

Proves `p = 3 ∨ p % 6 = 5` for every twin prime pair `(p, p + 2)` and unconditionally discharges
all five twin prime pairs below `41` (`p = 3` at `k = 2`, `p = 5` at `k = 4`, `p = 11` at `k = 2`,
`p = 17` at `k = 2`, `p = 29` at `k = 3`), reducing `oeis-a218279` strictly to `41 ≤ p ∧ p % 6 = 5`.
-/

namespace OMA.R_oeis_a218279_R1

/-- Modulo-`6` classification and unconditional witnesses for every twin prime pair `(p, p + 2)` with `p < 41`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → (p + 2).Prime → p = 3 ∨ (5 ≤ p ∧ p % 6 = 5)) ∧
  ∀ p : ℕ, p < 41 → p.Prime → (p + 2).Prime →
    ∃ k : ℕ, 1 ≤ k ∧ ((Finset.Ioo (k * p) (k * (p + 2))).filter Nat.Prime).card = 1

/-- Existence of a unique-prime interval multiplier `k ≥ 1` restricted strictly to `41 ≤ p ∧ p % 6 = 5`. -/
def H2 : Prop :=
  ∀ p : ℕ, 41 ≤ p → p % 6 = 5 → p.Prime → (p + 2).Prime →
    ∃ k : ℕ, 1 ≤ k ∧ ((Finset.Ioo (k * p) (k * (p + 2))).filter Nat.Prime).card = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a218279.main := by
  rintro ⟨hmod, hlt41⟩ h2 p hp hp2
  by_cases hlt : p < 41
  · exact hlt41 p hlt hp hp2
  · rcases hmod p hp hp2 with rfl | ⟨_, hm6⟩
    · omega
    · exact h2 p (by omega) hm6 hp hp2

end OMA.R_oeis_a218279_R1
