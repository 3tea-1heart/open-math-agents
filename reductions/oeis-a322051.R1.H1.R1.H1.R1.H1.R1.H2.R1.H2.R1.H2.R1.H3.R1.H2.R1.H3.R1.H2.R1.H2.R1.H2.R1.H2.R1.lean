import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388928

/-!
# Separation of base scale `m = 4` from `m ≥ 5` for inner-cone and tip-corner sector transfer

Splits the inner-cone and tip-corner sector transfer `(4*s + a, 2*s + b) ∈ gen (3*2^m) →
(10*s + a, 8*s + b) ∈ gen (7*2^m)` (`2*a < b ∨ b < 4`) between:
1. `H1`: Finite base scale `m = 4` (`s = 16`, comparing `gen 48` with `gen 112`).
2. `H2`: Scales `m ≥ 5` (where `s = 2^m ≥ 32` unlocks scale-`m` `KnightGate`).
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a322051

/-- Base-scale inner-cone and tip-corner sector transfer at `m = 4` (`s = 16`). -/
def H1 : Prop :=
  ∀ m : ℕ, m = 4 →
    let s := (2:ℤ)^m
    ∀ a b : ℤ, b < 2*s + a → 0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 →
      (2*a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
      (4*s + a, 2*s + b) ∈ gen (3 * 2^m) → (10*s + a, 8*s + b) ∈ gen (7 * 2^m)

/-- Inner-cone and tip-corner sector transfer for `m ≥ 5` (`s = 2^m ≥ 32`). -/
def H2 : Prop :=
  ∀ m : ℕ, 5 ≤ m →
    let s := (2:ℤ)^m
    ∀ a b : ℤ, b < 2*s + a → 0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 →
      (2*a < b ∨ b < 4) → (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
      (4*s + a, 2*s + b) ∈ gen (3 * 2^m) → (10*s + a, 8*s + b) ∈ gen (7 * 2^m)

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm s p hp hlt a b hb h2ab hhi hinner hcut
  have hba : b < 2*s + a := by dsimp only [a, b]; omega
  have hp_eq : (4*s + a, 2*s + b) = p := by
    ext <;> dsimp only [a, b] <;> ring
  have hsh_eq : (10*s + a, 8*s + b) = p + (6*s, 6*s) := by
    ext <;> dsimp only [Prod.fst_add, Prod.snd_add, a, b] <;> ring
  rw [← hsh_eq]
  rw [← hp_eq] at hp
  by_cases hm4 : m = 4
  · exact h1 m hm4 a b hba hb h2ab hhi hinner hcut hp
  · exact h2 m (by omega) a b hba hb h2ab hhi hinner hcut hp

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
