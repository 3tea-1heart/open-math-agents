import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387542
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/383836

/-!
# Partition of diagonal terminal-sector inclusion into outer right wing and inner cone

Splits the one-way terminal sector inclusion `p ∈ gen (3*2^m) → p + (6*s, 6*s) ∈ gen (7*2^m)`
(`s = 2^m`, `a = p.1 - 4*s`, `b = p.2 - 2*s`) into two complementary geometric sub-sectors:
1. `H1`: The outer right wing `4 ≤ b` and `0 ≤ 2*a - b ≤ 12` (where both `(a, b)` and its diagonal
   reflection `(b, a)` lie inside the single-tip cone `0 ≤ x + 2*y ∧ y ≤ 2*x`, so a five-step
   symmetry-conjugated dyadic cone chain transfers occupancy directly).
2. `H2`: The remaining inner cone and tip neighborhood (`2*a < b ∨ b < 4`).
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a322051

/-- Outer right-wing sector transfer (`4 ≤ b` and `0 ≤ 2*a - b ≤ 12`). -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    ∀ a b : ℤ, 4 ≤ b → 0 ≤ 2*a - b → 2*a - b ≤ 12 →
      (4*s + a, 2*s + b) ∈ gen (3*2^m) →
      (10*s + a, 8*s + b) ∈ gen (7*2^m)

/-- Inner cone and tip-corner sector transfer (`2*a < b ∨ b < 4`). -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    let s := (2:ℤ)^m
    ∀ p : ℤ × ℤ, p ∈ gen (3*2^m) → p.2 < p.1 →
      let a := p.1 - 4*s
      let b := p.2 - 2*s
      0 ≤ b → 0 ≤ 2*a + b → 2*a - b ≤ 12 → (2*a < b ∨ b < 4) →
      (13 ≤ b ∨ 0 < a ∨ 2*a + b = 0) →
        p + (6*s, 6*s) ∈ gen (7*2^m)

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hm s p hp hlt a b hb h2ab hhi hcut
  by_cases hwing : 4 ≤ b ∧ 0 ≤ 2*a - b
  · have hp_eq : (4*(2:ℤ)^m + a, 2*(2:ℤ)^m + b) = p := by
      apply Prod.ext <;> simp only [a, b, s] <;> ring
    have hsh_eq : (10*(2:ℤ)^m + a, 8*(2:ℤ)^m + b) = p + (6*s, 6*s) := by
      apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, a, b, s] <;> ring
    have hres := h1 m hm a b hwing.1 hwing.2 hhi (by rwa [hp_eq])
    rwa [← hsh_eq]
  · have hinner : 2*a < b ∨ b < 4 := by omega
    exact h2 m hm p hp hlt hb h2ab hhi hinner hcut

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
