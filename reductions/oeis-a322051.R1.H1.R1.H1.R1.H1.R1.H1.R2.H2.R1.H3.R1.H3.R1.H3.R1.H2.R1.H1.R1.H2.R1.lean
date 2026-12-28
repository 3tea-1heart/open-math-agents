import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1

-- Reduction oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2.R1 of step oeis-a322051.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H1.R1.H2
-- Credit: @nnkostov
-- Source: https://oeis.org/A322051
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/388806

/-!
# Explicit mod-8 closed-form occupancy across the 7-level terminal ray strips

Eliminates the simultaneous reflection equivalences across `y = 2 * 2^m` at `3 * 2^m` and `7 * 2^m`
by factoring both halves through the explicit mod-8 closed-form terminal occupancy predicate
`stripOcc (2^m) a b` on the seven depths `d = 2*a - b ∈ {0, 1, 2, 3, 4, 5, 6}`:
1. `H1`: Closed-form characterization of the upward ray `(4*2^m + a, 2*2^m + b) ∈ gen (3*2^m)`
   (which reduces via single-tip cone translation at scale `2^(m+1)` to `(a, b) ∈ gen (2^m)` and
   settles within diagonal strip depth `≤ 7`).
2. `H2`: Closed-form characterization of the companion interior rays `(4*2^m + a, 2*2^m - b)` at
   `3*2^m` and `(12*2^m + a, 2*2^m ± b)` at `7*2^m`.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a322051

/-- Upward-ray terminal occupancy at `3 * 2^m` matches the explicit mod-8 terminal strip formula. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ a b : ℤ, 0 < b → b < 2 * (2:ℤ)^m →
    0 ≤ 2*a - b → 2*a - b ≤ 6 →
    ((4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) ∈ gen (3 * 2^m) ↔
     (a + b ≤ 3 * (2:ℤ)^m ∧
      (2*a - b = 0 ∨
       (2*a - b = 1 ∧ a % 4 = 2) ∨
       (2*a - b = 2 ∧ a % 4 = 3) ∨
       (2*a - b = 3 ∧ a % 2 = 0) ∨
       (2*a - b = 4 ∧ a % 2 = 1 ∧ a ≤ (2:ℤ)^m) ∨
       (2*a - b = 5 ∧ a % 2 = 0) ∨
       (2*a - b = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))))

/-- Interior downward-ray occupancy at `3 * 2^m` and both rays at `7 * 2^m` match the same formula. -/
def H2 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∀ a b : ℤ, 0 < b → b < 2 * (2:ℤ)^m →
    0 ≤ 2*a - b → 2*a - b ≤ 6 →
    let occ : Prop :=
      a + b ≤ 3 * (2:ℤ)^m ∧
      (2*a - b = 0 ∨
       (2*a - b = 1 ∧ a % 4 = 2) ∨
       (2*a - b = 2 ∧ a % 4 = 3) ∨
       (2*a - b = 3 ∧ a % 2 = 0) ∨
       (2*a - b = 4 ∧ a % 2 = 1 ∧ a ≤ (2:ℤ)^m) ∨
       (2*a - b = 5 ∧ a % 2 = 0) ∨
       (2*a - b = 6 ∧ (a % 4 = 0 ∨ a % 4 = 1 ∨ a % 8 = 7)))
    ((4 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) ∈ gen (3 * 2^m) ↔ occ) ∧
    ((12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m + b) ∈ gen (7 * 2^m) ↔ occ) ∧
    ((12 * (2:ℤ)^m + a, 2 * (2:ℤ)^m - b) ∈ gen (7 * 2^m) ↔ occ)

theorem main : H1 → H2 →
    OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hm a b hb hblt hlo hhi
  have u3 := h1 m hm a b hb hblt hlo hhi
  obtain ⟨d3, u7, d7⟩ := h2 m hm a b hb hblt hlo hhi
  exact ⟨u3.trans d3.symm, u7.trans d7.symm⟩

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
