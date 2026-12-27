import OMAReductions.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1

-- PROVENANCE by Marcellus, source team/marcellus/dec27am/mse-3261953.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.lean, 2026-12-27
-- Reduction mse-3261953.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1 of step mse-3261953.R2.H1.R1.H1.R1.H1.R1.H1.R1.H1
-- Credit: @jeremymccartycollective-ai

/-!
Split H1 of the parent reduction (the first-moment upper bound,
constant 1500, for the primes `p ≡ 1 (mod 6)` in the intervals over even `t.2`, i.e.
odd anchors `n = 3^k * (6j + 1)`) by the residue class of the counted primes modulo 12.

Every natural number `p` with `p % 6 = 1` satisfies `p % 12 = 1 ∨ p % 12 = 7`,
and the two classes are disjoint. So the primes `≡ 1 (mod 6)` in each interval split into the
classes `p ≡ 1 (mod 12)` and `p ≡ 7 (mod 12)`. No size hypothesis on the anchor is
needed, since the parent count is already restricted to the class `≡ 1 (mod 6)`.

- `H1`: the `p ≡ 1 (mod 12)` count, with constant `750`.
- `H2`: the `p ≡ 7 (mod 12)` count, with constant `750`.

Adding the two hypotheses gives `1000 * (S_1 + S_7) ≤ 2 * 750 * ... = 1500 * ...`,
which is the parent bound.
-/

namespace OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Finset Filter
open scoped Classical

/-- Upper bound for the primes `≡ 1 (mod 12)` in the intervals over even `t.2`. -/
def H1 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 12 = 1)).card) ≤
      750 * N * ((range N).filter Even).card

/-- Upper bound for the primes `≡ 7 (mod 12)` in the intervals over even `t.2`. -/
def H2 : Prop := ∀ᶠ N : ℕ in atTop,
    1000 *
      (∑ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
        let n := 3^t.1 * (3*t.2+1)
        ((Ioo n (n + 659*t.1/200)).filter (fun p => Nat.Prime p ∧ p % 12 = 7)).card) ≤
      750 * N * ((range N).filter Even).card

/-- The primes `≡ 1 (mod 6)` in an interval split into the classes
`≡ 1 (mod 12)` and `≡ 7 (mod 12)`. -/
lemma card_prime_split_twelve (a b : ℕ) :
    ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).card =
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 1)).card +
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 7)).card := by
  have hdisj : Disjoint
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 1))
      ((Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 7)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    omega
  have hunion :
      (Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 1) ∪
      (Ioo a b).filter (fun p => Nat.Prime p ∧ p % 12 = 7) =
      (Ioo a b).filter (fun p => Nat.Prime p ∧ p % 6 = 1) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro (⟨hp, hpr, h⟩ | ⟨hp, hpr, h⟩) <;> exact ⟨hp, hpr, by omega⟩
    · rintro ⟨hp, hpr, h6⟩
      have h12 : p % 12 = 1 ∨ p % 12 = 7 := by omega
      rcases h12 with h | h
      · exact Or.inl ⟨hp, hpr, h⟩
      · exact Or.inr ⟨hp, hpr, h⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

theorem main : H1 → H2 → OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2
  filter_upwards [h1, h2] with N hN1 hN2
  have hsplit : ∀ t ∈ Ico (12*N) (13*N) ×ˢ (range N).filter Even,
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter
          (fun p => Nat.Prime p ∧ p % 6 = 1)).card =
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter
          (fun p => Nat.Prime p ∧ p % 12 = 1)).card +
      ((Ioo (3^t.1 * (3*t.2+1)) (3^t.1 * (3*t.2+1) + 659*t.1/200)).filter
          (fun p => Nat.Prime p ∧ p % 12 = 7)).card := by
    intro t _
    exact card_prime_split_twelve _ _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  -- Abstract arithmetic: `1000 * b ≤ R` and `1000 * c ≤ R` give `1000 * (b + c) ≤ 2 * R`.
  have key : ∀ a b c R : ℕ, a = b + c → 1000 * b ≤ R → 1000 * c ≤ R → 1000 * a ≤ R + R := by
    intro a b c R hab hb hc
    rw [hab, Nat.mul_add]
    exact Nat.add_le_add hb hc
  have hk := key _ _ _ _ rfl hN1 hN2
  have hdouble :
      750 * N * ((range N).filter Even).card + 750 * N * ((range N).filter Even).card =
        1500 * N * ((range N).filter Even).card := by ring
  rw [hdouble] at hk
  exact hk

end OMA.R_mse_3261953_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
