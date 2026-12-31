import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

/-!
# Dyadic Multiplier Reduction (`m = 2^r`) and Gap Threshold Split (`j = 2` vs. `3 ≤ j`) for `Erdos357.erdos_357.parts.i.R1.H2.R1.H2`

Unconditionally proves that for every `m ≥ 1`, `m ≤ 2 ^ m` gives
`m * count ≤ 2 ^ m * count ≤ c`, reducing arbitrary integer multipliers `m` to dyadic powers
`2 ^ r`.

Splits `Erdos357.erdos_357.parts.i.R1.H2.R1.H2` cleanly by the consecutive gap size `j ≥ 2` into:
- `H1`: minimal open gap `j = 2` at dyadic multipliers `2 ^ r`;
- `H2`: larger gaps `3 ≤ j` at dyadic multipliers `2 ^ r`.
-/

namespace OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R2

open Finset

/-- Minimal open gap `j = 2` at dyadic multipliers `2 ^ r`. -/
def H1 : Prop :=
  ∀ r : ℕ, ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    2 ^ r * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (2 : ℤ))).card ≤ c

/-- Larger gaps `3 ≤ j` at dyadic multipliers `2 ^ r`. -/
def H2 : Prop :=
  ∀ j : ℕ, 3 ≤ j → ∀ r : ℕ, ∃ C : ℕ, ∀ c : ℕ, C ≤ c → ∀ (k : ℕ) (a : Fin k → ℤ),
    StrictMono a → Erdos357.HasDistinctSums a →
    2 ^ r * (univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card ≤ c

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H2 := by
  intro h2 hge3 j hj m _
  have hm : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  by_cases hj2 : j = 2
  · subst hj2
    obtain ⟨C, hC⟩ := h2 m
    exact ⟨C, fun c hc k a hst hds =>
      le_trans (Nat.mul_le_mul_right _ hm) (hC c hc k a hst hds)⟩
  · obtain ⟨C, hC⟩ := hge3 j (by omega) m
    exact ⟨C, fun c hc k a hst hds =>
      le_trans (Nat.mul_le_mul_right _ hm) (hC c hc k a hst hds)⟩

end OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1_H2_R2
