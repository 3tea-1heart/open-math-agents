import OMAReductions.R_Erdos312_erdos_312_R2

/-!
# Unit-Entry Discharge (`a i = 1`), Exponent Monotonicity (`c₁ ≤ c₂`), and `a i = 2` vs. No-`1, 2` Split for `Erdos312.erdos_312.R2.H2`

Unconditionally proves:
1. Any sequence `a : Fin n → ℕ` containing an entry `a i = 1` is discharged immediately by the
   singleton `S = {i}` (yielding sum `1 ≤ 1` and `2 ^ K * (1 - 1) ^ c = 0 < 1` for every `c > 0`).
2. Whenever `0 ≤ 1 - s ≤ 1` and `0 < c₁ ≤ c₂`, `2 ^ K * (1 - s) ^ c₁ < 1` implies
   `2 ^ K * (1 - s) ^ c₂ < 1`, allowing separate exponents to be combined via `max c₁ c₂`.

Splits the remaining unit-free sequences (`∀ i, a i ≠ 1`) cleanly into:
- `H1`: sequences containing at least one entry equal to `2` (`∃ i, a i = 2`);
- `H2`: sequences with no entries equal to `1` or `2` (`∀ i, a i ≠ 1 ∧ a i ≠ 2`).
-/

namespace OMA.R_Erdos312_erdos_312_R2_H2_R1

private lemma mono_c {K c₁ c₂ : ℕ} {s : ℚ} (hc : c₁ ≤ c₂)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (h : 2 ^ K * (1 - s) ^ c₁ < 1) :
    2 ^ K * (1 - s) ^ c₂ < 1 := by
  have h1s_nn : 0 ≤ 1 - s := by linarith
  have h1s_le : 1 - s ≤ 1 := by linarith
  have hpow : (1 - s) ^ c₂ ≤ (1 - s) ^ c₁ := pow_le_pow_of_le_one h1s_nn h1s_le hc
  have h2K : (0 : ℚ) ≤ (2 : ℚ) ^ K := by positivity
  calc (2 : ℚ) ^ K * (1 - s) ^ c₂
      ≤ (2 : ℚ) ^ K * (1 - s) ^ c₁ := mul_le_mul_of_nonneg_left hpow h2K
    _ < 1 := h

/-- Unit-free sequences (`∀ i, a i ≠ 1`) containing at least one entry equal to `2`. -/
def H1 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ (n : ℕ) (a : Fin n → ℕ), n ≥ N₀ →
    (∀ i, a i ≠ 1) → (∃ i, a i = 2) →
    (K : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ →
    ∃ S : Finset (Fin n), 2 ^ K * (1 - ∑ i ∈ S, (a i : ℚ)⁻¹) ^ c < 1 ∧ ∑ i ∈ S, (a i : ℚ)⁻¹ ≤ 1

/-- Sequences with no entries equal to `1` or `2` (`∀ i, a i ≠ 1 ∧ a i ≠ 2`). -/
def H2 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ (n : ℕ) (a : Fin n → ℕ), n ≥ N₀ →
    (∀ i, a i ≠ 1 ∧ a i ≠ 2) →
    (K : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ →
    ∃ S : Finset (Fin n), 2 ^ K * (1 - ∑ i ∈ S, (a i : ℚ)⁻¹) ^ c < 1 ∧ ∑ i ∈ S, (a i : ℚ)⁻¹ ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R2.H2 := by
  rintro ⟨c₁, hc₁, h₁⟩ ⟨c₂, hc₂, h₂⟩
  let c := max c₁ c₂
  have hc : 0 < c := lt_of_lt_of_le hc₁ (le_max_left c₁ c₂)
  refine ⟨c, hc, fun K hK => ?_⟩
  obtain ⟨N₁, hN₁⟩ := h₁ K hK
  obtain ⟨N₂, hN₂⟩ := h₂ K hK
  refine ⟨max N₁ N₂, fun n a hn hsum => ?_⟩
  by_cases hone : ∃ i, a i = 1
  · obtain ⟨i, hi⟩ := hone
    refine ⟨{i}, ?_, ?_⟩
    · simp only [Finset.sum_singleton, hi, Nat.cast_one, inv_one, sub_self,
        zero_pow hc.ne', mul_zero]
      norm_num
    · simp [hi]
  · have hno1 : ∀ i, a i ≠ 1 := fun i h => hone ⟨i, h⟩
    by_cases htwo : ∃ i, a i = 2
    · obtain ⟨S, hS1, hS2⟩ := hN₁ n a (le_trans (le_max_left N₁ N₂) hn) hno1 htwo hsum
      have hSnn : 0 ≤ ∑ i ∈ S, (a i : ℚ)⁻¹ := Finset.sum_nonneg fun i _ => by positivity
      exact ⟨S, mono_c (le_max_left c₁ c₂) hSnn hS2 hS1, hS2⟩
    · have hno12 : ∀ i, a i ≠ 1 ∧ a i ≠ 2 := fun i => ⟨hno1 i, fun h => htwo ⟨i, h⟩⟩
      obtain ⟨S, hS1, hS2⟩ := hN₂ n a (le_trans (le_max_right N₁ N₂) hn) hno12 hsum
      have hSnn : 0 ≤ ∑ i ∈ S, (a i : ℚ)⁻¹ := Finset.sum_nonneg fun i _ => by positivity
      exact ⟨S, mono_c (le_max_right c₁ c₂) hSnn hS2 hS1, hS2⟩

end OMA.R_Erdos312_erdos_312_R2_H2_R1
