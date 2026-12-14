import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2

/-!
# Composite Lower Bound (`4 ≤ n`), Exponent Monotonicity (`k₁ ≤ k₂`), and `k = 1` vs. Dyadic `2^m` Split for `Erdos700.erdos_700.parts.iii.R2.H2`

Unconditionally proves:
1. Every composite integer `n > 1` satisfies `4 ≤ n` (since `2` and `3` are prime), and hence
   `1 ≤ Nat.log 2 n`.
2. Consequently, `Nat.log 2 n ^ k₁ ≤ Nat.log 2 n ^ k₂` whenever `k₁ ≤ k₂`, so the `k = 0` bound
   follows directly from `k = 1`, and every `k ≥ 2` follows from the dyadic exponent `2 ^ k`.

Splits `Erdos700.erdos_700.parts.iii.R2.H2` cleanly into:
- `H1`: linear-log bound `k = 1` (`Erdos700.f n * Nat.log 2 n ≤ C * n` for composite `4 ≤ n`);
- `H2`: dyadic-power-log bounds `k = 2 ^ m` (`1 ≤ m`, for composite `4 ≤ n`).
-/

namespace OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1

private lemma four_le_of_not_prime {n : ℕ} (hnp : ¬ n.Prime) (h1 : 1 < n) : 4 ≤ n := by
  by_contra hlt
  interval_cases n
  · exact hnp (by decide)
  · exact hnp (by decide)

private lemma one_le_log2_of_four_le {n : ℕ} (hn : 4 ≤ n) : 1 ≤ Nat.log 2 n := by
  have h : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  omega

/-- First logarithmic power bound (`k = 1`) on composite integers `4 ≤ n`. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 4 ≤ n → Erdos700.f n * Nat.log 2 n ≤ C * n

/-- Dyadic logarithmic power bounds (`k = 2 ^ m`, `1 ≤ m`) on composite integers `4 ≤ n`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 4 ≤ n →
    Erdos700.f n * Nat.log 2 n ^ (2 ^ m) ≤ C * n

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R2.H2 := by
  intro h1 hdyad k
  by_cases hk1 : k ≤ 1
  · obtain ⟨C, hC⟩ := h1
    refine ⟨C, fun n hnp hgt1 => ?_⟩
    have h4 : 4 ≤ n := four_le_of_not_prime hnp hgt1
    have hlog : 1 ≤ Nat.log 2 n := one_le_log2_of_four_le h4
    have hpow : Nat.log 2 n ^ k ≤ Nat.log 2 n := by
      calc Nat.log 2 n ^ k ≤ Nat.log 2 n ^ 1 := Nat.pow_le_pow_right hlog hk1
        _ = Nat.log 2 n := pow_one _
    exact le_trans (Nat.mul_le_mul_left _ hpow) (hC n hnp h4)
  · obtain ⟨C, hC⟩ := hdyad k (by omega)
    have hle : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨C, fun n hnp hgt1 => ?_⟩
    have h4 : 4 ≤ n := four_le_of_not_prime hnp hgt1
    have hlog : 1 ≤ Nat.log 2 n := one_le_log2_of_four_le h4
    exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog hle)) (hC n hnp h4)

end OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1
