import OMAReductions.R_Green36_green_36_R1_H2_R1

/-!
# Exponent Monotonicity (`d₁ ≤ d₂`), Dyadic Scale Reduction (`d = 2^m`), and `d = 1` vs. `d ≥ 2` Split for `Green36.green_36.R1.H2.R1.H2`

Unconditionally proves exact integer-power monotonicity in `d`: for any `1 ≤ d₁ ≤ d₂` and `1 ≤ n`:
1. If `(Nat.card H) ^ d₂ ≤ n ^ (2 * d₂ + 1)`, then `(Nat.card H) ^ d₁ ≤ n ^ (2 * d₁ + 1)`
   (raising to `d₁` and noting `(2 * d₂ + 1) * d₁ ≤ (2 * d₁ + 1) * d₂`).
2. If `n ^ (2 * d₂ - 1) ≤ m ^ d₂`, then `n ^ (2 * d₁ - 1) ≤ m ^ d₁`
   (raising to `d₁` and noting `(2 * d₁ - 1) * d₂ ≤ (2 * d₂ - 1) * d₁`).

Consequently every `d ≥ 2` follows from the dyadic exponent `2 ^ d` (with `1 ≤ d`), splitting
`Green36.green_36.R1.H2.R1.H2` cleanly into:
- `H1`: the base exponent `d = 1` (`Nat.card H ≤ n ^ 3` and `n ≤ |A i| * |B i|`);
- `H2`: dyadic exponents `d = 2 ^ m` (`1 ≤ m`).
-/

namespace OMA.R_Green36_green_36_R1_H2_R1_H2_R1

open scoped Pointwise Classical

private lemma pow_le_of_mul_pow_le {a b k : ℕ} (hk : 0 < k) (h : a ^ k ≤ b ^ k) : a ≤ b := by
  by_contra hlt
  have hba : b < a := by omega
  have hpow : b ^ k < a ^ k := Nat.pow_lt_pow_left hba (by omega)
  omega

private lemma upper_mono_d {h n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂)
    (hbd : h ^ d₂ ≤ n ^ (2 * d₂ + 1)) : h ^ d₁ ≤ n ^ (2 * d₁ + 1) := by
  have hd₂ : 0 < d₂ := by omega
  apply pow_le_of_mul_pow_le hd₂
  rw [← pow_mul, ← pow_mul]
  have h1 : h ^ (d₁ * d₂) ≤ n ^ ((2 * d₂ + 1) * d₁) := by
    rw [mul_comm d₁ d₂, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hbd d₁
  have hexp : (2 * d₂ + 1) * d₁ ≤ (2 * d₁ + 1) * d₂ := by nlinarith
  exact le_trans h1 (Nat.pow_le_pow_right hn hexp)

private lemma lower_mono_d {m n d₁ d₂ : ℕ} (hn : 1 ≤ n) (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂)
    (hbd : n ^ (2 * d₂ - 1) ≤ m ^ d₂) : n ^ (2 * d₁ - 1) ≤ m ^ d₁ := by
  have hd₂ : 0 < d₂ := by omega
  apply pow_le_of_mul_pow_le hd₂
  rw [← pow_mul, ← pow_mul]
  have hexp : (2 * d₁ - 1) * d₂ ≤ (2 * d₂ - 1) * d₁ := by
    have h1 : 2 * d₁ - 1 + 1 = 2 * d₁ := by omega
    have h2 : 2 * d₂ - 1 + 1 = 2 * d₂ := by omega
    nlinarith
  have h1 : n ^ ((2 * d₁ - 1) * d₂) ≤ n ^ ((2 * d₂ - 1) * d₁) :=
    Nat.pow_le_pow_right hn hexp
  have h2 : n ^ ((2 * d₂ - 1) * d₁) ≤ m ^ (d₁ * d₂) := by
    rw [mul_comm d₁ d₂, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left hbd d₁
  exact le_trans h1 h2

/-- Base exponent `d = 1`: `Nat.card H ≤ n ^ 3` and `n ≤ |A i| * |B i|`. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
      Nat.card H ≤ n ^ 3 ∧
      (∀ i : Fin n, n ≤ (A i).card * (B i).card) ∧
      Green36.Green36Property A B

/-- Dyadic exponents `d = 2 ^ m` (`1 ≤ m`). -/
def H2 : Prop :=
  ∀ m N : ℕ, 1 ≤ m →
    ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
      ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (A B : Fin n → Finset H),
        (Nat.card H) ^ (2 ^ m) ≤ n ^ (2 * (2 ^ m) + 1) ∧
        (∀ i : Fin n, n ^ (2 * (2 ^ m) - 1) ≤ ((A i).card * (B i).card) ^ (2 ^ m)) ∧
        Green36.Green36Property A B

theorem main : H1 → H2 → OMA.R_Green36_green_36_R1_H2_R1.H2 := by
  intro h1 h2 d N hd
  by_cases hd1 : d = 1
  · subst hd1
    obtain ⟨n, hnN, hn1, H, _, _, A, B, hH, hAB, hprop⟩ := h1 N
    exact ⟨n, hnN, hn1, H, inferInstance, inferInstance, A, B,
      by simpa using hH, fun i => by simpa using hAB i, hprop⟩
  · have hd2 : 1 ≤ d := hd
    obtain ⟨n, hnN, hn1, H, _, _, A, B, hH, hAB, hprop⟩ := h2 d N hd2
    have hle : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨n, hnN, hn1, H, inferInstance, inferInstance, A, B, ?_, ?_, hprop⟩
    · exact upper_mono_d hn1 hd hle hH
    · intro i
      exact lower_mono_d hn1 hd hle (hAB i)

end OMA.R_Green36_green_36_R1_H2_R1_H2_R1
