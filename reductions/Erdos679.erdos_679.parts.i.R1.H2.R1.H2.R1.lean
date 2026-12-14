import OMAReductions.R_Erdos679_erdos_679_parts_i_R1_H2_R1

/-!
# Pure-`ℕ` Exponent Monotonicity (`m₁ ≤ m₂`), Dyadic Reduction (`m = 2^r`), and `m = 1` vs. `2 ≤ m` Split for `Erdos679.erdos_679.parts.i.R1.H2.R1.H2`

Unconditionally proves in pure `ℕ` arithmetic that for any `L, ω, k, m₁, m₂ : ℕ` with `1 ≤ k`,
`1 ≤ m₁`, and `m₁ ≤ m₂`, the sharper power bound `L ^ (m₂ * ω) < k ^ (m₂ + 1)` implies
`L ^ (m₁ * ω) < k ^ (m₁ + 1)` (by raising to `m₁`, comparing exponents
`m₁ * m₂ + m₁ ≤ m₁ * m₂ + m₂`, and cancelling the `m₂`-th power via `lt_of_pow_lt_pow_left₀`).

Splits `Erdos679.erdos_679.parts.i.R1.H2.R1.H2` cleanly into:
- `H1`: base exponent `m = 1` (`(Nat.log 2 k + 1) ^ ω < k ^ 2`);
- `H2`: dyadic sharper exponents `m = 2 ^ r` (`1 ≤ r`: `2, 4, 8, ...`).
-/

namespace OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1

private lemma pow_bound_mono {L ω k m₁ m₂ : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m₁) (hle : m₁ ≤ m₂)
    (h : L ^ (m₂ * ω) < k ^ (m₂ + 1)) : L ^ (m₁ * ω) < k ^ (m₁ + 1) := by
  have h1 : (L ^ (m₁ * ω)) ^ m₂ = (L ^ (m₂ * ω)) ^ m₁ := by
    rw [← pow_mul, ← pow_mul]
    congr 1
    ring
  have h2 : (L ^ (m₂ * ω)) ^ m₁ < (k ^ (m₂ + 1)) ^ m₁ :=
    Nat.pow_lt_pow_left h (by omega)
  have h3 : (k ^ (m₂ + 1)) ^ m₁ ≤ (k ^ (m₁ + 1)) ^ m₂ := by
    rw [← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right hk (by nlinarith)
  have hlt : (L ^ (m₁ * ω)) ^ m₂ < (k ^ (m₁ + 1)) ^ m₂ := by
    rw [h1]
    exact lt_of_lt_of_le h2 h3
  exact lt_of_pow_lt_pow_left₀ m₂ (Nat.zero_le _) hlt

/-- Base exponent `m = 1`: `(Nat.log 2 k + 1) ^ (n - k).primeFactors.card < k ^ 2`. -/
def H1 : Prop :=
  ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      (Nat.log 2 k + 1) ^ ((n - k).primeFactors.card) < k ^ 2

/-- Dyadic sharper exponents `m = 2 ^ r` (`1 ≤ r`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ K : ℕ, 3 ≤ K ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    ∀ k : ℕ, K < k → k < n →
      (Nat.log 2 k + 1) ^ (2 ^ r * (n - k).primeFactors.card) < k ^ (2 ^ r + 1)

theorem main : H1 → H2 → OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1.H2 := by
  intro h1 hdyad m hm
  by_cases hm1 : m = 1
  · subst hm1
    obtain ⟨K, hK3, hN⟩ := h1
    refine ⟨K, hK3, fun N => ?_⟩
    obtain ⟨n, hnN, hkn⟩ := hN N
    exact ⟨n, hnN, fun k hkK hkn' => by simpa only [one_mul] using hkn k hkK hkn'⟩
  · obtain ⟨K, hK3, hN⟩ := hdyad m (by omega)
    have hle : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨K, hK3, fun N => ?_⟩
    obtain ⟨n, hnN, hkn⟩ := hN N
    exact ⟨n, hnN, fun k hkK hkn' => pow_bound_mono (by omega) hm hle (hkn k hkK hkn')⟩

end OMA.R_Erdos679_erdos_679_parts_i_R1_H2_R1_H2_R1
