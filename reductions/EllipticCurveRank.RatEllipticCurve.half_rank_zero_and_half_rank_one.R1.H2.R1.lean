import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1

/-!
# Precision Monotonicity and Rank-0 vs. Rank-1 Decoupling for the Half-Rank-0 / Half-Rank-1 Conjecture (`R1.H2`)

Unconditionally proves monotonicity of the integer discrepancy bound
`((k : ℤ) + 1) * |2 * C - M| < 2 * M` in the precision parameter `k` (allowing restriction to
dyadic precision `k = 2 ^ m` via `k ≤ 2 ^ k`), and decouples
`EllipticCurveRank.RatEllipticCurve.half_rank_zero_and_half_rank_one.R1.H2` into:
- `H1`: 50% of rational elliptic curves have rank `0` (dyadic precision `2 ^ m`);
- `H2`: 50% of rational elliptic curves have rank `1` (dyadic precision `2 ^ m`).
-/

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1_H2_R1

private lemma precision_mono {k₁ k₂ : ℕ} {a b : ℤ} (hle : k₁ ≤ k₂)
    (h : ((k₂ : ℤ) + 1) * |a| < b) : ((k₁ : ℤ) + 1) * |a| < b := by
  have hk : ((k₁ : ℤ) + 1) ≤ ((k₂ : ℤ) + 1) := by exact_mod_cast Nat.add_le_add_right hle 1
  have hmul : ((k₁ : ℤ) + 1) * |a| ≤ ((k₂ : ℤ) + 1) * |a| :=
    mul_le_mul_of_nonneg_right hk (abs_nonneg a)
  exact lt_of_le_of_lt hmul h

/-- Rank-0 Goldfeld–Katz–Sarnak half-density branch at dyadic precision `2 ^ m`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ H ≥ N,
    (((2 ^ m : ℕ) : ℤ) + 1) *
      |2 * ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = 0}).ncard : ℕ) : ℤ) -
        1 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)| <
    2 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)

/-- Rank-1 Goldfeld–Katz–Sarnak half-density branch at dyadic precision `2 ^ m`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ N : ℕ, ∀ H ≥ N,
    (((2 ^ m : ℕ) : ℤ) + 1) *
      |2 * ((({E ∈ EllipticCurveRank.RatEllipticCurve.heightLE H | E.rank = 1}).ncard : ℕ) : ℤ) -
        1 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)| <
    2 * (((EllipticCurveRank.RatEllipticCurve.heightLE H).ncard : ℕ) : ℤ)

theorem main :
    H1 → H2 →
      OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H2 := by
  intro h0 h1 r hr k
  have hk_le : k ≤ 2 ^ k := Nat.le_of_lt (Nat.lt_two_pow_self (n := k))
  rcases hr with rfl | rfl
  · obtain ⟨N, hN⟩ := h0 k
    exact ⟨N, fun H hH => precision_mono hk_le (hN H hH)⟩
  · obtain ⟨N, hN⟩ := h1 k
    exact ⟨N, fun H hH => precision_mono hk_le (hN H hH)⟩

end OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1_H2_R1
