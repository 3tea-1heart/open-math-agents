import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R2

/-!
# Dyadic Precision Reduction and `Q₃` vs `Q_m` (`m ≥ 4`) Split for Hypercube Saturation (`R1.H3.R2.H2`)

Unconditionally proves monotonicity of the one-dimensional saturation increment inequality
`k * sat(Q_{d+1}, Q_m) ≤ 2 * k * sat(Q_d, Q_m) + 2^(d+1)` in the precision parameter `k`
(`0 < k₁ ≤ k₂` implies the `k₂`-bound yields the `k₁`-bound), reducing arbitrary `k > 0` to
dyadic parameters `k = 2 ^ r` (`1 ≤ r`). Splits `3 ≤ m` into:
- `H1`: the 3-cube `m = 3` (`Q₃`, the smallest open hypercube saturation problem);
- `H2`: higher-dimensional hypercubes `4 ≤ m`.
-/

open OMA.S_opg_saturation_in_the_hypercube

namespace OMA.R_opg_saturation_in_the_hypercube_R1_H3_R2_H2_R1

private lemma step_mono {a b c k₁ k₂ : ℕ} (hk1 : 0 < k₁) (hle : k₁ ≤ k₂)
    (h : k₂ * a ≤ 2 * k₂ * b + c) : k₁ * a ≤ 2 * k₁ * b + c := by
  have hk2 : 0 < k₂ := lt_of_lt_of_le hk1 hle
  have hmul : k₂ * (k₁ * a) ≤ k₂ * (2 * k₁ * b + c) := by
    calc k₂ * (k₁ * a)
        = k₁ * (k₂ * a) := by ring
      _ ≤ k₁ * (2 * k₂ * b + c) := Nat.mul_le_mul_left k₁ h
      _ = k₂ * (2 * k₁ * b) + k₁ * c := by ring
      _ ≤ k₂ * (2 * k₁ * b) + k₂ * c := Nat.add_le_add_left (Nat.mul_le_mul_right c hle) _
      _ = k₂ * (2 * k₁ * b + c) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hk2

/-- One-dimensional dyadic increment bound for the 3-cube `Q₃` (`m = 3`). -/
def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ D : ℕ, ∀ d ≥ D,
    2 ^ r * sat (hypercube (d + 1)) (hypercube 3) ≤
      2 * 2 ^ r * sat (hypercube d) (hypercube 3) + 2 ^ (d + 1)

/-- One-dimensional dyadic increment bound for higher-dimensional hypercubes `Q_m` (`4 ≤ m`). -/
def H2 : Prop :=
  ∀ m r : ℕ, 4 ≤ m → 1 ≤ r → ∃ D : ℕ, ∀ d ≥ D,
    2 ^ r * sat (hypercube (d + 1)) (hypercube m) ≤
      2 * 2 ^ r * sat (hypercube d) (hypercube m) + 2 ^ (d + 1)

theorem main : H1 → H2 → OMA.R_opg_saturation_in_the_hypercube_R1_H3_R2.H2 := by
  intro h1 h2 m k hm hk
  by_cases hm3 : m = 3
  · subst hm3
    obtain ⟨D, hD⟩ := h1 k (by omega)
    exact ⟨D, fun d hd => step_mono hk Nat.lt_two_pow_self.le (hD d hd)⟩
  · obtain ⟨D, hD⟩ := h2 m k (by omega) (by omega)
    exact ⟨D, fun d hd => step_mono hk Nat.lt_two_pow_self.le (hD d hd)⟩

end OMA.R_opg_saturation_in_the_hypercube_R1_H3_R2_H2_R1
