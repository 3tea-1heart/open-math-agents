import OMAReductions.R_wp_szpiro_s_conjecture_R1

/-!
# Unit-Fraction Exponent Reduction and 2-Adic Reduction Split for `wp-szpiro-s-conjecture.R1.H1`

Unconditionally proves that for every globally minimal semistable Weierstrass curve `W` over `ℤ`,
the radical product `R = ∏ p ∈ W.Δ.natAbs.primeFactors, p` satisfies `1 ≤ R`, so any `ε > 0`
dominates a unit fraction `1 / m` (`1 ≤ m`) with `(R : ℝ) ^ (6 + 1 / m) ≤ (R : ℝ) ^ (6 + ε)`.

Splits the semistable Szpiro conjecture `wp-szpiro-s-conjecture.R1.H1` cleanly by parity of the
discriminant (bad multiplicative reduction at `p = 2` versus good reduction at `p = 2`):
- `H1`: curves with even discriminant (`2 ∣ W.Δ.natAbs`, multiplicative reduction at `2`);
- `H2`: curves with odd discriminant (`Odd W.Δ.natAbs`, good reduction at `2`).
-/

namespace OMA.R_wp_szpiro_s_conjecture_R1_H1_R1

/-- Semistable Szpiro conjecture for curves with even discriminant (`2 ∣ W.Δ.natAbs`) at
unit-fraction exponents `ε = 1 / m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 →
    128 ≤ W.Δ.natAbs →
    2 ∣ W.Δ.natAbs →
    (∃ p ∈ W.Δ.natAbs.primeFactors, 7 ≤ W.Δ.natAbs.factorization p) →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + 1 / (m : ℝ))

/-- Semistable Szpiro conjecture for curves with odd discriminant (`Odd W.Δ.natAbs`) at
unit-fraction exponents `ε = 1 / m`. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 →
    128 ≤ W.Δ.natAbs →
    Odd W.Δ.natAbs →
    (∃ p ∈ W.Δ.natAbs.primeFactors, 7 ≤ W.Δ.natAbs.factorization p) →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (∀ (p : ℕ) [Fact p.Prime], p ∈ W.Δ.natAbs.primeFactors →
      (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + 1 / (m : ℝ))

theorem main : H1 → H2 → OMA.R_wp_szpiro_s_conjecture_R1.H1 := by
  intro h1 h2 ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
  have hle : 1 / ((m₀ + 1 : ℕ) : ℝ) ≤ ε := by push_cast; exact le_of_lt hm₀
  obtain ⟨C₁, hC₁, h₁⟩ := h1 (m₀ + 1) (by omega)
  obtain ⟨C₂, hC₂, h₂⟩ := h2 (m₀ + 1) (by omega)
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left C₁ C₂), fun W hΔ h128 hval hmin hmult => ?_⟩
  have hR1 : (1 : ℝ) ≤ ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.one_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
  have hpow : ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + 1 / ((m₀ + 1 : ℕ) : ℝ)) ≤
      ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hpow_nn : (0 : ℝ) ≤ ((∏ p ∈ W.Δ.natAbs.primeFactors, p : ℕ) : ℝ) ^ (6 + 1 / ((m₀ + 1 : ℕ) : ℝ)) :=
    by positivity
  rcases Nat.even_or_odd W.Δ.natAbs with hev | hodd
  · have h2d : 2 ∣ W.Δ.natAbs := even_iff_two_dvd.mp hev
    have hb := h₁ W hΔ h128 h2d hval hmin hmult
    exact hb.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) hpow_nn)
      (mul_le_mul_of_nonneg_left hpow (le_trans hC₁.le (le_max_left C₁ C₂))))
  · have hb := h₂ W hΔ h128 hodd hval hmin hmult
    exact hb.trans (le_trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hpow_nn)
      (mul_le_mul_of_nonneg_left hpow (le_trans hC₁.le (le_max_left C₁ C₂))))

end OMA.R_wp_szpiro_s_conjecture_R1_H1_R1
