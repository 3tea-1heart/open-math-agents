import OMAReductions.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1

/-!
# Diagonal Discharge (`k = m`), Pure-`ℕ` Tolerance Monotonicity (`q₁ ≤ q₂`), and Dyadic Split for `Erdos1030.erdos_1030.R2.H2.R1.H2.R1.H2`

Unconditionally proves:
1. **Diagonal discharge (`k = m`)**: `q * (R(k+1) * R(k)) ≤ q * (R(k+1) * R(k)) + R(k) * R(k)`
   holds identically for every `k` and `q`, restricting the inequality to strictly ordered pairs
   `k < m`.
2. **Pure-`ℕ` monotonicity in `q`**: whenever `1 ≤ q₁ ≤ q₂`, multiplying `q₂ * A ≤ q₂ * B + C` by
   `q₁` and using `q₁ * C ≤ q₂ * C` yields `q₁ * A ≤ q₁ * B + C`, reducing all `q ≥ 2` to dyadic
   powers `q = 2 ^ r` (`1 ≤ r`).

Splits `Erdos1030.erdos_1030.R2.H2.R1.H2.R1.H2` cleanly into:
- `H1`: unit-gap bound `q = 1` (`k < m`);
- `H2`: dyadic precision bounds `q = 2 ^ r` (`1 ≤ r`, `k < m`).
-/

namespace OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1

private lemma mono_q {A B C q₁ q₂ : ℕ} (hq1 : 1 ≤ q₁) (hle : q₁ ≤ q₂)
    (h : q₂ * A ≤ q₂ * B + C) : q₁ * A ≤ q₁ * B + C := by
  have hq2_pos : 0 < q₂ := by omega
  apply Nat.le_of_mul_le_mul_left _ hq2_pos
  have h1 : q₂ * (q₁ * A) = q₁ * (q₂ * A) := by ring
  have h2 : q₁ * (q₂ * A) ≤ q₁ * (q₂ * B + C) := Nat.mul_le_mul_left q₁ h
  have h3 : q₁ * (q₂ * B + C) = q₂ * (q₁ * B) + q₁ * C := by ring
  have h4 : q₁ * C ≤ q₂ * C := Nat.mul_le_mul_right C hle
  have h5 : q₂ * (q₁ * B + C) = q₂ * (q₁ * B) + q₂ * C := by ring
  omega

/-- Unit-gap diagonal Ramsey ratio bound (`q = 1`, strictly ordered `k < m`). -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k < m →
    SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k ≤
      SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

/-- Dyadic precision bounds (`q = 2 ^ r`, `1 ≤ r`, strictly ordered `k < m`). -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → k < m →
    2 ^ r * (SimpleGraph.classicalRamsey (m + 1) (m + 1) * SimpleGraph.classicalRamsey k k) ≤
      2 ^ r * (SimpleGraph.classicalRamsey (k + 1) (k + 1) * SimpleGraph.classicalRamsey m m) +
        SimpleGraph.classicalRamsey m m * SimpleGraph.classicalRamsey k k

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1.H2 := by
  intro h1 hdyad q hq
  by_cases hq1 : q = 1
  · subst hq1
    obtain ⟨K, hK⟩ := h1
    refine ⟨K, fun k m hk hkm => ?_⟩
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact Nat.le_add_right _ _
    · simpa only [one_mul] using hK k m hk hlt
  · obtain ⟨K, hK⟩ := hdyad q (by omega)
    have hle : q ≤ 2 ^ q := Nat.le_of_lt Nat.lt_two_pow_self
    refine ⟨K, fun k m hk hkm => ?_⟩
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · exact Nat.le_add_right _ _
    · exact mono_q hq hle (hK k m hk hlt)

end OMA.R_Erdos1030_erdos_1030_R2_H2_R1_H2_R1_H2_R1
