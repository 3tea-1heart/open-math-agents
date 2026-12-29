import OMAReductions.R_Erdos470_erdos_470_parts_ii_R1_H2_R3

/-!
# Small-Gap Discharge (`q - p ≤ 6`), Gap-Parity Normalization, and Modulo-6 Split for Erdős Problem 470(ii) (`R1.H2.R3.H1`)

Unconditionally establishes three arithmetic reductions for the prime-gap criterion
`Erdos470.erdos_470.parts.ii.R1.H2.R3.H1`:
1. Taking the threshold `M ≥ 144`, every prime `p ≥ M` is odd and coprime to `6`, so
   `p % 6 = 1 ∨ p % 6 = 5` and any larger prime `q > p` is odd, forcing `Even (q - p)`.
2. Every consecutive prime gap with `q - p ≤ 6` (`q - p ∈ {2, 4, 6}`) automatically satisfies
   `6 * (q - p) * (q - p - 2) ≤ 144 ≤ p` and is discharged directly, leaving `8 ≤ q - p`.
3. Splits the remaining consecutive prime pairs (`144 ≤ p`, `Even (q - p)`, `8 ≤ q - p`) into:
   - `H1`: `p % 6 = 1`;
   - `H2`: `p % 6 = 5`.
-/

namespace OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R2

private lemma prime_mod_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 : ¬ (2 ∣ p) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h3 : ¬ (3 ∣ p) := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
    omega
  omega

/-- Consecutive prime gap bound for `144 ≤ p`, `p % 6 = 1`, `Even (q - p)`, `8 ≤ q - p`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → 144 ≤ p → p % 6 = 1 →
    p < q → Even (q - p) → 8 ≤ q - p →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 6 * (q - p) * (q - p - 2) ≤ p

/-- Consecutive prime gap bound for `144 ≤ p`, `p % 6 = 5`, `Even (q - p)`, `8 ≤ q - p`. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ p q : ℕ, p.Prime → q.Prime → M ≤ p → 144 ≤ p → p % 6 = 5 →
    p < q → Even (q - p) → 8 ≤ q - p →
    (∀ r : ℕ, p < r → r < q → ¬ r.Prime) → 6 * (q - p) * (q - p - 2) ≤ p

theorem main :
    H1 → H2 → OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3.H1 := by
  rintro ⟨M₁, h₁⟩ ⟨M₂, h₂⟩
  refine ⟨max 144 (max M₁ M₂), fun p q hp hq hM hpq hgap => ?_⟩
  have h144 : 144 ≤ p := le_trans (le_max_left _ _) hM
  have hM1 : M₁ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
  have hM2 : M₂ ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM
  have hp6 := prime_mod_six hp (by omega)
  have hq6 := prime_mod_six hq (by omega)
  have hev : Even (q - p) := by
    rw [Nat.even_iff]
    omega
  by_cases hsmall : q - p ≤ 6
  · have hbound : 6 * (q - p) * (q - p - 2) ≤ 144 := by
      have h1 : q - p ≤ 6 := hsmall
      have h2 : q - p - 2 ≤ 4 := by omega
      nlinarith
    omega
  · have h8 : 8 ≤ q - p := by
      rw [Nat.even_iff] at hev
      omega
    rcases hp6 with h1' | h5'
    · exact h₁ p q hp hq hM1 h144 h1' hpq hev h8 hgap
    · exact h₂ p q hp hq hM2 h144 h5' hpq hev h8 hgap

end OMA.R_Erdos470_erdos_470_parts_ii_R1_H2_R3_H1_R2
