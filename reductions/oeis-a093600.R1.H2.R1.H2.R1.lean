import OMAReductions.R_oeis_a093600_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a093600_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n e : ℕ, 300 < n → n ≤ 600 → 3 ≤ n → Odd n → 4 ≤ e → (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

/-! ### Rationals whose denominator is prime to `n` -/

def H2 : Prop :=
  ∀ n e : ℕ, 600 < n → 3 ≤ n → Odd n → 4 ≤ e → (n : ℤ) ^ (e - 1) ∣ OMA.S_oeis_a093600.b n →
    (n : ℤ) ^ (e - 3) ∣
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),
        (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

/-! ### Rationals whose denominator is prime to `n` -/

theorem main : H1 → H2 → OMA.R_oeis_a093600_R1_H2_R1.H2 := by
  intro h1 h2 n e hlo
  by_cases h : n ≤ 600
  · exact h1 n e hlo h
  · exact h2 n e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a093600_R1_H2_R1_H2_R1
