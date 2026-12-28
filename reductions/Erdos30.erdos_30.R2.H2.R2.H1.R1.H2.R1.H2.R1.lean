import OMAReductions.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1

-- Reduction Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2.R1 of step Erdos30.erdos_30.R2.H2.R2.H1.R1.H2.R1.H2
-- Credit: @everysinglething

/-!
The exact Baker--Harman--Pintz big-O prime-gap bound at exponent `21/40`, with an absolute
constant, implies the constant-1 Huxley bound at exponent `7/12` for all sufficiently large primes.
The only remaining ingredient is the elementary absorption of the constant by the larger exponent
`7/12 > 21/40`.
-/

namespace OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1

/-- Baker--Harman--Pintz (2001): there is an absolute constant `C > 0` such that every sufficiently
large prime `p` is followed by a prime `q ≤ p + C * p^(21/40)`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) ≤ (p : ℝ) + C * (p : ℝ) ^ ((21 : ℝ) / 40)

/-- Elementary absorption: for any fixed `C > 0`, eventually `C * p^(21/40) ≤ p^(7/12)`. -/
def H2 : Prop :=
  ∀ C : ℝ, 0 < C → ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ ≤ p →
    C * (p : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ^ ((7 : ℝ) / 12)

theorem main : H1 → H2 →
    OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hC, P₁, hP₁⟩ := h1
  obtain ⟨P₂, hP₂⟩ := h2 C hC
  refine ⟨max P₁ P₂, ?_⟩
  intro p hp hpmax
  have hp1 : P₁ ≤ p := le_trans (le_max_left _ _) hpmax
  have hp2 : P₂ ≤ p := le_trans (le_max_right _ _) hpmax
  obtain ⟨q, hq, hpq, hqle⟩ := hP₁ p hp hp1
  have habs : C * (p : ℝ) ^ ((21 : ℝ) / 40) ≤ (p : ℝ) ^ ((7 : ℝ) / 12) :=
    hP₂ p hp hp2
  refine ⟨q, hq, hpq, ?_⟩
  linarith

end OMA.R_Erdos30_erdos_30_R2_H2_R2_H1_R1_H2_R1_H2_R1
