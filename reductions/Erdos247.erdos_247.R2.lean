import FormalConjectures.ErdosProblems.«247»

-- Reduction Erdos247.erdos_247.R2 of Erdős Problem 247
-- Credit: @adavidzh

namespace OMA.R_Erdos247_erdos_247_R2
open Erdos247
open Filter

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ → ℕ), Function.Injective n → (StrictMono n) →
    atTop.limsup (fun k => (n k / k.succ : EReal)) = ⊤ →
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ → ℕ), ¬ Function.Injective n → (StrictMono n) →
    atTop.limsup (fun k => (n k / k.succ : EReal)) = ⊤ →
    Transcendental ℚ (∑' k, (1 : ℝ) / 2 ^ n k)

theorem main : H1 → H2 →
    type_of% @Erdos247.erdos_247 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : Function.Injective n
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_Erdos247_erdos_247_R2
