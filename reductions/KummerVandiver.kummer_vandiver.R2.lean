import FormalConjectures.Wikipedia.KummerVandiver

-- Reduction KummerVandiver.kummer_vandiver.R2 of Kummer–Vandiver conjecture
-- Credit: @adavidzh

namespace OMA.R_KummerVandiver_kummer_vandiver_R2
open KummerVandiver
open NumberField CyclotomicField IsCyclotomicExtension

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ+) (hp : p.Prime), Nonempty (ℕ+) → ¬ ↑p ∣ (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ+) (hp : p.Prime), ¬ Nonempty (ℕ+) → ¬ ↑p ∣ (classNumber (maximalRealSubfield (CyclotomicField p ℚ)))

theorem main : H1 → H2 →
    type_of% @KummerVandiver.kummer_vandiver := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p hp
  by_cases hc : Nonempty (ℕ+)
  · exact @h1 p hp hc
  · exact @h2 p hp hc

end OMA.R_KummerVandiver_kummer_vandiver_R2
