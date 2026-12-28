import OMAReductions.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2

/-!
Split H1 at w.re = 0.
-/

namespace OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ w : ℂ, w.re ≤ 0 → w ≠ 0 → IsAlgebraic ℚ w → Transcendental ℚ (Complex.exp w)

def H2 : Prop :=
  ∀ w : ℂ, 0 < w.re → w ≠ 0 → IsAlgebraic ℚ w → Transcendental ℚ (Complex.exp w)

theorem main : H1 → H2 → OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2.H1 := by
  intro h1 h2 w
  rcases le_or_gt w.re 0 with hle | hgt
  · exact h1 w hle
  · exact h2 w hgt

end OMA.R_ColossallyAbundantNumber_alaoglu_erdos_prime_powers_rational_conjecture_R1_H1_R2_H1_R1
