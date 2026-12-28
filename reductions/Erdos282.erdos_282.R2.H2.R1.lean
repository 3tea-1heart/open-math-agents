import OMAReductions.R_Erdos282_erdos_282_R2

namespace OMA.R_Erdos282_erdos_282_R2_H2_R1

open Filter Erdos282

/-- Denominator class `x.den ≡ 3 [MOD 8]`. -/
def H1 : Prop :=
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → x.den % 4 = 3 → x.den % 8 = 3 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

/-- Remaining denominator class within `x.den ≡ 3 [MOD 4]`. -/
def H2 : Prop :=
  ∀ {x : ℚ}, x ∈ Set.Ioo 0 1 → x.den % 4 = 3 → x.den % 8 ≠ 3 →
    greedyUnitFractionRem { n | Odd n } x =ᶠ[atTop] 0

theorem main : H1 → H2 → OMA.R_Erdos282_erdos_282_R2.H2 := by
  intro h1 h2 x hx h4
  by_cases h8 : x.den % 8 = 3
  · exact h1 hx h4 h8
  · exact h2 hx h4 h8

end OMA.R_Erdos282_erdos_282_R2_H2_R1
