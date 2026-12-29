import Mathlib.Init

namespace OMA.S_mo_121953

def GL2DetMultiplicative : Prop :=
  ∀ a b c d e f g h : Int,
    (a * e + b * g) * (c * f + d * h) - (a * f + b * h) * (c * e + d * g) =
      (a * d - b * c) * (e * h - f * g)

theorem main : GL2DetMultiplicative := by sorry

end OMA.S_mo_121953
