import OMAReductions.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1

/-!
Split H1 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1_H1_R1

open NumberField
open EllipticCurveRank.WeierstrassCurve (claudeAlpogeHowell31)

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), Module.finrank ℚ K ≤ 2 → x ^ 3 = 27 * algebraMap ℚ K claudeAlpogeHowell31.c₄ * x +
      54 * algebraMap ℚ K claudeAlpogeHowell31.c₆ →
    Algebra.adjoin ℚ ({x} : Set K) = ⊤ →
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 19

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (x : K), 2 < Module.finrank ℚ K → x ^ 3 = 27 * algebraMap ℚ K claudeAlpogeHowell31.c₄ * x +
      54 * algebraMap ℚ K claudeAlpogeHowell31.c₆ →
    Algebra.adjoin ℚ ({x} : Set K) = ⊤ →
    Nat.card {c : ClassGroup (𝓞 K) // c ^ 2 = 1} ≤ 2 ^ 19

theorem main : H1 → H2 → OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1.H1 := by
  intro h1 h2 K _ _ x
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K x h
  · exact h2 K x (Nat.lt_of_not_ge h)

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_claudeAlpogeHowell31_R1_H2_R1_H1_R1
