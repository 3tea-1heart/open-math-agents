import OMAReductions.R_wpc_generalized_ramanujan_R2

/-!
Split H4 at Module.finrank ℚ K = 2.
-/

namespace OMA.R_wpc_generalized_ramanujan_R2_H4_R1

open OMA.S_wpc_generalized_ramanujan NumberField IsDedekindDomain

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Module.finrank ℚ K ≤ 2 → 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (v : HeightOneSpectrum (𝓞 K)), IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω

def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 < Module.finrank ℚ K → 1 ≤ n → ∀ (ω : (Adeles K)ˣ → ℂ)
    (v : HeightOneSpectrum (𝓞 K)), IsTemperedAt (n := n)
      (finitePlaceMatrix v) (finiteMaxCompact v) (finiteSlab v) ω

theorem main : H1 → H2 → OMA.R_wpc_generalized_ramanujan_R2.H4 := by
  intro h1 h2 K _ _ n
  by_cases h : Module.finrank ℚ K ≤ 2
  · exact h1 K n h
  · exact h2 K n (Nat.lt_of_not_ge h)

end OMA.R_wpc_generalized_ramanujan_R2_H4_R1
