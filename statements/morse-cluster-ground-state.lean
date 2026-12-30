import Mathlib

/-!
# Global minimum of the 38-point Morse cluster at range parameter 6

Source: https://arxiv.org/abs/cond-mat/9709201
Credit: @IamSteveV
-/

namespace OMA.S_morse_cluster_ground_state

/-- The Morse cluster energy, in reduced units, at range parameter `ρ₀ = 6`, for `38` distinct
points in `ℝ³`. -/
noncomputable def morseEnergy (x : Fin 38 → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    (Real.exp (2 * 6 * (1 - dist (x i) (x j))) - 2 * Real.exp (6 * (1 - dist (x i) (x j))))

/-- The putative global minimum listed in the Cambridge Cluster Database (structure `38E`) is
the true global minimum of the `38`-point Morse cluster energy at `ρ₀ = 6`: `E* = -157.477108`
is the greatest lower bound of the energy over all configurations of `38` distinct points. -/
theorem main : IsGLB
    {e : ℝ | ∃ x : Fin 38 → EuclideanSpace ℝ (Fin 3), Function.Injective x ∧ e = morseEnergy x}
    (-157.477108) := by
  sorry

end OMA.S_morse_cluster_ground_state
