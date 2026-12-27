import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H1_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1_H2_R1

open Filter MeasureTheory OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → E.j ∉ cmInvariants →
    ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
    Tendsto (fun x : ℝ =>
      (∫ t in (1 : ℝ)..x,
        ({v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ t}.ncard : ℝ) *
          Real.log t / Real.sqrt t) / x -
        (2 / Real.pi) * traceDensity (coordinates ⌊x⌋₊) 0) atTop (𝓝 0)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → E.j ∉ cmInvariants →
    ∀ coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
    Tendsto (fun x : ℝ =>
      (∫ t in (1 : ℝ)..x,
        ({v ∈ goodPlacesWithTrace E 0 | (residueSize v : ℝ) ≤ t}.ncard : ℝ) *
          Real.log t / Real.sqrt t) / x -
        (2 / Real.pi) * traceDensity (coordinates ⌊x⌋₊) 0) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1_H2_R1
