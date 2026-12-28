import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1

/-!
Split H2 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1_H2_R1

open Filter IsDedekindDomain NumberField OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C →
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          C - ε ≤
            ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ N}.ncard : ℝ) *
              Real.log (N : ℝ) / Real.sqrt (N : ℝ)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → E.j ∉ cmInvariants →
    ∀ r : ℤ, r ≠ 0 →
    ∀ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (C : ℝ), 0 < C →
      Tendsto (fun n : ℕ => (2 / Real.pi) * traceDensity (coordinates n) r) atTop (𝓝 C) →
      ∀ ε : ℝ, 0 < ε →
        ∀ᶠ N : ℕ in atTop,
          C - ε ≤
            ({v ∈ goodPlacesWithTrace E r | residueSize v ≤ N}.ncard : ℝ) *
              Real.log (N : ℝ) / Real.sqrt (N : ℝ)

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_wpc_lang_trotter_conjecture_R1_H2_R1_H4_R1_H2_R1
