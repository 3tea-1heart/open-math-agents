import OMAReductions.R_wpc_lang_trotter_conjecture_R1_H1_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1_H1_R1

open Filter MeasureTheory OMA.S_wpc_lang_trotter_conjecture
open scoped Topology

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], 0 < E.Δ → E.j ∉ cmInvariants →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (a : ℕ), 1 ≤ a ∧ 0 < traceDensity (coordinates a) 0 ∧
      ∀ n ≥ a, traceDensity (coordinates (n+1)) 0 =
        if (n+1).Prime then traceDensity (coordinates n) 0 *
          (((n : ℝ)+1)^2 / (((n : ℝ)+1)^2-1))
        else traceDensity (coordinates n) 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.Δ ≤ 0 → E.j ∉ cmInvariants →
    ∃ (coordinates : ∀ n : ℕ, torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial))
      (a : ℕ), 1 ≤ a ∧ 0 < traceDensity (coordinates a) 0 ∧
      ∀ n ≥ a, traceDensity (coordinates (n+1)) 0 =
        if (n+1).Prime then traceDensity (coordinates n) 0 *
          (((n : ℝ)+1)^2 / (((n : ℝ)+1)^2-1))
        else traceDensity (coordinates n) 0

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1.H1 := by
  intro h1 h2 E _
  by_cases h : 0 < E.Δ
  · exact h1 E h
  · exact h2 E (not_lt.mp h)

end OMA.R_wpc_lang_trotter_conjecture_R1_H1_R1_H1_R1
