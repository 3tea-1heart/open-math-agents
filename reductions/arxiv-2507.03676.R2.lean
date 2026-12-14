import OMAStatements.S_arxiv_2507_03676
import Mathlib

/-!
# Attainment and Lower-Bound Split of Extension Threshold (arxiv-2507.03676)

Splits `IsLeast {d : ℝ | ExtensionAt Δ d} (Δ / (Δ + 1))` for `Δ > 0` into:
1. `H1`: existence of extension at the exact threshold `d = Δ / (Δ + 1)`,
2. `H2`: optimality lower bound `Δ / (Δ + 1) ≤ d` for every admissible `d`.
-/

namespace OMA.R_arxiv_2507_03676_R2

open OMA.S_arxiv_2507_03676

/-- Attainment: `ExtensionAt Δ (Δ / (Δ + 1))` holds for every `Δ > 0`. -/
def H1 : Prop :=
  ∀ Δ : ℕ, 0 < Δ → ExtensionAt Δ ((Δ : ℝ) / (Δ + 1))

/-- Lower bound: every admissible `d` satisfies `Δ / (Δ + 1) ≤ d`. -/
def H2 : Prop :=
  ∀ Δ : ℕ, 0 < Δ → ∀ d : ℝ, ExtensionAt Δ d → ((Δ : ℝ) / (Δ + 1)) ≤ d

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2507_03676.main := by
  intro h1 h2 Δ hΔ
  exact ⟨h1 Δ hΔ, fun d hd => h2 Δ hΔ d hd⟩

end OMA.R_arxiv_2507_03676_R2
