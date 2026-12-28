import OMAStatements.S_arxiv_2608_06625
import Mathlib

/-!
# Zero-Winding Discharge and Positive-vs-Negative Cable Split (arxiv-2608.06625)

Unconditionally discharges `q = 0` from `1 < p` and `p.Coprime q.natAbs`, and separates the
ribbon-concordance cable conjecture into positive longitudinal winding (`0 < q`) and
negative longitudinal winding (`q < 0`).
-/

namespace OMA.R_arxiv_2608_06625_R2

open OMA.S_arxiv_2608_06625

/-- Positive longitudinal winding `0 < q`. -/
def H1 : Prop :=
  ∀ (p : ℕ) (q : ℤ), 1 < p → 0 < q → p.Coprime q.natAbs →
    ∀ K C J : ℝ → E, IsCable p q K C → IsKnot J → ¬ KnotIsotopic J unknot →
      RibbonConcordant J C → ∃ K' : ℝ → E, IsCable p q K' J

/-- Negative longitudinal winding `q < 0`. -/
def H2 : Prop :=
  ∀ (p : ℕ) (q : ℤ), 1 < p → q < 0 → p.Coprime q.natAbs →
    ∀ K C J : ℝ → E, IsCable p q K C → IsKnot J → ¬ KnotIsotopic J unknot →
      RibbonConcordant J C → ∃ K' : ℝ → E, IsCable p q K' J

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2608_06625.main := by
  intro h1 h2 p q hp hcop K C J hcab hJ hunk hrib
  rcases lt_trichotomy q 0 with hneg | rfl | hpos
  · exact h2 p q hp hneg hcop K C J hcab hJ hunk hrib
  · exfalso
    have hp1 : p = 1 := by simpa [Nat.Coprime] using hcop
    omega
  · exact h1 p q hp hpos hcop K C J hcab hJ hunk hrib

end OMA.R_arxiv_2608_06625_R2
