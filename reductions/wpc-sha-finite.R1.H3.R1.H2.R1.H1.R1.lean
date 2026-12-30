import OMAReductions.R_wpc_sha_finite_R1_H3_R1_H2_R1

/-!
Split H1 by 0 < E.Δ vs E.Δ ≤ 0.
-/

namespace OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1_H1_R1

open Classical OMA.S_wpc_sha_finite OMA.R_wpc_sha_finite_R1 OMA.R_wpc_sha_finite_R1_H3_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), 0 < E.Δ → p.Prime →
    Finite {x : TateShafarevichClasses E // ∃ c : LocalCocycles E,
      Quot.mk _ c = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p • c.val g = galoisAction E g P - P}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (p : ℕ), E.Δ ≤ 0 → p.Prime →
    Finite {x : TateShafarevichClasses E // ∃ c : LocalCocycles E,
      Quot.mk _ c = x ∧ ∃ P : CurvePoints E (AlgebraicClosure ℚ),
        ∀ g, p • c.val g = galoisAction E g P - P}

theorem main : H1 → H2 → OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 E _ p
  by_cases h : 0 < E.Δ
  · exact h1 E p h
  · exact h2 E p (not_lt.mp h)

end OMA.R_wpc_sha_finite_R1_H3_R1_H2_R1_H1_R1
