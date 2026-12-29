import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_WeierstrassCurve_modThreeOrFiveIrreducible.lean

-- The isogeny argument is adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Excluding an Eisenstein congruence at five

A stable line supplies a quadratic kernel for a five-isogeny. Its modular
parameter and the rational root of the three-division polynomial would
give a simultaneous parametrisation of the same j-invariant. The rational
points of the curve of level fifteen rule this out for coprime invariants.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1

open WeierstrassCurve
open scoped Classical

def H1 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (let K := AlgebraicClosure ℚ
     ∀ P : (W.baseChange K).toAffine.Point, P ≠ 0 → 5 • P = 0 →
       ∃ σ : K ≃ₐ[ℚ] K, ∀ n : ℕ, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P ≠ n • P) →
    ∀ T : ℕ, 0 < T → ∃ q : ℕ, q.Prime ∧ ¬ q ∣ T ∧ ¬ (q : ℤ) ∣ W.Δ ∧
      (Nat.card (W.map (Int.castRingHom (ZMod q))).toAffine.Point : ZMod 5) ≠ 0

def H2 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    let K := AlgebraicClosure ℚ
    ∀ P : (W.baseChange K).toAffine.Point, P ≠ 0 → 5 • P = 0 →
      (∀ σ : K ≃ₐ[ℚ] K, ∃ n : ℕ, Affine.Point.map (W' := W.toAffine) σ.toAlgHom P = n • P) →
      ∃ v : ℚ, (v^2 + 10*v + 5)^3 * (W.Δ : ℚ) = (W.c₄ : ℚ)^3 * v

def H3 : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∃ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x = 0) →
    ∃ u : ℚ, (u+27)*(u+3)^3*(W.Δ : ℚ) = (W.c₄ : ℚ)^3*u

def H4 : Prop :=
  ∀ c d : ℤ, d ≠ 0 → IsCoprime c d → ∀ u v : ℚ,
    (u+27)*(u+3)^3*(d : ℚ) = (c : ℚ)^3*u →
    (v^2+10*v+5)^3*(d : ℚ) = (c : ℚ)^3*v → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro density five three incompatible W hΔ hc hr
  refine density W hΔ (fun P hp h5 => ?_)
  by_contra bad
  push Not at bad
  obtain ⟨v,hv⟩ := five W hΔ P hp h5 bad
  obtain ⟨u,hu⟩ := three W hΔ hr
  exact incompatible W.c₄ W.Δ hΔ hc u v hu hv

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
