-- corrects: mo-258760
import Mathlib

/-!
# Homeomorphic hypersurface germs and the homotopy type of their projectivised tangent cones

Source: https://mathoverflow.net/questions/258760
Credit: @SirMacke

Let `f, g : (ℂⁿ, 0) → (ℂ, 0)` be germs of analytic functions with isolated singularities, such that
the tangent cone `C(V(f), 0)` is a hyperplane, and suppose that there is a homeomorphism of germs
`(ℂⁿ, V(f), 0) → (ℂⁿ, V(g), 0)`. Question 1: do `ℙC(V(f), 0)` and `ℙC(V(g), 0)` have the same
homotopy type?

What changed: the original statement was "question 1 for all germs, or question 2 for all germs". A
proof of this disjunction for one of the two would leave the other open, and a counterexample to
question 1 would not refute it. Here question 1 is stated alone.

## Conventions

* `ℂⁿ` is `Fin n → ℂ`.
* If `f = f_m + f_(m+1) + ⋯` with `f_k` homogeneous of degree `k` and `f_m ≠ 0`, the tangent cone is
  `C(V(f), 0) = V(f_m)`. Here `f_k(v) = p k (fun _ => v)` for the power series `p` of `f` at 0.
* Isolated singularity: `df ≠ 0` on a punctured neighbourhood of 0.
* A homeomorphism of germs of pairs: open neighbourhoods `U, U'` of 0 and a homeomorphism
  `φ : U ≃ₜ U'` with `φ 0 = 0` and `φ (U ∩ V(f)) = U' ∩ V(g)`.
* `ℙC` is the quotient of `C ∖ {0}` by `v ∼ c • v` (`c ≠ 0`), with the quotient topology.

## Not covered

Question 2, on `C(V(f), 0) ∖ {0}` and `C(V(g), 0) ∖ {0}`, and question 3, on the minimal extra
hypotheses.
-/

namespace OMA.S_mo_258760_c2

open Topology

/-- `C` is the tangent cone `V(f_m)` of `V(f)` at `0`, where `f_m` is the lowest-degree nonzero
homogeneous term of the power series of `f` at `0`. -/
def IsTangentCone {n : ℕ} (f : (Fin n → ℂ) → ℂ) (C : Set (Fin n → ℂ)) : Prop :=
  ∃ p : FormalMultilinearSeries ℂ (Fin n → ℂ) ℂ, HasFPowerSeriesAt f p 0 ∧
    ∃ m : ℕ, (∀ k < m, ∀ v, p k (fun _ => v) = 0) ∧ (∃ w, p m (fun _ => w) ≠ 0) ∧
      C = {v | p m (fun _ => v) = 0}

/-- `f : (ℂⁿ, 0) → (ℂ, 0)` is an analytic germ with an isolated singularity at `0`. -/
def IsIsolatedSingularityGerm {n : ℕ} (f : (Fin n → ℂ) → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ ∀ᶠ x in 𝓝[≠] (0 : Fin n → ℂ), fderiv ℂ f x ≠ 0

/-- A homeomorphism of germs of pairs `(ℂⁿ, V(f), 0) → (ℂⁿ, V(g), 0)`. -/
def GermPairHomeomorphic {n : ℕ} (f g : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (U U' : Set (Fin n → ℂ)) (hU : IsOpen U) (hU' : IsOpen U') (h0 : (0 : Fin n → ℂ) ∈ U)
    (h0' : (0 : Fin n → ℂ) ∈ U') (φ : U ≃ₜ U'),
    φ ⟨0, h0⟩ = ⟨0, h0'⟩ ∧ ∀ x : U, f x = 0 ↔ g (φ x) = 0

/-- The relation `v ∼ c • v` (`c ≠ 0`) on `C ∖ {0}`. -/
def projSetoid {n : ℕ} (C : Set (Fin n → ℂ)) : Setoid ↥(C \ {0}) where
  r x y := ∃ c : ℂ, c ≠ 0 ∧ (y : Fin n → ℂ) = c • (x : Fin n → ℂ)
  iseqv := by
    refine ⟨fun x => ⟨1, one_ne_zero, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨c, hc, h⟩
      exact ⟨c⁻¹, inv_ne_zero hc, by rw [h, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    · rintro x y z ⟨c, hc, h⟩ ⟨d, hd, h'⟩
      exact ⟨d * c, mul_ne_zero hd hc, by rw [h', h, smul_smul]⟩

/-- The projectivized cone `ℙC = (C ∖ {0}) / ℂˣ`, with the quotient topology. -/
abbrev ProjCone {n : ℕ} (C : Set (Fin n → ℂ)) : Type := Quotient (projSetoid C)

/-- The hypotheses of the question. -/
def Hyp {n : ℕ} (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)) : Prop :=
  IsIsolatedSingularityGerm f ∧ IsIsolatedSingularityGerm g ∧
    IsTangentCone f Cf ∧ IsTangentCone g Cg ∧
    (∃ ℓ : (Fin n → ℂ) →L[ℂ] ℂ, ℓ ≠ 0 ∧ Cf = {v | ℓ v = 0}) ∧
    GermPairHomeomorphic f g

/-- Question 1: the projectivised tangent cones have the same homotopy type. -/
theorem main :
    ∀ (n : ℕ) (f g : (Fin n → ℂ) → ℂ) (Cf Cg : Set (Fin n → ℂ)),
      Hyp f g Cf Cg →
        Nonempty (ContinuousMap.HomotopyEquiv (ProjCone Cf) (ProjCone Cg)) := by
  sorry

end OMA.S_mo_258760_c2
