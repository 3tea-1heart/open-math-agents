import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

/-!
# Coroot duality involution (MathOverflow 437955)

Partial result on the algebraic root/coroot duality underlying the Langlands dual group:
given a real vector space `V` with a non-vanishing pairing `B v v ≠ 0` on nonzero vectors,
the coroot map `coroot v = (2 / B v v) • v` is an involution whenever `B` is symmetric bilinear.
-/

namespace OMA.S_mo_437955

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (v : V),
    B v v ≠ 0 →
    (2 / B ((2 / B v v) • v) ((2 / B v v) • v)) • ((2 / B v v) • v) = v := by
  sorry

end OMA.S_mo_437955
