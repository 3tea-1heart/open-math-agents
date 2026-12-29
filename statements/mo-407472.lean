import Mathlib

namespace OMA.S_mo_407472

open Matrix CategoryTheory

abbrev Coord := Fin 28 ⊕ Fin 28

/-- 保持实形式 Q 的整辛群。取题中定义分裂 E₇ 的四次型即得 U-duality 群。 -/
def integralStabilizer (Q : (Coord → ℝ) → ℝ) :
    Subgroup (symplecticGroup (Fin 28) ℤ) where
  carrier := {g | ∀ v, Q ((Int.castRingHom ℝ).mapMatrix g.val *ᵥ v) = Q v}
  one_mem' := by
    intro v
    change Q ((Int.castRingHom ℝ).mapMatrix (1 : Matrix Coord Coord ℤ) *ᵥ v) = Q v
    rw [map_one, one_mulVec]
  mul_mem' := by
    intro g h hg hh v
    change Q ((Int.castRingHom ℝ).mapMatrix (g.val * h.val) *ᵥ v) = Q v
    rw [map_mul, ← mulVec_mulVec, hg, hh]
  inv_mem' := by
    intro g hg v
    have h := hg ((Int.castRingHom ℝ).mapMatrix (g⁻¹).val *ᵥ v)
    have e : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [mulVec_mulVec, ← map_mul, e, map_one, one_mulVec] at h
    exact h.symm

/-- 对任一四次齐次型，商去中心负单位阵后，特征非 2 时各阶 inflation 都是同构。
可取 A 为平凡表示，特别是有理系数和奇素数域系数。 -/
theorem main :
    ∀ (Q : (Coord → ℝ) → ℝ), (∀ (a : ℝ) v, Q (a • v) = a ^ 4 * Q v) →
      ∃ z : integralStabilizer Q, z.val.val = -1 ∧ orderOf z = 2 ∧
        z ∈ Subgroup.center (integralStabilizer Q) ∧
        ∃ _h : (Subgroup.zpowers z).Normal,
          ∀ (k : Type) [Field k], (2 : k) ≠ 0 →
            ∀ (A : Rep k ((integralStabilizer Q) ⧸ Subgroup.zpowers z)) (n : ℕ),
              IsIso (groupCohomology.map (A := A) (QuotientGroup.mk' (Subgroup.zpowers z))
                (𝟙 _) n) := by sorry

end OMA.S_mo_407472
