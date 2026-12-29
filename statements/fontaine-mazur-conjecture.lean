import Mathlib

namespace OMA.S_fontaine_mazur_conjecture

/-- 取值于 p 进代数闭包的圆分特征的 r 次幂。 -/
noncomputable def tateCharacter (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (r : ℤ) :
    Gal(AlgebraicClosure K/K) →* (PadicAlgCl p)ˣ :=
  (Units.map ((algebraMap ℚ_[p] (PadicAlgCl p)).comp
    (algebraMap ℤ_[p] ℚ_[p])).toMonoidHom).comp <|
      (zpowGroupHom r).comp <| (cyclotomicCharacter (AlgebraicClosure K) p).comp
        (MulSemiringAction.toRingAut Gal(AlgebraicClosure K/K) (AlgebraicClosure K))

/-- Fontaine–Mazur 的零维情形。连续不可约表示解去 r 次 Tate 扭转后有有限像，
当且仅当它嵌入某个有限 Galois 扩张 L/K 的几何点函数空间的 r 次扭转。
这里 Hom_K(L, K̄) 是 Spec L 的几何点集，函数空间给出零次 étale 上同调的具体模型。 -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime]
      (n : ℕ) [NeZero n]
      (ρ : Representation (PadicAlgCl p) Gal(AlgebraicClosure K/K) (Fin n → PadicAlgCl p)),
      (∀ v, Continuous (fun g => ρ g v)) →
      ρ.IsIrreducible →
      ∀ r : ℤ,
        (Set.range (fun g v => (tateCharacter K p r g)⁻¹ • ρ g v)).Finite ↔
        ∃ L : IntermediateField K (AlgebraicClosure K),
          FiniteDimensional K L ∧ IsGalois K L ∧
          ∃ i : (Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p]
              ((L →ₐ[K] AlgebraicClosure K) → PadicAlgCl p),
            Function.Injective i ∧
            ∀ g v x, i (ρ g v) x =
              tateCharacter K p r g • i v ((g⁻¹).toAlgHom.comp x) := by sorry

end OMA.S_fontaine_mazur_conjecture
