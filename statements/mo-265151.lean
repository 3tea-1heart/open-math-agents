import Mathlib

namespace OMA.S_mo_265151

open CategoryTheory CategoryTheory.Limits

/-- 在自函子按自然同构取类所得的复合幺半群中，取与所有移位交换的可逆元。
这里记录的是保移位自等价的底层函子同构类。 -/
noncomputable abbrev gradedAut (D : Type*) [Category* D] [HasShift D ℤ] :=
  letI := endofunctorMonoidalCategory D
  (↥(Submonoid.centralizer (Set.range (fun n : ℤ => toSkeleton (shiftFunctor D n)))))ˣ

/-- 非零 Abelian 范畴的有界导出范畴给出的两项识别约束。
移位在保移位自等价群的中心嵌入 ℤ。在任何实现了全部移位的函子族中，
这些移位的代表构成收缩关系下的无限反链。 -/
theorem main :
    ∀ (A : Type 1) [Category.{0} A] [Abelian A] [HasDerivedCategory.{1} A],
      (∃ X : A, ¬ IsZero X) →
      let D := DerivedCategory.Bounded A
      (∃ s : Multiplicative ℤ →* Subgroup.center (gradedAut D),
        Function.Injective s ∧
        ∀ n : ℤ, (s (Multiplicative.ofAdd n)).val.val.val = toSkeleton (shiftFunctor D n)) ∧
      (∀ X : D, ¬ IsZero X → ∀ m n : ℤ,
        Nonempty (Retract (X⟦m⟧) (X⟦n⟧)) ↔ m = n) ∧
      (∀ (E : Type 1) [Category.{1} E] (R : E ⥤ (D ⥤ D)),
        (∀ n : ℤ, R.essImage (shiftFunctor D n)) →
        ∃ f : ℤ → E, ∀ m n : ℤ, Nonempty (Retract (f m) (f n)) ↔ m = n) := by sorry

end OMA.S_mo_265151
