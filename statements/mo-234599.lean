import Mathlib

namespace OMA.S_mo_234599

/-- 按固定次序枚举有理端点的闭区间。 -/
noncomputable def ratInterval (n : ℕ) : Set ℝ :=
  let p := (Denumerable.eqv (ℚ × ℚ)).symm n
  Set.Icc (p.1 : ℝ) (p.2 : ℝ)

/-- 取首个与集合有非空闭交集的区间，再取交集的下确界。 -/
noncomputable def representative (s : Set ℝ) : ℝ :=
  let n := sInf {k : ℕ | (s ∩ ratInterval k).Nonempty ∧ IsClosed (s ∩ ratInterval k)}
  sInf (s ∩ ratInterval n)

/-- 每个归约都诱导商集单射。若目标等价类均为 Δ⁰₂ 集，则每个商集单射
都由下面显式给出的归约诱导。 -/
theorem main :
    ∀ E F : Setoid ℝ,
      (∀ f : ℝ → ℝ, (∀ x y, E.r x y ↔ F.r (f x) (f y)) →
        ∃ j : Quotient E ↪ Quotient F, ∀ x, j (Quotient.mk E x) = Quotient.mk F (f x)) ∧
      ((∀ q : Quotient F,
          let C := {y | Quotient.mk F y = q}
          IsGδ C ∧ IsGδ Cᶜ) →
        ∀ j : Quotient E ↪ Quotient F,
          let f := fun x => representative {y | Quotient.mk F y = j (Quotient.mk E x)}
          (∀ x, Quotient.mk F (f x) = j (Quotient.mk E x)) ∧
          (∀ x y, E.r x y ↔ F.r (f x) (f y))) := by sorry

end OMA.S_mo_234599
