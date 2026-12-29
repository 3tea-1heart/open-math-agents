import Mathlib

namespace OMA.S_mo_224052

open Metric Set

/-- 开集上的每一对点都可由该开集的双全纯自同构互相移到。 -/
def HolomorphicallyHomogeneous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : Set E) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∃ g h : E → E,
    MapsTo g U U ∧ MapsTo h U U ∧ InvOn h g U U ∧
    DifferentiableOn ℂ g U ∧ DifferentiableOn ℂ h U ∧ g x = y

/-- 从单位多圆盘删去一个相对闭集，且该集包含于某个非恒零全纯函数的零集。
所得开集全纯齐性当且仅当删去的集合为空。这里函数空间使用上确界范数。 -/
theorem main :
    ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
      let D := ball (0 : Fin n → ℂ) 1
      IsOpen U → U ⊆ D → DifferentiableOn ℂ f D →
      (∃ b ∈ D, f b ≠ 0) → (∀ z ∈ D, f z ≠ 0 → z ∈ U) →
      (HolomorphicallyHomogeneous U ↔ U = D) := by sorry

end OMA.S_mo_224052
