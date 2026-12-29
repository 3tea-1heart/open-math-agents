import Mathlib

namespace OMA.S_mo_324356

abbrev Torus := Circle × Circle

/-- 在 T² × T² 上取两因子面积形式之差。对角线是拉格朗日环面，
两个投影的纤维都是辛除子。即使允许任意连续同伦，对角线的终像也
与每一条这样的纤维相交。因此 Hamiltonian 同位无法将它移入除子的补集。 -/
theorem main :
    ∀ H : C(unitInterval × Torus, Torus × Torus),
      (∀ x : Torus, H (0, x) = (x, x)) →
      ∀ p : Torus, (∃ x y : Torus, H (1, x) = (p, y)) ∧
                   (∃ x y : Torus, H (1, x) = (y, p)) := by sorry

end OMA.S_mo_324356
