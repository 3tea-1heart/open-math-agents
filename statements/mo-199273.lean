import Mathlib

namespace OMA.S_mo_199273

def F {R : Type} [CommSemiring R] (x z : R) : R :=
  3 * x ^ 4 + 11 * z ^ 4

def G {R : Type} [CommSemiring R] (x z : R) : R :=
  20 * x ^ 4 + 11 * x ^ 2 * z ^ 2 + 35 * z ^ 4

/-- 曲面 C × E 的齐次坐标代表。C 的坐标 (x,z,y) 权重为 (1,1,4)，
E 为 Weierstrass 三次曲线。局部环上要求坐标本原。 -/
structure Point (R : Type) [CommRing R] where
  x : R
  z : R
  y : R
  u : R
  v : R
  w : R
  base : IsUnit x ∨ IsUnit z
  cover : y ^ 2 = F x z * G x z
  fiber : IsUnit u ∨ IsUnit v ∨ IsUnit w
  cubic : v ^ 2 * w = u ^ 3 - u * w ^ 2

/-- 四元数代数 (-1,F) 的范数圆锥有本原解。 -/
def normConic {R : Type} [CommRing R] (d : R) : Prop :=
  ∃ a b t : R, (IsUnit a ∨ IsUnit b ∨ IsUnit t) ∧ a ^ 2 + b ^ 2 = d * t ^ 2

/-- 在 F 非零的图上取 (-1,F)，在 F 的零点改用 (-1,G)。
两者在交集上相差平方因子，因为 F G = y²。 -/
def splitsAt {R : Type} [CommRing R] (P : Point R) : Prop :=
  (F P.x P.z ≠ 0 ∧ normConic (F P.x P.z)) ∨
  (F P.x P.z = 0 ∧ G P.x P.z ≠ 0 ∧ normConic (G P.x P.z))

/-- 曲面处处局部有点。相应的范数圆锥在实处和所有奇素数处可解，
在 2 处对每个局部点都不可解。曲面没有有理点。 -/
theorem main :
    (Nonempty (Point ℝ) ∧ ∀ P : Point ℝ, splitsAt P) ∧
    (∀ (p : ℕ) [Fact p.Prime], Nonempty (Point ℤ_[p]) ∧
      ∀ P : Point ℤ_[p], splitsAt P ↔ p ≠ 2) ∧
    IsEmpty (Point ℚ) := by sorry

end OMA.S_mo_199273
