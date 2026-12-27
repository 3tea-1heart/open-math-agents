import Mathlib.Init

/-!
# Two identical objects circling the center of mass periodically in GR

Source: https://mathoverflow.net/questions/405118

Partial formalization of equal-mass two-body center-of-mass symmetry in `ℤ³`:
if `p₁ + p₂ = 0`, then `p₂ = -p₁` and the squared separation equals `4 * ‖p₁‖²`.
-/

namespace OMA.S_mo_405118

def dot (u v : Int × Int × Int) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def sub (u v : Int × Int × Int) : Int × Int × Int :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

theorem main :
    ∀ p₁ p₂ : Int × Int × Int,
      p₁.1 + p₂.1 = 0 → p₁.2.1 + p₂.2.1 = 0 → p₁.2.2 + p₂.2.2 = 0 →
      (p₂ = (-p₁.1, -p₁.2.1, -p₁.2.2)) ∧
      (dot (sub p₁ p₂) (sub p₁ p₂) = 4 * dot p₁ p₁) := by
  sorry

end OMA.S_mo_405118
