import Mathlib.Init

namespace OMA.S_mo_449582

/-- Sum of `f 0 + f 1 + ... + f (n - 1)` over `Int`. -/
def sumInt (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => sumInt f n + f n

/-- Core algebraic properties of the semisimple 2D TQFT / commutative Frobenius algebra `A_n = (Nat → Int)`
    with pointwise multiplication, unit `1`, trace counit `ε(f) = ∑_{i=0}^{n-1} f i`, and the
    genus-`g` surface partition function recursion `Z(g + 1) = h * Z(g)`:
    (1) Non-degeneracy of the Frobenius pairing `⟨f, g⟩ = ε(f * g)` on `0 ≤ i < n`.
    (2) Symmetry and Frobenius invariance `⟨f * g, k⟩ = ⟨f, g * k⟩`.
    (3) Closed-form genus-`g` partition function `Z(g) = h^g * Z(0)` and cobordism gluing
        multiplicativity `Z(g₁ + g₂) * Z(0) = Z(g₁) * Z(g₂)`. -/
theorem main :
    (∀ (n : Nat) (f : Nat → Int),
      (∀ g : Nat → Int, sumInt (fun i => f i * g i) n = 0) →
      ∀ i : Nat, i < n → f i = 0) ∧
    (∀ (n : Nat) (f g k : Nat → Int),
      sumInt (fun i => (f i * g i) * k i) n = sumInt (fun i => f i * (g i * k i)) n) ∧
    (∀ (Z : Nat → Int) (h : Int),
      (∀ g : Nat, Z (g + 1) = h * Z g) →
      (∀ g : Nat, Z g = h ^ g * Z 0) ∧
      (∀ g₁ g₂ : Nat, Z (g₁ + g₂) * Z 0 = Z g₁ * Z g₂)) := by
  sorry

end OMA.S_mo_449582
