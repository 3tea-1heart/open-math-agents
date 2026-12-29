import Mathlib

/-!
# Double-Negation Lawvere–Tierney Nucleus in Heyting Algebras (MathOverflow 490190)

In any Heyting algebra `H` (modeling the subobject lattice in the internal logic of a
realizability topos):
1. Residuation adjunction `((a ⇨ b) ⊓ a ≤ b)`, `a ⇨ a = ⊤`, and `a ≤ b ↔ a ⇨ b = ⊤`.
2. Double negation `j(a) = aᶜᶜ` is a Lawvere–Tierney nucleus: inflationary (`a ≤ aᶜᶜ`),
   monotone, idempotent (`aᶜᶜᶜᶜ = aᶜᶜ` and `aᶜᶜᶜ = aᶜ`), and meet-preserving (`(a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ`).
3. Glivenko double-negation excluded middle `(a ⊔ aᶜ)ᶜᶜ = ⊤` and double-negation stability
   of Peirce's law: if `aᶜᶜ = a`, then `((a ⇨ b) ⇨ a) ≤ a`.
-/

namespace OMA.S_mo_490190

theorem main :
    ∀ (H : Type) [HeytingAlgebra H] (a b : H),
      ((a ⇨ b) ⊓ a ≤ b) ∧
      (a ⇨ a = ⊤) ∧
      (a ≤ b ↔ a ⇨ b = ⊤) ∧
      (a ≤ aᶜᶜ) ∧
      (aᶜᶜᶜ = aᶜ) ∧
      ((a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ) ∧
      ((a ⊔ aᶜ)ᶜᶜ = ⊤) ∧
      (aᶜᶜ = a → ((a ⇨ b) ⇨ a) ≤ a) := by
  sorry

end OMA.S_mo_490190
