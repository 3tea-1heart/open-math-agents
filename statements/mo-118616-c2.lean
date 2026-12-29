-- corrects: mo-118616
import Mathlib

/-!
# Cocycles for the right and left regular representations on ℓ₂(G)

Source: https://mathoverflow.net/questions/118616
Credit: @yhay81

For a group `G` and a function `f : G → ℂ`, let `(λ_g f)(x) = f (g⁻¹ x)` and `(ρ_g f)(x) = f (x g)`.
The question: if `ρ_g f - f` belongs to `ℓ₂(G)` for every `g`, does `λ_g f - f` belong to `ℓ₂(G)` for
every `g`? The theorem below states the affirmative answer, for all groups `G` and all `f`.
It is false. The answer by Misha gives a counterexample on the infinite dihedral group, and the
refutation follows that idea, with a step function on the integers. The source calls amenable `G`
the case that seems most interesting; the infinite dihedral group is amenable, since it has an
infinite cyclic subgroup of index 2.

The former edition assumed that `G` is commutative; the source makes no such assumption.

Conventions: `G` is a discrete group, `f` is an arbitrary complex function, and membership in
`ℓ₂(G)` is Mathlib's `Memℓp _ 2`.

Not treated: the follow-up question, which asks for the smallest subspace `W` between `ℓ₂(G)` and the
space of all functions that contains the differences `λ_g f - f` for all such `f`.
-/

namespace OMA.S_mo_118616_c2

/-- The left regular representation, `(λ_g f)(x) = f (g⁻¹ x)`. -/
def leftReg {G : Type} [Group G] (g : G) (f : G → ℂ) : G → ℂ := fun x => f (g⁻¹ * x)

/-- The right regular representation, `(ρ_g f)(x) = f (x g)`. -/
def rightReg {G : Type} [Group G] (g : G) (f : G → ℂ) : G → ℂ := fun x => f (x * g)

theorem main : ∀ (G : Type) [Group G] (f : G → ℂ),
    (∀ g : G, Memℓp (rightReg g f - f) 2) → ∀ g : G, Memℓp (leftReg g f - f) 2 := by
  sorry

end OMA.S_mo_118616_c2
