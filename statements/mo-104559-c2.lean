-- corrects: mo-104559
import Mathlib

/-!
# Primitive ideal space of the complex convolution algebra of an infinite discrete group

Source: https://mathoverflow.net/questions/104559
The author clarifies the meaning of Prim in comment 269232.
-/

namespace OMA.S_mo_104559_c2

variable {G : Type} [Group G]

def InL1 (f : G → ℂ) : Prop := Summable (fun x => ‖f x‖)

noncomputable def conv (f g : G → ℂ) (x : G) : ℂ :=
  ∑' y : G, f y * g (y⁻¹ * x)

structure ProperLeft (L : Set (G → ℂ)) : Prop where
  inside : ∀ f ∈ L, InL1 f
  zero : 0 ∈ L
  sub : ∀ f ∈ L, ∀ g ∈ L, f - g ∈ L
  smul : ∀ (c : ℂ), ∀ f ∈ L, c • f ∈ L
  absorb : ∀ f : G → ℂ, InL1 f → ∀ g ∈ L, conv f g ∈ L
  proper : ∃ f : G → ℂ, InL1 f ∧ f ∉ L

/-- Annihilator of a simple left module, presented as a quotient by a maximal left ideal. -/
def Primitive (P : Set (G → ℂ)) : Prop :=
  ∃ L : Set (G → ℂ), ProperLeft L ∧
    (∀ M : Set (G → ℂ), ProperLeft M → L ⊆ M → M = L) ∧
    P = {f | InL1 f ∧ ∀ g : G → ℂ, InL1 g → conv f g ∈ L}

def Prim (H : Type) [Group H] := {P : Set (H → ℂ) // Primitive P}

instance : TopologicalSpace (Prim G) :=
  TopologicalSpace.generateFrom
    {U | ∃ f : G → ℂ, InL1 f ∧ U = {P : Prim G | f ∉ P.val}}

theorem main : ∀ (H : Type) [Group H] [Infinite H],
    T2Space (Prim H) ↔ ∀ x : H, (Set.range fun y : H => y * x * y⁻¹).Finite := by
  sorry

end OMA.S_mo_104559_c2
