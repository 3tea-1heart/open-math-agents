-- corrects: mo-344519
import Mathlib

/-!
# A simple commensurator of a regular tree lattice

Source: https://mathoverflow.net/questions/344519
Credit: @vince-gonzalez

The post explicitly allows any specific example. We ask for at least one
degree and one lattice. Simplicity is abstract group simplicity.
We use the vertex definition of tree lattice. Stabilizers are finite,
and reciprocal stabilizer orders sum to a finite covolume over vertex
orbits. Both vertex colours are counted. The two orbits of the full
colour-preserving group have stabilizers of equal Haar volume.
Uniformity and density of the commensurator are not assumed.
-/

namespace OMA.S_mo_344519_c2

def Preserving {V : Type} (T : SimpleGraph V) (c : V → Bool) :
    Subgroup (Equiv.Perm V) where
  carrier := {g | (∀ x y, T.Adj (g x) (g y) ↔ T.Adj x y) ∧
    ∀ x, c (g x) = c x}
  one_mem' := ⟨fun _ _ => Iff.rfl, fun _ => rfl⟩
  mul_mem' := by
    intro g h hg hh
    exact ⟨fun x y => (hg.1 (h x) (h y)).trans (hh.1 x y),
      fun x => (hg.2 (h x)).trans (hh.2 x)⟩
  inv_mem' := by
    intro g hg
    constructor
    · intro x y
      simpa using (hg.1 (g⁻¹ x) (g⁻¹ y)).symm
    · intro x
      simpa using (hg.2 (g⁻¹ x)).symm

def TreeLattice {V : Type} (G : Subgroup (Equiv.Perm V))
    (Γ : Subgroup G) : Prop :=
  let stab := fun x : V => {g : Γ // g.val.val x = x}
  (∀ x, Finite (stab x)) ∧
  ∃ D : Set V, (∀ x : V, ∃! y : D, ∃ g : Γ, g.val.val x = y.val) ∧
    Summable (fun y : D => (Nat.card (stab y.val) : ℝ)⁻¹)

def FiniteCosets {G : Type} [Group G] (H K : G → Prop) : Prop :=
  ∃ F : Set G, F.Finite ∧ (∀ x ∈ F, H x) ∧
    ∀ x, H x → ∃ y ∈ F, K (y⁻¹ * x)

def InComm {G : Type} [Group G] (Γ : Subgroup G) (g : G) : Prop :=
  let A := fun x : G => x ∈ Γ
  let B := fun x : G => g⁻¹ * x * g ∈ Γ
  let I := fun x : G => A x ∧ B x
  FiniteCosets A I ∧ FiniteCosets B I

theorem main : ∃ (n : ℕ) (V : Type) (T : SimpleGraph V) (c : V → Bool),
    3 ≤ n ∧ T.IsTree ∧
    (∀ x, Nonempty ({y : V // T.Adj x y} ≃ Fin n)) ∧
    (∀ x y, T.Adj x y → c x ≠ c y) ∧
    ∃ Γ C : Subgroup (Preserving T c),
      TreeLattice (Preserving T c) Γ ∧ (∀ g, g ∈ C ↔ InComm Γ g) ∧
      IsSimpleGroup C := by
  sorry

end OMA.S_mo_344519_c2
