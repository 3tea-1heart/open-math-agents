-- corrects: mo-466606
import Mathlib

/-!
# In Morse–Kelley set theory the universal class is the von Neumann universe

Source: https://mathoverflow.net/questions/466606
Credit: @yhay81

The question: is `U = V` provable in MK, where `U = {x : ∃ y, x ∈ y}` is the class of all sets and
`V` is the von Neumann universe?

The former edition compared two classes over Mathlib's `ZFSet`, which is one particular model. Here
the axioms of MK are written out and the equality is asserted in every model `(M, ∈)` of them. The
axioms form a first-order theory and the conclusion is a first-order statement, so by Gödel's
completeness theorem this is provability in MK.

Of the axioms the source quotes only the comprehension scheme; the list used here is the one of the
appendix of Kelley's *General Topology*. Everything in `M` is a class, and a set is a class that is a member of some
class. The comprehension scheme is `IsMK.classification`: it runs over all first-order formulas in
the language of `∈`, with class parameters and class quantifiers, by means of Mathlib's
`Set.Definable₁`. The proof file also checks that `IsMK` has a model (`isMK_classes`).

`V` is the union of the stages `V_α = ⋃_{β < α} 𝒫(V_β)`, `α` an ordinal, so that `V_0 = ∅`,
`V_{α+1} = 𝒫(V_α)` and `V_λ = ⋃_{β < λ} V_β` for limit `λ`. The function `α ↦ V_α` is itself a class
of the model. `main` says that this function, `U` and `V` exist and are unique, and that `U = V`.

The approach (construct the hierarchy, then show that every set occurs in a stage) is the one that
Alec Rhea describes in a comment under the question.
-/

namespace OMA.S_mo_466606_c2

open FirstOrder

universe u

/-- The only relation symbol, for membership; it is binary. -/
inductive MemRel : ℕ → Type
  | mem : MemRel 2

/-- The first-order language of set theory: no function symbols, one binary relation symbol. -/
def setLang : Language := ⟨fun _ => Empty, MemRel⟩

/-- The structure for `setLang` on `M` in which the relation symbol is interpreted by `E`. -/
abbrev setStructure {M : Type u} (E : M → M → Prop) : setLang.Structure M where
  funMap := fun f => f.elim
  RelMap := fun r v => match r with
    | .mem => E (v 0) (v 1)

section

variable {M : Type u} (E : M → M → Prop)

/-- `x` is a set: a member of some class. -/
def IsSet (x : M) : Prop := ∃ y, E x y

/-- `x ⊆ y`. -/
def Sub (x y : M) : Prop := ∀ z, E z x → E z y

/-- `p = {a, b}`. -/
def IsUPair (p a b : M) : Prop := ∀ z, E z p ↔ z = a ∨ z = b

/-- `p = (a, b) = {{a}, {a, b}}`. -/
def IsOPair (p a b : M) : Prop := ∃ s t, IsUPair E s a a ∧ IsUPair E t a b ∧ IsUPair E p s t

/-- `(a, b) ∈ f`. -/
def Maps (f a b : M) : Prop := ∃ p, IsOPair E p a b ∧ E p f

/-- `f` is a function: a class of ordered pairs which is single-valued. -/
def IsFunction (f : M) : Prop :=
  (∀ p, E p f → ∃ a b, IsOPair E p a b) ∧ ∀ a b c, Maps E f a b → Maps E f a c → b = c

/-- The axioms of Morse–Kelley set theory for the membership relation `E`. -/
structure IsMK : Prop where
  /-- Classes with the same members are equal. -/
  extent : ∀ a b, (∀ x, E x a ↔ E x b) → a = b
  /-- For every formula `φ` with parameters there is a class `{x : x is a set and φ(x)}`. -/
  classification : ∀ P : Set M,
    (letI := setStructure E; (Set.univ : Set M).Definable₁ setLang P) →
      ∃ c, ∀ x, E x c ↔ IsSet E x ∧ x ∈ P
  /-- For a set `x` there is a set having all subclasses of `x` as members. -/
  subsets : ∀ x, IsSet E x → ∃ y, IsSet E y ∧ ∀ z, Sub E z x → E z y
  /-- The union of two sets is a set. -/
  union : ∀ x y z, IsSet E x → IsSet E y → (∀ u, E u z ↔ E u x ∨ E u y) → IsSet E z
  /-- If the domain of a function is a set, then so is its range. -/
  substitution : ∀ f d r, IsFunction E f → (∀ a, E a d ↔ ∃ b, Maps E f a b) →
    (∀ b, E b r ↔ ∃ a, Maps E f a b) → IsSet E d → IsSet E r
  /-- The union of the members of a set is a set. -/
  amalgamation : ∀ x z, IsSet E x → (∀ u, E u z ↔ ∃ y, E y x ∧ E u y) → IsSet E z
  /-- A nonempty class has a member that is disjoint from it. -/
  regularity : ∀ x, (∃ y, E y x) → ∃ y, E y x ∧ ∀ z, ¬ (E z x ∧ E z y)
  /-- There is a set which contains `∅` and with every `x` also `x ∪ {x}`. -/
  infinity : ∃ y, IsSet E y ∧ (∃ e, E e y ∧ ∀ z, ¬ E z e) ∧
    ∀ x, E x y → ∃ s, E s y ∧ ∀ u, E u s ↔ E u x ∨ u = x
  /-- There is a function `c` with `c(x) ∈ x`, defined for all nonempty sets `x`. -/
  choice : ∃ c, IsFunction E c ∧ (∀ x, (∃ y, Maps E c x y) ↔ IsSet E x ∧ ∃ z, E z x) ∧
    ∀ x y, Maps E c x y → E y x

/-- `a` is an ordinal: transitive, and any two members are equal or comparable by membership. -/
def IsOrdinal (a : M) : Prop :=
  (∀ x, E x a → Sub E x a) ∧ ∀ x y, E x a → E y a → E x y ∨ x = y ∨ E y x

/-- `F` is the function `α ↦ V_α` on the class of all ordinals that are sets, where
`V_α = ⋃_{β ∈ α} 𝒫(V_β)`. -/
def IsHierarchy (F : M) : Prop :=
  IsFunction E F ∧ (∀ a, (∃ v, Maps E F a v) ↔ IsSet E a ∧ IsOrdinal E a) ∧
    ∀ a v, Maps E F a v → ∀ x, E x v ↔ ∃ b w, E b a ∧ Maps E F b w ∧ Sub E x w

/-- `U = {x : ∃ y, x ∈ y}`. -/
def IsUniversalClass (U : M) : Prop := ∀ x, E x U ↔ ∃ y, E x y

/-- `V` is the von Neumann universe, the union of all stages `V_α`. -/
def IsVonNeumannUniverse (V : M) : Prop :=
  ∃ F, IsHierarchy E F ∧ ∀ x, E x V ↔ ∃ a v, Maps E F a v ∧ E x v

end

theorem main : ∀ (M : Type u) (E : M → M → Prop), IsMK E →
    (∃! F, IsHierarchy E F) ∧ (∃! U, IsUniversalClass E U) ∧ (∃! V, IsVonNeumannUniverse E V) ∧
      ∀ U V, IsUniversalClass E U → IsVonNeumannUniverse E V → U = V := by
  sorry

end OMA.S_mo_466606_c2
