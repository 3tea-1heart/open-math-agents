-- corrects: mo-320157
import Mathlib

/-!
# Permutative Yang-Baxter monoids: is every finitely generated one finite?

Source: https://mathoverflow.net/questions/320157
Credit: @yhay81

The source considers a map `T : X² → X²`, `T(x, y) = (f(x, y), g(x, y))`. An element `1` is an
identity if `T(1, x) = (x, 1)` and `T(x, 1) = (1, x)` for all `x`. `T` is permutative if it
satisfies the Yang-Baxter equation, has an identity `1`, and for all `x, y` there is some `n` with
`Tⁿ(x, y) = (1, r)` for some `r`. Among its separate questions the source asks: "Is every finitely
generated permutative Yang-Baxter monoid necessarily finite?" The theorem below states exactly this
claim, for all permutative `(X, T)`.

The former edition stated only a side remark of the source, that the identity is unique.

Convention: `S` generates `X` if the only subset of `X` that contains `S` and `1` and is closed
under `f` and `g` is `X` itself. The source also derives a monoid operation `x ∘ y` from `T`, by
`Tⁿ(x, y) = (1, x ∘ y)`; a subset closed under `f` and `g` is closed under it too, so listing it as
a further operation would not change which sets generate.

Not covered: the other questions of the source (further natural examples, a characterization of
the permutative Yang-Baxter monoids on one generator, and whether the finite ones generate the
variety of all `(X, T)` satisfying the Yang-Baxter equation).
-/

namespace OMA.S_mo_320157_c2

/-- `e` is an identity of `T`. -/
def IsIdentity {X : Type} (T : X × X → X × X) (e : X) : Prop :=
  ∀ x, T (e, x) = (x, e) ∧ T (x, e) = (e, x)

/-- `T × 1_X` on `X³ = X × X × X`. -/
def T₁ {X : Type} (T : X × X → X × X) (p : X × X × X) : X × X × X :=
  ((T (p.1, p.2.1)).1, (T (p.1, p.2.1)).2, p.2.2)

/-- `1_X × T` on `X³ = X × X × X`. -/
def T₂ {X : Type} (T : X × X → X × X) (p : X × X × X) : X × X × X :=
  (p.1, (T (p.2.1, p.2.2)).1, (T (p.2.1, p.2.2)).2)

/-- The Yang-Baxter equation `(T × 1)(1 × T)(T × 1) = (1 × T)(T × 1)(1 × T)`. -/
def YangBaxter {X : Type} (T : X × X → X × X) : Prop :=
  ∀ p, T₁ T (T₂ T (T₁ T p)) = T₂ T (T₁ T (T₂ T p))

/-- `T` is permutative with identity `e`. -/
def Permutative {X : Type} (T : X × X → X × X) (e : X) : Prop :=
  YangBaxter T ∧ IsIdentity T e ∧ ∀ x y : X, ∃ (n : ℕ) (r : X), T^[n] (x, y) = (e, r)

/-- `S` generates `(X, T, e)`: the only subset that contains `S` and `e` and is closed under both
components of `T` is all of `X`. -/
def Generates {X : Type} (T : X × X → X × X) (e : X) (S : Set X) : Prop :=
  ∀ Y : Set X, S ⊆ Y → e ∈ Y →
    (∀ x ∈ Y, ∀ y ∈ Y, (T (x, y)).1 ∈ Y ∧ (T (x, y)).2 ∈ Y) → Y = Set.univ

/-- Every finitely generated permutative Yang-Baxter monoid is finite. -/
theorem main :
    ∀ (X : Type) (T : X × X → X × X) (e : X),
      Permutative T e → (∃ S : Set X, S.Finite ∧ Generates T e S) → Finite X := by
  sorry

end OMA.S_mo_320157_c2
