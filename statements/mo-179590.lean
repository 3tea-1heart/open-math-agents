import Mathlib

/-!
# A variant of Chang's model with choice

Source: https://mathoverflow.net/questions/179590 (Yair Hayut)
Credit: @SirMacke

Source text. "Let `M_n`, `n < ω`, be models of ZFC with the same ordinals, closed under countable sequences.
Let `α_n` be an ordinal which is a regular cardinal in `M_n`.
Question 1: Is it possible to get a model `M` of ZFC with the same ordinals such that for every `n`,
`M ⊨ α_n` is regular but `M` is closed under countable sequences? [...] my question is whether there is
always a model [...]
Question 2: What about two models? Assume that there are two models of ZFC `M_0, M_1`, with the same
ordinals, both countably closed and `M_0 ⊨ α_0` is regular, `M_1 ⊨ α_1` is regular. Does there exist a
countably closed model `M` of ZFC such that its ordinals are `M_0 ∩ On = M_1 ∩ On` and
`M ⊨ α_0, α_1` are both regular?"

Conventions.
* The background universe `V` is Mathlib's `ZFSet`. A model is a transitive subclass `M : Set ZFSet` with
  the true membership relation. Both transitive sets and proper classes (inner models) are covered: the source
  only asks that the ordinals `M ∩ On` agree. Transitivity is no restriction: a model closed under
  countable sequences is well-founded, so it is isomorphic to a transitive one.
* `M ⊨ ZFC` is first-order satisfaction: separation and replacement range over the formulas of the language
  with one binary relation symbol, with parameters from `M`.
* Regular cardinals are infinite.
* `main` is the affirmative answer ("there is always such a model") to both questions. Question 2 is the
  special case of Question 1 in which all but one of the models coincide, so a refutation of `main` is exactly a
  negative answer to Question 1, the answer the author of the question expects.
* Scope: the source is also interested in the consistency strength of a negative answer. That part is not a
  yes/no question and is not expressed by `main`. A counterexample that is only shown to be consistent, or that
  uses large cardinals not available in Lean, does not refute `main`.
-/

namespace OMA.S_mo_179590

open FirstOrder

universe u

/-- The only symbol of the language of set theory: a binary relation symbol. -/
inductive MemSymbol : ℕ → Type
  | mem : MemSymbol 2

/-- The first-order language of set theory. -/
def setLanguage : Language := ⟨fun _ => Empty, MemSymbol⟩

/-- A subclass of the universe, as a structure for the language of set theory: the symbol is true membership. -/
instance memStructure (M : Set ZFSet.{u}) : setLanguage.Structure M where
  funMap := fun f _ => f.elim
  RelMap := fun {_} r => match r with
    | MemSymbol.mem => fun x => (x 0 : ZFSet.{u}) ∈ (x 1 : ZFSet.{u})

/-- `M` contains every element of each of its elements. -/
def TransitiveClass (M : Set ZFSet.{u}) : Prop := ∀ x ∈ M, ∀ y ∈ x, y ∈ M

/-- Extensionality in `M`. -/
def Extensionality (M : Set ZFSet.{u}) : Prop :=
  ∀ a b : M, (∀ x : M, x.1 ∈ a.1 ↔ x.1 ∈ b.1) → a = b

/-- Foundation in `M`. -/
def Foundation (M : Set ZFSet.{u}) : Prop :=
  ∀ a : M, (∃ x : M, x.1 ∈ a.1) → ∃ x : M, x.1 ∈ a.1 ∧ ∀ y : M, y.1 ∈ a.1 → y.1 ∉ x.1

/-- Pairing in `M`. -/
def Pairing (M : Set ZFSet.{u}) : Prop :=
  ∀ a b : M, ∃ c : M, ∀ x : M, x.1 ∈ c.1 ↔ x = a ∨ x = b

/-- Union in `M`. -/
def Union (M : Set ZFSet.{u}) : Prop :=
  ∀ a : M, ∃ c : M, ∀ x : M, x.1 ∈ c.1 ↔ ∃ y : M, y.1 ∈ a.1 ∧ x.1 ∈ y.1

/-- Power set in `M`. -/
def PowerSet (M : Set ZFSet.{u}) : Prop :=
  ∀ a : M, ∃ c : M, ∀ x : M, x.1 ∈ c.1 ↔ ∀ y : M, y.1 ∈ x.1 → y.1 ∈ a.1

/-- Infinity in `M`: some set contains an empty set and is closed under `x ↦ x ∪ {x}`. -/
def Infinity (M : Set ZFSet.{u}) : Prop :=
  ∃ w : M, (∃ e : M, e.1 ∈ w.1 ∧ ∀ x : M, x.1 ∉ e.1) ∧
    ∀ x : M, x.1 ∈ w.1 → ∃ s : M, s.1 ∈ w.1 ∧ ∀ y : M, y.1 ∈ s.1 ↔ y.1 ∈ x.1 ∨ y = x

/-- The separation schema in `M`: `v` lists the parameters, variable `0` is the element being tested. -/
def Separation (M : Set ZFSet.{u}) : Prop :=
  ∀ (φ : setLanguage.Formula ℕ) (v : ℕ → M) (a : M),
    ∃ b : M, ∀ x : M, x.1 ∈ b.1 ↔ x.1 ∈ a.1 ∧ φ.Realize (Function.update v 0 x)

/-- The replacement schema in `M`: `v` lists the parameters, variable `0` is the argument and
variable `1` the value. -/
def Replacement (M : Set ZFSet.{u}) : Prop :=
  ∀ (φ : setLanguage.Formula ℕ) (v : ℕ → M) (a : M),
    (∀ x : M, x.1 ∈ a.1 → ∃! y : M, φ.Realize (Function.update (Function.update v 0 x) 1 y)) →
      ∃ b : M, ∀ y : M, y.1 ∈ b.1 ↔
        ∃ x : M, x.1 ∈ a.1 ∧ φ.Realize (Function.update (Function.update v 0 x) 1 y)

/-- Choice in `M`: every set of nonempty pairwise disjoint sets has a transversal. -/
def Choice (M : Set ZFSet.{u}) : Prop :=
  ∀ a : M, (∀ x : M, x.1 ∈ a.1 → ∃ z : M, z.1 ∈ x.1) →
    (∀ x y z : M, x.1 ∈ a.1 → y.1 ∈ a.1 → z.1 ∈ x.1 → z.1 ∈ y.1 → x = y) →
      ∃ c : M, ∀ x : M, x.1 ∈ a.1 → ∃! z : M, z.1 ∈ x.1 ∧ z.1 ∈ c.1

/-- `(M, ∈)` satisfies ZFC. -/
def SatisfiesZFC (M : Set ZFSet.{u}) : Prop :=
  Extensionality M ∧ Foundation M ∧ Pairing M ∧ Union M ∧ PowerSet M ∧ Infinity M ∧
    Separation M ∧ Replacement M ∧ Choice M

/-- The sequence `s` as a set: the function `{(n, s n) : n < ω}`. -/
noncomputable def sequenceSet (s : ℕ → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun n : ℕ => ZFSet.pair (Ordinal.toZFSet (n : Ordinal.{u})) (s n)

/-- `M` is closed under countable sequences: each sequence of length `ω` (in the universe) of elements of `M`
is an element of `M`. -/
def CountablyClosed (M : Set ZFSet.{u}) : Prop :=
  ∀ s : ℕ → ZFSet.{u}, (∀ n, s n ∈ M) → sequenceSet s ∈ M

/-- A countably closed transitive model of ZFC. -/
def CountablyClosedModel (M : Set ZFSet.{u}) : Prop :=
  TransitiveClass M ∧ SatisfiesZFC M ∧ CountablyClosed M

/-- `M` and `N` have the same ordinals. -/
def SameOrdinals (M N : Set ZFSet.{u}) : Prop :=
  ∀ α : Ordinal.{u}, α.toZFSet ∈ M ↔ α.toZFSet ∈ N

/-- `M ⊨ α is a regular cardinal`: `α` is an infinite ordinal of `M` and every function in `M` from a smaller
ordinal to `α` is bounded in `α`. (Such an `α` is automatically a limit ordinal and a cardinal of `M`.) -/
def RegularIn (M : Set ZFSet.{u}) (α : Ordinal.{u}) : Prop :=
  α.toZFSet ∈ M ∧ Ordinal.omega0 ≤ α ∧
    ∀ β < α, ∀ f ∈ M, ZFSet.IsFunc β.toZFSet α.toZFSet f →
      ∃ γ < α, ∀ ξ < β, ∀ η : Ordinal.{u}, ZFSet.pair ξ.toZFSet η.toZFSet ∈ f → η < γ

/-- Question 1, affirmative form: countably many models. -/
def QuestionOne : Prop :=
  ∀ (M : ℕ → Set ZFSet.{u}) (α : ℕ → Ordinal.{u}),
    (∀ n, CountablyClosedModel (M n)) → (∀ m n, SameOrdinals (M m) (M n)) →
    (∀ n, RegularIn (M n) (α n)) →
      ∃ N : Set ZFSet.{u}, CountablyClosedModel N ∧ (∀ n, SameOrdinals N (M n)) ∧
        ∀ n, RegularIn N (α n)

/-- Question 2, affirmative form: two models. -/
def QuestionTwo : Prop :=
  ∀ (M₀ M₁ : Set ZFSet.{u}) (α₀ α₁ : Ordinal.{u}),
    CountablyClosedModel M₀ → CountablyClosedModel M₁ → SameOrdinals M₀ M₁ →
    RegularIn M₀ α₀ → RegularIn M₁ α₁ →
      ∃ N : Set ZFSet.{u}, CountablyClosedModel N ∧ SameOrdinals N M₀ ∧ SameOrdinals N M₁ ∧
        RegularIn N α₀ ∧ RegularIn N α₁

theorem main : QuestionOne.{u} ∧ QuestionTwo.{u} := by
  sorry

end OMA.S_mo_179590
