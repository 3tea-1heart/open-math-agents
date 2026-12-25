import Mathlib

/-!
# $V$ as a $HOD$ of its class generic extension

Source: https://mathoverflow.net/questions/222497
Credit: @SirMacke

The question: does any model `V` of ZFC have a cofinality preserving class generic extension `V[G]`
such that `HOD^{V[G]} = V`?  (Roguski, and Fuchs, Hamkins and Reitz, obtain `HOD^{V[G]} = V` by
forcings that collapse cardinals.)

Conventions.
* As usual for statements about generic extensions, `V` ranges over the countable transitive models
  of ZFC; countability guarantees that generic filters exist.
* A class of `M` is a subset of `M` definable over `(M, ∈)` by a first-order formula with parameters
  in `M`.  A class forcing is a preorder with a largest element whose domain and order are classes
  of `M`.  A filter is generic if it meets every dense class.  Set forcings are included.
* `M[G]` is the set of values `τ_G` for `τ ∈ M`.  Members of `τ` that are not of the form `(σ, p)`
  with `p ∈ G` are ignored, so there is no need to single out the names.  Class forcing can destroy
  ZFC, hence `M[G]` is required to satisfy ZFC.
* `HOD` is computed in `M[G]` in the language `{∈}`, without a predicate for `M` or `G`.  For
  transitive models of ZFC, definability from ordinals over the whole model agrees with the usual
  definition of ordinal definability by the reflection principle.
* Cofinality preserving: every ordinal of `M` has the same cofinality in `M` and in `M[G]`.
-/

namespace OMA.S_mo_222497

/-- Formulas of the language of set theory in de Bruijn style: `all` binds the variable `0`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment `v` shifted by one, with the value `x` for the variable `0`. -/
def cons (x : ZFSet.{0}) (v : ℕ → ZFSet.{0}) : ℕ → ZFSet.{0}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure `(M, ∈)`. -/
def Sat (M : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat M p v
  | .and p q, v => Sat M p v ∧ Sat M q v
  | .all p, v => ∀ x ∈ M, Sat M p (cons x v)

/-- `M` is a transitive model of ZFC.  Extensionality and foundation hold in every transitive set. -/
structure IsZFCModel (M : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  omega : ZFSet.omega ∈ M
  pair : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  power : ∀ x ∈ M, ∃ y ∈ M, ∀ z ∈ M, z ⊆ x → z ∈ y
  sep : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat M p (cons x v)
  coll : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃ y ∈ M, Sat M p (cons y (cons x v))) →
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, Sat M p (cons y (cons x v))
  choice : ∀ a ∈ M, (∀ x ∈ a, x ≠ ∅) → (∀ x ∈ a, ∀ y ∈ a, x ≠ y → x ∩ y = ∅) →
    ∃ c ∈ M, ∀ x ∈ a, ∃! z, z ∈ x ∧ z ∈ c

/-- `S` is a class of `M`: a subset of `M` definable over `(M, ∈)` with parameters in `M`. -/
def IsClassOf (M S : Set ZFSet.{0}) : Prop :=
  S ⊆ M ∧ ∃ (p : Fm) (v : ℕ → ZFSet.{0}), (∀ n, v n ∈ M) ∧ ∀ x ∈ M, (x ∈ S ↔ Sat M p (cons x v))

/-- `(P, le)` is a class forcing of `M` with largest condition `one`;
`ZFSet.pair q p ∈ le` says that `q` is stronger than or equal to `p`. -/
structure IsClassForcing (M P le : Set ZFSet.{0}) (one : ZFSet.{0}) : Prop where
  dom : IsClassOf M P
  ord : IsClassOf M le
  refl : ∀ p ∈ P, ZFSet.pair p p ∈ le
  trans : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, ZFSet.pair p q ∈ le → ZFSet.pair q r ∈ le → ZFSet.pair p r ∈ le
  one_mem : one ∈ P
  le_one : ∀ p ∈ P, ZFSet.pair p one ∈ le

/-- `G` is a filter on `P` that meets every dense class of `M`. -/
structure IsGeneric (M P le G : Set ZFSet.{0}) : Prop where
  sub : G ⊆ P
  nonempty : G.Nonempty
  up : ∀ p ∈ G, ∀ q ∈ P, ZFSet.pair p q ∈ le → q ∈ G
  dir : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ le ∧ ZFSet.pair r q ∈ le
  meets : ∀ D : Set ZFSet.{0}, IsClassOf M D → D ⊆ P →
    (∀ p ∈ P, ∃ q ∈ D, ZFSet.pair q p ∈ le) → (G ∩ D).Nonempty

/-- `IsVal G τ x` says that `x` is the value `τ_G = {σ_G | ∃ p ∈ G, (σ, p) ∈ τ}`,
by recursion on `τ`. -/
def IsVal (G : Set ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} → Prop :=
  ZFSet.mem_wf.transGen.fix fun τ ih x =>
    ∀ y, y ∈ x ↔ ∃ (σ p : ZFSet.{0}) (h : Relation.TransGen (· ∈ ·) σ τ),
      p ∈ G ∧ ZFSet.pair σ p ∈ τ ∧ ih σ h y

/-- The extension `M[G]`. -/
def Ext (M G : Set ZFSet.{0}) : Set ZFSet.{0} := {x | ∃ τ ∈ M, IsVal G τ x}

/-- `b` is the cofinality of the ordinal `a` in `N`: the least ordinal from which some function in
`N` maps cofinally into `a`. -/
def IsCof (N : Set ZFSet.{0}) (a b : ZFSet.{0}) : Prop :=
  let Cofinal (c : ZFSet.{0}) : Prop :=
    ∃ f ∈ N, ZFSet.IsFunc c a f ∧ ∀ x ∈ a, ∃ i ∈ c, ∃ y ∈ a, ZFSet.pair i y ∈ f ∧ x ⊆ y
  b.IsOrdinal ∧ Cofinal b ∧ ∀ c ∈ b, ¬ Cofinal c

/-- `x` is definable in `N` from ordinals of `N`. -/
def IsOD (N : Set ZFSet.{0}) (x : ZFSet.{0}) : Prop :=
  x ∈ N ∧ ∃ (p : Fm) (v : ℕ → ZFSet.{0}), (∀ n, v n ∈ N ∧ (v n).IsOrdinal) ∧
    ∀ y ∈ N, (Sat N p (cons y v) ↔ y = x)

/-- The hereditarily ordinal definable sets of `N`: the members of transitive classes of
ordinal definable sets. -/
def HOD (N : Set ZFSet.{0}) : Set ZFSet.{0} :=
  {x | ∃ t : Set ZFSet.{0}, x ∈ t ∧ (∀ y ∈ t, ∀ z ∈ y, z ∈ t) ∧ ∀ y ∈ t, IsOD N y}

/-- Every countable transitive model `M` of ZFC has a cofinality preserving class generic extension
`M[G]`, again a model of ZFC, whose `HOD` is `M`. -/
theorem main :
    ∀ M : Set ZFSet.{0}, M.Countable → IsZFCModel M →
      ∃ (P le G : Set ZFSet.{0}) (one : ZFSet.{0}),
        IsClassForcing M P le one ∧ IsGeneric M P le G ∧
        IsZFCModel (Ext M G) ∧
        (∀ a ∈ M, a.IsOrdinal → ∀ b, IsCof M a b ↔ IsCof (Ext M G) a b) ∧
        HOD (Ext M G) = M := by
  sorry

end OMA.S_mo_222497
