import Mathlib

/-!
# A least model contains a given model and a given set

Source: https://mathoverflow.net/questions/93067
Credit: @SirMacke

The post: "M is a transitive model of ZFC, x is a set and x is a subset of some element of M. Can we define a
least transitive model M[x] of ZFC such that M is contained in M[x] and x is an element of M[x]?"
(If x is a generic filter over M for a forcing notion in M, the usual generic extension is such a model.)

`main` is the affirmative answer, for every M and every x: among the transitive models N of ZFC with M contained in N
and x in N there is one which is contained in all the others. If it exists it is unique, so this property
defines M[x]. A single pair M, x without a least N refutes `main`.

Conventions. Sets are the elements of `ZFSet`. A transitive model is a transitive class `M : Set ZFSet` with the true
membership relation. Both sets and proper classes are allowed, for M and for N, as the post does not restrict
them. No condition is put on the height of N: it may contain more ordinals than M.
`IsTransModelZFC` lists the axioms of ZFC as they read in a transitive class. Extensionality and Foundation
hold in every transitive class. Separation and Replacement are schemes, for all first-order formulas with parameters
from M and quantifiers ranging over M.
-/

namespace OMA.S_mo_93067

universe u

/-- First-order formulas in the language of set theory, with de Bruijn indices: `all` binds the variable 0. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (p : Fm) : Fm

/-- The assignment `v` shifted by one, with the value `x` for the variable 0. -/
def cons (x : ZFSet.{u}) (v : ℕ → ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => x
  | n + 1 => v n

/-- Satisfaction in the structure `(M, ∈)`: quantifiers range over `M`. -/
def Sat (M : Set ZFSet.{u}) : Fm → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat M p v
  | .and p q, v => Sat M p v ∧ Sat M q v
  | .all p, v => ∀ x ∈ M, Sat M p (cons x v)

/-- `M` is a transitive model of ZFC. -/
structure IsTransModelZFC (M : Set ZFSet.{u}) : Prop where
  /-- `M` is transitive. -/
  trans : ∀ x ∈ M, ∀ y ∈ x, y ∈ M
  pairing : ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{u}) ∈ M
  union : ∀ x ∈ M, ZFSet.sUnion x ∈ M
  /-- The power set in the sense of `M` consists of the subsets which belong to `M`. -/
  power : ∀ x ∈ M, ∃ p ∈ M, ∀ y, y ∈ p ↔ y ∈ M ∧ y ⊆ x
  /-- The set of finite von Neumann ordinals belongs to `M`. -/
  infinity : Ordinal.omega0.toZFSet ∈ M
  separation : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ M) → ∀ a ∈ M,
    ∃ b ∈ M, ∀ y, y ∈ b ↔ y ∈ a ∧ Sat M p (cons y v)
  /-- If `p` defines a function on `a` in `M`, then its range is a set of `M`. -/
  replacement : ∀ (p : Fm) (v : ℕ → ZFSet.{u}), (∀ n, v n ∈ M) → ∀ a ∈ M,
    (∀ x ∈ a, ∃! y, y ∈ M ∧ Sat M p (cons y (cons x v))) →
    ∃ b ∈ M, ∀ y, y ∈ b ↔ y ∈ M ∧ ∃ x ∈ a, Sat M p (cons y (cons x v))
  /-- Every set of pairwise disjoint nonempty sets has a transversal. -/
  choice : ∀ a ∈ M, (∀ x ∈ a, ∃ z, z ∈ x) →
    (∀ x ∈ a, ∀ y ∈ a, ∀ z, z ∈ x → z ∈ y → x = y) →
    ∃ c ∈ M, ∀ x ∈ a, ∃! z, z ∈ x ∧ z ∈ c

theorem main : ∀ M : Set ZFSet.{u}, IsTransModelZFC M →
    ∀ a ∈ M, ∀ x : ZFSet.{u}, x ⊆ a →
      ∃ N : Set ZFSet.{u}, IsLeast {N | IsTransModelZFC N ∧ M ⊆ N ∧ x ∈ N} N := by
  sorry

end OMA.S_mo_93067
