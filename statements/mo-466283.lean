import Mathlib

/-!
# Naive way to violate SCH at aleph_omega

Source: https://mathoverflow.net/questions/466283
Credit: @SirMacke

Let kappa be a singular strong limit cardinal of cofinality omega with 2^kappa = kappa^{++}, and let
(kappa_n) be an increasing sequence of regular cardinals with supremum kappa. Does the full support product
of the Levy collapses Col(kappa_n^{++}, < kappa_{n+1}) necessarily collapse kappa^{++}?
`main` states the affirmative answer, for every such kappa and every such sequence.

Conventions.
* Smaller conditions are stronger. A condition of Col(lam, < mu) is a partial function p on mu x lam with
  fewer than lam elements in its domain and p(alpha, xi) < alpha. Cardinals are represented by the well-orders
  `c.ord.ToType`. The full support product is the product type with the coordinatewise order.
* Col(lam, < mu) presupposes lam < mu, so the sequence satisfies kappa_n^{++} < kappa_{n+1}. Without it the
  factors can all be trivial (for example kappa_n = aleph_n) and there is no collapse to speak of.
* Sets are the types in `Type`, so cardinals are elements of `Cardinal.{0}`; the definitions are given for every
  universe.
* The sequence is an arbitrary one of the ambient universe. A Prikry generic sequence, in the Prikry
  extension, is one instance.
* A forcing notion P collapses a cardinal mu when it is forced that mu is not a cardinal any more, that is,
  densely many conditions force some name to be a function from a set of size less than mu onto mu. Such a name
  is given by the relation `F r a b`, read: r forces the value at a to be b.
* Scope: this is the main question. The side question on the exact cofinality of the product of the
  kappa_n^{++} modulo finite in a Prikry extension is not part of `main`.
-/

namespace OMA.S_mo_466283

open Cardinal Order

universe u

/-- The Levy collapse Col(lam, < mu): partial functions p on mu x lam of size less than lam such that
p(alpha, xi) < alpha. -/
structure LevyCollapse (lam mu : Cardinal.{u}) : Type u where
  /-- the partial function; `none` means undefined -/
  val : mu.ord.ToType → lam.ord.ToType → Option mu.ord.ToType
  /-- the value at (alpha, xi) is below alpha -/
  val_lt : ∀ α ξ β, val α ξ = some β → β < α
  /-- the domain has fewer than lam elements -/
  small : #{x : mu.ord.ToType × lam.ord.ToType // val x.1 x.2 ≠ none} < lam

/-- A condition is stronger when it extends the other one as a partial function. -/
instance (lam mu : Cardinal.{u}) : Preorder (LevyCollapse lam mu) where
  le p q := ∀ α ξ β, q.val α ξ = some β → p.val α ξ = some β
  le_refl _ _ _ _ h := h
  le_trans _ _ _ hpq hqr α ξ β h := hpq α ξ β (hqr α ξ β h)

/-- The full support product of the collapses Col(k_n^{++}, < k_{n+1}), ordered coordinatewise. -/
abbrev CollapseProduct (k : ℕ → Cardinal.{u}) : Type u :=
  ∀ n, LevyCollapse (succ (succ (k n))) (k (n + 1))

/-- The condition q forces that there is a function from a subset of A onto B. The relation `F r a b` says
that r forces the value at a to be b. -/
def ForcesOnto {P : Type u} [Preorder P] (q : P) (A B : Type u) : Prop :=
  ∃ F : P → A → B → Prop,
    (∀ r s a b, s ≤ r → F r a b → F s a b) ∧
    (∀ r a b b', F r a b → F r a b' → b = b') ∧
    ∀ b, ∀ r ≤ q, ∃ s ≤ r, ∃ a, F s a b

/-- P forces that mu is not a cardinal: densely many conditions force a map from a set of size less than mu
onto mu. -/
def Collapses (P : Type u) [Preorder P] (mu : Cardinal.{u}) : Prop :=
  ∀ p : P, ∃ q ≤ p, ∃ A : Type u, #A < mu ∧ ForcesOnto q A mu.ord.ToType

theorem main : ∀ (κ : Cardinal.{0}) (k : ℕ → Cardinal.{0}),
    κ.IsSingular → κ.IsStrongLimit → κ.ord.cof = ℵ₀ → 2 ^ κ = succ (succ κ) →
    StrictMono k → (∀ n, (k n).IsRegular) → (∀ n, succ (succ (k n)) < k (n + 1)) → ⨆ n, k n = κ →
    Collapses (CollapseProduct k) (succ (succ κ)) := by
  sorry

end OMA.S_mo_466283
