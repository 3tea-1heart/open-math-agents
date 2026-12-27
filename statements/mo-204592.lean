import Mathlib.Init

namespace OMA.S_mo_204592

/-- An additive abelian group with negation, used as the carrier of graded spaces. -/
structure AddGroup0 where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  zero_add : ∀ a : carrier, add zero a = a
  add_zero : ∀ a : carrier, add a zero = a
  add_neg : ∀ a : carrier, add a (neg a) = zero
  neg_add : ∀ a : carrier, add (neg a) a = zero
  add_comm : ∀ a b : carrier, add a b = add b a

/-- A homological vector field (cochain differential) on an additive group: `d² = 0`. -/
structure QSpace where
  space : AddGroup0
  diff : space.carrier → space.carrier
  diff_zero : diff space.zero = space.zero
  diff_add : ∀ a b : space.carrier, diff (space.add a b) = space.add (diff a) (diff b)
  diff_neg : ∀ a : space.carrier, diff (space.neg a) = space.neg (diff a)
  diff_sq : ∀ a : space.carrier, diff (diff a) = space.zero

/-- Direct sum of two `QSpace`s (used to assemble higher-spin towers of fields). -/
def qSum (X Y : QSpace) : QSpace where
  space := {
    carrier := X.space.carrier × Y.space.carrier
    zero := (X.space.zero, Y.space.zero)
    add p q := (X.space.add p.1 q.1, Y.space.add p.2 q.2)
    neg p := (X.space.neg p.1, Y.space.neg p.2)
    add_assoc a b c := Prod.ext (X.space.add_assoc a.1 b.1 c.1) (Y.space.add_assoc a.2 b.2 c.2)
    zero_add a := Prod.ext (X.space.zero_add a.1) (Y.space.zero_add a.2)
    add_zero a := Prod.ext (X.space.add_zero a.1) (Y.space.add_zero a.2)
    add_neg a := Prod.ext (X.space.add_neg a.1) (Y.space.add_neg a.2)
    neg_add a := Prod.ext (X.space.neg_add a.1) (Y.space.neg_add a.2)
    add_comm a b := Prod.ext (X.space.add_comm a.1 b.1) (Y.space.add_comm a.2 b.2)
  }
  diff p := (X.diff p.1, Y.diff p.2)
  diff_zero := Prod.ext X.diff_zero Y.diff_zero
  diff_add a b := Prod.ext (X.diff_add a.1 b.1) (Y.diff_add a.2 b.2)
  diff_neg a := Prod.ext (X.diff_neg a.1) (Y.diff_neg a.2)
  diff_sq a := Prod.ext (X.diff_sq a.1) (Y.diff_sq a.2)

/-- An additive homomorphism between two `QSpace`s (representing a map in `Map(X, M)`). -/
structure AddHom (X M : QSpace) where
  toFun : X.space.carrier → M.space.carrier
  map_zero : toFun X.space.zero = M.space.zero
  map_add : ∀ a b : X.space.carrier, toFun (X.space.add a b) = M.space.add (toFun a) (toFun b)
  map_neg : ∀ a : X.space.carrier, toFun (X.space.neg a) = M.space.neg (toFun a)

/-- The AKSZ mapping-space differential `δ_even(f) = Q ∘ f - f ∘ D` for even-degree maps. -/
def akszDiffEven {X M : QSpace} (f : AddHom X M) : AddHom X M where
  toFun x := M.space.add (M.diff (f.toFun x)) (M.space.neg (f.toFun (X.diff x)))
  map_zero := by
    rw [f.map_zero, M.diff_zero, X.diff_zero, f.map_zero]
    exact M.space.add_neg M.space.zero
  map_add a b := by
    rw [f.map_add, M.diff_add, X.diff_add, f.map_add]
    have hneg : M.space.neg (M.space.add (f.toFun (X.diff a)) (f.toFun (X.diff b))) =
        M.space.add (M.space.neg (f.toFun (X.diff a))) (M.space.neg (f.toFun (X.diff b))) := by
      have h1 : M.space.add (M.space.add (f.toFun (X.diff a)) (f.toFun (X.diff b)))
          (M.space.add (M.space.neg (f.toFun (X.diff a))) (M.space.neg (f.toFun (X.diff b)))) =
          M.space.zero := by
        rw [M.space.add_assoc, ← M.space.add_assoc (f.toFun (X.diff b)),
            M.space.add_comm (f.toFun (X.diff b)), M.space.add_assoc,
            M.space.add_neg, M.space.add_zero, M.space.add_neg]
      have h2 := congrArg (M.space.add (M.space.neg (M.space.add (f.toFun (X.diff a)) (f.toFun (X.diff b))))) h1
      rw [← M.space.add_assoc, M.space.neg_add, M.space.zero_add, M.space.add_zero] at h2
      exact h2.symm
    rw [hneg, M.space.add_assoc, ← M.space.add_assoc (M.diff (f.toFun b)),
        M.space.add_comm (M.diff (f.toFun b)), M.space.add_assoc,
        ← M.space.add_assoc]
  map_neg a := by
    rw [f.map_neg, M.diff_neg, X.diff_neg, f.map_neg]
    have h1 : M.space.add (M.space.add (M.diff (f.toFun a)) (M.space.neg (f.toFun (X.diff a))))
        (M.space.add (M.space.neg (M.diff (f.toFun a))) (M.space.neg (M.space.neg (f.toFun (X.diff a))))) =
        M.space.zero := by
      rw [M.space.add_assoc, ← M.space.add_assoc (M.space.neg (f.toFun (X.diff a))),
          M.space.add_comm (M.space.neg (f.toFun (X.diff a))), M.space.add_assoc,
          M.space.add_neg, M.space.add_zero, M.space.add_neg]
    have h2 := congrArg (M.space.add (M.space.neg (M.space.add (M.diff (f.toFun a)) (M.space.neg (f.toFun (X.diff a)))))) h1
    rw [← M.space.add_assoc, M.space.neg_add, M.space.zero_add, M.space.add_zero] at h2
    exact h2

/-- The AKSZ mapping-space differential `δ_odd(f) = Q ∘ f + f ∘ D` for odd-degree maps. -/
def akszDiffOdd {X M : QSpace} (f : AddHom X M) : AddHom X M where
  toFun x := M.space.add (M.diff (f.toFun x)) (f.toFun (X.diff x))
  map_zero := by
    rw [f.map_zero, M.diff_zero, X.diff_zero, f.map_zero, M.space.add_zero]
  map_add a b := by
    rw [f.map_add, M.diff_add, X.diff_add, f.map_add]
    rw [M.space.add_assoc, ← M.space.add_assoc (M.diff (f.toFun b)),
        M.space.add_comm (M.diff (f.toFun b)), M.space.add_assoc,
        ← M.space.add_assoc]
  map_neg a := by
    rw [f.map_neg, M.diff_neg, X.diff_neg, f.map_neg]
    have h1 : M.space.add (M.space.add (M.diff (f.toFun a)) (f.toFun (X.diff a)))
        (M.space.add (M.space.neg (M.diff (f.toFun a))) (M.space.neg (f.toFun (X.diff a)))) =
        M.space.zero := by
      rw [M.space.add_assoc, ← M.space.add_assoc (f.toFun (X.diff a)),
          M.space.add_comm (f.toFun (X.diff a)), M.space.add_assoc,
          M.space.add_neg, M.space.add_zero, M.space.add_neg]
    have h2 := congrArg (M.space.add (M.space.neg (M.space.add (M.diff (f.toFun a)) (f.toFun (X.diff a))))) h1
    rw [← M.space.add_assoc, M.space.neg_add, M.space.zero_add, M.space.add_zero] at h2
    exact h2

/-- A map `f : X → M` solves the unfolded AKSZ equation of motion `dΦ = Q(Φ)` iff
    it is a cochain map (`Q ∘ f = f ∘ D`). -/
def IsUnfoldedSolution {X M : QSpace} (f : AddHom X M) : Prop :=
  ∀ x : X.space.carrier, M.diff (f.toFun x) = f.toFun (X.diff x)

/-- Core algebraic backbone of AKSZ sigma models and their higher-spin (unfolded) generalizations:
    1. `δ_odd ∘ δ_even = 0` on `Map(X, M)` (first-half nilpotency of the AKSZ BV differential).
    2. `δ_even ∘ δ_odd = 0` on `Map(X, M)` (second-half nilpotency of the AKSZ BV differential).
    3. A map `f` satisfies the unfolded equation `Q ∘ f = f ∘ D` iff `δ_even(f) = 0`.
    4. Every unfolded solution preserves `Q`-cocycles (`M.diff (f x) = 0` when `X.diff x = 0`).
    5. Direct sums of `QSpace`s preserve the homological condition `Q² = 0`, allowing
       infinite/multi-spin higher-spin targets to be assembled componentwise. -/
theorem main :
    (∀ (X M : QSpace) (f : AddHom X M) (x : X.space.carrier),
      (akszDiffOdd (akszDiffEven f)).toFun x = M.space.zero) ∧
    (∀ (X M : QSpace) (f : AddHom X M) (x : X.space.carrier),
      (akszDiffEven (akszDiffOdd f)).toFun x = M.space.zero) ∧
    (∀ (X M : QSpace) (f : AddHom X M),
      IsUnfoldedSolution f ↔ ∀ x : X.space.carrier, (akszDiffEven f).toFun x = M.space.zero) ∧
    (∀ (X M : QSpace) (f : AddHom X M),
      IsUnfoldedSolution f → ∀ x : X.space.carrier, X.diff x = X.space.zero →
        M.diff (f.toFun x) = M.space.zero) ∧
    (∀ (X Y : QSpace) (p : (qSum X Y).space.carrier),
      (qSum X Y).diff ((qSum X Y).diff p) = (qSum X Y).space.zero) := by
  sorry

end OMA.S_mo_204592
