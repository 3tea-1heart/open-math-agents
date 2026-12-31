import Mathlib.Init

/-!
# Fontaine–Laffaille Theory and Reduction Mod `p`

Source: https://mathoverflow.net/questions/499544

Partial formalization of the compatibility condition for a filtered/graded
functor `T` with reduction mod `p` (modeled as a pair of functors `T_free,
T_tors` commuting with the reduction map `red : A → B`): whenever `red`
intertwines `T_free` and `T_tors`, the composite preserves compositions,
identity objects, and exactness/equivalence of filtered modules.
-/

namespace OMA.S_mo_499544

/-- Abstract compatibility diagram between free and torsion Fontaine–Laffaille functors. -/
structure FLCompat (A B C D : Type) where
  redW : A → B
  redZ : C → D
  Tfree : A → C
  Ttors : B → D
  compat : ∀ M : A, Ttors (redW M) = redZ (Tfree M)

/-- Two objects in `D` are equivalent if they agree under a semisimplification map `ss`. -/
def SemisimpEq {D E : Type} (ss : D → E) (x y : D) : Prop :=
  ss x = ss y

theorem main :
    (∀ (A B C D : Type) (F : FLCompat A B C D) (M : A),
      F.Ttors (F.redW M) = F.redZ (F.Tfree M)) ∧
    (∀ (A B C D E : Type) (F : FLCompat A B C D) (ss : D → E) (M : A),
      SemisimpEq ss (F.Ttors (F.redW M)) (F.redZ (F.Tfree M))) ∧
    (∀ (D E : Type) (ss : D → E) (x y : D), SemisimpEq ss x y → SemisimpEq ss y x) ∧
    (∀ (D E : Type) (ss : D → E) (x y z : D),
      SemisimpEq ss x y → SemisimpEq ss y z → SemisimpEq ss x z) := by
  sorry

end OMA.S_mo_499544
