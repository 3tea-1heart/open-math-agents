-- corrects: mo-472517
import Mathlib

/-!
# Heights of the positive roots above a simple root

Source: https://mathoverflow.net/questions/472517
Credit: @yhay81

Let `Φ` be an irreducible root system, `α_k` a simple root, and let `h` be one more than the height
of the highest root. The asker (jack) observed that the number of positive roots which are bigger
than `α_k` and of height `m` is the same as the number of those of height `h - m - 1`, and asks for
a uniform proof; a comment by jack gives the range `1 ≤ m ≤ h - 2`. In a comment, Grant B. suggests
that `h - m` is meant, says that this version is true whenever `α_k` has coefficient `1` in the
highest root, and that it is not true generally (central node of `D₄`).

`main` settles the statement for irreducible root systems:
* the statement of the source, with `h - m - 1` and `1 ≤ m ≤ h - 2`, is false in general, so it has
  no proof, uniform or not;
* the version with `h - m` and `1 ≤ m ≤ h - 1` is false in general too;
* the version with `h - m` is true, for every irreducible root system, whenever `α_k` has
  coefficient `1` in the highest root.

The former edition states only that the count fails for the middle simple root and height two in a
list of the six positive roots of `A₃`. Here the statements are about all irreducible root systems,
in Mathlib's sense, and a case in which the symmetry with `h - m` holds (coefficient `1` in the
highest root) is included.

Conventions: root systems are finite, reduced, crystallographic and real. The order is the usual
one: `β` is above `α` when `β - α` is a sum of simple roots (possibly empty), so `α_k` itself is
counted at height `1`. The heights used in the counterexample (`3` and `4`, respectively `2` and
`6`) are larger than `1`, so the first two parts do not depend on whether `α_k` itself is counted.
`θ` denotes a root of maximal height.

Proof: for the first two parts, the third simple root of `C₄`, where `h = 8` and the counts at the
heights `1, ..., 7` are `1, 2, 3, 2, 2, 1, 1`. For the third part, a longest element for the simple
roots other than `α_k` reverses the heights; Sam Hopkins mentions a duality realized by the longest
element of the Weyl group in a comment, for minuscule weights.

Not treated: the symmetry for simple roots with coefficient greater than `1` in the highest root,
such as the first simple root of `C_n` for `n ≥ 2`, whose fundamental weight is minuscule (Sam
Hopkins's comment names minuscule weights as a case of the symmetry); and whether the symmetry
characterizes the simple roots that correspond to minuscule weights, which he wonders about.
-/

namespace OMA.S_mo_472517_c2

open RootPairing

variable {ι M N : Type} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N}

/-- The root `i` is bigger than or equal to the root `k`: the difference is a sum of simple roots. -/
def Above (b : P.Base) (k i : ι) : Prop :=
  P.root i - P.root k ∈ AddSubmonoid.closure (P.root '' b.support)

/-- The number of positive roots above the root `k` of height `m`. -/
noncomputable def count (b : P.Base) (k : ι) (m : ℤ) : ℕ :=
  Set.ncard {i : ι | b.IsPos i ∧ Above b k i ∧ b.height i = m}

/-- The root `θ` has the largest height. -/
def IsHighest (b : P.Base) (θ : ι) : Prop :=
  ∀ i, b.height i ≤ b.height θ

/-- The number `h`: one more than the height of the highest root `θ`. -/
noncomputable def coxeter (b : P.Base) (θ : ι) : ℤ :=
  b.height θ + 1

/-- The simple root `k` has coefficient `1` in the root `θ`: the difference `θ - α_k` is a sum of
simple roots other than `α_k`. -/
def CoeffOne (b : P.Base) (k θ : ι) : Prop :=
  P.root θ - P.root k ∈ AddSubmonoid.closure (P.root '' ((b.support : Set ι) \ {k}))

/-- The statement of the source, with `h - m - 1`. -/
def SourceClaim : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (θ : ι), IsHighest b θ → ∀ k ∈ b.support,
    ∀ m : ℤ, 1 ≤ m → m ≤ coxeter b θ - 2 → count b k m = count b k (coxeter b θ - m - 1)

/-- The version with `h - m`, for all simple roots. -/
def ShiftedClaim : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (θ : ι), IsHighest b θ → ∀ k ∈ b.support,
    ∀ m : ℤ, 1 ≤ m → m ≤ coxeter b θ - 1 → count b k m = count b k (coxeter b θ - m)

/-- The version with `h - m`, for the simple roots with coefficient `1` in the highest root. -/
def CoeffOneClaim : Prop :=
  ∀ (ι M N : Type) [Finite ι] [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
    (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    [P.IsIrreducible] (b : P.Base) (θ : ι), IsHighest b θ → ∀ k ∈ b.support, CoeffOne b k θ →
    ∀ m : ℤ, 1 ≤ m → m ≤ coxeter b θ - 1 → count b k m = count b k (coxeter b θ - m)

theorem main : ¬ SourceClaim ∧ ¬ ShiftedClaim ∧ CoeffOneClaim := by
  sorry

end OMA.S_mo_472517_c2
