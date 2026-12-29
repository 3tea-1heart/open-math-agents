-- corrects: mo-260431
import Mathlib

/-!
# VC dimension of axis-parallel boxes on the torus

Source: https://mathoverflow.net/questions/260431
Credit: @yhay81

The question. A family `H` of sets shatters a set `P` of points if every subset of `P` has the
form `h ∩ P` with `h ∈ H`, and the VC dimension of `H` is the largest number of points of a
shattered set. Let `C` be the class of all axis-parallel boxes on the `d`-dimensional unit torus,
that is, the class of all sets in `[0,1]^d` which are products of `d` elements of `D`, where `D`
consists of all subintervals of `[0,1]` and all complements of subintervals. What is the VC
dimension of `C`?

The answer stated here. For every `d` the VC dimension `v d` is a finite number, and
`v d / (d * log₂ d)` tends to `1` as `d` tends to infinity. So the VC dimension is `d log₂ d` to
leading order, with the exact constant, and it is not linear in `d`. This is
a theorem of Gillibert, Lachmann and Müllner (arXiv 2004.13861). The posted answer on MathOverflow
reports their result in its update of May 2020, with the words that the VC dimension is on the
order of `d log₂ d`. The posted answer also says that the precise VC dimension appears to be still
an open problem. No formula for the value at each single `d` is claimed here. The paper reports the
values `3`, `6`, `11` for `d = 1, 2, 3`, found with computer assistance (a personal communication of
Manfred Scheucher to its authors), and gives no formula for general `d`.

What was wrong with the former edition. It stated only the case `d = 1` (the family `D` itself has
VC dimension `3`) and said nothing about boxes in higher dimension, which the question is about.

Conventions. The torus is represented by `[0,1]^d`, as the source itself proposes. A subinterval of
`[0,1]` is an order-connected subset of `[0,1]`: open, closed or half-open, possibly empty or a
single point. Complements are taken in `[0,1]`. A shattered set lies in `[0,1]^d` automatically,
because the whole set `P` must be of the form `h ∩ P`. The value of the quotient at `d = 0` and
`d = 1`, where the denominator is `0`, has no influence on the limit.

The proof that comes with this statement. Upper bound: count the unions of `d` cyclic arcs,
treating the sets that contain a long arc separately; this count is our own and differs from the one
in Theorem 3.2 of the paper. Lower bound: the strategy of Section 4 of Gillibert, Lachmann and
Müllner, namely a matrix with their extraction property (for any prescribed symbols, one for each
row, there are distinct columns that realise them), whose existence follows from a counting argument
together with the marriage theorem of Hall. The details of the count are simplified: all matrices
are counted, not only the balanced ones.
-/

namespace OMA.S_mo_260431_c2

open Filter Topology

/-- The subintervals of `[0,1]` and their complements in `[0,1]`. -/
def D : Set (Set ℝ) :=
  {s | s ⊆ Set.Icc 0 1 ∧ (s.OrdConnected ∨ (Set.Icc 0 1 \ s).OrdConnected)}

/-- The axis-parallel boxes on the `d`-dimensional torus: products of `d` elements of `D`. -/
def C (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {B | ∃ I : Fin d → Set ℝ, (∀ i, I i ∈ D) ∧ B = Set.univ.pi I}

/-- `H` shatters the finite set `P`: every subset of `P` is cut out by a member of `H`. -/
def Shatters {X : Type} (H : Set (Set X)) (P : Finset X) : Prop :=
  ∀ Q : Set X, Q ⊆ P → ∃ B ∈ H, B ∩ P = Q

/-- `n` is the VC dimension of `H`: the largest number of points of a shattered set. -/
def IsVCDim {X : Type} (H : Set (Set X)) (n : ℕ) : Prop :=
  (∃ P : Finset X, Shatters H P ∧ P.card = n) ∧ ∀ P : Finset X, Shatters H P → P.card ≤ n

/-- The class of axis-parallel boxes on the `d`-dimensional torus has a finite VC dimension `v d`
for every `d`, and `v d` is asymptotically equal to `d * log₂ d`. -/
theorem main : ∃ v : ℕ → ℕ, (∀ d, IsVCDim (C d) (v d)) ∧
    Tendsto (fun d : ℕ => (v d : ℝ) / (d * Real.logb 2 d)) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_260431_c2
