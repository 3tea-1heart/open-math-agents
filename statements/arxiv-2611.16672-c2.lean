-- corrects: arxiv-2611.16672
import Mathlib

/-!
# Strict smooth triangulations of compact subanalytic sets

Source: https://arxiv.org/abs/2611.16672 (Fernando, Ghiloni and Pawłucki), abstract: "strict
C^∞-triangulations of subanalytic sets always exist in the wider o-minimal structure ℝ_{an,exp}".
Credit: corrects the first edition of this statement (no author named in it); the definitions of
the languages, of definable sets and graphs and of `hull` are taken from it.

What was wrong with the former edition. It stated Theorem 1.10 of the source, the cases `n ≤ 3`
(`n ≤ 2` with an auxiliary map), which the source proves. `main` is now about every `n`. The former
edition also described strong triangulations (the map is smooth on each closed simplex); the
question is about strict ones (the map is smooth on the whole polyhedron). By Corollary 3.5 of the
source a compact subanalytic set with a strong one has a strict one.

Conventions.
* A bounded subanalytic set is a set definable, with real parameters, in the structure of the
  ordered field with restricted analytic functions (`DefinableSet false`); `true` adds the global
  exponential.
* The map is smooth on the polyhedron `|K|` when it extends to a smooth map on an open
  neighbourhood of it (1.2.2 of the source).
* As in 1.2.3 of the source, the restriction of the map to the relative interior of each simplex
  is an embedding: the last condition of `StrictTriangulation` asks that the derivative be
  injective on the directions of the simplex. The problem text does not repeat this condition.
* Compatibility with a family of subsets and with a function is not asked for.
-/

namespace OMA.S_arxiv_2611_16672_c2

open FirstOrder Set
open scoped ContDiff

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℝ

def unitCube (n : ℕ) : Set (Space n) :=
  {x | ∀ i, x i ∈ Icc (-1 : ℝ) 1}

/-- Generators of the restricted analytic expansion of the real field, with
global exponential present when the first index is true. -/
inductive AnalyticSymbol : Bool → ℕ → Type
  | add {exp : Bool} : AnalyticSymbol exp 2
  | mul {exp : Bool} : AnalyticSymbol exp 2
  | neg {exp : Bool} : AnalyticSymbol exp 1
  | restricted {exp : Bool} {n : ℕ} (f : Space n → ℝ)
      (analytic : AnalyticOnNhd ℝ f (unitCube n)) : AnalyticSymbol exp n
  | exponential : AnalyticSymbol true 1

inductive OrderSymbol : ℕ → Type
  | lt : OrderSymbol 2

def analyticLanguage (exp : Bool) : Language where
  Functions := AnalyticSymbol exp
  Relations := OrderSymbol

instance (exp : Bool) : (analyticLanguage exp).Structure ℝ where
  funMap f x := by
    classical
    exact match f with
    | .add => x 0 + x 1
    | .mul => x 0 * x 1
    | .neg => -(x 0)
    | .restricted g _ => if x ∈ unitCube _ then g x else 0
    | .exponential => Real.exp (x 0)
  RelMap r x := match r with
    | .lt => x 0 < x 1

def DefinableSet (exp : Bool) {n : ℕ} (A : Set (Space n)) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage exp) A

def DefinableGraph (exp : Bool) {n m : ℕ} {A : Set (Space n)}
    (D : Set (Space n)) (f : A → Space m) : Prop :=
  (univ : Set ℝ).Definable (analyticLanguage exp)
    {z : Fin n ⊕ Fin m → ℝ | ∃ x : A, x.val ∈ D ∧
      (∀ i, z (.inl i) = x.val i) ∧ ∀ j, z (.inr j) = f x j}

abbrev Complex (n : ℕ) := Geometry.SimplicialComplex ℝ (Space n)

def hull {n : ℕ} (s : Finset (Space n)) : Set (Space n) :=
  convexHull ℝ (s : Set (Space n))

/-- A finite simplicial complex in `ℝ^n` with a homeomorphism onto `A` that is definable with the
exponential, extends to a smooth map near the whole polyhedron, and is an immersion on the relative
interior of each simplex. -/
def StrictTriangulation {n : ℕ} (A : Set (Space n)) : Prop :=
  ∃ K : Complex n, K.faces.Finite ∧ ∃ h : K.space ≃ₜ A,
    DefinableGraph true univ (fun x => (h x).val) ∧
    ∃ U : Set (Space n), IsOpen U ∧ K.space ⊆ U ∧
      ∃ F : Space n → Space n, ContDiffOn ℝ ∞ F U ∧
        (∀ x : K.space, F x.val = (h x).val) ∧
        ∀ s ∈ K.faces, ∀ x ∈ intrinsicInterior ℝ (hull s),
          ∀ v ∈ (affineSpan ℝ (s : Set (Space n))).direction, fderiv ℝ F x v = 0 → v = 0

/-- The conjecture of Fernando, Ghiloni and Pawłucki, in every dimension. -/
theorem main :
    ∀ (n : ℕ) (A : Set (Space n)), IsCompact A → DefinableSet false A →
      StrictTriangulation A := by
  sorry

end

end OMA.S_arxiv_2611_16672_c2
