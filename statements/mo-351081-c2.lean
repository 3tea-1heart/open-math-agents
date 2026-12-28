-- corrects: mo-351081
import Mathlib

/-!
# Pointwise and local homotopy equivalences of complexes of real vector bundles

Source: https://mathoverflow.net/questions/351081
Credit: @yhay81

The question. Let `f : E → F` be a morphism of complexes of real vector bundles on a manifold `X`. If `f` is a homotopy
equivalence over an open set `U` (that is, `g`, `H`, `K` can be chosen as bundle morphisms over `U`), then `f` is a pointwise
homotopy equivalence at every point of `U`. Does the converse hold, in the continuous setting and in the smooth setting? The
asker first expected a counterexample, found none, and ended with the guess that the answer is yes in both settings.

The theorem states that guess, for every open `U`: `f` is a homotopy equivalence on `U` if and only if it is a pointwise homotopy
equivalence at every point of `U`. No trivialization over `U` is assumed, and the complexes may be unbounded.

What was wrong with the former edition: it asserted that some family of scalar maps, for complexes with zero differential on the
real line, satisfies the pointwise condition at the single point `0` and is not a homotopy equivalence on any neighbourhood of `0`.
The source asks about a pointwise equivalence at all points of `U`.

Idea of the proof: the mapping cone of `f` is exact at every point of `U`; its differentials have generalized inverses of class `C^k`
near every point; these are glued with a partition of unity, and they give a contraction of the cone, whose blocks give `g`, `-H`, `K`.

Conventions.
* `k = 0` is the continuous setting (`ContMDiffOn` with exponent `0` is `ContinuousOn`, and the two assumptions `IsManifold` and
  `ContMDiffVectorBundle` hold automatically). `k = ∞` is the smooth setting.
* `X` is a Hausdorff second countable manifold of dimension `m`, without boundary. The fibres are finite dimensional, and each bundle
  has constant rank (which is automatic when `X` is connected).
* `d n` goes from degree `n` to degree `n + 1`, and `H n`, `K n` go from degree `n + 1` to degree `n`. The bracket `[d, H]` of the
  source is the graded one, `d H + H d`.

Not treated: the remark in parentheses that the implication should fail in the real analytic setting.
-/

namespace OMA.S_mo_351081_c2

open Bundle Set
open scoped Manifold ContDiff

universe u v w

section Definitions

variable {m : ℕ} {X : Type u} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin m)) X]

/-- A family of linear maps `φ x : A x → B x` between the fibres of two vector bundles is a morphism of vector bundles of class
`C^k` over `U` if the map `(x, a) ↦ (x, φ x a)` of total spaces is of class `C^k` over `U`. -/
def IsMorphismOn (k : WithTop ℕ∞) (U : Set X)
    {MA MB : Type v} [NormedAddCommGroup MA] [NormedSpace ℝ MA] [NormedAddCommGroup MB] [NormedSpace ℝ MB]
    {A B : X → Type w} [∀ x, AddCommGroup (A x)] [∀ x, Module ℝ (A x)] [∀ x, TopologicalSpace (A x)]
    [∀ x, AddCommGroup (B x)] [∀ x, Module ℝ (B x)] [∀ x, TopologicalSpace (B x)]
    [TopologicalSpace (TotalSpace MA A)] [TopologicalSpace (TotalSpace MB B)]
    [FiberBundle MA A] [FiberBundle MB B] (φ : ∀ x, A x →L[ℝ] B x) : Prop :=
  ContMDiffOn ((𝓡 m).prod 𝓘(ℝ, MA)) ((𝓡 m).prod 𝓘(ℝ, MB)) k
    (fun p : TotalSpace MA A => (⟨p.1, φ p.1 p.2⟩ : TotalSpace MB B)) {p | p.1 ∈ U}

variable {ME MF : ℤ → Type v}
  [∀ n, NormedAddCommGroup (ME n)] [∀ n, NormedSpace ℝ (ME n)]
  [∀ n, NormedAddCommGroup (MF n)] [∀ n, NormedSpace ℝ (MF n)]
  {E F : ℤ → X → Type w}
  [∀ n x, AddCommGroup (E n x)] [∀ n x, Module ℝ (E n x)] [∀ n x, TopologicalSpace (E n x)]
  [∀ n x, AddCommGroup (F n x)] [∀ n x, Module ℝ (F n x)] [∀ n x, TopologicalSpace (F n x)]
  [∀ n, TopologicalSpace (TotalSpace (ME n) (E n))] [∀ n, TopologicalSpace (TotalSpace (MF n) (F n))]
  [∀ n, FiberBundle (ME n) (E n)] [∀ n, FiberBundle (MF n) (F n)]

variable (ME) in
/-- `d` makes the bundles `E n` a complex of vector bundles of class `C^k` on `X`. -/
structure IsComplex (k : WithTop ℕ∞) (d : ∀ n x, E n x →L[ℝ] E (n + 1) x) : Prop where
  morphism : ∀ n, IsMorphismOn (m := m) (MA := ME n) (MB := ME (n + 1)) k univ (d n)
  sq_zero : ∀ n x e, d (n + 1) x (d n x e) = 0

variable (ME MF) in
/-- `f` is a morphism of complexes of vector bundles of class `C^k` on `X`. -/
structure IsComplexMorphism (k : WithTop ℕ∞) (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x)
    (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x) (f : ∀ n x, E n x →L[ℝ] F n x) : Prop where
  morphism : ∀ n, IsMorphismOn (m := m) (MA := ME n) (MB := MF n) k univ (f n)
  comm : ∀ n x e, f (n + 1) x (dE n x e) = dF n x (f n x e)

/-- The homotopy equivalence equations at the point `x`: `g` is a morphism of complexes from the fibre of `F` to the fibre of
`E`, `g f = Id - [d, H]` and `f g = Id - [d, K]`. -/
structure HomotopyEquations (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x) (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x)
    (f : ∀ n x, E n x →L[ℝ] F n x) (x : X) (g : ∀ n, F n x →L[ℝ] E n x)
    (H : ∀ n, E (n + 1) x →L[ℝ] E n x) (K : ∀ n, F (n + 1) x →L[ℝ] F n x) : Prop where
  comm : ∀ n y, g (n + 1) (dF n x y) = dE n x (g n y)
  left : ∀ n e, g (n + 1) (f (n + 1) x e) = e - (dE n x (H n e) + H (n + 1) (dE (n + 1) x e))
  right : ∀ n y, f (n + 1) x (g (n + 1) y) = y - (dF n x (K n y) + K (n + 1) (dF (n + 1) x y))

/-- `f` is a pointwise homotopy equivalence at `x`. -/
def IsPointwiseHomotopyEquivalence (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x) (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x)
    (f : ∀ n x, E n x →L[ℝ] F n x) (x : X) : Prop :=
  ∃ (g : ∀ n, F n x →L[ℝ] E n x) (H : ∀ n, E (n + 1) x →L[ℝ] E n x) (K : ∀ n, F (n + 1) x →L[ℝ] F n x),
    HomotopyEquations dE dF f x g H K

variable (ME MF) in
/-- `f` is a homotopy equivalence on `U`: `g`, `H`, `K` can be chosen to be morphisms of vector bundles of class `C^k` over
`U`. (Their values outside `U` play no role.) -/
def IsHomotopyEquivalenceOn (k : WithTop ℕ∞) (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x)
    (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x) (f : ∀ n x, E n x →L[ℝ] F n x) (U : Set X) : Prop :=
  ∃ (g : ∀ n x, F n x →L[ℝ] E n x) (H : ∀ n x, E (n + 1) x →L[ℝ] E n x) (K : ∀ n x, F (n + 1) x →L[ℝ] F n x),
    (∀ n, IsMorphismOn (m := m) (MA := MF n) (MB := ME n) k U (g n)) ∧
    (∀ n, IsMorphismOn (m := m) (MA := ME (n + 1)) (MB := ME n) k U (H n)) ∧
    (∀ n, IsMorphismOn (m := m) (MA := MF (n + 1)) (MB := MF n) k U (K n)) ∧
    ∀ x ∈ U, HomotopyEquations dE dF f x (fun n => g n x) (fun n => H n x) (fun n => K n x)

end Definitions

theorem main :
    ∀ (k : WithTop ℕ∞), (k = 0 ∨ k = ∞) →
    ∀ (m : ℕ) (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) X] [IsManifold (𝓡 m) k X]
      (ME MF : ℤ → Type v)
      [∀ n, NormedAddCommGroup (ME n)] [∀ n, NormedSpace ℝ (ME n)] [∀ n, FiniteDimensional ℝ (ME n)]
      [∀ n, NormedAddCommGroup (MF n)] [∀ n, NormedSpace ℝ (MF n)] [∀ n, FiniteDimensional ℝ (MF n)]
      (E F : ℤ → X → Type w)
      [∀ n x, AddCommGroup (E n x)] [∀ n x, Module ℝ (E n x)] [∀ n x, TopologicalSpace (E n x)]
      [∀ n x, AddCommGroup (F n x)] [∀ n x, Module ℝ (F n x)] [∀ n x, TopologicalSpace (F n x)]
      [∀ n, TopologicalSpace (TotalSpace (ME n) (E n))] [∀ n, TopologicalSpace (TotalSpace (MF n) (F n))]
      [∀ n, FiberBundle (ME n) (E n)] [∀ n, FiberBundle (MF n) (F n)]
      [∀ n, VectorBundle ℝ (ME n) (E n)] [∀ n, VectorBundle ℝ (MF n) (F n)]
      [∀ n, ContMDiffVectorBundle k (ME n) (E n) (𝓡 m)] [∀ n, ContMDiffVectorBundle k (MF n) (F n) (𝓡 m)]
      (dE : ∀ n x, E n x →L[ℝ] E (n + 1) x) (dF : ∀ n x, F n x →L[ℝ] F (n + 1) x)
      (f : ∀ n x, E n x →L[ℝ] F n x),
      IsComplex (m := m) ME k dE → IsComplex (m := m) MF k dF → IsComplexMorphism (m := m) ME MF k dE dF f →
      ∀ U : Set X, IsOpen U →
        (IsHomotopyEquivalenceOn (m := m) ME MF k dE dF f U ↔
          ∀ x ∈ U, IsPointwiseHomotopyEquivalence dE dF f x) := by
  sorry

end OMA.S_mo_351081_c2
