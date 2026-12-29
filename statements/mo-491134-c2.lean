-- corrects: mo-491134
import Mathlib

/-! Source: https://mathoverflow.net/questions/491134
A prime divisor inside the diminished base locus of D stays inside that of the reduction D_s,
for every closed point s of a dense open subset of Spec R. Line bundles are given by transition functions. -/
namespace OMA.S_mo_491134_c2

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

variable {X Y : Scheme.{0}} {I : Type}

def restrictSec {U V : X.Opens} (h : V ≤ U) (s : Γ(X, U)) : Γ(X, V) :=
  X.presheaf.map (homOfLE h).op s

abbrev Transitions (X : Scheme.{0}) {J : Type} (U : J → X.Opens) :=
  ∀ i j, Γ(X, U i ⊓ U j)

def line (U : I → X.Opens) (g : Transitions X U) : Prop :=
  (∀ x : X, ∃ i, x ∈ U i) ∧ (∀ i j, IsUnit (g i j)) ∧
  ∀ i j k (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
    restrictSec (le_inf hi hj) (g i j) * restrictSec (le_inf hj hk) (g j k) =
      restrictSec (le_inf hi hk) (g i k)

def glues (U : I → X.Opens) (g : Transitions X U) (s : ∀ i, Γ(X, U i)) : Prop :=
  ∀ i j, restrictSec (V := U i ⊓ U j) inf_le_left (s i) =
    g i j * restrictSec (V := U i ⊓ U j) inf_le_right (s j)

-- The nonvanishing opens of sections of positive powers form a basis.
def ample (U : I → X.Opens) (a : Transitions X U) : Prop :=
  line U a ∧ ∀ (x : X) (W : X.Opens), x ∈ W →
    ∃ (m : ℕ) (s : ∀ i, Γ(X, U i)), 0 < m ∧ glues U (fun i j => a i j ^ m) s ∧
      (∃ i, x ∈ X.basicOpen (s i)) ∧ ∀ i, X.basicOpen (s i) ≤ W

-- On any common refinement, test the stable base locus of nD + A.
def diminished (f : Y ⟶ X) (U : I → X.Opens) (g : Transitions X U) : Set Y :=
  {x | ∃ (J : Type) (V : J → Y.Opens) (r : J → I)
      (h : ∀ j, V j ≤ f ⁻¹ᵁ U (r j)) (a : Transitions Y V) (n : ℕ),
    ample V a ∧ 0 < n ∧
    ∀ m : ℕ, 0 < m → ∀ s : ∀ j, Γ(Y, V j),
      glues V (fun i j =>
        ((f.appLE (U (r i) ⊓ U (r j)) (V i ⊓ V j)
          (inf_le_inf (h i) (h j)) (g (r i) (r j))) ^ n * a i j) ^ m) s →
      ∀ j, x ∉ Y.basicOpen (s j)}

def primeSupport (X : Scheme.{0}) (E : Set X) : Prop :=
  IsClosed E ∧ IsIrreducible E ∧ E ≠ Set.univ ∧
    ∀ F : Set X, IsClosed F → IsIrreducible F → E ⊆ F → F = E ∨ F = Set.univ

theorem main :
    ∀ (R : Type) [CommRing R] [Algebra.FiniteType ℤ R]
      (e : R →+* ℂ), Function.Injective e →
    ∀ (M : Scheme.{0}) (p : M ⟶ Spec (CommRingCat.of R)),
      IsSeparated p → LocallyOfFiniteType p → QuasiCompact p →
    ∀ (K : Type) (U : K → M.Opens) (g : Transitions M U), line U g →
    ∀ E : Set M, IsClosed E →
    let b := Spec.map (CommRingCat.ofHom e)
    let Z := pullback p b
    let q := pullback.fst p b
    let π := pullback.snd p b
    AlgebraicGeometry.IsIntegral Z → Smooth π → IsProper π →
    (∃ (J : Type) (V : J → Z.Opens) (a : Transitions Z V), ample V a) →
    primeSupport Z (q ⁻¹' E) →
    q ⁻¹' E ⊆ diminished q U g →
    ∃ W : (Spec (CommRingCat.of R)).Opens, Dense (W : Set (Spec (CommRingCat.of R))) ∧
      ∀ s : Spec (CommRingCat.of R), s ∈ W → IsClosed ({s} : Set (Spec (CommRingCat.of R))) →
        (p.fiberι s) ⁻¹' E ⊆ diminished (p.fiberι s) U g := by sorry

end

end OMA.S_mo_491134_c2
