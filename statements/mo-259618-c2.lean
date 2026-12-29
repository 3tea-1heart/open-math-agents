-- corrects: mo-259618
import Mathlib

/- Source: https://mathoverflow.net/questions/259618
Use the full Čech nerve of a finite affine cover. On each intersection,
a list represents a sum of forms a db₁ ∧ ... ∧ dbₚ. Equality is tested
in the exterior algebra of the relative Kähler differentials. -/

namespace OMA.S_mo_259618_c2

open CategoryTheory AlgebraicGeometry

universe u

noncomputable section

variable {X : Scheme.{u}} {m : ℕ} (U : Fin m → X.Opens)

def meetOpen {l : ℕ} (t : Fin l → Fin m) : X.Opens :=
  ⨅ i, U (t i)

abbrev Forms (A : Type u) (p : ℕ) := List (A × (Fin p → A))

abbrev Cochains :=
  ∀ (p q : ℕ) (t : Fin (q + 1) → Fin m), Forms Γ(X, meetOpen U t) p

def inFiltration (N a : ℕ) (x : Cochains U) : Prop :=
  ∀ p q t, (p < a ∨ p + q ≠ N) → x p q t = []

def faceRestriction {l r : ℕ} (t : Fin l → Fin m) (g : Fin r → Fin l) :
    Γ(X, meetOpen U (t ∘ g)) → Γ(X, meetOpen U t) :=
  let h : meetOpen U t ≤ meetOpen U (t ∘ g) := le_iInf_comp (fun j => U (t j)) g
  fun z => (X.presheaf.map (homOfLE h).op).hom z

def cech (x : Cochains U) (p : ℕ) :
    ∀ (q : ℕ) (t : Fin (q + 1) → Fin m), Forms Γ(X, meetOpen U t) p
  | 0, _ => []
  | q + 1, t =>
    (List.finRange (q + 2)).flatMap fun i =>
      let s := t ∘ i.succAbove
      let ρ := faceRestriction U t i.succAbove
      (x p q s).map fun w => ((-1 : Γ(X, meetOpen U t)) ^ (p + i.val) * ρ w.1,
        fun j => ρ (w.2 j))

def deRham (x : Cochains U) (q : ℕ) (t : Fin (q + 1) → Fin m) :
    ∀ p : ℕ, Forms Γ(X, meetOpen U t) p
  | 0 => []
  | p + 1 => (x p q t).map fun w => (1, Fin.cons w.1 w.2)

def totalD (x : Cochains U) : Cochains U :=
  fun p q t => cech U x p q t ++ deRham U x q t p

variable {k : Type u} [Field k] (f : X ⟶ Spec (CommRingCat.of k))

def sameForm (V : X.Opens) (p : ℕ) (v w : Forms Γ(X, V) p) : Prop :=
  letI : Algebra k Γ(X, V) :=
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appTop ≫
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op).hom.toAlgebra
  let eval := fun z : Forms Γ(X, V) p =>
    (z.map fun b => b.1 • ExteriorAlgebra.ιMulti Γ(X, V) p
      (fun j => KaehlerDifferential.D k Γ(X, V) (b.2 j))).sum
  eval v = eval w

/-- A representative in F^a with boundary in F^(a+n), whose boundary
cannot be cancelled modulo F^(a+n+1) by changing it in F^(a+1). -/
def nonzeroPageD (n : ℕ) : Prop :=
  ∃ (N a : ℕ) (x : Cochains U), inFiltration U N a x ∧
    (∀ p q t, p < a + n → sameForm f (meetOpen U t) p (totalD U x p q t) []) ∧
    ¬ ∃ y : Cochains U, inFiltration U N (a + 1) y ∧
      ∀ p q t, p < a + n + 1 →
        sameForm f (meetOpen U t) p (totalD U x p q t) (totalD U y p q t)

end

theorem main :
    ∀ (k : Type u) [Field k] (p : ℕ) [CharP k p], 0 < p →
      ∀ n : ℕ, 1 ≤ n → ∃ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)),
        IsIntegral X ∧ Smooth f ∧ IsProper f ∧
        ∃ (m : ℕ) (U : Fin m → X.Opens), (∀ i, IsAffineOpen (U i)) ∧
          (⨆ i, U i) = ⊤ ∧ nonzeroPageD U f n := by sorry

end OMA.S_mo_259618_c2
