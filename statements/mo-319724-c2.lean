-- corrects: mo-319724
import Mathlib

/-! Source: https://mathoverflow.net/questions/319724
Every irreducible rational quartic surface has a singularity of one of the types (a) to (e). -/
namespace OMA.S_mo_319724_c2

open MvPolynomial
universe u

variable {K : Type u} [Field K]

/-- A projective map represented by forms of a common positive degree. -/
def forms {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ i, (f i).IsHomogeneous d

noncomputable def applyForms {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) K)
    (x : Fin n → K) : Fin m → K := fun i => eval x (f i)

/-- Identity projectively wherever the composite is defined, on a nonempty open. -/
def inverseOn {n m : ℕ} (S : Set (Fin n → K))
    (f : Fin m → MvPolynomial (Fin n) K) (g : Fin n → MvPolynomial (Fin m) K) : Prop :=
  (∃ x ∈ S, applyForms g (applyForms f x) ≠ 0) ∧
  ∀ x ∈ S, ∃ c : K, applyForms g (applyForms f x) = c • x

def rationalQuartic (F : MvPolynomial (Fin 4) K) : Prop :=
  ∃ (f : Fin 4 → MvPolynomial (Fin 3) K) (g : Fin 3 → MvPolynomial (Fin 4) K),
    forms f ∧ forms g ∧ (∀ x, eval (applyForms f x) F = 0) ∧
    inverseOn {x | x ≠ 0} f g ∧ inverseOn {y | y ≠ 0 ∧ eval y F = 0} g f

noncomputable def chart (F : MvPolynomial (Fin 4) K) (i : Fin 4) :
    MvPolynomial (Fin 3) K :=
  bind₁ (Fin.insertNth (α := fun _ => MvPolynomial (Fin 3) K) i 1 X) F

/-- Order of the translated equation, also in positive characteristic. -/
def orderAtLeast (G : MvPolynomial (Fin 3) K) (p : Fin 3 → K) (d : ℕ) : Prop :=
  ∀ m : Fin 3 →₀ ℕ, Finsupp.degree m < d →
    coeff m (bind₁ (fun i => X i + C (p i)) G) = 0

def multiplicityAt (G : MvPolynomial (Fin 3) K) (p : Fin 3 → K) (d : ℕ) : Prop :=
  orderAtLeast G p d ∧ ¬ orderAtLeast G p (d + 1)

/-- Chart i of the blowup at a point of multiplicity two. The exceptional plane
is parametrized on this chart by setting coordinate i to zero. -/
def transform (G : MvPolynomial (Fin 3) K) (p : Fin 3 → K) (i : Fin 3)
    (H : MvPolynomial (Fin 3) K) : Prop :=
  bind₁ (fun j => C (p j) + X i * (if j = i then 1 else X j)) G = X i ^ 2 * H

/-- A projective line in the exceptional plane with generic multiplicity two
on the strict transform, tested on an affine part of the line. -/
def doubleLine (H : MvPolynomial (Fin 3) K) (i : Fin 3) : Prop :=
  ∃ a v : Fin 3 → K, a i = 0 ∧ v i = 0 ∧ v ≠ 0 ∧
    Set.Infinite {t : K | multiplicityAt H (a + t • v) 2}

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] (F : MvPolynomial (Fin 4) K),
      F.IsHomogeneous 4 → Irreducible F → rationalQuartic F →
      ∃ j : Fin 4, let G := chart F j;
        (∃ p, multiplicityAt G p 4) ∨
        (∃ p, multiplicityAt G p 3) ∨
        Set.Infinite {p | orderAtLeast G p 2} ∨
        (∃ p, multiplicityAt G p 2 ∧
          ∃ i H, transform G p i H ∧
            (doubleLine H i ∨
              ∃ q : Fin 3 → K, q i = 0 ∧ multiplicityAt H q 2 ∧
                ∃ k L, transform H q k L ∧ doubleLine L k)) := by sorry

end OMA.S_mo_319724_c2
