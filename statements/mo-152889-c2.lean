-- corrects: mo-152889
import Mathlib

/-!
Source: https://mathoverflow.net/questions/152889
Credit: Sudharsan Rajendiran

Count pairs of classes, using primitive forms as specified in the catalogue
to exclude common rescaling. Representations need not be primitive.
-/

namespace OMA.S_mo_152889_c2

abbrev Form := Fin 6 → ℤ

def evalQ {R : Type} [CommRing R] (q : Form) (v : Fin 3 → R) : R :=
  (q 0 : R) * v 0 ^ 2 + (q 1 : R) * v 1 ^ 2 + (q 2 : R) * v 2 ^ 2 +
  (q 3 : R) * v 1 * v 2 + (q 4 : R) * v 2 * v 0 + (q 5 : R) * v 0 * v 1

def primitivePositive (q : Form) : Prop :=
  (∀ d : ℕ, (∀ i, d ∣ (q i).natAbs) → d = 1) ∧
  ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < evalQ q v

def equivalentOver (R : Type) [CommRing R] (q r : Form) : Prop :=
  ∃ e : (Fin 3 → R) ≃ₗ[R] (Fin 3 → R), ∀ v, evalQ q v = evalQ r (e v)

def sameGenus (q r : Form) : Prop :=
  equivalentOver ℝ q r ∧
  ∀ (p : ℕ) [Fact p.Prime], equivalentOver (PadicInt p) q r

def represented (q : Form) : Set ℤ :=
  Set.range (evalQ (R := ℤ) q)

/-- A finite list of representatives suffices for all ordered pairs of classes. -/
theorem main :
    ∃ s : Finset (Form × Form), ∀ q r : Form,
      primitivePositive q → primitivePositive r → sameGenus q r →
      ¬ equivalentOver ℤ q r → represented q = represented r →
      ∃ t ∈ s, equivalentOver ℤ q t.1 ∧ equivalentOver ℤ r t.2 := by
  sorry

end OMA.S_mo_152889_c2
