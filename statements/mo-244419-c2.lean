-- corrects: mo-244419
import Mathlib

/-! Source: https://mathoverflow.net/questions/244419
The explicitly requested counterexample alternative. -/

open MeasureTheory

namespace OMA.S_mo_244419_c2

inductive IsSemialg {ι : Type} : Set (ι → ℝ) → Prop
  | pos (p : MvPolynomial ι ℝ) : IsSemialg {x | 0 < MvPolynomial.eval x p}
  | compl (S : Set (ι → ℝ)) : IsSemialg S → IsSemialg Sᶜ
  | union (S T : Set (ι → ℝ)) : IsSemialg S → IsSemialg T → IsSemialg (S ∪ T)

abbrev Space (m : ℕ) := Fin m → ℝ

/-- Local analytic coordinates straighten the stratum to a coordinate plane. -/
def Stratum {m : ℕ} (S : Set (Space m)) (d : ℕ) : Prop :=
  d ≤ m ∧ IsConnected S ∧ IsSemialg S ∧
  ∀ x ∈ S, ∃ (U V : Set (Space m)) (φ ψ : Space m → Space m),
    IsOpen U ∧ x ∈ U ∧ IsOpen V ∧ AnalyticOnNhd ℝ φ U ∧ AnalyticOnNhd ℝ ψ V ∧
    (∀ y ∈ U, φ y ∈ V ∧ ψ (φ y) = y) ∧ (∀ z ∈ V, ψ z ∈ U ∧ φ (ψ z) = z) ∧
    ∀ y ∈ U, (y ∈ S ↔ ∀ i : Fin m, d ≤ i.val → φ y i = 0)

/-- Analytic functions on the stratum, via local ambient extensions. -/
def OnPiece {m : ℕ} (S : Set (Space m)) (g : S → ℝ) : Prop :=
  ∀ x : S, ∃ (U : Set (Space m)) (h : Space m → ℝ),
    IsOpen U ∧ x.val ∈ U ∧ AnalyticOnNhd ℝ h U ∧ ∀ y : S, y.val ∈ U → g y = h y.val

def LogAnalyticPiece {m : ℕ} (S : Set (Space m)) (F : Space m → ℝ) : Prop :=
  (fun x : S => F x.val) ∈ Algebra.adjoin ℝ
    {g : S → ℝ | OnPiece S g ∨
      ∃ h : S → ℝ, OnPiece S h ∧ (∀ x, 0 < h x) ∧ g = fun x => Real.log (h x)}

def HasDecomposition {m : ℕ} (F : Space m → ℝ) : Prop :=
  ∃ (N : ℕ) (C : Fin N → Set (Space m)) (d : Fin N → ℕ),
    (∀ x, ∃! i, x ∈ C i) ∧
    (∀ i, Stratum (C i) (d i) ∧ LogAnalyticPiece (C i) F) ∧
    ∀ i j, i ≠ j → (C i ∩ closure (C j)).Nonempty → C i ⊆ closure (C j) ∧ d i < d j

theorem main :
    ∃ (m n : ℕ) (f : Space m → Space n → ℝ),
      IsSemialg {z : (Fin m ⊕ Option (Fin n)) → ℝ |
        z (.inr none) = f (fun i => z (.inl i)) (fun j => z (.inr (some j)))} ∧
      (∀ x, Integrable (f x)) ∧
      ¬ HasDecomposition (fun x => ∫ y, f x y) := by sorry

end OMA.S_mo_244419_c2
