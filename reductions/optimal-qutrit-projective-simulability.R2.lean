import OMAStatements.S_optimal_qutrit_projective_simulability
import Mathlib

-- Reduction optimal-qutrit-projective-simulability.R2
-- Credit: @TheBeems
-- Compare scores on the entire tuple, keeping all original outcome labels.
-- Separation yields membership in the hull itself, so no limit of
-- probabilistic simulations needs to be interpreted as an exact one.

namespace OMA.R_optimal_qutrit_projective_simulability_R2
open Matrix OMA.S_optimal_qutrit_projective_simulability
open scoped ComplexOrder

def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → IsClosed (convexHull ℝ
    {P : Fin N → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
      (∀ a b, a ≠ b → P a * P b = 0) ∧ ∑ a, P a = 1})

def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∀ E : Fin N → Matrix (Fin 3) (Fin 3) ℂ,
    (∀ a, (E a).PosSemidef) → ∑ a, E a = 1 →
    ∀ f : (Fin N → Matrix (Fin 3) (Fin 3) ℂ) →L[ℝ] ℝ,
    ∃ P ∈ {P : Fin N → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
      (∀ a b, a ≠ b → P a * P b = 0) ∧ ∑ a, P a = 1},
      f (fun a => (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) •
        (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))) ≤ f P

theorem main : H1 → H2 → type_of% @OMA.S_optimal_qutrit_projective_simulability.main := by
  classical
  intro closed score N hn E pos total
  let S : Set (Fin N → Matrix (Fin 3) (Fin 3) ℂ) :=
    {P : Fin N → Matrix (Fin 3) (Fin 3) ℂ |
      (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
      (∀ a b, a ≠ b → P a * P b = 0) ∧ ∑ a, P a = 1}
  let x : Fin N → Matrix (Fin 3) (Fin 3) ℂ :=
    fun a => (c : ℂ) • E a + ((1 - c : ℝ) : ℂ) •
        (((E a).trace / 3) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
  letI : LocallyConvexSpace ℝ (Fin N → Matrix (Fin 3) (Fin 3) ℂ) := by
    change LocallyConvexSpace ℝ (Fin N → Fin 3 → Fin 3 → ℂ)
    infer_instance
  have hx : x ∈ convexHull ℝ S := by
    by_contra outside
    obtain ⟨f, u, below, above⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ S) (closed N hn) outside
    obtain ⟨P, hp, hle⟩ := score N hn E pos total f
    exact (not_lt_of_ge hle) ((below P (subset_convexHull ℝ S hp)).trans above)
  obtain ⟨ι, fi, w, z, hw, hs, hz, he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  letI : Fintype ι := fi
  let e := (Fintype.equivFin ι).symm
  have sumw : ∑ l, w (e l) = 1 := (e.sum_comp w).trans hs
  refine ⟨Fintype.card ι, fun l => w (e l), fun a l => z (e l) a, ?_,
    fun l => hw (e l), sumw, fun a l => (hz (e l)).1 a,
    fun a b l => (hz (e l)).2.1 a b, fun l => (hz (e l)).2.2, ?_⟩
  · by_contra! hempty
    letI : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    simp at hs
  · intro a
    change x a = ∑ l, (w (e l) : ℂ) • z (e l) a
    have hsx : (∑ l, w (e l) • z (e l)) = x :=
      (e.sum_comp (fun i => w i • z i)).trans he
    rw [← hsx, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro l _
    change w (e l) • z (e l) a = _
    apply Matrix.ext
    intro i j
    change w (e l) • (z (e l) a i j) = (w (e l) : ℂ) * (z (e l) a i j)
    exact Algebra.smul_def _ _

end OMA.R_optimal_qutrit_projective_simulability_R2
