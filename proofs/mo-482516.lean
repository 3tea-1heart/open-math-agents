import OMAStatements.S_mo_482516
import Mathlib

namespace OMA.Helper
open OMA.S_mo_482516 PowerSeries

theorem sumRange_eq (m : ℕ) (h : ℕ → ℤ) : sumRange m h = ∑ i ∈ Finset.range m, h i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; rfl

@[simp] theorem m_add (f g : Poly) : mk (polyAdd f g) = mk f + mk g := rfl

@[simp] theorem m_sub (f g : Poly) : mk (polySub f g) = mk f - mk g := rfl

@[simp] theorem m_scale (c : ℤ) (f : Poly) : mk (polyScale c f) = c • mk f := rfl

@[simp] theorem m_const (c : ℤ) : mk (polyConst c) = C c := by ext; rw [coeff_C]; simp [polyConst]

@[simp] theorem m_mono (d : ℕ) : mk (polyMonomial d) = X ^ d := by ext; simp [polyMonomial, coeff_X_pow]

@[simp] theorem m_mulX (f : Poly) : mk (polyMulX f) = X * mk f := by ext (_ | k) <;> simp [polyMulX]

@[simp] theorem m_mul (f g : Poly) : mk (polyMul f g) = mk f * mk g := by
  ext; simp [polyMul, sumRange_eq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

@[simp] theorem m_deriv (f : Poly) : mk (polyDeriv f) = d⁄dX ℤ (mk f) := by
  ext; simp [polyDeriv, coeff_derivative, mul_comm]

theorem of_mk {f g : Poly} (h : mk f = mk g) (k : ℕ) : f k = g k := by simpa using congrArg (coeff k) h

theorem key (σ τ : Poly) (n k : ℕ) : slOp σ τ (polyMonomial n) k =
    n * (n - 1 : ℕ) * (if n - 2 ≤ k then σ (k - (n - 2)) else 0)
      + n * (if n - 1 ≤ k then τ (k - (n - 1)) else 0) := by
  have e : mk (slOp σ τ (polyMonomial n))
      = (n * (n - 1)) • (mk σ * X ^ (n - 2)) + n • (mk τ * X ^ (n - 1)) := by
    simp [slOp, Nat.sub_sub]; ring
  have := congrArg (coeff k) e
  rw [map_add, map_nsmul, map_nsmul] at this
  simpa [coeff_mul_X_pow'] using this

theorem part1 (σ τ : Poly) (h1 : degLe (slOp σ τ (polyMonomial 1)) 1)
    (h2 : degLe (slOp σ τ (polyMonomial 2)) 2) : degLe τ 1 ∧ degLe σ 2 := by
  have ht : degLe τ 1 := fun k hk => by simpa [key] using h1 k hk
  refine ⟨ht, fun k hk => ?_⟩
  have := h2 k hk
  simp [key, ht (k - 1) (by omega), show 1 ≤ k by omega] at this
  exact this

theorem part2 (σ τ : Poly) (n : ℕ) (hσ : degLe σ 2) (hτ : degLe τ 1) :
    degLe (slOp σ τ (polyMonomial n)) n ∧
      slOp σ τ (polyMonomial n) n = ((n : ℤ) * ((n : ℤ) - 1)) * σ 2 + (n : ℤ) * τ 1 := by
  rcases n with _ | _ | m
  · exact ⟨fun k _ => by simp [key], by simp [key]⟩
  · exact ⟨fun k hk => by simpa [key] using hτ k hk, by simp [key]⟩
  · refine ⟨fun k hk => ?_, ?_⟩
    · rw [key, hσ _ (by omega), hτ _ (by omega)]; simp
    · rw [key, if_pos (by omega), if_pos (by omega), show m + 2 - (m + 2 - 2) = 2 by omega,
        show m + 2 - (m + 2 - 1) = 1 by omega]
      simp

theorem herm : ∀ n, mk (hermite (n + 1)) = X * mk (hermite n) - d⁄dX ℤ (mk (hermite n)) ∧
    d⁄dX ℤ (mk (hermite (n + 1))) = (n + 1 : ℤ⟦X⟧) * mk (hermite n)
  | 0 => by simp [hermite]
  | n + 1 => by
    obtain ⟨a, b⟩ := herm n
    have r : mk (hermite (n + 2)) = X * mk (hermite (n + 1)) - (n + 1 : ℤ⟦X⟧) * mk (hermite n) := by
      simp [hermite]
    refine ⟨by rw [r, b], ?_⟩
    simp [r, b]
    linear_combination -(n + 1 : ℤ⟦X⟧) * a

theorem lag : ∀ n, mk (laguerreInt (n + 1))
      = ((n : ℤ⟦X⟧) + 1 - X) * mk (laguerreInt n) + X * d⁄dX ℤ (mk (laguerreInt n)) ∧
    d⁄dX ℤ (mk (laguerreInt (n + 1))) = (n + 1 : ℤ⟦X⟧) * (d⁄dX ℤ (mk (laguerreInt n)) - mk (laguerreInt n))
  | 0 => by simp [laguerreInt]
  | n + 1 => by
    obtain ⟨a, b⟩ := lag n
    have r : mk (laguerreInt (n + 2))
        = mk (laguerreInt (n + 1)) * ((n : ℤ⟦X⟧) + (n : ℤ⟦X⟧) + 1 + 1 + 1 - X) - (n + 1 : ℤ⟦X⟧) ^ 2 * mk (laguerreInt n) := by
      simp [laguerreInt]; ring
    have dr := congrArg (d⁄dX ℤ) r
    simp [sq] at dr
    push_cast
    exact ⟨by linear_combination r - X * b + (n + 1 : ℤ⟦X⟧) * a,
      by linear_combination dr + ((n : ℤ⟦X⟧) + 1 - X) * b + (n + 1 : ℤ⟦X⟧) * a⟩

theorem tch : ∀ n, (1 - X ^ 2) * d⁄dX ℤ (mk (chebT n)) = (n : ℤ⟦X⟧) * (X * mk (chebT n) - mk (chebT (n + 1))) ∧
    (1 - X ^ 2) * d⁄dX ℤ (mk (chebT (n + 1))) = (n + 1 : ℤ⟦X⟧) * (mk (chebT n) - X * mk (chebT (n + 1)))
  | 0 => by simp [chebT, sq]
  | n + 1 => by
    obtain ⟨a, b⟩ := tch n
    have r : mk (chebT (n + 2)) = 2 * X * mk (chebT (n + 1)) - mk (chebT n) := by
      simp [chebT, mul_assoc]
    have dr := congrArg (d⁄dX ℤ) r
    simp [two_mul] at dr
    push_cast
    exact ⟨by linear_combination b + (n + 1 : ℤ⟦X⟧) * r,
      by linear_combination (1 - X ^ 2) * dr + 2 * X * b - a + (n + 2 : ℤ⟦X⟧) * X * r⟩

theorem gf (A : FPS) (h : ∀ n, mk (A (n + 2)) = 2 * X * mk (A (n + 1)) - mk (A n)) (h0 : mk (A 0) = 1)
    (n : ℕ) : mk (fpsMul chebDenom A n) = if n = 0 then 1 else if n = 1 then mk (A 1) - 2 * X else 0 := by
  have s : mk (fpsMul chebDenom A n) = ∑ j ∈ Finset.range (n + 1), mk (chebDenom j) * mk (A (n - j)) := by
    simp only [← m_mul]; ext; simp [fpsMul, sumRange_eq, -m_mul]
  rcases n with _ | _ | n <;> simp [s, Finset.sum_range_succ', chebDenom, h, h0] <;> ring

end OMA.Helper

open OMA.Helper OMA.S_mo_482516 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_482516.main := by
  refine ⟨part1, part2, fun n k => ?_, fun n k => ?_, fun n k => ?_, by decide⟩
  · obtain ⟨a, b⟩ := herm n
    refine ⟨of_mk (by simp [b]) k, of_mk ?_ k⟩
    have := congrArg (d⁄dX ℤ) a
    simp [b] at this
    simp [slOp]
    linear_combination this
  · refine ⟨of_mk ?_ k, ?_, ?_⟩
    · obtain ⟨a, b⟩ := tch n
      have da := congrArg (d⁄dX ℤ) a
      simp [sq] at da
      simp [slOp]
      apply mul_left_cancel₀ (show (1 - X ^ 2 : ℤ⟦X⟧) ≠ 0 from
        fun h => by simpa using congrArg constantCoeff h)
      linear_combination (1 - X ^ 2) * da + (n + 1 : ℤ⟦X⟧) * X * a - (n : ℤ⟦X⟧) * b
    · rw [← coeff_mk k (fpsMul _ _ _), gf chebU (fun m => by simp [chebU, mul_assoc]) (by simp [chebU]) n]
      rcases n with _ | _ | n <;> simp [chebU, polyConst, coeff_one]
    · rw [← coeff_mk k (fpsMul _ _ _), gf chebT (fun m => by simp [chebT, mul_assoc]) (by simp [chebT]) n]
      rcases n with _ | _ | n <;> simp [chebT, polyConst, polyScale, polyMonomial, coeff_one, coeff_X, two_mul, neg_ite]
  · obtain ⟨a, b⟩ := lag n
    refine ⟨of_mk ?_ k, of_mk ?_ k⟩
    · simp [b]; ring
    · have := congrArg (d⁄dX ℤ) a
      simp [b, slOp] at this ⊢
      linear_combination -this
