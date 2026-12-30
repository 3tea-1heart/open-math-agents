import Mathlib

namespace OMA.S_mo_222429

open scoped UpperHalfPlane MatrixGroups

noncomputable section

abbrev Digits := ZMod 7 × ZMod 7

def lift7 (b : Digits) : ℤ√10 := ⟨b.1.val, b.2.val⟩

/-- The identity and the matrices S T_b for the trace from level (7). -/
def cosetRep : Option Digits → SL(2, ℤ√10)
  | none => 1
  | some b => ⟨!![0, -1; 1, lift7 b], by simp [Matrix.det_fin_two]⟩

def sigma (x : ℤ√10) : ℝ := x.re + x.im * Real.sqrt 10

def inversion (z : ℍ) : ℍ := ⟨(-(z : ℂ))⁻¹, z.im_inv_neg_coe_pos⟩

def divide7 (z : ℍ) : ℍ := (⟨1 / 7, by norm_num⟩ : {r : ℝ // 0 < r}) • z

/-- Fricke involution in parallel weight 4, with determinant normalization. -/
def fricke (f : ℍ → ℍ → ℂ) (z w : ℍ) : ℂ :=
  f (divide7 (inversion z)) (divide7 (inversion w)) /
    (49 ^ 2 * ((z : ℂ) * (w : ℂ)) ^ 4)

/-- Unnormalized trace to full level in parallel weight 4. -/
def levelTrace (f : ℍ → ℍ → ℂ) (z w : ℍ) : ℂ :=
  f z w + ∑ b : Digits,
    let u := sigma (lift7 b) +ᵥ z
    let v := sigma (star (lift7 b)) +ᵥ w
    f (inversion u) (inversion v) / ((u : ℂ) * (v : ℂ)) ^ 4

/-- The U operator at (7) in Fourier coefficient normalization. -/
def heckeU (f : ℍ → ℍ → ℂ) (z w : ℍ) : ℂ :=
  (∑ b : Digits, f (divide7 (sigma (lift7 b) +ᵥ z))
    (divide7 (sigma (star (lift7 b)) +ᵥ w))) / 49

/-- Arithmetic of the level, the trace cosets and the local eigenvalue restriction
under the Fricke trace condition. No newform existence is assumed. -/
theorem main :
    (Ideal.span {(7 : ℤ√10)}).IsPrime ∧
    Nat.card ((ℤ√10) ⧸ Ideal.span {(7 : ℤ√10)}) = 49 ∧
    (∀ g : SL(2, ℤ√10), ∃! i : Option Digits, (7 : ℤ√10) ∣ (g * (cosetRep i)⁻¹) 1 0) ∧
    ∀ f : ℍ → ℍ → ℂ,
      levelTrace (fricke f) = fricke f + (49 : ℂ)⁻¹ • heckeU f ∧
      (f ≠ 0 → levelTrace (fricke f) = 0 →
        ∀ a : ℂ, heckeU f = a • f → a = 49 ∨ a = -49) := by sorry

end

end OMA.S_mo_222429
