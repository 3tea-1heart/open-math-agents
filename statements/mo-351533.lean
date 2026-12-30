import Mathlib

namespace OMA.S_mo_351533

noncomputable section
open MvPolynomial

/-- 两组坐标为 uᵢ = xᵢ - 1 和 yᵢ，因而格作用的增广点成为原点。 -/
abbrev P (n : ℕ) := MvPolynomial (Fin n × Bool) ℂ

def act {n : ℕ} (σ : Equiv.Perm (Fin n)) : P n →ₐ[ℂ] P n :=
  rename (fun i : Fin n × Bool => (σ i.1, i.2))

def sgn {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ := (σ.sign : ℤ)

def alternants (n : ℕ) : Submodule ℂ (P n) where
  carrier := {p | ∀ σ, act σ p = sgn σ • p}
  zero_mem' := by intro σ; rw [map_zero, smul_zero]
  add_mem' := by
    intro p q hp hq σ
    rw [map_add, hp σ, hq σ, smul_add]
  smul_mem' := by
    intro c p hp σ
    rw [map_smul, hp σ, smul_comm]

/-- 对角余不变量环的定义理想。 -/
def invariantsPlus (n : ℕ) : Ideal (P n) :=
  Ideal.span {p | constantCoeff p = 0 ∧ ∀ σ, act σ p = p}

def signPart (n : ℕ) : Submodule ℂ (P n ⧸ invariantsPlus n) :=
  (alternants n).map (Ideal.Quotient.mkₐ ℂ (invariantsPlus n)).toLinearMap

/-- 等谱 Hilbert 概形的交错多项式理想。 -/
def J (n : ℕ) : Ideal (P n) := Ideal.span (alternants n : Set (P n))

def torusDenom (n : ℕ) : P n := ∏ i : Fin n, (1 + X (i, false))

abbrev Laurent (n : ℕ) := Localization.Away (torusDenom n)

def relations (n : ℕ) : Ideal (Laurent n) :=
  (RingHom.ker constantCoeff * J n).map (algebraMap (P n) (Laurent n))

/-- 局部化理想在 (x,y) = (1,0) 的纤维，表示为商环中的子空间。 -/
def fiber (n : ℕ) : Submodule ℂ (Laurent n ⧸ relations n) :=
  (((J n).map (algebraMap (P n) (Laurent n))).restrictScalars ℂ).map
    (Ideal.Quotient.mkₐ ℂ (relations n)).toLinearMap

/-- Kivinen 定理 4.16 中的代数步骤。符号本征类恰有交错代表元，
且把代表元送到局部化理想的纤维给出线性同构。 -/
theorem main : ∀ n : ℕ,
    (∀ p : P n, Ideal.Quotient.mk (invariantsPlus n) p ∈ signPart n ↔
      ∀ σ, Ideal.Quotient.mk (invariantsPlus n) (act σ p) =
        sgn σ • Ideal.Quotient.mk (invariantsPlus n) p) ∧
    ∃ e : signPart n ≃ₗ[ℂ] fiber n, ∀ a : alternants n,
      (e ⟨Ideal.Quotient.mk (invariantsPlus n) a.val, ⟨a.val, a.property, rfl⟩⟩).val =
        Ideal.Quotient.mk (relations n) (algebraMap (P n) (Laurent n) a.val) := by sorry

end
end OMA.S_mo_351533
