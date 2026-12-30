import OMAReductions.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `minc-lieb-permanental-dominance-conjecture.R1.H2.R1.H2.R1.H1`.
Given Hermitian PSD `A` with `A *ᵥ 1 = 0`, spectral diagonalization gives
`A = U * diagonal λ * Uᴴ` with `λ i ≥ 0`. Setting `C = diagonal (√λ) * Uᴴ` yields
`Cᴴ * C = A`. Then `‖C *ᵥ 1‖² = 1ᴴ * A *ᵥ 1 = 0`, so `C *ᵥ 1 = 0`, which implies
`C * (1 - vecMulVec 1 (Pi.single k 1)) = C` and hence `A = (C * D)ᴴ * (C * D)`.
-/

namespace OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1

open Finset Matrix OMA.S_minc_lieb_permanental_dominance_conjecture
open scoped BigOperators ComplexOrder

private lemma isHermitianPSD_to_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : IsHermitianPSD A) : A.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1, fun x => ?_⟩
  have hstar : star (star x ⬝ᵥ (A *ᵥ x)) = star x ⬝ᵥ (A *ᵥ x) := by
    calc
      star (star x ⬝ᵥ (A *ᵥ x)) = star (A *ᵥ x) ⬝ᵥ x := by
        rw [star_dotProduct, star_star, dotProduct_comm]
      _ = (star x ᵥ* Aᴴ) ⬝ᵥ x := by rw [Matrix.star_mulVec]
      _ = (star x ᵥ* A) ⬝ᵥ x := by rw [hA.1.eq]
      _ = star x ⬝ᵥ (A *ᵥ x) := (Matrix.dotProduct_mulVec (star x) A x).symm
  have him : (star x ⬝ᵥ (A *ᵥ x)).im = 0 := Complex.conj_eq_iff_im.mp hstar
  rw [Complex.le_def]
  exact ⟨hA.2 x, by simp [him]⟩

private theorem h1_proof :
    ∀ (n : ℕ) (k : Fin n) (A : Matrix (Fin n) (Fin n) ℂ),
      IsHermitianPSD A → A *ᵥ (fun _ => 1) = 0 →
      let D := (1 : Matrix (Fin n) (Fin n) ℂ) - vecMulVec (fun _ => 1) (Pi.single k 1)
      ∃ C : Matrix (Fin n) (Fin n) ℂ, A = (C * D)ᴴ * (C * D) := by
  intro n k A hA hA1 D
  have hpsd : A.PosSemidef := isHermitianPSD_to_posSemidef hA
  let U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let svec : Fin n → ℂ := fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)
  let S : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal svec
  let C : Matrix (Fin n) (Fin n) ℂ := S * Uᴴ
  have hS_herm : Sᴴ = S := by
    ext i j
    simp only [S, conjTranspose_apply, diagonal_apply]
    by_cases h : i = j
    · subst h; simp [svec]
    · simp [h, Ne.symm h]
  have hSS : S * S = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    simp only [svec, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hpsd.eigenvalues_nonneg i)]
  have hCC : Cᴴ * C = A := by
    calc
      Cᴴ * C = (U * Sᴴ) * (S * Uᴴ) := by
        simp only [C, conjTranspose_mul, conjTranspose_conjTranspose]
      _ = U * (S * S) * Uᴴ := by
        rw [hS_herm, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) * Uᴴ := by rw [hSS]
      _ = A := by
        have hspec := hA.1.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at hspec
        exact hspec.symm
  let ones : Fin n → ℂ := fun _ => 1
  let v : Fin n → ℂ := C *ᵥ ones
  have hv_dot : star v ⬝ᵥ v = 0 := by
    calc
      star v ⬝ᵥ v = (star ones ᵥ* Cᴴ) ⬝ᵥ (C *ᵥ ones) := by
        simp only [v, Matrix.star_mulVec]
      _ = star ones ⬝ᵥ (Cᴴ *ᵥ (C *ᵥ ones)) :=
          (Matrix.dotProduct_mulVec (star ones) Cᴴ (C *ᵥ ones)).symm
      _ = star ones ⬝ᵥ ((Cᴴ * C) *ᵥ ones) := by rw [Matrix.mulVec_mulVec]
      _ = star ones ⬝ᵥ (A *ᵥ ones) := by rw [hCC]
      _ = star ones ⬝ᵥ 0 := by rw [hA1]
      _ = 0 := dotProduct_zero _
  have hv_re_sum : ∑ i : Fin n, ((v i).re ^ 2 + (v i).im ^ 2) = 0 := by
    have hre := congrArg Complex.re hv_dot
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.zero_re] at hre
    have hpt : ∀ i : Fin n, (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2 := by
      intro i
      change (starRingEnd ℂ (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simpa only [hpt] using hre
  have hv_zero : ∀ i : Fin n, v i = 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      add_nonneg (sq_nonneg (v i).re) (sq_nonneg (v i).im)).mp hv_re_sum
    intro i
    have hi := h0 i (Finset.mem_univ i)
    have hre0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hre0 him0
  have hCD : C * D = C := by
    change C * ((1 : Matrix (Fin n) (Fin n) ℂ) - vecMulVec (fun _ => 1) (Pi.single k 1)) = C
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul]
    have hsum : ∑ l : Fin n, C i l * (Pi.single k (1 : ℂ) : Fin n → ℂ) j = 0 := by
      rw [← Finset.sum_mul]
      have hvi : ∑ l : Fin n, C i l = 0 := by
        simpa [v, ones, Matrix.mulVec, dotProduct] using hv_zero i
      rw [hvi, zero_mul]
    rw [hsum, sub_zero]
  refine ⟨C, ?_⟩
  rw [hCD, hCC]

end OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1.H1 :=
  OMA.P_minc_lieb_permanental_dominance_conjecture_R1_H2_R1_H2_R1_H1.h1_proof
