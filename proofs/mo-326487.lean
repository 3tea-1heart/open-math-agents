import OMAStatements.S_mo_326487

open OMA.S_mo_326487

namespace Ramanujam

section Contact

open Polynomial

lemma factorization (a : ℂ) :
    onCubic (osculating a) = (X - C a)^5 * (X - C (-5*a)) := by
  simp only [onCubic, osculating, map_mul, map_pow, map_neg, map_ofNat]
  ring

lemma restriction_injective : Function.Injective onCubic := by
  intro q r h
  have hc (i : ℕ) := congrArg (fun f : Polynomial ℂ => f.coeff i) h
  cases q
  cases r
  congr 1
  · simpa [onCubic, coeff_C, coeff_X, coeff_X_pow] using hc 0
  · simpa [onCubic, coeff_C, coeff_X, coeff_X_pow] using hc 1
  · simpa [onCubic, coeff_C, coeff_X, coeff_X_pow] using hc 2
  · simpa [onCubic, coeff_C, coeff_X, coeff_X_pow] using hc 3
  · simpa [onCubic, coeff_C, coeff_X, coeff_X_pow] using hc 4

-- 限制式的最高项相同，且都没有五次项。因此差的次数至多为四。
lemma contact (a : ℂ) (q : Conic) : (X - C a)^5 ∣ onCubic q ↔ q = osculating a := by
  have hd : (X - C a)^5 ∣ onCubic (osculating a) := ⟨_, factorization a⟩
  refine ⟨fun h => restriction_injective (sub_eq_zero.mp ?_), fun h => h.symm ▸ hd⟩
  apply eq_zero_of_dvd_of_natDegree_lt (dvd_sub h hd)
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  unfold onCubic
  rw [add_sub_add_right_eq_sub]
  compute_degree!

end Contact

open MvPolynomial

lemma normalize (c d : ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃! s : ℂ × ℂ, s.1^3 * s.2^2 * c = 1 ∧ s.1^2 * s.2 * d = 1 := by
  refine ⟨(c / d^2, d^3 / c^2), ?_, ?_⟩
  · dsimp
    constructor <;> field_simp
  · rintro ⟨k, l⟩ ⟨h₁, h₂⟩
    dsimp at h₁ h₂
    apply Prod.ext
    · apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
      calc
        k * d^2 = k * d^2 * (k^3 * l^2 * c) := by rw [h₁, mul_one]
        _ = c * (k^2 * l * d)^2 := by ring
        _ = c := by rw [h₂]; ring
    · apply (eq_div_iff (pow_ne_zero 2 hc)).mpr
      calc
        l * c^2 = l * c^2 * (k^2 * l * d)^3 := by rw [h₂]; ring
        _ = d^3 * (k^3 * l^2 * c)^2 := by ring
        _ = d^3 := by rw [h₁]; ring

lemma slice (b : ℂ) (q : Conic) (p : Fin 4 → ℂ)
    (hc : eval p (strictCubic b) ≠ 0) (hd : eval p (strictConic q b) ≠ 0) :
    ∃! s : ℂ × ℂ, eval (rescale s p) (strictCubic b) = 1 ∧
      eval (rescale s p) (strictConic q b) = 1 := by
  have c (s : ℂ × ℂ) : eval (rescale s p) (strictCubic b) =
      s.1^3 * s.2^2 * eval p (strictCubic b) := by
    simp [strictCubic, rescale]
    ring
  have d (s : ℂ × ℂ) : eval (rescale s p) (strictConic q b) =
      s.1^2 * s.2 * eval p (strictConic q b) := by
    simp [strictConic, rescale]
    ring
  simp_rw [c, d]
  exact normalize _ _ hc hd

-- 先在四元多项式环上构造可逆的对角代换，再降到商环。
noncomputable def diagonal (f : Fin 4 → ℂ) : P →ₐ[ℂ] P :=
  aeval (fun i => C (f i) * X i)

lemma diagonal_comp (f g : Fin 4 → ℂ) (h : ∀ i, g i * f i = 1) :
    (diagonal f).comp (diagonal g) = AlgHom.id ℂ P := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [diagonal, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq,
    AlgHom.id_apply, ← mul_assoc]
  rw [← map_mul, h, map_one, one_mul]

noncomputable def diagonalEquiv (f : Fin 4 → ℂ) (hf : ∀ i, f i ≠ 0) : P ≃ₐ[ℂ] P :=
  AlgEquiv.ofAlgHom (diagonal f) (diagonal (fun i => (f i)⁻¹))
    (diagonal_comp _ _ (fun i => inv_mul_cancel₀ (hf i)))
    (diagonal_comp _ _ (fun i => mul_inv_cancel₀ (hf i)))

noncomputable def weights (a : ℂ) : Fin 4 → ℂ := ![a^3, (a^8)⁻¹, (a^6)⁻¹, a^12]

lemma weights_ne_zero (a : ℂ) (ha : a ≠ 0) : ∀ i, weights a i ≠ 0 := by
  intro i
  fin_cases i <;> simp [weights, ha]

lemma map_cubic (a : ℂ) (ha : a ≠ 0) :
    diagonal (weights a) (strictCubic (-5*a)) = strictCubic (-5) := by
  apply MvPolynomial.funext
  intro p
  simp only [strictCubic, diagonal, map_mul, map_sub, map_pow, map_ofNat,
    aeval_X, aeval_C, algebraMap_eq, eval_C, eval_X]
  simp [weights]
  field_simp <;> ring

lemma map_conic (a : ℂ) (ha : a ≠ 0) :
    diagonal (weights a) (strictConic (osculating a) (-5*a)) =
      strictConic (osculating 1) (-5) := by
  apply MvPolynomial.funext
  intro p
  simp only [strictConic, diagonal, map_mul, map_add, map_pow, map_ofNat,
    aeval_X, aeval_C, algebraMap_eq, eval_C, eval_X]
  simp [weights, osculating]
  field_simp <;> ring

lemma iso (a : ℂ) (ha : a ≠ 0) :
    Nonempty ((P ⧸ surfaceIdeal (osculating a) (-5*a)) ≃ₐ[ℂ]
      (P ⧸ surfaceIdeal (osculating 1) (-5))) := by
  let e := diagonalEquiv (weights a) (weights_ne_zero a ha)
  refine ⟨Ideal.quotientEquivAlg _ _ e ?_⟩
  unfold surfaceIdeal
  rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton]
  have he (f : P) : (e : P →+* P) f = diagonal (weights a) f := rfl
  rw [he, he, map_sub, map_sub, map_one, map_cubic a ha, map_conic a ha]

end Ramanujam

open Ramanujam

theorem OMA.solution : type_of% @OMA.S_mo_326487.main := by
  intro a ha
  exact ⟨contact a, factorization a, slice _ _, iso a ha⟩
