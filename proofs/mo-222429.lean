import OMAStatements.S_mo_222429

open OMA.S_mo_222429
open scoped UpperHalfPlane MatrixGroups

namespace HilbertSeven

private abbrev R := ℤ√10
private abbrev P : Ideal R := Ideal.span {(7 : R)}

private lemma dvd_digits (x : R) :
    (7 : R) ∣ x ↔ (x.re : ZMod 7) = 0 ∧ (x.im : ZMod 7) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa using Zsqrtd.intCast_dvd (7 : ℤ) x

-- The norm form is anisotropic mod 7 because 10 reduces to the nonsquare 3.
private lemma norm_test (x : R) : (x.norm : ZMod 7) = 0 ↔ (7 : R) ∣ x := by
  have test : ∀ a b : ZMod 7, a * a - 10 * b * b = 0 ↔ a = 0 ∧ b = 0 := by
    decide
  rw [dvd_digits, Zsqrtd.norm_def]
  push_cast
  exact test _ _

private lemma prime_level : P.IsPrime := by
  let hp : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply (Ideal.span_singleton_prime (show (7 : R) ≠ 0 by norm_num)).mpr
  refine ⟨by norm_num, ?_, ?_⟩
  · intro hu
    have h := (norm_test 1).mpr (isUnit_iff_dvd_one.mp hu)
    rw [Zsqrtd.norm_one, Int.cast_one] at h
    exact one_ne_zero h
  · intro x y h
    rw [← norm_test, Zsqrtd.norm_mul, Int.cast_mul, mul_eq_zero] at h
    exact h.imp (norm_test x).mp (norm_test y).mp

private def digits (x : R) : Digits := (x.re, x.im)

private lemma digits_lift (b : Digits) : digits (lift7 b) = b := by
  simp only [digits, lift7, Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma same_residue (x y : R) :
    Ideal.Quotient.mk P x = Ideal.Quotient.mk P y ↔ digits x = digits y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, dvd_digits]
  simp only [Zsqrtd.re_sub, Zsqrtd.im_sub, Int.cast_sub, sub_eq_zero, digits, Prod.mk.injEq]

private lemma residues_bijective :
    Function.Bijective (fun b => Ideal.Quotient.mk P (lift7 b)) := by
  constructor
  · intro b c h
    simpa only [digits_lift] using (same_residue (lift7 b) (lift7 c)).mp h
  · intro t
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective t
    exact ⟨digits x, (same_residue _ _).mpr (digits_lift _)⟩

private lemma residue_card : Nat.card (R ⧸ P) = 49 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ residues_bijective)]
  simp [Digits, Nat.card_eq_fintype_card, ZMod.card]

-- The bottom row of g gives a point of the projective line over the residue field.
private lemma finite_coset (g : SL(2, R)) (b : Digits) :
    (7 : R) ∣ (g * (cosetRep (some b))⁻¹) 1 0 ↔
    Ideal.Quotient.mk P (g 1 0) * Ideal.Quotient.mk P (lift7 b) =
      Ideal.Quotient.mk P (g 1 1) := by
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  change (7 : R) ∣ (g.val * (cosetRep (some b)).val.adjugate) 1 0 ↔ _
  simp [cosetRep, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, sub_eq_add_neg]

private lemma cosets (g : SL(2, R)) :
    ∃! i : Option Digits, (7 : R) ∣ (g * (cosetRep i)⁻¹) 1 0 := by
  let q := Ideal.Quotient.mk P
  let hP : P.IsPrime := prime_level
  let hfin : Finite (R ⧸ P) := Finite.of_surjective _ residues_bijective.surjective
  have infinity : (7 : R) ∣ (g * (cosetRep none)⁻¹) 1 0 ↔ q (g 1 0) = 0 := by
    simp [cosetRep, q, Ideal.Quotient.eq_zero_iff_mem, P, Ideal.mem_span_singleton]
  by_cases hc : q (g 1 0) = 0
  · refine ⟨none, infinity.mpr hc, ?_⟩
    rintro (_ | b) hb
    · rfl
    · have he : q (g 1 0) * q (lift7 b) = q (g 1 1) := (finite_coset g b).mp hb
      rw [hc, zero_mul] at he
      have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        simpa only [Matrix.det_fin_two] using g.property
      have h := congrArg q hd
      rw [map_sub, map_mul, map_mul, hc, ← he, mul_zero, mul_zero, sub_zero, map_one] at h
      exact (zero_ne_one h).elim
  · have hi : Function.Injective (fun x : R ⧸ P => q (g 1 0) * x) :=
      fun _ _ h => mul_left_cancel₀ hc h
    obtain ⟨t, ht⟩ := Finite.surjective_of_injective hi (q (g 1 1))
    obtain ⟨b, rfl⟩ := residues_bijective.surjective t
    refine ⟨some b, (finite_coset g b).mpr ht, ?_⟩
    rintro (_ | b') hb'
    · exact (hc (infinity.mp hb')).elim
    · exact congrArg some (residues_bijective.injective
        (hi (((finite_coset g b').mp hb').trans ht.symm)))

private lemma coe_divide (z : ℍ) : (divide7 z : ℂ) = (z : ℂ) / 7 := by
  simp only [divide7, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

private lemma coe_inversion (z : ℍ) : (inversion z : ℂ) = (-(z : ℂ))⁻¹ := rfl

private lemma inversion_sq (z : ℍ) : inversion (inversion z) = z := by
  apply UpperHalfPlane.coe_injective
  simp only [coe_inversion, ← neg_inv, inv_inv, neg_neg]

private lemma fricke_point_sq (z : ℍ) :
    divide7 (inversion (divide7 (inversion z))) = z := by
  apply UpperHalfPlane.coe_injective
  simp only [coe_divide, coe_inversion]
  field_simp [z.ne_zero]

private lemma fricke_sq (f : ℍ → ℍ → ℂ) : fricke (fricke f) = f := by
  funext z w
  simp only [fricke, fricke_point_sq, coe_divide, coe_inversion]
  field_simp [z.ne_zero, w.ne_zero]
  ring

private lemma fricke_smul (a : ℂ) (f : ℍ → ℍ → ℂ) : fricke (a • f) = a • fricke f := by
  funext z w
  simp only [fricke, Pi.smul_apply, smul_eq_mul, mul_div_assoc]

-- A single S T_b summand after the Fricke transform.
private lemma trace_term (f : ℍ → ℍ → ℂ) (u v : ℍ) :
    fricke f (inversion u) (inversion v) / ((u : ℂ) * (v : ℂ)) ^ 4 =
      (49 : ℂ)⁻¹ * (f (divide7 u) (divide7 v) / 49) := by
  simp only [fricke, inversion_sq, coe_inversion]
  field_simp [u.ne_zero, v.ne_zero]

private lemma trace_formula (f : ℍ → ℍ → ℂ) :
    levelTrace (fricke f) = fricke f + (49 : ℂ)⁻¹ • heckeU f := by
  funext z w
  simp only [levelTrace, heckeU, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    trace_term, Finset.sum_div, Finset.mul_sum]

private lemma local_eigenvalue (f : ℍ → ℍ → ℂ) (hf : f ≠ 0)
    (ht : levelTrace (fricke f) = 0) (a : ℂ) (ha : heckeU f = a • f) :
    a = 49 ∨ a = -49 := by
  rw [trace_formula, ha, smul_smul] at ht
  have hw : fricke f = (-((49 : ℂ)⁻¹ * a)) • f := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left ht
  have hsq := fricke_sq f
  rw [hw, fricke_smul, hw, smul_smul] at hsq
  have hs := smul_left_injective ℂ hf (hsq.trans (one_smul ℂ f).symm)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  field_simp at hs
  linear_combination hs

end HilbertSeven

open HilbertSeven

theorem OMA.solution : type_of% @OMA.S_mo_222429.main := by
  exact ⟨prime_level, residue_card, cosets, fun f => ⟨trace_formula f, local_eigenvalue f⟩⟩
