import OMAStatements.S_mo_361586
import Mathlib

-- Problem: mo-361586
-- Upstream: https://mathoverflow.net/questions/361586
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_361586
open OMA.S_mo_361586 LaurentPolynomial
noncomputable section

-- m-parity, expressed as the ZMod 2 grading of the Laurent polynomial ring
abbrev P (f : HomflyRing) (p : ZMod 2) : Prop :=
  f ∈ AddMonoidAlgebra.gradeBy LPoly (Int.castAddHom (ZMod 2)) p

theorem parityHom {n : ℕ} (L : SkeinLink n) : P (homfly L) n := by
  have hC (a : LPoly) : P (C a) 0 := AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have hT (k : ℤ) : P (T k) k := AddMonoidAlgebra.single_mem_gradeBy _ _ _
  have key (x : LPoly) {f g : HomflyRing} {i j : ZMod 2} (hf : P f i) (hg : P g j) (h : j = i + 1) :
      P (-(C x ^ 2) * f - C x * T 1 * g) i := by
    refine sub_mem ?_ ?_
    · convert SetLike.mul_mem_graded (neg_mem (SetLike.pow_mem_graded 2 (hC x))) hf using 2
      simp
    · convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (hC x) (hT 1)) hg using 2
      subst h; push_cast; grind
  induction L with (simp only [homfly, varL, varLinv, varM, varMinv])
  | unlink n => simpa [P] using SetLike.pow_mem_graded n (SetLike.mul_mem_graded (neg_mem (hC lAddInv)) (hT (-1)))
  | posSplit a c ha hc => exact key _ ha hc (by simp)
  | posMerge a c ha hc => exact key _ ha hc (by push_cast; grind)
  | negSplit a c ha hc => exact key _ ha hc (by simp)
  | negMerge a c ha hc => exact key _ ha hc (by push_cast; grind)
  | splitUnion a c ha hc =>
    convert SetLike.mul_mem_graded (SetLike.mul_mem_graded (SetLike.mul_mem_graded
      (neg_mem (hC lAddInv)) (hT (-1))) ha) hc using 2
    push_cast; grind
  | connSum a c ha hc => simpa [P] using SetLike.mul_mem_graded ha hc

theorem hasP {f : HomflyRing} {n : ℕ} (h : P f n) : HasMParity f n := fun k hk =>
  ZMod.intCast_eq_zero_iff_even.1 <| by simpa [sub_eq_zero] using h k (Finsupp.mem_support_iff.2 hk)

theorem lInv : varL * varLinv = 1 := by
  rw [varL, varLinv, ← map_mul, ← T_add]; exact map_one _

theorem mInv : varM * varMinv = 1 := by rw [varM, varMinv, ← T_add]; rfl

theorem cA : (C lAddInv : HomflyRing) = varL + varLinv := map_add C _ _

theorem delta_eq : deltaFactor = varL^2 * ((C lAddInv)^2 - varM^2) := by
  have h : deltaFactor = varL^4 + 2*varL^2 + 1 - varL^2 * varM^2 := by
    simp [deltaFactor, varL, varM, ← map_pow, T_pow, map_ofNat]
  rw [h, cA]
  grind [lInv]

theorem plusM : evalPlus varM = evalPlus (C lAddInv) :=
  Eq.trans (by simp [evalPlus, varM, T, -single_eq_C_mul_T]) (evalPlus.commutes lAddInv).symm

theorem minusM : evalMinus varM = -evalMinus (C lAddInv) := by
  rw [show evalMinus (C lAddInv) = algebraMap _ _ lAddInv from evalMinus.commutes _]
  simp [evalMinus, varM, T, -single_eq_C_mul_T]

theorem evalDiv {f : HomflyRing} (h : deltaFactor ∣ f) : evalPlus f = 0 ∧ evalMinus f = 0 := by
  obtain ⟨g, rfl⟩ := h
  simp [delta_eq, plusM, minusM]

theorem special (e : HomflyRing →ₐ[LPoly] EvalRing) (b : EvalRing) (hb : b*b = 1)
    (hm : e varM = -b * (e varL + e varLinv)) {n : ℕ} (L : SkeinLink n) : e (homfly L) = b^n := by
  have hl : e varL * e varLinv = 1 := by rw [← map_mul, lInv, map_one]
  have hm' : e varM * e varMinv = 1 := by rw [← map_mul, mInv, map_one]
  have hu : -e (C lAddInv) * e varMinv = b := by rw [cA, map_add]; grind
  induction L <;> simp only [homfly, map_sub, map_mul, map_neg, map_pow, pow_add, pow_succ, *] <;> grind

theorem specialPlus {n : ℕ} (L : SkeinLink n) : evalPlus (homfly L) = (-1)^n :=
  special _ _ (by ring) (by simp [plusM, cA]) L

theorem evalInjective : Function.Injective (algebraMap LPoly EvalRing) :=
  IsLocalization.injective _ (M := Submonoid.powers lAddInv) <|
    powers_le_nonZeroDivisors_of_noZeroDivisors fun h => by simpa [lAddInv] using congr(($h).coeff 1)

theorem deltaDvdPower (j : ℕ) :
    deltaFactor ∣ (T (2*(j : ℤ)) : HomflyRing) - C (lAddInv^(2*j)) := by
  have h : deltaFactor ∣ varM^2 - (C lAddInv)^2 := ⟨-(varLinv^2), by rw [delta_eq]; grind [lInv]⟩
  simpa [varM, ← pow_mul, T_pow, mul_comm] using h.trans (sub_dvd_pow_sub_pow (varM^2) ((C lAddInv)^2) j)

theorem characterize (f : HomflyRing) (p : ℕ) (hp : HasMParity f p) :
    deltaFactor ∣ f ↔ evalPlus f = 0 := by
  refine ⟨fun h => (evalDiv h).1, fun hf => ?_⟩
  set N := p + 2 * ∑ k ∈ f.coeff.support, k.natAbs with hN
  have hd : deltaFactor ∣ f * T N - C (∑ k ∈ f.coeff.support, f.coeff k * lAddInv^(2 * ((k + N) / 2).toNat)) := by
    nth_rw 1 [← AddMonoidAlgebra.sum_coeff_single f]
    rw [Finsupp.sum, Finset.sum_mul, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k hk => ?_
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (Int.natAbs i)) hk
    obtain ⟨t, ht⟩ := hp k (Finsupp.mem_support_iff.1 hk)
    generalize e : ((k + N) / 2).toNat = j
    rw [single_eq_C_mul_T, mul_T_assoc, show k + N = 2 * (j : ℤ) by omega, map_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (deltaDvdPower j) _
  have h := (evalDiv hd).1
  rw [map_sub, map_mul, hf, zero_mul, zero_sub, neg_eq_zero] at h
  rw [evalInjective ((evalPlus.commutes _).symm.trans (h.trans (map_zero _).symm)), map_zero,
    sub_zero] at hd
  exact (isUnit_T _).dvd_mul_right.1 hd

end
end OMA.Aux_mo_361586

open OMA.S_mo_361586 OMA.Aux_mo_361586 LaurentPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_361586.main := by
  have hT (k : ℕ) : (C (T (-k)) : HomflyRing) = varLinv^k := by simp [varLinv, ← map_pow, T_pow]
  have h2 := hT 2
  have h3 := hT 3
  have h4 := hT 4
  refine ⟨by simp [homfly], ?_, ?_, ?_, ?_, ?_,
    fun a => ⟨specialPlus a, by simpa using special evalMinus 1 (by ring) (by simp [minusM, cA]) a,
      hasP (parityHom a)⟩,
    characterize, fun _ => evalDiv,
    fun a b => (characterize _ _ (hasP (sub_mem (parityHom a) (parityHom b)))).2 (by simp [specialPlus]),
    ?_, ?_, ?_, ?_, fun h => by
      have := (evalDiv h).1
      rw [map_sub, specialPlus, specialPlus] at this
      have := evalInjective (a₁ := -1 - 1) (a₂ := 0) (by simpa using this)
      simpa [AddMonoidAlgebra.coeff_sub] using congr(($this).coeff 0)⟩
  all_goals
    intros
    simp only [homfly, hopfPos, hopfNeg, trefoilR, trefoilL, figureEight, delta_eq, cA]
    grind [lInv, mInv]
