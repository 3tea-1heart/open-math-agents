import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Removing Fourier coefficients by an average

The phase of the translate by j/p is the standard additive character.
Orthogonality computes the average term by term and uniqueness of the
q-expansion identifies the coefficients of the given cusp form.
-/

namespace DepleteProjection

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Function.Periodic
open scoped MatrixGroups ModularForm

private lemma period (N : ℕ) :
    (1 : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
  change (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods
  rw [strictPeriods_Gamma1]
  exact AddSubgroup.mem_zmultiples _

private lemma phase {p : ℕ} [NeZero p] (j : ZMod p) (z : ℍ) :
    qParam 1 (((j.val : ℝ) / (p : ℝ)) +ᵥ z : ℍ) =
      ZMod.stdAddChar j * qParam 1 z := by
  rw [coe_vadd, ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  unfold qParam
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private lemma phase_sum (p n : ℕ) [NeZero p] :
    ∑ j : ZMod p, ZMod.stdAddChar j ^ n = if p ∣ n then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (n : ZMod p) (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.natCast_eq_zero_iff, ZMod.card, Nat.cast_ite, Nat.cast_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_comm]

theorem project (M p : ℕ) [NeZero p] (hM : 0 < M)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1)
    (F : CuspForm ((Gamma1 (M*p^2)).map (mapGL ℝ)) 1)
    (he : ∀ z : ℍ, F z = f z - (p : ℂ)⁻¹ *
      ∑ j : ZMod p, f (((j.val : ℝ) / (p : ℝ)) +ᵥ z))
    (n : ℕ) :
    (qExpansion 1 F).coeff n = if p ∣ n then 0 else (qExpansion 1 f).coeff n := by
  letI : NeZero M := ⟨hM.ne'⟩
  let a := fun m => (qExpansion 1 f).coeff m
  let b := fun m => if p ∣ m then (0 : ℂ) else a m
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have expand (z : ℍ) : HasSum (fun m => a m * qParam 1 z ^ m) (f z) :=
    ModularForm.hasSum_qExpansion (f := f) one_pos (period M) z
  have coeffs (z : ℍ) : HasSum (fun m => b m • qParam 1 z ^ m) (F z) := by
    let t := fun j : ZMod p => ((j.val : ℝ) / (p : ℝ)) +ᵥ z
    let terms := fun (j : ZMod p) (m : ℕ) => a m * qParam 1 (t j) ^ m
    have ht : HasSum (fun m => ∑ j : ZMod p, terms j m) (∑ j : ZMod p, f (t j)) :=
      hasSum_sum (f := terms) (a := fun j => f (t j)) (s := Finset.univ)
        fun j _ => expand (t j)
    have hterm : (fun m => b m • qParam 1 z ^ m) =
        (fun m => a m * qParam 1 z ^ m - (p : ℂ)⁻¹ * ∑ j : ZMod p, terms j m) := by
      funext m
      simp only [terms, t, phase, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul,
        phase_sum, smul_eq_mul, b]
      by_cases hd : p ∣ m
      · rw [if_pos hd, if_pos hd, zero_mul]
        field_simp
        <;> ring
      · simp [hd]
    rw [hterm, he]
    exact (expand z).sub (ht.mul_left (p : ℂ)⁻¹)
  exact (ModularFormClass.qExpansion_coeff_unique (f := F) (c := b)
    one_pos (period (M*p^2)) coeffs n).symm

end DepleteProjection

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
  exact DepleteProjection.project
