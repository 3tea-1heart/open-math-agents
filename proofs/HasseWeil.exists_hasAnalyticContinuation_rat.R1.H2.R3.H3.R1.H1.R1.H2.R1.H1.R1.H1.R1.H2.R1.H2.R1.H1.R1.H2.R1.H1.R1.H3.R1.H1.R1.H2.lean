import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The translation average at level M p²

For an element of Γ₀(M p²) with bottom row (c,d), moving the translation
by j/p past that matrix sends j to d²j modulo p. The new bottom-right
entry is d minus a multiple of M. Each translate therefore has level
Γ₁(M p²) and the sum transforms with the original character.
-/

namespace DepleteAverage

open UpperHalfPlane CongruenceSubgroup Matrix Matrix.SpecialLinearGroup
open Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm Pointwise

private noncomputable def shift {p : ℕ} [NeZero p] (j : ZMod p) : GL (Fin 2) ℝ :=
  upperRightHom ((j.val : ℝ) / p)

private lemma shift_apply {p : ℕ} [NeZero p] (j : ZMod p) (f : ℍ → ℂ) (z : ℍ) :
    (f ∣[(1 : ℤ)] shift j) z = f (((j.val : ℝ) / p) +ᵥ z) := by
  have hs : shift j • z = ((j.val : ℝ) / p) +ᵥ z := by
    ext
    simp [shift, σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, hs]
  simp [shift, σ, denom, val_det_apply]

private lemma drop_one {M N : ℕ} (h : M ∣ N) {x : ℤ} (hx : (x : ZMod N) = 1) :
    (x : ZMod M) = 1 := by
  simpa only [map_intCast, map_one] using congrArg (ZMod.castHom h (ZMod M)) hx

private lemma drop_zero {M N : ℕ} (h : M ∣ N) {x : ℤ} (hx : (x : ZMod N) = 0) :
    (x : ZMod M) = 0 := by
  simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom h (ZMod M)) hx

private lemma lower {M p : ℕ} : Gamma0 (M*p^2) ≤ Gamma0 M :=
  fun _ h => Gamma0_mem.mpr (drop_zero (dvd_mul_right M (p^2)) (Gamma0_mem.mp h))

private lemma lower_one {M p : ℕ} : Gamma1 (M*p^2) ≤ Gamma1 M := by
  intro γ h
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem _ _).mp h
  have hv : M ∣ M*p^2 := dvd_mul_right _ _
  exact (Gamma1_mem _ _).mpr ⟨drop_one hv ha, drop_one hv hd, drop_zero hv hc⟩

private lemma perm {M p : ℕ} [NeZero p] (h3 : 3 ∣ M) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 (M*p^2)) :
    ∃ e : Equiv.Perm (ZMod p), ∀ j, ∃ δ ∈ Gamma0 M,
      shift j * mapGL ℝ γ = mapGL ℝ δ * shift (e j) ∧
      (δ 1 1 : ZMod 3) = (γ 1 1 : ZMod 3) ∧
      (γ ∈ Gamma1 (M*p^2) → e j = j ∧ δ ∈ Gamma1 M) := by
  have hcp : p ∣ M*p^2 := dvd_mul_of_dvd_right (by rw [pow_two]; exact dvd_mul_right _ _) _
  have hc0 := Gamma0_mem.mp hγ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    simpa only [det_fin_two] using γ.property
  have had : (γ 0 0 : ZMod p) * γ 1 1 = 1 := by
    simpa only [Int.cast_sub, Int.cast_mul, Int.cast_one, drop_zero hcp hc0,
      mul_zero, sub_zero] using congrArg (fun x : ℤ => (x : ZMod p)) hdet
  let e : Equiv.Perm (ZMod p) :=
    { toFun := fun j => (γ 1 1 : ZMod p)^2 * j
      invFun := fun j => (γ 0 0 : ZMod p)^2 * j
      left_inv := by
        intro j
        dsimp only
        rw [← mul_assoc, ← mul_pow, had, one_pow, one_mul]
      right_inv := by
        intro j
        dsimp only
        rw [← mul_assoc, ← mul_pow, mul_comm (γ 1 1 : ZMod p), had, one_pow, one_mul] }
  refine ⟨e, fun j => ?_⟩
  let i := (j.val : ℤ)
  let l := ((e j).val : ℤ)
  have hk0 : (p : ℤ) ∣ i * γ 1 1 - γ 0 0 * l := by
    apply (CharP.intCast_eq_zero_iff (ZMod p) p _).mp
    simp only [i, l, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    change j * γ 1 1 - γ 0 0 * ((γ 1 1 : ZMod p)^2 * j) = 0
    rw [pow_two, ← mul_assoc, ← mul_assoc, had, one_mul, mul_comm j, sub_self]
  obtain ⟨k, hk⟩ := hk0
  obtain ⟨r, hr⟩ := (CharP.intCast_eq_zero_iff (ZMod (M*p^2)) (M*p^2) _).mp hc0
  have hc : γ 1 0 = (M : ℤ)*p^2*r := by simpa only [Nat.cast_mul, Nat.cast_pow] using hr
  rw [hc] at hdet
  let δ : SL(2, ℤ) := ⟨!![γ 0 0 + i*M*p*r, γ 0 1 + k - i*l*M*r;
                            γ 1 0, γ 1 1 - l*M*p*r], by
    simp [det_fin_two, hc]
    linear_combination hdet + (M : ℤ)*p*r*hk⟩
  have hδ : δ ∈ Gamma0 M := Gamma0_mem.mpr (Gamma0_mem.mp (lower hγ))
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    have hk' : (k : ℝ) = ((i : ℝ) * γ 1 1 - γ 0 0 * (l : ℝ)) / p := by
      apply (eq_div_iff hp).mpr
      rw [mul_comm]
      exact_mod_cast hk.symm
    have hi : (i : ℝ) = j.val := by simp [i]
    have hl : (l : ℝ) = (e j).val := by simp [l]
    apply Units.ext
    ext x y
    fin_cases x <;> fin_cases y <;>
      simp [shift, Matrix.mul_apply, Fin.sum_univ_two] <;>
      simp [δ, hc, hk', hi, hl] <;>
      field_simp <;> ring
  · have hm := (ZMod.natCast_eq_zero_iff M 3).mpr h3
    simp [δ, hm]
  · intro h
    have hd := ((Gamma1_mem _ _).mp h).2.1
    have hold := (Gamma1_mem _ _).mp (lower_one h)
    refine ⟨?_, (Gamma1_mem _ _).mpr ⟨?_, ?_, hold.2.2⟩⟩
    · change (γ 1 1 : ZMod p)^2 * j = j
      rw [drop_one hcp hd, one_pow, one_mul]
    · simp [δ, hold.1, ZMod.natCast_self]
    · simp [δ, hold.2.1, ZMod.natCast_self]

private noncomputable def restrict {Γ Δ : Subgroup (GL (Fin 2) ℝ)}
    (f : CuspForm Γ 1) (h : Δ ≤ Γ) : CuspForm Δ 1 where
  toFun := f
  slash_action_eq' g hg := f.slash_action_eq' g (h hg)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

private lemma translated_level {M p : ℕ} [NeZero p] (h3 : 3 ∣ M) (j : ZMod p) :
    (Gamma1 (M*p^2)).map (mapGL ℝ) ≤
      ConjAct.toConjAct (shift j)⁻¹ • ((Gamma1 M).map (mapGL ℝ)) := by
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨e, he⟩ := perm (p := p) h3 γ (Gamma1_in_Gamma0 _ hγ)
  obtain ⟨δ, _, hid, _, hδ⟩ := he j
  obtain ⟨hej, hδ'⟩ := hδ hγ
  rw [map_inv, Subgroup.mem_inv_pointwise_smul_iff, ConjAct.toConjAct_smul,
    hid, hej, mul_inv_cancel_right]
  exact ⟨δ, hδ', rfl⟩

theorem average (M p : ℕ) [NeZero p] (_hM : 0 < M) (h3 : 3 ∣ M)
    (f : CuspForm ((Gamma1 M).map (mapGL ℝ)) 1)
    (hf : ∀ γ ∈ Gamma0 M,
      (f : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (f : ℍ → ℂ)) :
    ∃ F : CuspForm ((Gamma1 (M*p^2)).map (mapGL ℝ)) 1,
      (∀ γ ∈ Gamma0 (M*p^2), (F : ℍ → ℂ) ∣[(1 : ℤ)] (mapGL ℝ γ) =
        (if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1) • (F : ℍ → ℂ)) ∧
      ∀ z : ℍ, F z = f z - (p : ℂ)⁻¹ *
        ∑ j : ZMod p, f (((j.val : ℝ) / (p : ℝ)) +ᵥ z) := by
  let N := M*p^2
  let Γ := (Gamma1 N).map (mapGL ℝ)
  let f' : CuspForm Γ 1 := restrict f (Subgroup.map_mono (lower_one (p := p)))
  let g : ZMod p → CuspForm Γ 1 := fun j =>
    restrict (CuspForm.translate f (shift j)) (translated_level h3 j)
  let F := f' - (p : ℂ)⁻¹ • ∑ j, g j
  let t := fun j : ZMod p => (f : ℍ → ℂ) ∣[(1 : ℤ)] shift j
  have hF : (F : ℍ → ℂ) = (f : ℍ → ℂ) - (p : ℂ)⁻¹ • ∑ j, t j := by
    simp only [F, FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_sum] <;> rfl
  refine ⟨F, ?_, ?_⟩
  · intro γ hγ
    let χ := if (γ 1 1 : ZMod 3) = 1 then (1 : ℂ) else -1
    have hlow : (f : ℍ → ℂ) ∣[(1 : ℤ)] γ = χ • (f : ℍ → ℂ) := hf γ (lower hγ)
    have hsum : (∑ j, t j) ∣[(1 : ℤ)] γ = χ • ∑ j, t j := by
      obtain ⟨e, he⟩ := perm h3 γ hγ
      rw [SlashAction.sum_slash, Finset.smul_sum]
      refine Fintype.sum_equiv e _ _ fun j => ?_
      obtain ⟨δ, hδ, hid, hd, _⟩ := he j
      change (t j) ∣[(1 : ℤ)] (mapGL ℝ γ) = χ • t (e j)
      unfold t
      rw [← SlashAction.slash_mul, hid, SlashAction.slash_mul, hf δ hδ, hd,
        ModularForm.smul_slash]
      simp [χ, σ, shift, val_det_apply]
    change (F : ℍ → ℂ) ∣[(1 : ℤ)] γ = χ • (F : ℍ → ℂ)
    rw [hF, sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
      ModularForm.SL_smul_slash, hlow, hsum, smul_add, smul_neg, smul_comm χ]
  · intro z
    simp only [hF, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, t, shift_apply]

end DepleteAverage

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  exact DepleteAverage.average
