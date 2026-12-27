import OMAStatements.S_oeis_a373312
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.CharP.Two

open OMA.S_oeis_a373312 PowerSeries

abbrev S := PowerSeries (ZMod 2)
noncomputable abbrev φ := map (Int.castRingHom (ZMod 2))

theorem minus (a b : S) : a-b = a+b := by
  ext
  rw [map_sub,map_add,CharTwo.sub_eq_add]

theorem frob (f : S) : expand 2 (by decide) f = f^2 := by
  simpa [expand] using (MvPowerSeries.map_frobenius_expand (f:=f) 2 (by decide))

-- The finite coefficient formula is the usual power series substitution.
theorem compose (A G : PowerSeries ℤ) (g : constantCoeff G = 0) :
    φ (psComp A G) = (φ A).subst (φ G) := by
  have p := HasSubst.of_constantCoeff_zero g
  have e : psComp A G = A.subst G := by
    ext n
    rw [psComp,coeff_mk,coeff_subst' p]
    simp only [smul_eq_mul]
    symm
    refine finsum_eq_sum_of_support_subset _ fun k h => ?_
    obtain ⟨B,rfl⟩ := X_dvd_iff.mpr g
    by_contra b
    simp only [Finset.mem_coe,Finset.mem_range] at b
    exact h (by dsimp only; rw [mul_pow,coeff_X_pow_mul',if_neg (by omega),mul_zero])
  rw [e]
  exact map_subst p A

-- Cancel A by its compositional inverse. In characteristic two
-- squaring a series is substitution of X².
theorem inner {A G : PowerSeries ℤ} (z : constantCoeff A = 0)
    (o : coeff 1 A = 1) (g : constantCoeff G = 0) (h : A^2 = psComp A G) :
    φ G = X^2 := by
  have h₀ : constantCoeff (φ A) = 0 := by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,z,map_zero]
  have h₁ : IsUnit (coeff 1 (φ A)) := by simp [φ,o]
  have p := HasSubst.of_constantCoeff_zero h₀
  let B := (φ A).substInvOfIsUnit h₁
  have e : B.subst (φ A) = X := subst_substInvOfIsUnit_left _ h₀ h₁
  have t (f : S) (q : constantCoeff f = 0) : B.subst ((φ A).subst f) = f := by
    rw [← subst_comp_subst_apply p (.of_constantCoeff_zero q), e, subst_X (.of_constantCoeff_zero q)]
  have a := congrArg φ h
  rw [map_pow,compose _ _ g,← frob,expand_apply] at a
  exact (t _ (by rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,g,map_zero] : constantCoeff (φ G) = 0)).symm.trans
    ((congrArg (fun u : S => B.subst u) a.symm).trans (t _ (by simp)))

theorem support {A : S} (h : A^2=A-X) (n : ℕ) (hn : 0<n) :
    coeff n A=1 ↔ ∃ k : ℕ, n=2^k := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have e := congrArg (coeff n) (sub_eq_iff_eq_add.mp ((frob A).trans h).symm)
    rw [map_add,coeff_expand,coeff_X] at e
    by_cases p : n=1
    · subst n; exact iff_of_true (by simpa using e) ⟨0,rfl⟩
    rw [if_neg p,add_zero] at e
    rw [e]
    constructor
    · split
      · intro l
        obtain ⟨k,r⟩ := (ih (n/2) (by omega) (by omega)).mp l
        exact ⟨k+1,by rw [pow_succ]; omega⟩
      · simp
    · rintro ⟨_|k,hk⟩
      · simp [p] at hk
      rw [pow_succ] at hk
      rw [if_pos (by omega)]
      exact (ih (n/2) (by omega) (by omega)).mpr ⟨k,by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a373312.main := by
  intro A ⟨z,o,G,q,h⟩ n
  rw [coeff_zero_eq_constantCoeff] at z
  have g : constantCoeff G = 0 := by simpa [z] using congrArg constantCoeff q
  have e := inner z o g h
  have r := congrArg φ q
  rw [map_mul,map_mul,map_X,e,map_pow,map_sub,map_one,← frob (1-φ A),map_sub,map_one,frob,minus] at r
  have s : (X*(1+φ A))^2 = X*(1+φ A)-X := by
    rw [mul_pow,← frob (1+φ A),map_add,map_one,frob,r]; ring
  have t := support s (n+1) (by omega)
  rw [coeff_succ_X_mul,map_add,coeff_one,coeff_map] at t
  rw [← Int.odd_iff,← ZMod.intCast_eq_one_iff_odd]
  change (Int.castRingHom (ZMod 2)) (coeff n A)=1 ↔ _
  by_cases l : n=0
  · subst n
    simp only [coeff_zero_eq_constantCoeff,z,map_zero,zero_ne_one,false_iff]
    rintro ⟨_|k,hk,r⟩
    · omega
    have := Nat.two_pow_pos k
    rw [pow_succ] at r
    omega
  rw [if_neg l,zero_add] at t
  rw [t]
  refine exists_congr fun k => ?_
  have := Nat.two_pow_pos k
  by_cases a : k=0
  · subst k; simp; omega
  omega
