import OMAStatements.S_oeis_a274479
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open OMA.S_oeis_a274479 PowerSeries Finset

abbrev R := PowerSeries (ZMod 3)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 3))

lemma compose (A G : PowerSeries ℤ) (z : constantCoeff (red G) = 0) :
    red (psComp A G) = subst (red G) (red A) := by
  ext n
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' z),
    finsum_eq_sum_of_support_subset _ (s := range (n+1))]
  · simp only [psComp,red,coeff_map,coeff_mk,map_sum,map_mul,← map_pow,smul_eq_mul]
  · intro k h
    apply mem_range.mpr
    by_contra! e
    have v := pow_dvd_pow_of_dvd (X_dvd_iff.mpr z) k
    exact h (by dsimp only; rw [X_pow_dvd_iff.mp v n (by omega),smul_zero])

theorem OMA.solution : type_of% @OMA.S_oeis_a274479.main := by
  rintro A ⟨z,c,G,d,a⟩
  let B := red A
  let Y := red G
  let D : R := 1-2*X-4*X^2
  let E := (1-X)*B-X
  let Q := (1-X)*B+X
  have bz : constantCoeff B = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply];simp [B,red,coeff_map,z]
  have bc : coeff 1 B = 1 := by simp [B,red,coeff_map,c]
  have g : Y*D = X^2 := by simpa [Y,D,red,map_ofNat] using congrArg red d
  have y : X^2 ∣ Y := by
    have u : IsUnit D := isUnit_iff_constantCoeff.mpr (by simp [D])
    rw [← u.dvd_mul_right,g]
  have yz := X_dvd_iff.mp ((dvd_pow_self X (by decide : 2 ≠ 0)).trans y)
  have t : HasSubst Y := HasSubst.of_constantCoeff_zero' yz
  have comp : subst Y B = B^2 := by
    rw [← compose A G yz,← a,map_pow]
  -- Factoring the difference of squares gives a second factor Q
  -- with linear coefficient 2. Composition with Y doubles the order.
  have fact : E*Q = D*subst Y E := by
    have three : (3:R) = 0 := by
      rw [← map_ofNat (C (R:=ZMod 3)),show (3:ZMod 3)=0 by decide,map_zero]
    unfold E Q
    rw [← coe_substAlgHom t,map_sub,map_mul,map_sub,map_one,substAlgHom_X,
      coe_substAlgHom,comp]
    unfold D at g ⊢
    linear_combination (1+B^2)*g + 2*X^2*B^2*three
  have vanish (n : ℕ) : X^(n+2) ∣ E := by
    induction n with
    | zero =>
      rw [X_pow_dvd_iff]
      intro i hi
      obtain _|_|i := i
      · simp [E,coeff_zero_eq_constantCoeff_apply,bz]
      · simp [E,coeff_one_mul,bc,bz]
      · omega
    | succ n ih =>
      have j : Y^(n+2) ∣ subst Y E := by
        have v := map_dvd (substAlgHom (R:=ZMod 3) t) ih
        rw [map_pow,substAlgHom_X,coe_substAlgHom] at v
        exact v
      have h : X^(n+2+2) ∣ E*Q := by
        rw [fact]
        apply dvd_mul_of_dvd_right
        have l := pow_dvd_pow_of_dvd y (n+2)
        rw [← pow_mul] at l
        exact (pow_dvd_pow X (by omega : n+2+2 ≤ 2*(n+2))).trans (l.trans j)
      obtain ⟨W,w⟩ := ih
      have m := X_pow_dvd_iff.mp h (1+(n+2)) (by omega)
      rw [w,mul_assoc,coeff_X_pow_mul (W*Q) (n+2) 1] at m
      have zw : constantCoeff W = 0 := by
        apply (by decide : ∀ w : ZMod 3, (1+1)*w=0 → w=0)
        simpa [Q,coeff_one_mul,bc,bz] using m
      rw [w,show n.succ+2 = n+2+1 by omega,pow_succ]
      exact mul_dvd_mul (dvd_refl _) (X_dvd_iff.mpr zw)
  have eq : (1-X)*B = X := sub_eq_zero.mp (show E = 0 by
    ext i; rw [map_zero]; exact X_pow_dvd_iff.mp (vanish i) i (by omega))
  intro n hn
  change coeff n A ≡ 1 [ZMOD ((3:ℕ):ℤ)]
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_one]
  change coeff n B = 1
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact bc
    | succ n =>
      have h := congrArg (coeff (n+1+1)) eq
      rw [sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_X,if_neg (by omega),sub_eq_zero] at h
      exact h.trans (ih (by omega))
