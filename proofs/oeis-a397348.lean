import OMAStatements.S_oeis_a397348
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open PowerSeries
open scoped PowerSeries
noncomputable section

variable {R : Type*} [CommRing R]
def E (A : R⟦X⟧) := X * derivative R A
lemma eco (A : R⟦X⟧) (n : ℕ) : coeff n (E A) = (n:R) * coeff n A := by
  cases n <;> simp [E,coeff_succ_X_mul,coeff_derivative,mul_comm]
lemma emap (f : ℤ →+* R) (A : ℤ⟦X⟧) :
    PowerSeries.map f (E A) = E (PowerSeries.map f A) := by
  ext n; simp [coeff_map,eco]
abbrev F₂ := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))

-- Frobenius doubles each exponent. Away from the initial X, this
-- reduces the support question to a smaller coefficient.
lemma dyadic {B : F₂} (h : B = X + B^2) (n : ℕ) (hn : 0 < n) :
    coeff n B = 1 ↔ ∃ k : ℕ, n = 2^k := by
  have sqB : B^2 = expand 2 (by decide) B := by
    simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := B) 2 (by decide)).symm
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h,map_add,sqB,coeff_expand,coeff_X]
    by_cases e : n = 1
    · subst n; exact iff_of_true (by norm_num) ⟨0,rfl⟩
    rw [if_neg e,zero_add]
    constructor
    · intro q
      split at q
      · obtain ⟨j,hj⟩ := (ih (n/2) (by omega) (by omega)).mp q
        exact ⟨j+1,by rw [pow_succ,← hj]; omega⟩
      · exact (zero_ne_one q).elim
    · rintro ⟨_|j,rfl⟩
      · exact (e rfl).elim
      · rw [if_pos (dvd_pow_self 2 (Nat.succ_ne_zero j))]
        apply (ih _ (by omega) (by omega)).mpr
        exact ⟨j,by rw [pow_succ,Nat.mul_div_cancel _ (by decide)]⟩

-- D = X d/dX. The logarithmic derivative L is integral because A
-- is a unit. Over the rationals the hypothesis gives
-- 3 D L = 3 D² A + 1 + X - A.
lemma reduce {A L : ℤ⟦X⟧} (h : E A = A*L)
    (r : 3*E L = 3*E (E A)+1+X-A) : red A = 1+X*(red A)^2 := by
  let B := red A
  let V := red L
  have three : (3:F₂) = 1 := by rw [← map_ofNat C 3,show (3:ZMod 2)=1 by decide,map_one]
  have idem (G : F₂) : E (E G) = E G := by
    ext n
    rw [eco,eco,← mul_assoc,← pow_two,ZMod.pow_card]
  have l : E B = B*V := by simpa [B,V,red,emap] using congrArg red h
  have e : E V = E B + 1 + X - B := by
    simpa [V,B,red,map_ofNat,three,emap,idem] using congrArg red r
  have dx : E V = X := by
    have q := congrArg E e
    have add (f g : F₂) : E (f+g) = E f + E g := by simp [E,mul_add]
    have sub (f g : F₂) : E (f-g) = E f - E g := by simp [E,mul_sub]
    rw [idem,sub,add,add,idem,show E (1:F₂)=0 by simp [E],
        show E (X:F₂)=X by simp [E]] at q
    linear_combination q
  have t : E B = B-1 := by linear_combination dx - e
  have s : E B = E B*V+B*X := by
    have p : E (B*V) = E B*V+B*E V := by
      simp only [E,Derivation.leibniz,smul_eq_mul];ring
    rw [← dx,← p,← l,idem]
  change B = 1+X*B^2
  linear_combination B*s - E B*l + (E B-1)*t

theorem OMA.solution : type_of% @OMA.S_oeis_a397348.main := by
  intro a h
  let A := mk a
  let f := Int.castRingHom ℚ
  let B := PowerSeries.map f A
  let F : ℚ⟦X⟧ := mk fun n => if n=0 then 0 else if n=1 then 1
    else ((3*(n:ℚ)^2-1)/(3*(n:ℚ)^2))*a n
  have eq : B = subst F (PowerSeries.exp ℚ) := by
    rw [← show (mk fun n => (a n:ℚ)) = subst F (PowerSeries.exp ℚ) from h]
    ext n; simp [B,f,A,coeff_map]
  have z : constantCoeff F = 0 := by simp [F]
  have t := HasSubst.of_constantCoeff_zero' z
  have b0 : constantCoeff B = 1 := by
    rw [eq,← coeff_zero_eq_constantCoeff_apply,coeff_subst' t,finsum_eq_single _ 0]
    · simp [coeff_zero_eq_constantCoeff_apply,constantCoeff_exp]
    · intro i hi; simp [coeff_zero_eq_constantCoeff_apply,z,zero_pow hi]
  have a0 : constantCoeff A = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply] at b0 ⊢
    simpa [B,coeff_map,f] using b0
  have d : E B = B*E F := by
    unfold E; rw [eq,derivative_subst t,derivative_exp]; ring
  have c : coeff 1 B = 1 := by
    have s := congrArg (coeff 1) d
    rw [eco,coeff_one_mul,eco,← coeff_zero_eq_constantCoeff_apply (φ:=E F),eco,b0] at s
    simpa [F] using s
  let L := A.invOfUnit 1 * E A
  have l : E A = A*L := by
    unfold L
    rw [← mul_assoc,mul_invOfUnit A 1 (by simpa using a0),one_mul]
  have m : PowerSeries.map f L = E F := by
    apply (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff B) by rw [b0];exact isUnit_one)).mul_left_cancel
    rw [← d,← emap,l,map_mul _ A L]
  have r : 3*E L = 3*E (E A)+1+X-A := by
    apply PowerSeries.map_injective f (by exact Int.cast_injective)
    change PowerSeries.map f _ = _
    rw [map_mul,map_ofNat,emap,m,map_sub,map_add,map_add,map_mul,map_ofNat,map_one,
      map_X,emap,emap]
    change 3*E (E F) = 3*E (E B)+1+X-B
    ext n
    rw [← map_ofNat (C (R:=ℚ)) 3,coeff_C_mul,map_sub,map_add,map_add,coeff_C_mul,
      eco,eco,eco,eco,coeff_X,coeff_one]
    obtain _|_|n := n
    · simp [coeff_zero_eq_constantCoeff_apply,b0]
    · norm_num [c,F]
    · simp [B,A,coeff_map,F,f]
      field_simp
  have y : X*red A = X+(X*red A)^2 := by linear_combination X*(reduce l r)
  intro n
  rw [← ZMod.intCast_eq_one_iff_odd]
  have q := dyadic y (n+1) (by omega)
  rw [coeff_succ_X_mul] at q
  simpa [A,red,coeff_map] using q
