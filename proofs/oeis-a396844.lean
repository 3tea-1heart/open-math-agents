import OMAStatements.S_oeis_a396844
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
open OMA.S_oeis_a396844 PowerSeries
noncomputable section

-- Set A = X(1 + 4 X D). This absorbs both the linear term and
-- the factor of four, leaving a coefficientwise recursion for D.
abbrev R := PowerSeries ℤ
def U (f : R) := 1+4*X*f
def V (f : R) := 1+4*X*(f-U f^2)
def B (f : R) := X^2*V f
def T (f : R) : R := U f^2 - X*(V f^2 * subst (B f) f)

lemma zeroB (f) : constantCoeff (B f) = 0 := by simp [B]

lemma improve {n : ℕ} {f g : R} (h : X^n ∣ f-g) : X^(n+1) ∣ T f-T g := by
  have lift {a b : R} (p : X^n ∣ a-b) : X^(n+1) ∣ (1+4*X*a)-(1+4*X*b) := by
    rw [add_sub_add_left_eq_sub,← mul_sub,pow_succ']
    exact mul_dvd_mul (dvd_mul_left _ _) p
  have u : X^(n+1) ∣ U f^2-U g^2 := (lift h).trans (sub_dvd_pow_sub_pow _ _ 2)
  have l : X^n ∣ (X:R)^(n+1) := pow_dvd_pow _ (by omega)
  have v : X^n ∣ V f - V g := by
    apply l.trans
    apply lift
    rw [sub_sub_sub_comm]
    exact dvd_sub h (l.trans u)
  have e : X^n ∣ B f-B g := by
    rw [B,B,← mul_sub]
    exact dvd_mul_of_dvd_right v _
  have a : X^n ∣ subst (B f) f - subst (B g) g := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [map_sub,sub_eq_zero,coeff_subst' (HasSubst.of_constantCoeff_zero' (zeroB f)),
      coeff_subst' (HasSubst.of_constantCoeff_zero' (zeroB g))]
    apply finsum_congr
    intro j
    have p := X_pow_dvd_iff.mp (e.trans (sub_dvd_pow_sub_pow _ _ j)) i hi
    rw [map_sub,sub_eq_zero] at p
    rw [p]
    by_cases b : j<n
    · have q := X_pow_dvd_iff.mp h j b
      rw [map_sub,sub_eq_zero] at q
      rw [q]
    have q := pow_dvd_pow_of_dvd (X_dvd_iff.mpr (zeroB g)) j
    rw [X_pow_dvd_iff.mp q i (by omega),smul_zero,smul_zero]
  rw [T,T,sub_sub_sub_comm]
  apply dvd_sub u
  rw [← mul_sub,pow_succ']
  apply mul_dvd_mul (dvd_refl _)
  have q := v.trans (sub_dvd_pow_sub_pow _ _ 2)
  convert dvd_add (dvd_mul_of_dvd_left q (subst (B f) f)) (dvd_mul_of_dvd_right a (V g^2)) using 1; ring

-- For its nth coefficient the update only reads earlier coefficients.
def d (n : ℕ) : ℤ := coeff n (T (mk fun i => if _h : i<n then d i else 0))
termination_by n

def D : R := mk d
lemma fixed : D = T D := by
  ext n
  rw [D,coeff_mk,d]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply X_pow_dvd_iff.mp (improve (n:=n) ?_) n (by omega)
  rw [X_pow_dvd_iff]
  intro i hi
  rw [map_sub,coeff_mk,dif_pos hi,coeff_mk,sub_self]

lemma solution : subst (X*(X*U D)-4*X*(X*U D)^2) (X*U D) = X^2 := by
  have h := HasSubst.of_constantCoeff_zero' (zeroB D)
  have a : subst (B D) (U D) = 1+4*B D*subst (B D) D := by
    rw [U,← coe_substAlgHom h,map_add,map_one,map_mul,map_mul,map_ofNat,substAlgHom_X,coe_substAlgHom]
  rw [show X*(X*U D)-4*X*(X*U D)^2 = B D by unfold B V U; ring,
    subst_mul h,subst_X h,a]
  have t : D = U D^2-X*(V D^2 * subst (B D) D) := fixed
  have v : V D = 1+4*X*(D-U D^2) := rfl
  unfold B at t ⊢
  linear_combination 4*X^3*t + X^2*v

-- Modulo four D = 1 - X D(X^2), so degrees 0,1,3,7,15 alternate in sign.
lemma fifteen : (↑(coeff 15 D) : ZMod 4) = 1 := by
  let φ := Int.castRingHom (ZMod 4)
  let F := PowerSeries.map φ D
  have four : (4:PowerSeries (ZMod 4))=0 := by
    rw [show (4:PowerSeries (ZMod 4))=C 4 from rfl,show (4:ZMod 4)=0 by decide,map_zero]
  have e : F = 1-X*expand 2 (by decide) F := by
    have a := congrArg (PowerSeries.map φ) fixed
    have m : PowerSeries.map φ (subst (B D) D) = subst (PowerSeries.map φ (B D)) F :=
      map_subst (h:=φ) (HasSubst.of_constantCoeff_zero' (zeroB D)) D
    have u : PowerSeries.map φ (U D) = 1 := by simp [U,map_ofNat,four]
    have v : PowerSeries.map φ (V D) = 1 := by simp [V,map_ofNat,four]
    rw [T,map_sub,map_pow,u,map_mul,map_X,map_mul,map_pow,v,m,B,map_mul,map_pow,map_X,v] at a
    simpa only [one_pow,one_mul,mul_one,expand_apply] using a
  have z : coeff 0 F = 1 := by rw [e]; simp
  have step (n : ℕ) : coeff (2*n+1) F = -coeff n F := by
    have t := congrArg (coeff (2*n+1)) e
    rw [map_sub,coeff_one,if_neg (by omega),coeff_succ_X_mul,coeff_expand_mul,zero_sub] at t
    exact t
  change coeff 15 F = 1
  rw [step 7,step 3,step 1,step 0,z,neg_neg,neg_neg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396844.main) := by
  intro h
  have p : ¬ ∃ k : ℕ, 17=2*4^k+1 := by
    rintro ⟨_|_|k,e⟩
    · norm_num at e
    · norm_num at e
    have : 16 ≤ 4^(k+2) := Nat.pow_le_pow_right (by decide : 0<4) (by omega : 2 ≤ k+2)
    omega
  have t := (h (X*U D) (by simp) (by simp [U]) solution 17 (by decide)).2 p
  rw [coeff_succ_X_mul,U,map_add,coeff_one,if_neg (by decide),zero_add,
    show (4:R)=C 4 from rfl,mul_assoc,coeff_C_mul,coeff_succ_X_mul] at t
  have z := (ZMod.intCast_zmod_eq_zero_iff_dvd (coeff 15 D) 4).mpr (by omega)
  rw [fifteen] at z
  exact (by decide : (1:ZMod 4)≠0) z
