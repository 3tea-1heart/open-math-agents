import OMAStatements.S_oeis_a369083
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
open OMA.S_oeis_a369083 PowerSeries
noncomputable section

abbrev R := PowerSeries (ZMod 2)
lemma two : (2:R) = 0 := by
  rw [show (2:R)=C 2 from rfl,show (2:ZMod 2)=0 by decide,map_zero]

-- Pascal's rule gives the series for every power at once.
def S (m : ℕ) : R := mk fun n => ((4*n+m).choose n : ZMod 2)
def T := S 1
lemma base : S 0 = 1 := by
  ext n
  cases n with
  | zero => simp [S]
  | succ n =>
    have h := Nat.add_one_mul_choose_eq (4*n+3) n
    rw [show 4*n+3+1 = 4*(n+1) by omega,mul_right_comm] at h
    have e := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) h
    rw [S,coeff_mk,Nat.add_zero,← e,Nat.cast_mul,Nat.cast_ofNat,show (4:ZMod 2)=0 by decide,
      zero_mul,coeff_one,if_neg (by omega)]

lemma pascal (m) : S (m+1) = S m + X*S (m+4) := by
  ext n
  cases n with
  | zero => simp [S]
  | succ n =>
    rw [map_add,coeff_succ_X_mul,S,S,S,coeff_mk,coeff_mk,coeff_mk,
      ← Nat.add_assoc,Nat.choose_succ_succ',Nat.cast_add,add_comm]
    rw [show 4*n+(m+4) = 4*(n+1)+m by omega]

lemma nextS (m) : S (m+1) = T*S m := by
  ext n
  induction n generalizing m with
  | zero => simp [S,T]
  | succ n ih =>
    induction m with
    | zero => rw [base,mul_one]; rfl
    | succ m im =>
      conv_lhs => rw [pascal (m+1)]
      conv_rhs => rw [pascal m,mul_add,mul_left_comm T X]
      rw [map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,im]
      exact congrArg (_ + ·) (ih (m+4))
lemma power (m) : S m = T^m := by
  induction m with
  | zero => rw [base,pow_zero]
  | succ m ih => rw [nextS,ih,pow_succ']
lemma fixed : T = 1+X*T^4 := by
  have h := pascal 0
  rw [base,power (0+4)] at h
  exact h

-- In characteristic two the Euler derivative extracts the odd part.
def E (f : R) := X * derivative (ZMod 2) f
lemma eco (n) (f : R) : coeff n (E f) = (n:ZMod 2) * coeff n f := by
  cases n <;> simp [E,coeff_succ_X_mul,coeff_derivative,mul_comm]
def Eqn (f : R) := f = 1 + X*(f^2 + (f-E f)*E f)

lemma model : Eqn (T^3) := by
  have t := congrArg (derivative (ZMod 2)) fixed
  have a : (4:R)=0 := by linear_combination 2*two
  have b : (3:R)=1 := by linear_combination two
  simp only [map_add,derivative_one,Derivation.leibniz,smul_eq_mul,derivative_X,
    derivative_pow,Nat.cast_ofNat,a,zero_mul,mul_zero,zero_add,add_zero,mul_one,one_mul] at t
  have o : E (T^3)=X*T^6 := by
    rw [E,derivative_pow,t,Nat.cast_ofNat,b,show 3-1 = (2:ℕ) by decide]; ring
  have e : T^3-X*T^6=T^2 := by linear_combination T^2*fixed
  rw [Eqn,o,e]
  linear_combination (T^2+T-1+X*T^4)*fixed + (T-1)*two

lemma unique {f g} (h : Eqn f) (k : Eqn g) : f=g := by
  have p (n : ℕ) : X^n ∣ f-g := by
    induction n with
    | zero => simp
    | succ n ih =>
      have q : X^n ∣ E f-E g := by
        rw [X_pow_dvd_iff]
        intro i hi
        rw [map_sub,eco,eco,← mul_sub,← map_sub,X_pow_dvd_iff.mp ih i hi,mul_zero]
      unfold Eqn at h k
      rw [h,k,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      apply mul_dvd_mul (dvd_refl _)
      have a := ih.trans (sub_dvd_pow_sub_pow _ _ 2)
      have b := dvd_mul_of_dvd_left (dvd_sub ih q) (E f)
      have c := dvd_mul_of_dvd_right q (g-E g)
      convert dvd_add a (dvd_add b c) using 1 <;> ring
  ext n
  exact sub_eq_zero.mp (by rw [← map_sub]; exact X_pow_dvd_iff.mp (p (n+1)) n (by omega))

theorem OMA.solution : type_of% @OMA.S_oeis_a369083.main := by
  intro A h n
  let O : PowerSeries ℤ := mk fun i => if Odd i then coeff i A else 0
  have o : mk (fun i => (-1:ℤ)^i * coeff i A) = A-2*O := by
    ext j
    dsimp only [O]
    rw [coeff_mk,map_sub,show (2:PowerSeries ℤ)=C 2 from rfl,coeff_C_mul,coeff_mk]
    rcases Nat.even_or_odd' j with ⟨i,rfl|rfl⟩ <;> simp [Nat.odd_iff,pow_succ,pow_mul] <;> ring
  rw [o] at h
  have e : A = 1+X*(A^2+(A-O)*O) := by
    have hn : (4:PowerSeries ℤ)≠0 := by
      intro t
      have := congrArg (constantCoeff (R:=ℤ)) t
      norm_num [map_ofNat] at this
    apply mul_left_cancel₀ hn
    linear_combination h
  let φ := Int.castRingHom (ZMod 2)
  let F := PowerSeries.map φ A
  have q : PowerSeries.map φ O = E F := by
    ext j
    rw [eco]
    rcases Nat.even_or_odd' j with ⟨i,rfl|rfl⟩ <;>
      simp [Nat.odd_iff,O,F,φ,show (2:ZMod 2)=0 by decide]
  have v : Eqn F := by
    simpa only [Eqn,F,map_add,map_one,map_mul,map_X,map_pow,map_sub,q] using congrArg (PowerSeries.map φ) e
  have eq : F = S 3 := (unique v model).trans (power 3).symm
  apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mp
  rw [Int.cast_natCast]
  change coeff n F = _
  rw [eq,S,coeff_mk]
