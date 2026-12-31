import OMAStatements.S_oeis_a303562
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open PowerSeries
open scoped Classical

open OMA.S_oeis_a303562
private lemma pow_diff {R : Type*} [CommRing R] (F G : PowerSeries R)
    (hF : F.constantCoeff = 1) (hG : G.constantCoeff = 1) (n r : ℕ)
    (hag : ∀ k < n, F.coeff k = G.coeff k) :
    (F ^ r).coeff n - (G ^ r).coeff n = (r : R) * (F.coeff n - G.coeff n) := by
  obtain ⟨T, hT⟩ : (X : PowerSeries R) ^ n ∣ F - G := X_pow_dvd_iff.mpr fun k hk => by simp [hag k hk]
  have shift (U : PowerSeries R) : (X ^ n * U).coeff n = U.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  rw [← map_sub, ← (Commute.all F G).mul_geom_sum₂ r, hT, mul_assoc, shift, map_mul,
    show constantCoeff (∑ i ∈ Finset.range r, F ^ i * G ^ (r - 1 - i)) = (r : R) by simp [hF, hG],
    show F.coeff n - G.coeff n = T.constantCoeff by rw [← map_sub, hT, shift], mul_comm]

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

-- Compare the given inverse with the inverse of the sparse series
-- T = 1 + X T⁴ in characteristic two. Only a parity descent is needed.
abbrev R := PowerSeries (ZMod 2)
noncomputable def T : R := PowerSeries.mk fun n =>
  if ∃ k : ℕ, 3*n+1 = 4^k then 1 else 0

lemma t0 : constantCoeff T = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply,T,coeff_mk,if_pos ⟨0,rfl⟩]

lemma t_eq : T = 1 + X*T^4 := by
  have v : T^4 = expand 4 (by decide) T := by
    change T^(2*2) = expand (2*2) (by decide) T
    rw [pow_mul,sq_exp,sq_exp,expand_mul]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff,t0]
  | succ n =>
    have h : (∃ k : ℕ, 3*(n+1)+1 = 4^k) ↔ 4 ∣ n ∧ ∃ k : ℕ, 3*(n/4)+1 = 4^k := by
      constructor
      · rintro ⟨_|k,e⟩
        · simp at e
        rw [pow_succ] at e
        exact ⟨by omega,k,by omega⟩
      rintro ⟨q,k,e⟩
      exact ⟨k+1,by rw [pow_succ]; omega⟩
    rw [map_add,coeff_one,if_neg (by omega),zero_add,coeff_succ_X_mul,v,coeff_expand]
    simp only [T,coeff_mk,h]
    split_ifs <;> simp_all

noncomputable def B := Ring.inverse T
lemma tb : T*B=1 := Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by simp [t0]))
lemma b0 : constantCoeff B = 1 := by
  have e := congrArg constantCoeff tb
  rwa [map_mul,t0,one_mul,map_one] at e

lemma b_eq : B = B^2 + X*T^2 := by
  calc
    B = T*B*B := by rw [tb,one_mul]
    _ = B^2 + X*T^2*(T*B)^2 := by linear_combination B^2*t_eq
    _ = _ := by rw [tb,one_pow,mul_one]

lemma oddpow (e : ℕ) : B^(2*e+1) = (B^(e+1))^2 + X*(T*B^e)^2 := by
  calc
    _ = B*(B^e)^2 := by rw [pow_succ',pow_mul']
    _ = (B^2 + X*T^2)*(B^e)^2 := congrArg (· * (B^e)^2) b_eq
    _ = _ := by rw [pow_succ B e,mul_pow,mul_pow]; ring

lemma diag (m q : ℕ) (hm : 0<m) (hq : Odd q) : coeff m (B^(m*q+1)) = 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rcases Nat.even_or_odd' m with ⟨j,rfl|rfl⟩
    · rw [mul_assoc,oddpow,map_add,sq_exp,coeff_expand_mul]
      obtain ⟨i,rfl⟩ : ∃ i, j=i+1 := ⟨j-1,by omega⟩
      rw [show 2*(i+1)=2*i+1+1 by omega,coeff_succ_X_mul,sq_exp,
        coeff_expand_of_not_dvd (h:=by omega),add_zero]
      exact ih _ (by omega) (by omega)
    obtain ⟨r,rfl⟩ := hq
    rw [show (2*j+1)*(2*r+1)+1 = (2*j*r+j+r+1)*2 by ring,pow_mul,sq_exp]
    exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

lemma zero (m : ℕ) (h : 2 ≤ m) : coeff m (B^(m^2+3*m+1)) = 0 := by
  rcases Nat.even_or_odd' m with ⟨j,rfl|rfl⟩
  · rw [show (2*j)^2 + 3*(2*j)+1 = 2*j*(2*(j+1)+1)+1 by ring]
    exact diag _ _ (by omega) (by exact ⟨j+1,rfl⟩)
  rw [show (2*j+1)^2 + 3*(2*j+1)+1 = 2*((j*(2*(j+2)+1)+1)+1)+1 by ring,
    oddpow,map_add,sq_exp,coeff_expand_of_not_dvd (h:=by omega),zero_add,coeff_succ_X_mul,
    pow_succ B,mul_left_comm T,tb,mul_one,sq_exp,coeff_expand_mul]
  exact diag _ _ (by omega) ⟨j+2,rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a303562.main := by
  intro A z o h n
  let red := PowerSeries.map (Int.castRingHom (ZMod 2))
  let F := red A
  let G := red (Ring.inverse A)
  have u : F*G=1 := by
    unfold F G
    rw [← map_mul,Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr (by simp [z])),map_one]
  have f0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [F,red,coeff_map,z]
  have g0 : constantCoeff G = 1 := by
    have q := congrArg constantCoeff u
    rwa [map_mul,f0,one_mul,map_one] at q
  have agree : G=B := by
    ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _|_|r
      · rw [coeff_zero_eq_constantCoeff,g0,b0]
      · have q := congrArg (coeff 1) u
        rw [coeff_mul,coeff_one,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (f:=fun i j => coeff i F*coeff j G),Finset.sum_range_succ,Finset.sum_range_one] at q
        have f1 : coeff 1 F=1 := by simp [F,red,coeff_map,o]
        have b1 : coeff 1 B=1 := by
          rw [b_eq,map_add,sq_exp,coeff_expand_of_not_dvd (h:=by decide),zero_add,
            coeff_succ_X_mul,coeff_zero_eq_constantCoeff,map_pow,t0,one_pow]
        simp [coeff_zero_eq_constantCoeff,f0,g0,f1] at q
        rw [b1]
        exact add_right_cancel (q.trans (show (1:ZMod 2)+1=0 by decide).symm)
      set m := r+2
      have d := pow_diff G B g0 b0 m (m^2+3*m+1) ih
      have p : coeff m (G^(m^2+3*m+1))=0 := by
        have v := h (m+1) (by omega)
        rw [Nat.add_sub_cancel,show (m+1)^2+(m+1)-1=m^2+3*m+1 by
          rw [show (m+1)^2=m^2+2*m+1 by ring]; omega] at v
        unfold G red
        rw [← map_pow,coeff_map,v,map_zero]
      have l : ((m^2+3*m+1:ℕ):ZMod 2)=1 := by
        rcases Nat.even_or_odd' m with ⟨j,e|e⟩ <;>
          simp [e,show (2:ZMod 2)=0 by decide] <;> decide
      rw [p,zero m (by omega),sub_self,l,one_mul] at d
      exact sub_eq_zero.mp d.symm
  have ft : F=T := by
    rw [agree] at u
    linear_combination T*u - F*tb
  rw [← ZMod.intCast_eq_one_iff_odd]
  change coeff n F = 1 ↔ _
  have e (k : ℕ) : 3 ∣ 4^k-1 := by
    induction k with
    | zero => decide
    | succ k ih =>
      have : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
      rw [pow_succ]; omega
  have eq (k : ℕ) : 3*n+1=4^k ↔ n=(4^k-1)/3 := by
    have := e k
    have : 0 < (4:ℕ)^k := Nat.pow_pos (by decide)
    omega
  rw [ft,T,coeff_mk]
  simp [eq]
