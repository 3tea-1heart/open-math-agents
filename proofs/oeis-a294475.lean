import OMAStatements.S_oeis_a294475
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
-- Credit: @menelikbaye-digitalmethod
open OMA.S_oeis_a294475 PowerSeries

abbrev R := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))
lemma squareSeries (f : R) : f^2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=f) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

lemma power (B : PowerSeries ℤ) (k m : ℕ) :
    coeff (k+1) (B^m) * ((k:ℤ)+1) = (m:ℤ) * coeff k (B^(m-1) * derivative ℤ B) := by
  rw [← coeff_derivative,derivative_pow,mul_assoc,← map_natCast (C (R:=ℤ)) m,coeff_C_mul]

-- In characteristic two, the diagonal of g^(2n) vanishes for n>0.
-- This is the diagonal observation used in the proof of A294359.
lemma diag (g : R) (n : ℕ) (hn : 0 < n) : coeff n (g^(2*n)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pow_mul',squareSeries,coeff_expand]
    split
    · have p := ih (n/2) (by omega) (by omega)
      rwa [show 2*(n/2)=n by omega] at p
    rfl

-- For even n, multiplying a square by b = 1+X f² leaves its nth
-- coefficient unchanged. For odd n the entire power is a square.
lemma vanish (b f : R) (h : b = 1+X*f^2) (n t : ℕ) (hn : 0<n) :
    coeff n (b^(n*(n+2*t)+1)) = 0 := by
  rcases Nat.even_or_odd n with ⟨r,rfl⟩|⟨r,rfl⟩
  · rw [show (r+r)*(r+r+2*t)+1 = 1+(r+t)*(2*(r+r)) by ring,pow_add,pow_one,pow_mul]
    have s (g : R) (k : ℕ) (p : 0<k) (q : 2 ∣ k) : coeff k (b*g^(2*k)) = 0 := by
      rw [h,add_mul,one_mul,map_add,diag g k p,zero_add,mul_assoc,pow_mul',← mul_pow,squareSeries]
      cases k
      · omega
      rw [coeff_succ_X_mul,coeff_expand,if_neg (by omega)]
    exact s _ _ hn (by omega)
  rw [show (2*r+1)*(2*r+1+2*t)+1 = (2*r*(r+t)+2*r+t+1)*2 by ring,
    pow_mul,squareSeries,coeff_expand,if_neg (by omega)]

lemma divideCoeff {n c d : ℤ} (h : c*n = (n+1)^2*d) (hc : Even c) (hd : Even d) :
    ∃ k : ℤ, c = 2*(n+1)^2*k := by
  obtain ⟨v,hv⟩ := hc
  obtain ⟨w,hw⟩ := hd
  refine ⟨v - (n+2)*w,?_⟩
  linear_combination -(n+2)*h + (n+1)^2*hv - (n+1)^2*(n+2)*hw

theorem OMA.solution : type_of% @OMA.S_oeis_a294475.main := by
  intro F z e n hn
  let B := Ring.inverse F
  let f := red F
  let b := red B
  have u : f*b = 1 := by
    unfold f b B; rw [← map_mul,Ring.mul_inverse_cancel _ (isUnit_iff_constantCoeff.mpr
      (by rw [z]; exact isUnit_one)),map_one]
  have eq : f = f^2+X*(f^2)^2 := by
    rw [← expand_apply 2 (by decide),← expand_apply (2*2) (by decide),
      expand_mul 2 (by decide) 2 (by decide)] at e
    simpa only [f,red,map_add,map_mul,map_X,map_expand,← squareSeries] using congrArg red e
  have hb : b = 1+X*f^2 := by
    linear_combination b^2*eq + ((f*b+1)*(1+X*f^2)-b)*u
  have db : b^2 * derivative (ZMod 2) b = 1 := by
    have q : b^3 = b^2 + X := by
      calc
        _ = b^2 + X*(f*b)^2 := by linear_combination b^2*hb
        _ = _ := by rw [u,one_pow,mul_one]
    have v := congrArg (derivative (ZMod 2)) q
    have two : (2:R) = 0 := by
      rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
    have three : (3:R) = 1 := by rw [show (3:R) = 2+1 by norm_num,two,zero_add]
    rw [map_add,derivative_X,derivative_pow,derivative_pow] at v
    simpa [two,three] using v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let m := (k+1+1)^2
  have even (v : PowerSeries ℤ) (j) (h : coeff j (red v) = 0) : Even (coeff j v) := by
    rw [even_iff_two_dvd]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
  have c : Even (coeff (k+1) (B^m)) := by
    apply even
    rw [map_pow,show m = (k+1)*(k+1+2*1)+1 by unfold m; ring]
    exact vanish b f hb _ 1 (by omega)
  have d : Even (coeff k (B^(m-1)*derivative ℤ B)) := by
    apply even
    have D : red (derivative ℤ B) = derivative (ZMod 2) b := by
      ext j; simp [b,red,coeff_map,coeff_derivative]
    have l : m-1 = k*(k+2*2)+1+2 := by
      have : m = k*(k+2*2)+1+2+1 := by unfold m; ring
      omega
    rw [map_mul,map_pow,D,l,pow_add,mul_assoc,db,mul_one]
    exact vanish b f hb _ 2 (by omega)
  have q := power B k m
  have hm : (m:ℤ) = (↑(k+1:ℕ)+1:ℤ)^2 := by simp [m]
  rw [hm,← Nat.cast_succ] at q
  obtain ⟨v,hv⟩ := divideCoeff q c d
  refine ⟨(-1:ℤ)^k.succ*v,?_⟩
  rw [hv]
  ring
