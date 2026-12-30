import OMAStatements.S_oeis_a294359
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
-- Credit: @Volkopat
-- Credit: @matteson
-- Credit: @semyonfox
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A294359
open OMA.S_oeis_a294359 PowerSeries

abbrev R := PowerSeries (ZMod 2)
noncomputable abbrev red := PowerSeries.map (Int.castRingHom (ZMod 2))
lemma squareSeries (f : R) : f^2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R:=ZMod 2) (f:=f) 2 (by decide)
  rw [ZMod.frobenius_zmod,MvPowerSeries.map_id] at h
  exact h.symm

-- In characteristic two, the diagonal of g^(2n) vanishes for n>0.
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

theorem OMA.solution : type_of% @OMA.S_oeis_a294359.main := by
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
  rw [even_iff_two_dvd]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change coeff n (red (B^((n+1)^2))) = 0
  rw [map_pow,show (n+1)^2 = n*(n+2*1)+1 by ring]
  exact vanish b f hb _ 1 hn
