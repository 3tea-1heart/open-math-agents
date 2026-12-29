import OMAStatements.S_oeis_a397356
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Source: https://oeis.org/A397356
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/31924
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386300 (binary comparison series)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/26451 (original comparison argument)
namespace OMA.P_oeis_a397356
open PowerSeries
open scoped Classical

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

private noncomputable def B : PowerSeries (ZMod 2) :=
  mk fun n => if n = 0 ∨ ∃ k : ℕ, n = 2 ^ k then 1 else 0

private lemma b_eq : B = B ^ 2 + X := by
  -- Split the binary support once, before testing the two residue classes.
  have splitPow (n : ℕ) : (∃ k : ℕ, n = 2^k) ↔ n = 1 ∨ ∃ k : ℕ, n = 2 * 2^k := by
    constructor
    · rintro ⟨_ | k,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨k,pow_succ' _ _⟩
    · rintro (rfl | ⟨k,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨k+1,(pow_succ' _ _).symm⟩
  ext n
  rw [map_add,sq_exp,coeff_X]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [coeff_expand_mul]
    simp [B,splitPow (2*m), show 2*m ≠ 1 by omega]
  · rw [coeff_expand_of_not_dvd (h := by omega)]
    simp [B,splitPow (2*m+1), show ∀ k : ℕ, 2*m+1 ≠ 2*2^k by intros; omega]

private lemma odd_pow (e : ℕ) : B ^ (2 * e + 1) = (B ^ (e + 1)) ^ 2 + X * (B ^ e) ^ 2 := by
  rw [pow_succ, mul_comm 2 e, pow_mul, mul_comm, pow_succ B e, mul_pow]
  linear_combination (B ^ e) ^ 2 * b_eq

/-- If q is even, no coefficient of positive degree j survives at
the same index in B^(j*q). Halving both degree and exponent reduces
to an odd degree of a square. -/
private lemma vanish (j q : ℕ) (hj : 0 < j) : (B ^ (j*(2*q))).coeff j = 0 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases Nat.even_or_odd' j with ⟨r, rfl | rfl⟩
    · rw [show 2*r*(2*q)=r*(2*q)*2 by ring, pow_mul, sq_exp, coeff_expand_mul]
      exact ih r (by omega) (by omega)
    · rw [show (2*r+1)*(2*q)=(2*r+1)*q*2 by ring, pow_mul, sq_exp]
      exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

/-- Consecutive powers differ by X times a lower power. The two
parities then reduce to a square and the preceding vanishing lemma. -/
private lemma model (n : ℕ) (hn : 1 < n) :
    (B ^ (n^2)).coeff n = (B ^ (n^2-1)).coeff n := by
  have two : 2 ≤ n^2 := by nlinarith
  have diff : B^(n^2-1) - B^(n^2) = X * B^(n^2-2) := by
    have e : B - B^2 = X := by linear_combination b_eq
    rw [← e, sub_mul, ← pow_succ' B (n^2-2), ← pow_add]
    rw [show (n^2-2)+1=n^2-1 by omega, show 2+(n^2-2)=n^2 by omega]
  have h := congrArg (coeff (R:=ZMod 2) n) diff
  rw [map_sub] at h
  symm
  apply sub_eq_zero.mp
  rw [h]
  rcases Nat.even_or_odd' n with ⟨r,hr|hr⟩
  · have eq : ∃ t, n^2-2=t*2 := by
      rw [hr, show (2*r)^2=4*r^2 by ring]
      exact ⟨(4*r^2-2)/2,by omega⟩
    obtain ⟨t,hq⟩ := eq
    rw [hq,pow_mul, show n = (2*(r-1)+1)+1 by omega, coeff_succ_X_mul, sq_exp]
    exact coeff_expand_of_not_dvd 2 (by decide) _ (by omega)
  · have hr0 : 0 < r := by omega
    have hpow : n^2 = 4*(r*(r+1))+1 := by rw [hr];ring
    let t := 2*(r*(r+1))-1
    have ht : 0 < r*(r+1) := by positivity
    have he : n^2-2 = 2*t+1 := by unfold t;omega
    have ht' : t+1 = r*(2*(r+1)) := by
      rw [show r*(2*(r+1)) = 2*(r*(r+1)) by ring]
      unfold t
      omega
    rw [he, hr, coeff_succ_X_mul, odd_pow, map_add, sq_exp,
      coeff_expand_mul, ht', vanish r _ hr0,
      show 2*r = (2*(r-1)+1)+1 by omega, coeff_succ_X_mul, sq_exp,
      coeff_expand_of_not_dvd (h := by omega), add_zero]

/-- Two series agreeing before degree n have an exact linear
difference at n after raising both to any fixed power. -/
private lemma compare (F : PowerSeries (ZMod 2)) (h0 : F.constantCoeff = 1)
    (n : ℕ) (ih : ∀ j < n, F.coeff j = B.coeff j) (e : ℕ) :
    (F^e).coeff n - (B^e).coeff n = (F.coeff n - B.coeff n) * e := by
  obtain ⟨T,ht⟩ : (X : PowerSeries (ZMod 2))^n ∣ F - B :=
    X_pow_dvd_iff.mpr fun j hj => by rw [map_sub,ih j hj,sub_self]
  have first (U : PowerSeries (ZMod 2)) : (X^n*U).coeff n = U.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul U n 0
  have b0 : B.constantCoeff = 1 := by simp [B,← coeff_zero_eq_constantCoeff_apply]
  have h := congrArg (coeff (R:=ZMod 2) n) ((Commute.all F B).mul_geom_sum₂ e)
  rw [ht,mul_assoc,first,map_mul,map_sub] at h
  have d := congrArg (coeff (R:=ZMod 2) n) ht
  rw [map_sub,first] at d
  rw [← h,d]
  simp [h0,b0]

theorem result : type_of% @OMA.S_oeis_a397356.main := by
  intro A h0 h1 he
  let φ := Int.castRingHom (ZMod 2)
  let F := (Ring.inverse A).map φ
  let C := A.map φ
  have inv : C * F = 1 := by
    have u := isUnit_iff_constantCoeff.mpr (show IsUnit A.constantCoeff by rw [h0]; exact isUnit_one)
    dsimp only [C,F]
    rw [← map_mul, Ring.mul_inverse_cancel A u, map_one]
  have c0 : C.constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, h0, map_one]
  have c1 : C.coeff 1 = 1 := by rw [coeff_map, h1, map_one]
  have f0 : F.constantCoeff = 1 := by
    simpa only [map_mul,c0,one_mul,map_one] using congrArg constantCoeff inv
  have f1 : F.coeff 1 = 1 := by
    have h := congrArg (coeff (R:=ZMod 2) 1) inv
    rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
    simp [Finset.sum_range_succ,coeff_zero_eq_constantCoeff_apply,c0,c1,f0,coeff_one] at h
    exact (show ∀ x : ZMod 2, x+1=0 → x=1 by decide) _ h
  have eq : F = B := by
    ext m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      rcases m with _ | _ | r
      · simp [B, coeff_zero_eq_constantCoeff_apply, f0]
      · simp [B,f1,show ∃ k : ℕ, 1=2^k from ⟨0,rfl⟩]
      · let n := r+2
        have hn : 1 < n := by omega
        have e : (F^(n^2)).coeff n = (F^(n^2-1)).coeff n := by
          simpa only [F,← map_pow,coeff_map] using congrArg φ (he n hn)
        have d := compare F f0 n ih (n^2)
        rw [e,model n hn,compare F f0 n ih,
          Nat.cast_sub (Nat.one_le_pow 2 n (by omega)),Nat.cast_one] at d
        linear_combination -d
  rw [eq] at inv
  have hc : X * C = 1 - B := by
    have : (X : PowerSeries (ZMod 2)) = B * (1 - B) := by linear_combination -b_eq
    linear_combination C * this + (1 - B) * inv
  intro n
  have h := congrArg (coeff (R:=ZMod 2) (n+1)) hc
  rw [coeff_succ_X_mul, map_sub, coeff_one, if_neg (by omega),zero_sub] at h
  simp only [B, coeff_mk, Nat.succ_ne_zero,false_or] at h
  rw [← ZMod.intCast_eq_one_iff_odd]
  change C.coeff n = 1 ↔ _
  rw [h]; split_ifs with h <;> simp [h]

end OMA.P_oeis_a397356

theorem OMA.solution : type_of% @OMA.S_oeis_a397356.main := OMA.P_oeis_a397356.result
