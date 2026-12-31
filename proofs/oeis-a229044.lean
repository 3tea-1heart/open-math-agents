import OMAStatements.S_oeis_a229044
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open PowerSeries
open scoped Classical



open OMA.S_oeis_a229044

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

private lemma source_cond (n : ℕ) (hn : 0 < n) : ((mk a) ^ (n ^ 2)).coeff (n + 1) = 0 := by
  let P : PowerSeries ℤ := mk fun k => if k < n + 1 then a k else 0
  let r := n ^ 2
  have h0 : a 0 = 1 := by rw [a]; decide
  have hdiff := pow_diff (mk a) P (by simp [h0]) (by simp [P, h0]) (n + 1) r (fun k hk => by simp only [P, coeff_mk, if_pos hk])
  have hdiv : ((n : ℤ) ^ 2) ∣ (P ^ r).coeff (n + 1) := by
    have hd := congrArg (coeff (R := ℤ) n) (derivative_pow P r)
    rw [coeff_derivative, mul_assoc, show (r : PowerSeries ℤ) = C (r : ℤ) by simp, coeff_C_mul] at hd
    refine ⟨(P ^ r).coeff (n + 1) - ((n : ℤ) - 1) * (P ^ (r - 1) * derivative ℤ P).coeff n, ?_⟩
    dsimp [r] at hd ⊢; push_cast at hd ⊢; linear_combination -((n : ℤ) - 1) * hd
  have hrec : a (n + 1) = -((P ^ r).coeff (n + 1)) / ((n : ℤ) ^ 2) := by
    conv_lhs => rw [a]
    simp [P, r, show ¬n + 1 < 2 by omega]; rfl
  have hex := Int.ediv_mul_cancel (dvd_neg.mpr hdiv)
  rw [coeff_mk, show P.coeff (n + 1) = 0 by simp [P], sub_zero, show (r : ℤ) = (n : ℤ) ^ 2 by simp [r],
    hrec, mul_comm] at hdiff
  change ((mk a) ^ r).coeff (n + 1) = 0
  change (-((P ^ r).coeff (n + 1)) / _ * _) = -((P ^ r).coeff (n + 1)) at hex
  rw [hex] at hdiff; omega

private lemma sq_exp (F : PowerSeries (ZMod 2)) : F ^ 2 = expand 2 (by decide) F := by
  simpa [PowerSeries.expand] using (MvPowerSeries.map_frobenius_expand (f := F) 2 (by decide)).symm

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
-- In characteristic two, the diagonal of g^(2n) vanishes for n>0.
-- This is the diagonal observation used in the proof of A294359.
lemma diag (g : F₂) (n : ℕ) (hn : 0 < n) : coeff n (g^(2*n)) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [pow_mul',sq_exp,coeff_expand]
    split
    · have p := ih (n/2) (by omega) (by omega)
      rwa [show 2*(n/2)=n by omega] at p
    rfl

-- Multiplication by a normalized series does not change the
-- first possible nonzero coefficient.
lemma first {n : ℕ} {F G : F₂} (h : ∀ i<n, coeff i F = 0) (g : constantCoeff G = 1) :
    coeff n (G*F) = coeff n F := by
  obtain ⟨W,w⟩ := X_pow_dvd_iff.mpr h
  rw [w,mul_comm, mul_assoc,coeff_X_pow_mul',coeff_X_pow_mul']
  simp [coeff_zero_eq_constantCoeff_apply,g]

noncomputable def D (B : F₂) := B - (1 + X*B^2)

lemma peel (B : F₂) (z : constantCoeff B = 1) (n j : ℕ) (p : 0<n) (e : 2 ∣ n)
    (ih : ∀ i<n, coeff i (D B) = 0) :
    coeff n (B^(j*(2*n)+1)) = coeff n (D B) := by
  have h (g : F₂) : coeff n (g^(2*n) * (1+X*B^2)) = 0 := by
    rw [mul_add,mul_one,map_add,diag g n p,zero_add,mul_left_comm,pow_mul',
      ← mul_pow,sq_exp]
    cases n
    · omega
    rw [coeff_succ_X_mul,coeff_expand,if_neg (by omega)]
  rw [pow_succ,pow_mul,← first (G:=(B^j)^(2*n)) ih (by simp [z]),D,mul_sub,map_sub,h,sub_zero]

lemma quadratic (B : F₂) (b : B = red (mk a)) : B = 1+X*B^2 := by
  have z : constantCoeff B = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply,b]
    simp [red,coeff_map,show a 0 = 1 by rw [a];decide]
  have two : (2:F₂) = 0 := by
    rw [← map_ofNat (C (R:=ZMod 2)),show (2:ZMod 2)=0 by decide,map_zero]
  suffices D B = 0 from sub_eq_zero.mp this
  ext m; rw [map_zero]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    obtain _|k := m
    · simp [D,coeff_zero_eq_constantCoeff_apply,z]
    by_cases e : k = 0
    · subst k
      rw [D,map_sub,map_add,coeff_succ_X_mul,coeff_zero_eq_constantCoeff_apply,map_pow,z]
      simp [b,red,coeff_map,show a 1 = 1 by rw [a];decide]
    rcases Nat.even_or_odd' k with ⟨j,h|h⟩
    · have sd : coeff k ((mk a)^(k^2-1)*derivative ℤ (mk a)) = 0 := by
        have l := congrArg (coeff k) (derivative_pow (mk a) (k^2))
        rw [coeff_derivative,source_cond k (by omega),mul_assoc,
          show ((k^2 : ℕ) : PowerSeries ℤ) = C ((k^2 : ℕ) : ℤ) by simp,coeff_C_mul,zero_mul] at l
        exact (mul_eq_zero.mp l.symm).resolve_left (by positivity)
      have d : red (derivative ℤ (mk a)) = derivative (ZMod 2) B := by
        ext i; simp [b,red,coeff_map,coeff_derivative]
      have s : coeff k (B^(k^2-1)*derivative (ZMod 2) B) = 0 := by
        rw [← d,b,← map_pow,← map_mul,coeff_map,sd,map_zero]
      have t : derivative (ZMod 2) (D B) = derivative (ZMod 2) B - B^2 := by
        simp [D,Derivation.leibniz,derivative_pow,two,smul_eq_mul]
      have r := first (n:=k) (F:=derivative (ZMod 2) (D B)) (G:=B^(k^2-1))
        (fun i l => by rw [coeff_derivative,ih _ (by omega),zero_mul]) (by simp [z])
      rw [coeff_derivative,t,mul_sub,map_sub,s,← pow_add,
        show k^2-1+2=j*(2*k)+1 by
          have : 0<k^2 := by positivity
          have : k^2=j*(2*k) := by rw [h]; ring
          omega,
        peel B z k j (by omega) (by omega) (fun i l => ih i (by omega)),
        ih k (by omega),show (k:ZMod 2)=0 by rw [ZMod.natCast_eq_zero_iff];omega] at r
      simpa using r.symm
    · have s : coeff (k+1) (B^(k^2)) = 0 := by
        rw [b,← map_pow,coeff_map,source_cond k (by omega),map_zero]
      rw [show k^2=j*(2*(k+1))+1 by rw [h];ring,
        peel B z (k+1) j (by omega) (by omega) ih] at s
      exact s

theorem OMA.solution : type_of% @OMA.S_oeis_a229044.main := by
  intro n
  let B := red (mk a)
  have h : X*B = X+(X*B)^2 := by linear_combination X*(quadratic B rfl)
  have q := dyadic h (n+1) (by omega)
  rw [← ZMod.intCast_eq_one_iff_odd]
  simpa [B,red,coeff_map,coeff_succ_X_mul] using q
