import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Reduction OeisA115257.conjecture.R1.H1.R1.H2.R2.H2.R1.H2.R1 of step OeisA115257.conjecture.R1.H1.R1.H2.R2.H2.R1.H2
-- Credit: @dchaplinsky

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1

open Polynomial OeisA115257 Finset OMA.R_OeisA115257_conjecture_R1
open OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2
open OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1
open scoped Classical

-- Source: https://oeis.org/A115257 (Zhi-Wei Sun)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/17075
-- Credit: @LDJAI for A115257Lift, BinomialPowerTwo and A115257Valuation.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/113305
-- Credit: @Alewawa for the binary degree gap.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386068
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386555
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386941
-- Credit: @dchaplinsky for the lift and the earlier fixed-offset cases.
-- offset_exclusion excludes all degrees h through n/2 for n=2h+s
-- when 1 ≤ s < h/4. The proof aligns both factors using Laurent
-- polynomials. Two lifts eliminate the unknown boundary coefficients
-- and reduce the problem to a descent on divisibility by powers of two.

private lemma pattern_shift (r k : ℕ) (hk : k < 2^r) :
    (Nat.digits 2 (2^r+k)).sum = (Nat.digits 2 k).sum + 1 := by
  have hd (x : ℕ) :
      (Nat.digits 2 x).sum = x % 2 + (Nat.digits 2 (x/2)).sum := by
    by_cases hz : x = 0
    · simp [hz]
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hz), List.sum_cons]
  induction r generalizing k with
  | zero =>
    have : k = 0 := by simp at hk; omega
    rw [this, add_zero, (A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨0,rfl⟩]
    simp
  | succ r ih =>
    rw [pow_succ] at hk ⊢
    have h := ih (k/2) (by omega)
    rw [hd (2^r*2+k), hd k, show (2^r*2+k)/2 = 2^r+k/2 by omega, h]
    omega

private lemma pattern_residue (n : ℕ) (z : ℤ) (hn : 0 < n)
    (w : 4*z = (n.centralBinom:ℤ)^2) :
    z % 8 = if (Nat.digits 2 n).sum = 1 then 1 else
        if (Nat.digits 2 n).sum = 2 then 4 else 0 := by
  have dv (e : ℕ) : 2^e ∣ n.centralBinom ↔ e ≤ (Nat.digits 2 n).sum := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val]
  have h₁ := dv 1
  have h₂ := dv 2
  have h₃ := dv 3
  norm_num at h₁ h₂ h₃
  have hn' := A115257Valuation.digit_sum_pos hn
  let b := (n.centralBinom:ℤ)/8
  split_ifs with h h'
  · have hb : (n.centralBinom:ℤ) = 8*b + 2 ∨ (n.centralBinom:ℤ) = 8*b + 6 := by
      dsimp [b]; omega
    rcases hb with ha | ha <;> rw [ha] at w
    · have : z = 8*(2*b^2 + b) + 1 := by linarith
      omega
    · have : z = 8*(2*b^2 + 3*b + 1) + 1 := by linarith
      omega
  · have hb : (n.centralBinom:ℤ) = 8*b + 4 := by dsimp [b]; omega
    rw [hb] at w
    have : z = 8*(2*b^2 + 2*b) + 4 := by linarith
    omega
  · have hb : (n.centralBinom:ℤ) = 8*b := by dsimp [b]; omega
    rw [hb] at w
    have : z = 16*b^2 := by linarith
    omega

private lemma pattern_shifted (r k : ℕ) (z : ℤ) (hk : k < 2^r) (hp : 0 < k)
    (w : 4*z = ((2^r+k).centralBinom:ℤ)^2) :
    z % 8 = if (∃ t : ℕ, k = 2^t) then 4 else 0 := by
  have h := pattern_residue (2^r+k) z (by omega) w
  rw [pattern_shift r k hk] at h
  have hd := A115257Valuation.digit_sum_pos hp
  rw [← A115257Valuation.digit_sum_eq_one_iff]
  split_ifs at h ⊢ <;> omega

private lemma pattern_high (m i : ℕ) (z : ℤ)
    (w : 4*z = if i < m then ((m-i).centralBinom:ℤ)^2 else 0) :
    z % 4 = if (∃ t : ℕ, m-i = 2^t) then 1 else 0 := by
  by_cases hi : i < m
  · rw [if_pos hi] at w
    have h := pattern_residue (m-i) z (by omega) w
    simp only [A115257Valuation.digit_sum_eq_one_iff] at h
    split_ifs at h ⊢ <;> omega
  · rw [if_neg hi] at w
    have hn : ¬ ∃ t : ℕ, m-i = 2^t := by
      rintro ⟨t, ht⟩
      have : 0 < 2^t := by positivity
      omega
    rw [if_neg hn]
    omega

open LaurentPolynomial

lemma ds105_square (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (2:ℤ) ∣ (P^2).coeff i - (if 2 ∣ i then P.coeff (i/2) else 0) := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_sq, mul_assoc (2 : ℤ[T;T⁻¹]), two_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    split_ifs at * <;> omega
  | C_mul_T j x =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, pow_two, AddMonoidAlgebra.single_mul_single,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    have h : (2:ℤ) ∣ x*x-x := by
      rw [← mul_sub_one]
      rcases (show (2:ℤ) ∣ x ∨ 2 ∣ x-1 by omega) with hx | hx
      · exact dvd_mul_of_dvd_left hx _
      · exact dvd_mul_of_dvd_right hx _
    split_ifs <;> omega

lemma ds105_square_even (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (2:ℤ) ∣ (P^2).coeff (2*i) - P.coeff i := by
  simpa only [if_pos (dvd_mul_right (2:ℤ) i), show (2*i)/2=i by omega]
    using ds105_square P (2*i)

lemma ds105_mul_dvd (P Q : ℤ[T;T⁻¹]) (i d : ℤ)
    (h : ∀ j : ℤ, P.coeff j ≠ 0 → d ∣ Q.coeff (i-j)) :
    d ∣ (P*Q).coeff i := by
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  apply Finset.dvd_sum
  intro j hj
  rw [neg_add_eq_sub]
  exact dvd_mul_of_dvd_right (h j (Finsupp.mem_support_iff.mp hj)) _

lemma ds105_mul_zero (P Q : ℤ[T;T⁻¹]) (i : ℤ)
    (h : ∀ j : ℤ, P.coeff j ≠ 0 → Q.coeff (i-j) = 0) :
    (P*Q).coeff i = 0 := by
  exact zero_dvd_iff.mp (ds105_mul_dvd P Q i 0 (fun j hj => zero_dvd_iff.mpr (h j hj)))

private lemma ds105_step (a d : ℤ) (H R : ℤ[T;T⁻¹])
    (dh : ∀ i < a, H.coeff i = 0) (hh : H.coeff a = 1)
    (sH : ∀ i : ℤ, H.coeff i ≠ 0 → 2*d ∣ i)
    (eq : ∀ i < 2*a, ¬ 2*d ∣ i → (2:ℤ) ∣ (R^2+H*R).coeff i)
    (sR : ∀ i < a, ¬ (2:ℤ) ∣ R.coeff i → d ∣ i) :
    ∀ i < a, ¬ (2:ℤ) ∣ R.coeff i → 2*d ∣ i := by
  intro i hi ri
  by_contra bi
  let S := R.coeff.support.filter fun j => j < a ∧ ¬ (2:ℤ) ∣ R.coeff j ∧ ¬ 2*d ∣ j
  have smem (j : ℤ) (hj : j < a) (rj : ¬ (2:ℤ) ∣ R.coeff j) (bj : ¬ 2*d ∣ j) :
      j ∈ S := mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega),hj,rj,bj⟩
  have sn : S.Nonempty := ⟨i,smem i hi ri bi⟩
  let j := S.min' sn
  obtain ⟨_,hj,rj,bj⟩ := mem_filter.mp (S.min'_mem sn)
  have da : 2*d ∣ a := sH a (by omega)
  have bk : ¬ 2*d ∣ a+j := fun h => bj ((dvd_add_right da).mp h)
  have sq : (2:ℤ) ∣ (R^2).coeff (a+j) := by
    have e := ds105_square R (a+j)
    split_ifs at e with dv
    · have h : (2:ℤ) ∣ R.coeff ((a+j)/2) := by
        by_contra bad
        apply bk
        rw [show a+j=2*((a+j)/2) by omega]
        exact mul_dvd_mul dvd_rfl (sR _ (by omega) bad)
      omega
    · omega
  have pr : (2:ℤ) ∣ ((H-T a)*R).coeff (a+j) := by
    apply ds105_mul_dvd
    intro v hv
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, T_apply] at hv
    have va : v ≠ a := by rintro rfl; simp [hh] at hv
    rw [if_neg va.symm, sub_zero] at hv
    have big : a < v := lt_of_le_of_ne (le_of_not_gt fun h => hv (dh v h)) va.symm
    have nb : ¬ 2*d ∣ a+j-v := fun h => bk ((dvd_sub_left (sH v hv)).mp h)
    by_contra fail
    have m := S.min'_le _ (smem _ (by omega) fail nb)
    change j ≤ _ at m
    omega
  rw [sub_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single_mul_add,one_mul] at pr
  have all := eq _ (by omega) bk
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at all
  exact rj ((dvd_sub_right ((dvd_add_right sq).mp all)).mp pr)

theorem dyadic_descent (m c : ℤ) (t : ℕ) (hm : 1 ≤ m) (hc : c = 2^t)
    (cm : c ≤ 2*m) (dvd : c ∣ 2*m)
    (H B R : ℤ[T;T⁻¹]) (ε : ℤ)
    (dh : ∀ i < 12*m, H.coeff i = 0)
    (hh : H.coeff (12*m) = 1)
    (db : ∀ i < 10*m, B.coeff i = 0)
    (cb : B.coeff (12*m-c) = 1)
    (sH : ∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i)
    (sB : ∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i)
    (dr : ∀ i < 0, (2:ℤ) ∣ R.coeff i)
    (eq : ∀ i < 24*m, (2:ℤ) ∣
      (R^2+H*R+(1+H)*B+LaurentPolynomial.C ε*T (16*m)+T (24*m-c)).coeff i) : False := by
  have cp : 0 < c := by rw [hc]; positivity
  have d16 : c ∣ 16*m := by rw [show 16*m=8*(2*m) by ring]; exact dvd_mul_of_dvd_right dvd _
  have d24 : c ∣ 24*m-c := by
    rw [show 24*m=12*(2*m) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right dvd _) dvd_rfl
  have known (i : ℤ) (hi : i < 24*m) (nd : ¬ c ∣ i) :
      (2:ℤ) ∣ (R^2+H*R).coeff i := by
    have zB : B.coeff i = 0 := by by_contra h; exact nd (sB i h)
    have zHB : (H*B).coeff i = 0 := by
      apply ds105_mul_zero
      intro j hj
      by_contra bad
      exact nd ((dvd_sub_left (sH j hj)).mp (sB _ bad))
    have z16 : 16*m ≠ i := fun e => nd (e ▸ d16)
    have z24 : 24*m-c ≠ i := fun e => nd (e ▸ d24)
    have e := eq i hi
    rw [add_mul,one_mul,← LaurentPolynomial.single_eq_C_mul_T] at e
    simpa only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,zB,zHB,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,T_apply,
      if_neg z16, if_neg z24, add_zero] using e
  have stage (k : ℕ) (hk : k ≤ t) :
      ∀ i < 12*m, ¬ (2:ℤ) ∣ R.coeff i → (2:ℤ)^k ∣ i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have d : 2*2^k ∣ c := by rw [hc,← pow_succ']; exact pow_dvd_pow _ hk
      rw [pow_succ']
      refine ds105_step (12*m) _ H R dh hh (fun i hi => d.trans (sH i hi)) ?_
        (ih (by omega))
      intro i hi nd
      exact known i (by omega) (fun u => nd (d.trans u))
  have gap : ¬ 2*c ∣ 12*m-c := by
    have div : 2*c ∣ 12*m := by
      rw [show 12*m=2*(3*(2*m)) by ring]
      exact mul_dvd_mul dvd_rfl (dvd_mul_of_dvd_right dvd _)
    intro bad
    have h := (dvd_sub_right div).mp bad
    have := Int.le_of_dvd cp h
    omega
  have sq : (2:ℤ) ∣ (R^2).coeff (12*m-c) := by
    have e := ds105_square R (12*m-c)
    split_ifs at e with dv
    · have h : (2:ℤ) ∣ R.coeff ((12*m-c)/2) := by
        by_contra bad
        apply gap
        have h := stage t le_rfl _ (by omega) bad
        rw [← hc] at h
        rw [show 12*m-c=2*((12*m-c)/2) by omega]
        exact mul_dvd_mul dvd_rfl h
      omega
    · omega
  have pr : (2:ℤ) ∣ (H*R).coeff (12*m-c) := by
    apply ds105_mul_dvd
    intro j hj
    have := le_of_not_gt (fun h => hj (dh j h))
    exact dr _ (by omega)
  have zHB : (H*B).coeff (12*m-c) = 0 := by
    apply ds105_mul_zero
    intro j hj
    have := le_of_not_gt (fun h => hj (dh j h))
    exact db _ (by omega)
  have e := eq (12*m-c) (by omega)
  rw [add_mul,one_mul,← LaurentPolynomial.single_eq_C_mul_T] at e
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,cb,zHB,
    AddMonoidAlgebra.coeff_single,Finsupp.single_apply,T_apply,
    if_neg (by omega : 16*m ≠ 12*m-c), if_neg (by omega : 24*m-c ≠ 12*m-c), add_zero] at e
  omega

open LaurentPolynomial
namespace Offset
variable {P Q : ℤ[T;T⁻¹]} {a b n k : ℤ}

lemma sh (i j : ℤ) (p : ℤ[T;T⁻¹]) : (T j*p).coeff i = p.coeff (i-j) := by
  rw [T,AddMonoidAlgebra.coeff_single_mul_apply,one_mul,show -j+i = i-j by ring]
lemma c2 (P : ℤ[T;T⁻¹]) (i : ℤ) : (2*P).coeff i = 2*P.coeff i := by
  rw [two_mul,two_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
lemma c4 (P : ℤ[T;T⁻¹]) (i : ℤ) : (4*P).coeff i = 4*P.coeff i := by
  rw [show (4:ℤ[T;T⁻¹]) = 2*2 by norm_num,mul_assoc,c2,c2]
  ring
lemma ct (i j : ℤ) : (T j:ℤ[T;T⁻¹]).coeff i = if j = i then 1 else 0 :=
  Finsupp.single_apply
lemma cc (i j : ℤ) : (LaurentPolynomial.C j:ℤ[T;T⁻¹]).coeff i = if 0 = i then j else 0 :=
  Finsupp.single_apply
lemma evLift (P : ℤ[T;T⁻¹]) (d : ∀ i, (2:ℤ) ∣ P.coeff i) :
    ∃ Q : ℤ[T;T⁻¹], P = 2*Q := by
  refine ⟨AddMonoidAlgebra.ofCoeff (P.coeff.mapRange (fun x => x/2) (by simp)), ?_⟩
  apply LaurentPolynomial.ext
  intro i
  rw [c2,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.mapRange_apply]
  have := d i
  omega

lemma loM (h : ∀ i < a, P.coeff i = 0) (e : b ≤ a) : ∀ i < b, P.coeff i = 0 :=
  fun i hi => h i (hi.trans_le e)
lemma loT (a : ℤ) : ∀ i < a, (T a : ℤ[T;T⁻¹]).coeff i = 0 := by
  intro i hi
  rw [ct,if_neg hi.ne']
lemma loC (a : ℤ) : ∀ i < 0, (LaurentPolynomial.C a : ℤ[T;T⁻¹]).coeff i = 0 := by
  intro i hi
  rw [cc,if_neg hi.ne']
lemma loOne : ∀ i < 0, (1 : ℤ[T;T⁻¹]).coeff i = 0 := by
  rw [← T_zero]; exact loT 0
lemma loAdd (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < a, Q.coeff i = 0) :
    ∀ i < a, (P+Q).coeff i = 0 := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp i hi,hq i hi,add_zero]
lemma loSub (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < a, Q.coeff i = 0) :
    ∀ i < a, (P-Q).coeff i = 0 := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hp i hi,hq i hi,sub_zero]
lemma loMul (hp : ∀ i < a, P.coeff i = 0) (hq : ∀ i < b, Q.coeff i = 0) :
    ∀ i < a+b, (P*Q).coeff i = 0 := by
  intro i hi
  apply ds105_mul_zero
  intro j hj
  have j' : a ≤ j := le_of_not_gt (fun z => hj (hp _ z))
  exact hq _ (by omega)
lemma loSq (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a+a, (P^2).coeff i = 0 := by
  rw [sq]; exact loMul hp hp
lemma lo2 (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a, (2*P).coeff i = 0 := by
  intro i hi
  rw [c2,hp _ hi,mul_zero]
lemma moM (h : ∀ i < a, n ∣ P.coeff i) (e : b ≤ a) : ∀ i < b, n ∣ P.coeff i :=
  fun i hi => h i (hi.trans_le e)
lemma moAdd (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < a, n ∣ Q.coeff i) :
    ∀ i < a, n ∣ (P+Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact dvd_add (hp _ hi) (hq _ hi)
lemma moSub (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < a, n ∣ Q.coeff i) :
    ∀ i < a, n ∣ (P-Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
  exact dvd_sub (hp _ hi) (hq _ hi)
lemma moLo (hp : ∀ i < a, P.coeff i = 0) : ∀ i < a, n ∣ P.coeff i :=
  fun i hi => by rw [hp i hi]; exact dvd_zero _
lemma moMul (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < b, Q.coeff i = 0) :
    ∀ i < a+b, n ∣ (P*Q).coeff i := by
  intro i hi
  rw [mul_comm]
  apply ds105_mul_dvd
  intro j hj
  have j' : b ≤ j := le_of_not_gt (fun z => hj (hq _ z))
  exact hp _ (by omega)
lemma mo2 (hp : ∀ i < a, (2:ℤ) ∣ P.coeff i) : ∀ i < a, (4:ℤ) ∣ (2*P).coeff i := by
  intro i hi
  rw [c2]; have := hp i hi; omega
lemma moSq (hp : ∀ i < a, (2:ℤ) ∣ P.coeff i) : ∀ i < a+a, (4:ℤ) ∣ (P^2).coeff i := by
  let Q : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (P.coeff.filter (fun i => a ≤ i))
  have hq : ∀ i < a, Q.coeff i = 0 := by
    intro i hi
    simp [Q,hi.not_ge]
  have sub : ∀ i, (2:ℤ) ∣ (P-Q).coeff i := by
    intro i
    by_cases h : i < a
    · simp [hq i h,hp i h]
    · simp [Q,le_of_not_gt h]
  obtain ⟨R,r⟩ := evLift _ sub
  have e : P^2 = Q^2+4*(R^2+Q*R) := by rw [show P = Q+2*R by linear_combination r];ring
  intro i hi
  rw [e,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,loSq hq _ hi,zero_add]
  exact dvd_mul_right ..
end Offset

namespace Offset
lemma moBoth {a b n : ℤ} {P Q : ℤ[T;T⁻¹]}
    (hp : ∀ i < a, n ∣ P.coeff i) (hq : ∀ i < b, n ∣ Q.coeff i) :
    ∀ i < a+b, n ∣ (P*Q).coeff i := by
  intro i hi
  rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum]
  apply Finset.dvd_sum
  intro j _
  by_cases lt : j < a
  · exact dvd_mul_of_dvd_left (hp _ lt) _
  · exact dvd_mul_of_dvd_right (hq _ (by omega)) _

lemma firstOrder (m w : ℤ) (hm : 1 ≤ m) (hw : 0 ≤ w) (bw : w ≤ 4*m)
    (U D M Y : ℤ[T;T⁻¹]) (dd : ∀ i < -w, D.coeff i = 0)
    (dm : ∀ i < -w, M.coeff i = 0)
    (eq : U^2+T (16*m)*M+4*Y = 2*((1+U)*D)) :
    ∀ i < 16*m-w, (2:ℤ) ∣ D.coeff i := by
  let a := (16*m-w+1)/2
  have sq : ∀ i < 16*m-w, (2:ℤ) ∣ (U^2).coeff i := by
    intro i hi
    have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,c2,sh,dm _ (by omega : i-16*m < -w)] at e
    omega
  have low : ∀ i < a, (2:ℤ) ∣ U.coeff i := by
    intro i hi
    have ec := ds105_square_even U i
    have := sq (2*i) (by dsimp [a] at hi;omega)
    omega
  have v := moM (moSq low) (show 16*m-w ≤ a+a by dsimp [a];omega)
  have prod : ∀ i < 16*m-w, (2:ℤ) ∣ (D+U*D).coeff i := by
    intro i hi
    have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
    simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c4,c2,sh,
      dm _ (by omega : i-16*m < -w),add_mul,one_mul] at e
    have ve := v _ hi
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    omega
  have step (k : ℤ) (lower : ∀ i < k, (2:ℤ) ∣ D.coeff i) :
      ∀ i < min (16*m-w) (a+k), (2:ℤ) ∣ D.coeff i := by
    intro i hi
    have p := prod i (by omega)
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply] at p
    have q := moBoth low lower i (by omega)
    omega
  exact moM (step _ (step _ (step _ (moLo dd)))) (by dsimp [a];omega)
end Offset

namespace Offset
lemma liftedShape (m u w : ℤ) (hm : 1 ≤ m) (hu : 0 ≤ u) (uw : u ≤ w) (sw : u+w ≤ 4*m)
    (G H Z B A D Y : ℤ[T;T⁻¹])
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (da : ∀ i < -u, A.coeff i = 0) (dd : ∀ i < -w, D.coeff i = 0)
    (eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-D)+4*Y = 2*(A*D)) :
    ∃ b E V : ℤ[T;T⁻¹], (∀ i < -(2*m), b.coeff i = 0) ∧
      (∀ i < -w, (2:ℤ) ∣ (Z+b^2).coeff i) ∧
      (∀ i < -u, E.coeff i = 0) ∧ (∀ i < -w, V.coeff i = 0) ∧
      A = 1+(H+T (16*m)*b)+2*E ∧ D = T (16*m)*(Z+b^2)+2*V := by
  let x : ℤ[T;T⁻¹] := T (16*m)
  have dx : ∀ i < 16*m, x.coeff i = 0 := loT _
  have md := firstOrder m w hm (by omega) (by omega) (A-1) D (G+x*Z-D) Y dd
    (loSub (loAdd (loM dg (by omega)) (loM (loMul dx dz) (by omega))) dd)
    (by rw [show 1+(A-1) = A by ring];exact eq)
  have key : (A-1-H)^2 = x*(D-x*Z)+2*(A*D-2*Y+x*B-(A-1)*H) := by
    dsimp only [x]
    linear_combination eq + hs
  have du : ∀ i < 14*m, (2:ℤ) ∣ (A-1-H).coeff i := by
    intro i hi
    have e := ds105_square_even (A-1-H) i
    rw [key,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,c2] at e
    have lhs := moBoth (moLo (n := 2) dx) (moSub (moM md (show 12*m ≤ 16*m-w by omega)) (moLo (loM (loMul dx dz) (by omega)))) (2*i) (by omega)
    omega
  let Q : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff ((A-1-H).coeff.filter (fun i => 14*m ≤ i))
  have dq : ∀ i < 14*m, Q.coeff i = 0 := by
    intro i hi
    simp [Q,hi.not_ge]
  let b := T (-(16*m))*Q
  have db : ∀ i < -(2*m), b.coeff i = 0 := loM (loMul (loT _) dq) (by omega)
  have bq : x*b = Q := by
    dsimp only [x,b]
    rw [←mul_assoc,←T_add,add_neg_cancel,T_zero,one_mul]
  have sub : ∀ i, (2:ℤ) ∣ (A-1-H-x*b).coeff i := by
    rw [bq]
    intro i
    by_cases h : i < 14*m
    · rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,dq i h,sub_zero]
      exact du i h
    · simp [Q,le_of_not_gt h]
  obtain ⟨E,e⟩ := evLift _ sub
  have ea : A = 1+(H+x*b)+2*E := by linear_combination e
  have de : ∀ i < -u, E.coeff i = 0 := by
    have d := loSub (loSub (loSub da (loM loOne (by omega))) (loM dh (by omega))) (loM (loMul dx db) (by omega))
    rw [e] at d
    intro i hi
    have := d i hi
    rw [c2] at this
    omega
  have lift : x*(D-x*(Z+b^2)) = 2*(2*(x*b*E+E^2)-(A*D-2*Y+x*B-(A-1)*H)) := by
    rw [show A-1-H = x*b+2*E by linear_combination e] at key
    linear_combination -key
  have ev : ∀ i, (2:ℤ) ∣ (D-x*(Z+b^2)).coeff i := by
    intro i
    have a := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (i+16*m)) lift
    dsimp only [x] at a
    rw [sh,add_sub_cancel_right,c2] at a
    exact ⟨_,a⟩
  obtain ⟨V,v⟩ := evLift _ ev
  have dv : ∀ i < -w, V.coeff i = 0 := by
    have d := loSub dd (loM (loMul dx (loAdd (loM dz (by omega)) (loSq db))) (by omega))
    rw [v] at d
    intro i hi
    have := d i hi
    rw [c2] at this
    omega
  refine ⟨b,E,V,db,?_,de,dv,ea,by dsimp only [x] at v;linear_combination v⟩
  intro i hi
  have t := ev (i+16*m)
  dsimp only [x] at t
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,sh,add_sub_cancel_right] at t
  have := md (i+16*m) (by omega)
  omega
end Offset

namespace Offset
lemma twice_eq {A B : ℤ[T;T⁻¹]} (eq : 2*A = 2*B) : A = B := by
  apply LaurentPolynomial.ext
  intro i
  have e := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff i) eq
  rw [c2,c2] at e
  omega

set_option maxHeartbeats 1300000 in
lemma secondShape (m w : ℤ) (hm : 1 ≤ m) (bw : w ≤ 4*m)
    (G H Z B A Y b E U δ P V : ℤ[T;T⁻¹])
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (dv : ∀ i < -w, V.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-(T (16*m)*δ+2*V))+4*Y =
      2*(A*(T (16*m)*δ+2*V))) :
    ∃ L : ℤ[T;T⁻¹], (∀ i < -(4*m), L.coeff i = 0) ∧
      (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E := by
  have e : T (16*m)*(V-P+δ*(1+U)) =
      2*(Y+E^2+U*E-A*V-T (16*m)*δ*E) := by
    apply twice_eq
    subst P A U δ
    linear_combination -eq + hs
  have ev : ∀ i, (2:ℤ) ∣ (V-P+δ*(1+U)).coeff i := by
    intro i
    have a := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (i+16*m)) e
    rw [sh,add_sub_cancel_right,c2] at a
    exact ⟨_,a⟩
  obtain ⟨L,le⟩ := evLift _ ev
  have dl : ∀ i < -(4*m), (2*L).coeff i = 0 := by
    rw [←le,eP,eU,eδ]
    have dp := loAdd (loAdd dg (loM dB (by omega))) (loM (loMul db dh) (by omega))
    have du := loAdd dh (loM (loMul (loT (16*m)) db) (by omega))
    have dδ := loAdd (loM dz (by omega)) (loSq db)
    exact loAdd (loSub (loM dv (by omega)) (loM dp (by omega)))
      (loM (loMul dδ (loAdd loOne (loM du (by omega)))) (by omega))
  refine ⟨L,?_,?_⟩
  · intro i hi
    have h := dl i hi
    rw [c2] at h
    omega
  · have l : T (16*m)*L = Y+E^2+U*E-A*V-T (16*m)*δ*E := by
      apply twice_eq
      rw [le] at e
      linear_combination e
    linear_combination l - A*le
end Offset

open LaurentPolynomial

private lemma dy105_shift (a i : ℤ) (P : ℤ[T;T⁻¹]) :
    (T a * P).coeff i = P.coeff (i-a) := by
  conv_lhs => rw [show i = a + (i-a) by omega]
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

-- Translate the old collection and insert its next missing power of two.
private lemma dy105_extend (u n : ℕ) (un : u ≤ n) (a b : ℤ) (P : ℤ[T;T⁻¹])
    (hp : ∀ i : ℤ, P.coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < n ∧ i = a-2^j) then 1 else 0) :
    ∀ i : ℤ, (T (b-a)*P + T (b-2^n)).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < n+1 ∧ i = b-2^j) then 1 else 0 := by
  intro i
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,hp,T_apply]
  have iff' : (∃ j : ℕ, u ≤ j ∧ j < n+1 ∧ i = b-2^j) ↔
      (∃ j : ℕ, u ≤ j ∧ j < n ∧ i-(b-a) = a-2^j) ∨ b-2^n = i := by
    constructor
    · rintro ⟨j,hj,hk,e⟩
      rcases (Nat.le_of_lt_succ hk).eq_or_lt with rfl | lt
      · exact Or.inr e.symm
      · exact Or.inl ⟨j,hj,lt,by omega⟩
    · rintro (⟨j,hj,hk,e⟩|e)
      · exact ⟨j,hj,by omega,by omega⟩
      · exact ⟨n,un,by omega,e.symm⟩
  rw [iff']
  by_cases eq : b-2^n = i
  · have no : ¬∃ j : ℕ, u ≤ j ∧ j < n ∧ i-(b-a) = a-2^j := by
      rintro ⟨j,_,hj,e⟩
      have := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hj
      omega
    rw [if_neg no,if_pos eq,if_pos (Or.inr eq),zero_add]
  · simp [eq]

private lemma dy105_initial (n : ℕ) :
    ∃ Z : ℤ[T;T⁻¹], ∀ i : ℤ, Z.coeff i =
      if (∃ j : ℕ, 0 ≤ j ∧ j < n ∧ i = 0-2^j) then 1 else 0 := by
  induction n with
  | zero =>
    exact ⟨0,fun i => by simp⟩
  | succ n ih =>
    obtain ⟨Z,hz⟩ := ih
    exact ⟨_,dy105_extend 0 n (Nat.zero_le _) 0 0 Z hz⟩

private lemma dy105_pair (u : ℕ) (h : ℤ) :
    ∀ i : ℤ, ((T (h-2^u) + T (h-2^(u+1))) : ℤ[T;T⁻¹]).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < u+2 ∧ i = h-2^j) then 1 else 0 := by
  have one (i : ℤ) : (T (h-2^u) : ℤ[T;T⁻¹]).coeff i =
      if (∃ j : ℕ, u ≤ j ∧ j < u+1 ∧ i = h-2^j) then 1 else 0 := by
    rw [T_apply]
    apply if_congr _ rfl rfl
    constructor
    · exact fun e => ⟨u,le_rfl,by omega,e.symm⟩
    · rintro ⟨j,hj,hk,e⟩
      rwa [show j = u by omega,eq_comm] at e
  simpa only [sub_self,T_zero,one_mul] using
    dy105_extend u (u+1) (by omega) h h _ one

private lemma dy105_bounds (t k : ℕ) (ht : t+1 ≤ k) (w c : ℤ)
    (hw : 2*w = 2^k) (ec : c = 2^t) (H : ℤ[T;T⁻¹])
    (hc : ∀ i : ℤ, H.coeff i =
      if (∃ j : ℕ, t ≤ j ∧ j < k+1 ∧ i = 8*w-2^j) then 1 else 0) :
    (∀ i < 6*w, H.coeff i = 0) ∧ H.coeff (6*w) = 1 ∧
    (∀ i ≥ 8*w, H.coeff i = 0) ∧ H.coeff (8*w-c) = 1 ∧
    (∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [hc,if_neg]
    rintro ⟨j,_,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (Nat.le_of_lt_succ hj)
    omega
  · rw [hc,if_pos]
    exact ⟨k,by omega,by omega,by omega⟩
  · intro i hi
    rw [hc,if_neg]
    rintro ⟨j,_,_,e⟩
    have : 0 < (2:ℤ)^j := by positivity
    omega
  · rw [hc,if_pos]
    exact ⟨t,le_rfl,by omega,by rw [ec]⟩
  · intro i hi
    rw [hc] at hi
    split_ifs at hi with hi'
    · obtain ⟨j,hj,_,e⟩ := hi'
      rw [e,ec,show 8*w = 4*2^k by omega]
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) (pow_dvd_pow _ hj)
    · exact False.elim (hi rfl)

-- At each doubling, the new H has one extra monomial. Its off-diagonal
-- products with the translated old H give the second summand of the new B.
private lemma dy105_build (t k : ℕ) (ht : t+1 ≤ k) (c w : ℤ)
    (ec : c = 2^t) (hw : 2*w = 2^k) (pw : 0 < w) :
    ∃ G H B : ℤ[T;T⁻¹],
      (∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t+1 ≤ j ∧ j < k+2 ∧ i = 8*w-2^j) then 1 else 0) ∧
      (∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j < k+1 ∧ i = 8*w-2^j) then 1 else 0) ∧
      H^2 = T (8*w)*(G+2*B) ∧
      (∀ i < 5*w, B.coeff i = 0) ∧ B.coeff (6*w-c) = 1 ∧
      (∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i) := by
  induction k, ht using Nat.le_induction generalizing w with
  | base =>
    rw [pow_succ] at hw
    have he : c = w := by omega
    have hg := dy105_pair (t+1) (8*w)
    have hh := dy105_pair t (8*w)
    have z1 : 8*w - 2^t = 7*w := by omega
    have z2 : 8*w - 2^(t+1) = 6*w := by rw [pow_succ]; omega
    have z3 : 8*w - 2^(t+1+1) = 4*w := by rw [pow_succ,pow_succ]; omega
    rw [z2,z3] at hg
    rw [z1,z2] at hh
    refine ⟨_,_,T (5*w),hg,hh,?_,?_,?_,?_⟩
    · have a : T (7*w) = (T w : ℤ[T;T⁻¹]) * T (6*w) := by rw [← T_add]; congr 1; omega
      have b : T (8*w) = (T w : ℤ[T;T⁻¹]) * T (7*w) := by rw [← T_add]; congr 1; omega
      have d : T (6*w) = (T w : ℤ[T;T⁻¹]) * T (5*w) := by rw [← T_add]; congr 1; omega
      have e : T (5*w) = (T w : ℤ[T;T⁻¹]) * T (4*w) := by rw [← T_add]; congr 1; omega
      rw [b,a,d,e]
      ring
    · intro i hi
      rw [T_apply,if_neg (by omega)]
    · rw [T_apply,if_pos (by omega)]
    · intro i hi
      rw [T_apply] at hi
      rw [show i = 5*w by split_ifs at hi <;> omega,he]
      exact dvd_mul_left _ _
  | succ k hk ih =>
    let v : ℤ := 2^(k-1)
    have hv : 2*v = 2^k := by
      rw [show v = 2^(k-1) by rfl,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have wv : w = 2*v := by rw [pow_succ] at hw; omega
    have pv : 0 < v := by dsimp [v]; positivity
    have pc : 0 < c := by rw [ec]; positivity
    have dv : c ∣ v := by rw [ec]; exact pow_dvd_pow _ (by omega : t ≤ k-1)
    obtain ⟨G,H,B,g,h,s,db,cb,sb⟩ := ih v hv pv
    obtain ⟨dh,_,_,ch,sh⟩ := dy105_bounds t k hk v c hv ec H h
    have g' := dy105_extend (t+1) (k+2) (by omega) (8*v) (8*w) G g
    have h' := dy105_extend t (k+1) (by omega) (8*v) (8*w) H h
    have a1 : 8*w-8*v = 8*v := by omega
    have a2 : 8*w-2^(k+2) = 8*v := by rw [pow_succ,pow_succ]; omega
    have a3 : 8*w-2^(k+1) = 12*v := by rw [pow_succ]; omega
    rw [a1,a2] at g'
    rw [a1,a3] at h'
    refine ⟨_,_,T (8*v)*B + T (4*v)*H,g',h',?_,?_,?_,?_⟩
    · have a : T (8*w) = (T (8*v) : ℤ[T;T⁻¹])^2 := by rw [pow_two,← T_add]; congr 1; omega
      have b : T (12*v) = (T (8*v) : ℤ[T;T⁻¹]) * T (4*v) := by rw [← T_add]; congr 1; omega
      have e : T (8*v) = (T (4*v) : ℤ[T;T⁻¹])^2 := by rw [pow_two,← T_add]; congr 1; omega
      rw [a,b]
      rw [e] at s ⊢
      linear_combination (T (4*v))^4 * s
    · intro i hi
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift,
        db _ (by omega),dh _ (by omega),add_zero]
    · rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift,
        db _ (by omega),show 6*w-c-4*v = 8*v-c by omega,ch,zero_add]
    · intro i hi
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,dy105_shift,dy105_shift] at hi
      by_cases hb : B.coeff (i-8*v) = 0
      · rw [hb,zero_add] at hi
        exact (dvd_sub_left (dvd_mul_of_dvd_right dv 4)).mp (sh _ hi)
      · exact (dvd_sub_left (dvd_mul_of_dvd_right dv 8)).mp (sb _ hb)

theorem dyadic_data (m c : ℤ) (r t : ℕ) (hm : 1 ≤ m) (hr : 4 ≤ r)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t) :
    ∃ Z G H B : ℤ[T;T⁻¹],
      (∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0) ∧
      (∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0) ∧
      (∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0) ∧
      H^2 = T (16*m)*(G+2*B) ∧
      (∀ i < -c, Z.coeff i = 0) ∧
      (∀ i < 8*m, G.coeff i = 0) ∧
      (∀ i < 12*m, (G-T (8*m)).coeff i = 0) ∧
      (∀ i < 12*m, H.coeff i = 0) ∧ H.coeff (12*m) = 1 ∧
      (∀ i ≥ 16*m, H.coeff i = 0) ∧
      (∀ i < 10*m, B.coeff i = 0) ∧ B.coeff (12*m-c) = 1 ∧
      (∀ i : ℤ, H.coeff i ≠ 0 → c ∣ i) ∧
      (∀ i : ℤ, B.coeff i ≠ 0 → c ∣ i) := by
  have hw : 2*(2*m) = 2^(r-2) := by
    have e : (2:ℤ)^r = 2^(r-2)*4 := by
      rw [show (4:ℤ) = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
    omega
  have hw' : 8*m = 2^(r-1) := by
    rw [show r-1 = r-2+1 by omega,pow_succ]
    omega
  obtain ⟨Z,z⟩ := dy105_initial (t+1)
  have zc (i : ℤ) : Z.coeff i =
      if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0 := by
    simpa only [Nat.zero_le,true_and,Nat.lt_succ_iff,zero_sub] using z i
  obtain ⟨G,H,B,g,h,s,db,cb,sb⟩ :=
    dy105_build t (r-2) (by omega) c (2*m) ec hw (by linarith only [hm])
  obtain ⟨dh,ch,nh,_,sh⟩ := dy105_bounds t (r-2) (by omega) (2*m) c hw ec H h
  rw [show 8*(2*m)=16*m by omega] at g h s nh
  rw [show r-2+2=r by omega] at g
  rw [show 6*(2*m)=12*m by omega] at dh ch cb
  rw [show 5*(2*m)=10*m by omega] at db
  refine ⟨Z,G,H,B,zc,?_,?_,s,?_,?_,?_,dh,ch,nh,db,cb,sh,sb⟩
  · intro i
    simpa only [show ∀ j : ℕ, t+1 ≤ j ↔ t < j from fun _ => by omega] using g i
  · intro i
    simpa only [show ∀ j : ℕ, j < r-2+1 ↔ j+1 < r from fun _ => by omega] using h i
  · intro i hi
    rw [zc,if_neg]
    rintro ⟨j,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
    omega
  · intro i hi
    rw [g,if_neg]
    rintro ⟨j,_,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show j ≤ r-1 by omega)
    omega
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,g,T_apply]
    by_cases eq : 8*m = i
    · rw [if_pos eq,if_pos,sub_self]
      exact ⟨r-1,by omega,by omega,by omega⟩
    · rw [if_neg eq,if_neg,sub_zero]
      rintro ⟨j,_,hj,e⟩
      have lo : j ≤ r-2 := by
        by_contra! hlt
        rw [show j = r-1 by omega] at e
        omega
      have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) lo
      omega

open LaurentPolynomial

private lemma bi105_tm (a : ℤ) (P : ℤ[T;T⁻¹]) (i : ℤ) :
    (T a * P).coeff i = P.coeff (i-a) := by
  conv_lhs => rw [show i = a+(i-a) by omega]
  rw [T, AddMonoidAlgebra.coeff_single_mul_add, one_mul]

private lemma bi105_one (i : ℤ) :
    (1 : ℤ[T;T⁻¹]).coeff i = if 0 = i then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero, T_apply]

private lemma bi105_four (P : ℤ[T;T⁻¹]) (i : ℤ) : (4*P).coeff i = 4*P.coeff i := by
  rw [show 4*P=P+P+P+P by ring]
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  ring

private lemma bi105_lift (P : ℤ[T;T⁻¹]) (d : ∀ i, (4:ℤ) ∣ P.coeff i) :
    ∃ Y : ℤ[T;T⁻¹], P = 4*Y := by
  let Y : ℤ[T;T⁻¹] := AddMonoidAlgebra.ofCoeff (P.coeff.mapRange (fun z => z/4) (by decide))
  refine ⟨Y,LaurentPolynomial.ext fun i => ?_⟩
  rw [bi105_four]
  change P.coeff i = 4*(P.coeff i/4)
  have := d i
  omega

-- A positive offset after a leading bit adds exactly one to the binary digit sum.
private lemma bi105_offset (r : ℕ) (x z : ℤ) (pos : 0 < x) (lt : x < 2^r)
    (w : 4*z = (((2^r+x).toNat.centralBinom:ℤ)^2)) :
    z % 16 = if (∃ j : ℕ, x = 2^j) then 4 else 0 := by
  have ep : x.toNat < 2^r := by exact_mod_cast (show (x.toNat:ℤ) < 2^r by omega)
  have split : (2^r+x).toNat = 2^r + x.toNat := by
    have e : ((2^r:ℕ):ℤ) = 2^r := by norm_cast
    omega
  rw [split] at w
  have d (k : ℕ) : 2^k ∣ (2^r+x.toNat).centralBinom ↔
      k ≤ (Nat.digits 2 x.toNat).sum + 1 := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero _),
      A115257Valuation.central_val,pattern_shift r x.toNat ep]
  have d2 := d 2
  have d3 := d 3
  norm_num at d2 d3
  have one : (∃ j : ℕ, x = 2^j) ↔ (Nat.digits 2 x.toNat).sum = 1 := by
    rw [A115257Valuation.digit_sum_eq_one_iff]
    apply exists_congr
    intro j
    have e : ((2^j:ℕ):ℤ) = 2^j := by norm_cast
    omega
  rw [one]
  have low := A115257Valuation.digit_sum_pos (by omega : 0 < x.toNat)
  generalize (2^r+x.toNat).centralBinom = y at d2 d3 w
  let b := (y:ℤ)/8
  split_ifs with h
  · have eq : (y:ℤ) = 8*b+4 := by dsimp [b]; omega
    rw [eq] at w
    have : z = 16*(b^2+b)+4 := by linarith
    omega
  · have eq : (y:ℤ) = 8*b := by dsimp [b]; omega
    rw [eq] at w
    have : z = 16*b^2 := by linarith
    omega

private lemma bi105_exact (r : ℕ) (z : ℤ) (w : 4*z = (((2^r:ℤ).toNat.centralBinom:ℤ)^2)) :
    z % 8 = 1 := by
  have e : (2^r:ℤ).toNat = 2^r := by
    rw [← show ((2^r:ℕ):ℤ) = 2^r by norm_cast, Int.toNat_natCast]
  rw [e] at w
  have h := pattern_residue (2^r) z (by positivity) w
  rwa [(A115257Valuation.digit_sum_eq_one_iff _).mpr ⟨r,rfl⟩, if_pos rfl] at h

private lemma bi105_plain (x z : ℤ) (w : 4*z = if 0 < x then (x.toNat.centralBinom:ℤ)^2 else 0) :
    z % 4 = if (∃ j : ℕ, x = 2^j) then 1 else 0 := by
  have he : (∃ j : ℕ, x = 2^j) ↔ (∃ j : ℕ, x.toNat-0 = 2^j) := by
    apply exists_congr
    intro j
    have e : ((2^j:ℕ):ℤ) = 2^j := by norm_cast
    have p : 0 < (2:ℤ)^j := by positivity
    omega
  rw [he]
  apply pattern_high
  simpa only [Nat.sub_zero,show 0 < x.toNat ↔ 0 < x by omega] using w

-- Split the exponents at the given lower cutoff.
private lemma bi105_merge (x a b : ℤ) (l r : ℕ) (le : l ≤ r)
    (ha : a = if (∃ j : ℕ, l ≤ j ∧ j < r ∧ x = 2^j) then 1 else 0)
    (hb : b = if (∃ j : ℕ, j < l ∧ x = 2^j) then 1 else 0) :
    a + b = if (x < 2^r ∧ ∃ j : ℕ, x = 2^j) then 1 else 0 := by
  rw [ha,hb]
  by_cases ex : ∃ j : ℕ, x = 2^j
  · obtain ⟨j,rfl⟩ := ex
    have inj (k : ℕ) : (2:ℤ)^j = 2^k ↔ j = k :=
      (pow_right_strictMono₀ (by decide : (1:ℤ) < 2)).injective.eq_iff
    have left : (∃ k : ℕ, l ≤ k ∧ k < r ∧ (2:ℤ)^j = 2^k) ↔ l ≤ j ∧ j < r := by
      constructor
      · rintro ⟨k,hk,hk',e⟩
        rw [(inj k).mp e]; exact ⟨hk,hk'⟩
      · exact fun h => ⟨j,h.1,h.2,rfl⟩
    have right : (∃ k : ℕ, k < l ∧ (2:ℤ)^j = 2^k) ↔ j < l := by
      constructor
      · rintro ⟨k,hk,e⟩
        exact ((inj k).mp e).symm ▸ hk
      · exact fun h => ⟨j,h,rfl⟩
    have both : (∃ k : ℕ, (2:ℤ)^j = 2^k) := ⟨j,rfl⟩
    simp only [left,right,both,and_true,pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)]
    split_ifs <;> omega
  · rw [if_neg (fun ⟨j,_,_,e⟩ => ex ⟨j,e⟩), if_neg (fun ⟨j,_,e⟩ => ex ⟨j,e⟩),
      if_neg (fun h => ex h.2), add_zero]

private lemma bi105_front (m : ℤ) (r t : ℕ) (ht : t+3 ≤ r) (eh : 16*m = 2^r)
    (Z G : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (gc : ∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0)
    (i : ℤ) :
    G.coeff i + Z.coeff (i-16*m) =
      if (0 < i ∧ ∃ j : ℕ, 16*m-i = 2^j) then 1 else 0 := by
  simp only [show 0 < i ↔ 16*m-i < 2^r by omega]
  refine bi105_merge _ _ _ (t+1) r (by omega) ?_ ?_
  · rw [gc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega
  · rw [zc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega

private lemma bi105_back (m c : ℤ) (r t : ℕ) (ht : t+3 ≤ r)
    (eh : 8*m = 2^(r-1)) (ec : c = 2^t)
    (Z H : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (hc : ∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0)
    (i : ℤ) :
    H.coeff (i-8*m) + (Z-T (-c)).coeff (i-24*m) =
      if (16*m < i ∧ ∃ j : ℕ, 24*m-i = 2^j) then 1 else 0 := by
  simp only [show 16*m < i ↔ 24*m-i < 2^(r-1) by omega]
  refine bi105_merge _ _ _ t (r-1) (by omega) ?_ ?_
  · rw [hc]
    refine if_congr (exists_congr fun j => ?_) rfl rfl
    omega
  · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,zc,T_apply]
    by_cases cut : -c = i-24*m
    · have off : ¬∃ j : ℕ, j < t ∧ 24*m-i = 2^j := by
        rintro ⟨j,hj,h⟩
        have := pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hj
        omega
      rw [if_pos (show ∃ j : ℕ, j ≤ t ∧ i-24*m = -(2^j:ℤ) from ⟨t,le_rfl,by omega⟩),
        if_pos cut, if_neg off, sub_self]
    · rw [if_neg cut, sub_zero]
      refine if_congr (exists_congr fun j => ?_) rfl rfl
      by_cases hj : j = t
      · subst j; omega
      · omega

private lemma bi105_z (c s : ℤ) (t : ℕ) (ec : c = 2^t) (sc : c ≤ s) (cs : s < 2*c)
    (Z : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (i : ℤ) :
    Z.coeff i = if (-s ≤ i ∧ ∃ j : ℕ, -i = 2^j) then 1 else 0 := by
  rw [zc]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨j,hj,e⟩
    have := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) hj
    exact ⟨by omega,j,by omega⟩
  · rintro ⟨e,j,hj⟩
    refine ⟨j,?_,by omega⟩
    by_contra! h
    have lo := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (show t+1 ≤ j by omega)
    rw [pow_succ] at lo
    omega

private lemma bi105_gap (m : ℤ) (r : ℕ) (eh : 16*m = 2^r) (eh' : 8*m = 2^(r-1))
    (x : ℤ) (lo : 8*m < x) (hi : x < 16*m) : ¬∃ j : ℕ, x = 2^j := by
  rintro ⟨j,rfl⟩
  have lj := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (eh'.symm.trans_lt lo)
  have uj := (pow_lt_pow_iff_right₀ (by decide : (1:ℤ) < 2)).mp (hi.trans_eq eh)
  omega

private lemma bi105_nonpos (x : ℤ) (hx : x ≤ 0) : ¬∃ j : ℕ, x = 2^j := by
  rintro ⟨j,rfl⟩
  exact (not_lt.mpr hx) (by positivity)

-- The intervals are separated by the dyadic points 2h, h and h/2
-- in the variable 2h-i. Only the two exact leading powers are special.
private lemma bi105_compare (m s : ℤ) (r : ℕ) (hm : 1 ≤ m)
    (eh : 16*m = 2^r) (eh' : 8*m = 2^(r-1)) (hs : 0 ≤ s) (su : s < 4*m)
    (i z p l w : ℤ)
    (zc : z = if (-s ≤ i ∧ ∃ j : ℕ, -i = 2^j) then 1 else 0)
    (pc : p = (if 0 = i then 1 else 0) + (if 0 = i-16*m then 1 else 0)
      + (if (16*m < i ∧ ∃ j : ℕ, 32*m-i = 2^j) then 1 else 0))
    (lc : l = z + (if (0 < i ∧ ∃ j : ℕ, 16*m-i = 2^j) then 1 else 0)
      + (if (16*m < i ∧ ∃ j : ℕ, 24*m-i = 2^j) then 1 else 0))
    (wc : 4*w = if -s ≤ i ∧ i < 32*m then (((32*m-i).toNat.centralBinom:ℤ)^2) else 0) :
    4 ∣ w-p ∧ (i < 8*m → i ≠ 0 → 16 ∣ w-p-4*z) ∧ (i < 24*m → 8 ∣ w-p-4*l) := by
  have eh2 : 32*m = 2^(r+1) := by rw [pow_succ]; omega
  by_cases neg : i < 0
  · have zp : p = 0 := by
      rw [pc,if_neg (by omega : 0 ≠ i),if_neg (by omega : 0 ≠ i-16*m),if_neg (fun h => (by omega : ¬16*m < i) h.1)]
      norm_num
    have zl : l = z := by
      rw [lc,if_neg (fun h => (by omega : ¬0 < i) h.1),
        if_neg (fun h => (by omega : ¬16*m < i) h.1),add_zero,add_zero]
    by_cases start : -s ≤ i
    · rw [if_pos ⟨start,by omega⟩,show 32*m-i = 2^(r+1)+(-i) by omega] at wc
      have off := bi105_offset (r+1) (-i) w (by omega) (by omega) wc
      simp only [start,true_and] at zc
      split_ifs at zc off <;> omega
    · rw [if_neg (fun h => start h.1)] at zc wc
      omega
  have zz : z = 0 := by
    rw [zc,if_neg (fun h => bi105_nonpos (-i) (by omega) h.2)]
  by_cases top : 24*m ≤ i
  · have wp : w % 4 = if (∃ j : ℕ, 32*m-i = 2^j) then 1 else 0 := by
      apply bi105_plain
      rw [wc]
      exact if_congr (by omega) rfl rfl
    simp only [show 16*m < i by omega,true_and,if_neg (by omega : 0 ≠ i),
      if_neg (by omega : 0 ≠ i-16*m), zero_add] at pc
    omega
  rw [if_pos (show -s ≤ i ∧ i < 32*m by omega)] at wc
  by_cases zero : i = 0
  · subst i
    rw [sub_zero,eh2] at wc
    have q := bi105_exact (r+1) w wc
    rw [if_pos (rfl : (0:ℤ)=0)] at pc
    simp only [if_neg (by omega : 0 ≠ 0-16*m),lt_irrefl,
      show ¬16*m < 0 by omega,false_and,if_false] at pc lc
    omega
  have pi : 0 < i := by omega
  rw [if_neg (by omega : 0 ≠ i)] at pc
  rcases lt_trichotomy i (16*m) with low | eq | high
  · have no : ¬16*m < i := by omega
    simp only [no,false_and,if_false,if_neg (by omega : 0 ≠ i-16*m),pi,true_and] at pc lc
    rw [show 32*m-i=2^r+(16*m-i) by omega] at wc
    have off := bi105_offset r (16*m-i) w (by omega) (by omega) wc
    by_cases short : i < 8*m
    · have gap := bi105_gap m r eh eh' (16*m-i) (by omega) (by omega)
      rw [if_neg gap] at lc off
      omega
    · split_ifs at lc off <;> omega
  · rw [show 32*m-i=2^r by omega] at wc
    have q := bi105_exact r w wc
    have no := bi105_nonpos (16*m-i) (by omega)
    simp only [show ¬16*m < i by omega, false_and, if_false, if_pos (by omega : 0 = i-16*m),
      no,and_false] at pc lc
    omega
  · have gap := bi105_gap m r eh eh' (32*m-i) (by omega) (by omega)
    have no := bi105_nonpos (16*m-i) (by omega)
    simp only [high,true_and,gap,no,and_false,if_false,if_neg (by omega : 0 ≠ i-16*m)] at pc lc
    rw [show 32*m-i=2^(r-1)+(24*m-i) by omega] at wc
    have off := bi105_offset (r-1) (24*m-i) w (by omega) (by omega) wc
    split_ifs at lc off <;> omega

private lemma bi105_finish (m : ℤ) (hm : 1 ≤ m) (W P L Z : ℤ[T;T⁻¹])
    (zero : L.coeff 0 = Z.coeff 0)
    (bounds : ∀ i, 4 ∣ W.coeff i - P.coeff i ∧
      (i < 8*m → i ≠ 0 → 16 ∣ W.coeff i - P.coeff i - 4*Z.coeff i) ∧
      (i < 24*m → 8 ∣ W.coeff i - P.coeff i - 4*L.coeff i)) :
    ∃ (Y : ℤ[T;T⁻¹]) (ε : ℤ), W = P+4*Y ∧
      (∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*LaurentPolynomial.C ε).coeff i) ∧
      (∀ i < 24*m, (2:ℤ) ∣ (Y-L).coeff i) := by
  obtain ⟨Y,hy⟩ := bi105_lift (W-P) (by
    intro i
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
    exact (bounds i).1)
  have eq (i : ℤ) : W.coeff i - P.coeff i = 4*Y.coeff i := by
    have e := congrArg (fun Q : ℤ[T;T⁻¹] => Q.coeff i) hy
    rwa [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,bi105_four] at e
  have two (i : ℤ) (hi : i < 24*m) : 2 ∣ Y.coeff i - L.coeff i := by
    have d := (bounds i).2.2 hi
    rw [eq] at d
    omega
  refine ⟨Y,(Y.coeff 0-Z.coeff 0)/2,by rw [← hy]; ring, ?_, ?_⟩
  · intro i hi
    simp only [two_mul,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply,LaurentPolynomial.C_apply]
    by_cases hz : i = 0
    · subst i
      have d := two 0 (by omega)
      rw [zero] at d
      rw [if_pos rfl]
      omega
    · rw [if_neg hz]
      have d := (bounds i).2.1 hi hz
      rw [eq] at d
      omega
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply]
    exact two i hi

theorem binary_y (m c s : ℤ) (r t : ℕ) (hm : 1 ≤ m) (hr : 4 ≤ r)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c)
    (Z G H W : ℤ[T;T⁻¹])
    (zc : ∀ i : ℤ, Z.coeff i = if (∃ j : ℕ, j ≤ t ∧ i = -(2^j:ℤ)) then 1 else 0)
    (gc : ∀ i : ℤ, G.coeff i = if (∃ j : ℕ, t < j ∧ j < r ∧ i = 16*m-2^j) then 1 else 0)
    (hc : ∀ i : ℤ, H.coeff i = if (∃ j : ℕ, t ≤ j ∧ j+1 < r ∧ i = 16*m-2^j) then 1 else 0)
    (wc : ∀ i : ℤ, 4*W.coeff i = if -s ≤ i ∧ i < 32*m then
      (((32*m-i).toNat.centralBinom:ℤ)^2) else 0) :
    ∃ (Y : ℤ[T;T⁻¹]) (ε : ℤ),
      W = 1 + T (16*m)*(1+G)+T (32*m)*Z + 4*Y ∧
      (∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*LaurentPolynomial.C ε).coeff i) ∧
      (∀ i < 24*m, (2:ℤ) ∣ (Y-(Z+G+T (16*m)*Z+T (8*m)*H+
        T (24*m)*(Z-T (-c)))).coeff i) := by
  have eh' : 8*m = 2^(r-1) := by
    have e : (2:ℤ)^(r-1)*2 = 2^r := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  have hs : 0 ≤ s := by
    have : 0 < (2:ℤ)^t := by positivity
    omega
  have su : s < 4*m := by
    have a := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) ht
    rw [pow_add] at a
    norm_num at a
    omega
  let P := 1 + T (16*m)*(1+G)+T (32*m)*Z
  let L := Z+G+T (16*m)*Z+T (8*m)*H+T (24*m)*(Z-T (-c))
  have pc (i : ℤ) : P.coeff i =
      (if 0 = i then 1 else 0) + (if 0 = i-16*m then 1 else 0)
      + (if (16*m < i ∧ ∃ j : ℕ, 32*m-i = 2^j) then 1 else 0) := by
    have fr := bi105_front m r t ht eh Z G zc gc (i-16*m)
    simp only [show i-16*m-16*m = i-32*m by omega, show 0 < i-16*m ↔ 16*m < i by omega,
      show 16*m-(i-16*m) = 32*m-i by omega] at fr
    simp only [P,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,bi105_tm,bi105_one]
    rw [← fr]
    ring
  have lc (i : ℤ) : L.coeff i =
      Z.coeff i + (if (0 < i ∧ ∃ j : ℕ, 16*m-i = 2^j) then 1 else 0)
      + (if (16*m < i ∧ ∃ j : ℕ, 24*m-i = 2^j) then 1 else 0) := by
    simp only [L,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,bi105_tm]
    rw [← bi105_front m r t ht eh Z G zc gc i, ← bi105_back m c r t ht eh' ec Z H zc hc i]
    ring
  have zero : L.coeff 0 = Z.coeff 0 := by
    simp only [lc,lt_irrefl,show ¬16*m < 0 by omega,false_and,if_false,add_zero]
  refine bi105_finish m hm W P L Z zero (fun i => ?_)
  exact bi105_compare m s r hm eh eh' hs su i _ _ _ _
    (bi105_z c s t ec sc cs Z zc i) (pc i) (lc i) (wc i)

open LaurentPolynomial

private lemma br105_shift (P : ℤ[X]) (k i : ℤ) :
    (T k * P.toLaurent).coeff i = if k ≤ i then P.coeff (i-k).toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [_root_.map_add,mul_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hp,hq,
      Polynomial.coeff_add]
    split <;> simp
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T,T_mul,mul_T_assoc,← LaurentPolynomial.single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,Polynomial.coeff_monomial]
    split_ifs <;> first | rfl | omega

private lemma br105_equation (h s u : ℕ) (hu : 2*u ≤ s) (a d : ℤ[X]) :
    T (-(s:ℤ)) * (X^(h+u)*d - X^(s-2*u)*a^2 + 2*a*d).toLaurent =
      T (h:ℤ)*(T ((u:ℤ)-s)*d.toLaurent) - (T (-(u:ℤ))*a.toLaurent)^2 +
      2*(T (-(u:ℤ))*a.toLaurent)*(T ((u:ℤ)-s)*d.toLaurent) := by
  have e₁ : (T (-(s:ℤ)) * T (↑(h+u:ℕ)) : ℤ[T;T⁻¹]) = T (h:ℤ)*T ((u:ℤ)-s) := by
    rw [← T_add,← T_add]
    congr 1
    omega
  have e₂ : (T (-(s:ℤ)) * T (↑(s-2*u:ℕ)) : ℤ[T;T⁻¹]) = T (-(u:ℤ))^2 := by
    rw [← T_add,T_pow]
    congr 1
    omega
  have e₃ : (T (-(s:ℤ)) : ℤ[T;T⁻¹]) = T (-(u:ℤ))*T ((u:ℤ)-s) := by
    rw [← T_add]
    congr 1
    omega
  simp only [_root_.map_add,_root_.map_sub,_root_.map_mul,Polynomial.toLaurent_X_pow,map_ofNat]
  rw [_root_.map_pow]
  linear_combination d.toLaurent * e₁ - a.toLaurent^2 * e₂ + 2*a.toLaurent*d.toLaurent * e₃

theorem offset_bridge (r h s u : ℕ) (eh : h = 2^r) (hu : 2*u ≤ s)
    (f : ℤ[X]) (hf : f.Monic) (df : f.natDegree = h+u)
    (div : f ∣ ∑ i ∈ range (2*h+s+1), Polynomial.C (((2*h+s-i).centralBinom:ℤ)^2) * X^i) :
    ∃ W A D : ℤ[T;T⁻¹],
      (∀ i : ℤ, 4*W.coeff i = if -(s:ℤ) ≤ i ∧ i < 2*(h:ℤ) then
         (((2*(h:ℤ)-i).toNat.centralBinom:ℤ)^2) else 0) ∧
      (∀ i < -(u:ℤ), A.coeff i = 0) ∧ (∀ i ≥ (h:ℤ), A.coeff i = 0) ∧
      (∀ i < (u:ℤ)-s, D.coeff i = 0) ∧
      W = T (h:ℤ)*(1+D)-A^2+2*A*(1+D) := by
  let a (j : ℕ) := (j.centralBinom:ℤ)^2
  let F := ∑ i ∈ range (2*h+s+1), Polynomial.C (a (2*h+s-i)) * X^i
  have fm : F.Monic := A115257Lift.monic_revInt a _ (by decide)
  have degree : F.natDegree = 2*h+s := A115257Lift.natDegree_revInt a _ (by decide)
  obtain ⟨g,fg⟩ := div
  change F = f*g at fg
  have hg : g.Monic := by
    have e := fm.leadingCoeff
    rw [fg,leadingCoeff_mul,hf.leadingCoeff,one_mul] at e
    exact e
  have dg : g.natDegree = h+u+(s-2*u) := by
    rw [fg,natDegree_mul hf.ne_zero hg.ne_zero] at degree
    omega
  have ph : 0 < h := by rw [eh]; positivity
  obtain ⟨W,ew,w⟩ := central_shape (2*h+s) F rfl
  have e : f*g = X^(2*(h+u)+(s-2*u)) + 4*W := by
    rw [← fg,show 2*(h+u)+(s-2*u) = 2*h+s by omega,ew]
  obtain ⟨A,C',_,da,_,shape⟩ := general_shape (h+u) (s-2*u) (by omega) f g W hf hg df dg e
  refine ⟨T (-(s:ℤ))*W.toLaurent,T (-(u:ℤ))*A.toLaurent,
    T ((u:ℤ)-s)*C'.toLaurent-1,?_,?_,?_,?_,?_⟩
  · intro i
    rw [br105_shift]
    split_ifs with h₁ h₂
    · rw [w,if_pos (by omega),show 2*h+s-(i- -(s:ℤ)).toNat = (2*(h:ℤ)-i).toNat by omega]
    · rw [w,if_neg (by omega)]
    · omega
    · simp
  · intro i hi
    rw [br105_shift,if_neg (by omega)]
  · intro i hi
    rw [br105_shift,if_pos (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]
  · intro i hi
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,br105_shift,if_neg (by omega),
      ← T_zero,T_apply,if_neg (by omega),sub_zero]
  · rw [add_sub_cancel,shape]
    exact br105_equation h s u hu A C'

namespace Offset
set_option maxHeartbeats 1000000 in
lemma modLow (m u w : ℤ) (hm : 1 ≤ m) (hu : 0 ≤ u) (uw : u ≤ w) (sw : u+w ≤ 4*m)
    (G H Z B A Y b E U δ P L : ℤ[T;T⁻¹]) (ε : ℤ)
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (dd : ∀ i < -w, (2:ℤ) ∣ δ.coeff i)
    (de : ∀ i < -u, E.coeff i = 0) (dl : ∀ i < -(4*m), L.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (y4 : ∀ i < 8*m, (4:ℤ) ∣ (Y-Z-2*LaurentPolynomial.C ε).coeff i)
    (y2 : ∀ i < 10*m, (2:ℤ) ∣ (Y-(Z+G)).coeff i)
    (eq : (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E) :
    (∀ i < 5*m, (2:ℤ) ∣ (E-b).coeff i) ∧
    (∀ i < 8*m, (2:ℤ) ∣
      (L-(LaurentPolynomial.C ε+δ*(1+b)+(b+δ)*(E-b)+b*G)).coeff i) := by
  have dU : ∀ i < 12*m, U.coeff i = 0 := by
    rw [eU]
    exact loAdd dh (loM (loMul (loT (16*m)) db) (by omega))
  have ds : ∀ i < 10*m, (P-G).coeff i = 0 := by
    rw [eP,show G+B+b*H-G = B+b*H by ring]
    exact loAdd dB (loM (loMul db dh) (by omega))
  have dP : ∀ i < 8*m, P.coeff i = 0 := by
    rw [← sub_add_cancel P G]
    exact loAdd (loM ds (by omega)) dg
  have dδ : ∀ i < -(4*m), δ.coeff i = 0 := by
    rw [eδ]
    exact loAdd (loM dz (by linarith only [hu,uw,sw])) (loM (loSq db) (by omega))
  -- These five terms vanish over the integers in both comparisons.
  let J := T (16*m)*L - U*E + U*P - δ*U^2 + T (16*m)*δ*E
  have dJ : ∀ i < 10*m, J.coeff i = 0 := by
    exact loAdd (loSub (loAdd (loSub
      (loM (loMul (loT (16*m)) dl) (by omega))
      (loM (loMul dU de) (by omega)))
      (loM (loMul dU dP) (by omega)))
      (loM (loMul dδ (loSq dU)) (by omega)))
      (loM (loMul (loMul (loT (16*m)) dδ) de) (by omega))
  have sq : ∀ i < 10*m, (2:ℤ) ∣ ((E-b)^2).coeff i := by
    have idn : (E-b)^2 = J-(Y-(Z+G))+(P-G) +
        2*(A*L+E*P-δ*U-δ*E-δ*E*U-b*E-Z) := by
      dsimp only [J]
      rw [eA,eδ] at eq ⊢
      linear_combination -eq
    rw [idn]
    apply moAdd (moAdd (moSub (moLo dJ) y2) (moLo ds))
    intro i _
    rw [c2]
    exact dvd_mul_right ..
  have dt : ∀ i < 5*m, (2:ℤ) ∣ (E-b).coeff i := by
    intro i hi
    have := ds105_square_even (E-b) i
    have := sq (2*i) (by omega)
    omega
  refine ⟨dt,?_⟩
  -- In the mixed term the bound on δ modulo two suffices, since
  -- its coefficient in the equation is doubled.
  have dc : ∀ i < 8*m, (2:ℤ) ∣
      (δ*U-E*(P-G)-U*L+δ*E*U-(E-b)*G).coeff i := by
    exact moSub (moAdd (moLo (loSub (loSub
      (loM (loMul dδ dU) (by omega))
      (loM (loMul de ds) (by omega)))
      (loM (loMul dU dl) (by omega))))
      (moM (moMul (moMul dd de) dU) (by omega)))
      (moM (moMul dt dg) (by omega))
  let N := L-(LaurentPolynomial.C ε+δ*(1+b)+(b+δ)*(E-b)+b*G)
  have dn : ∀ i < 8*m, (4:ℤ) ∣ (2*N).coeff i := by
    have idn : 2*N = (Y-Z-2*LaurentPolynomial.C ε)+(E-b)^2-J-P +
        2*(δ*U-E*(P-G)-U*L+δ*E*U-(E-b)*G) - 4*(E*L+b*G) := by
      dsimp only [N,J]
      rw [eA] at eq
      rw [eδ] at eq ⊢
      linear_combination eq
    rw [idn]
    apply moSub (moAdd (moSub (moSub (moAdd y4 (moM (moSq dt) (by omega)))
      (moLo (loM dJ (by omega)))) (moLo dP)) (mo2 dc))
    intro i _
    rw [c4]
    exact dvd_mul_right ..
  intro i hi
  change (2:ℤ) ∣ N.coeff i
  have v := dn i hi
  rw [c2] at v
  omega
end Offset

namespace Offset
set_option maxHeartbeats 2200000 in
lemma modHigh (m c : ℤ) (hm : 1 ≤ m) (_cm : c ≤ 2*m)
    (G H Z B A Y b E U δ P L : ℤ[T;T⁻¹]) (ε : ℤ)
    (hs : H^2 = T (16*m)*(G+2*B))
    (dz : ∀ i < -(2*m), Z.coeff i = 0)
    (_dg : ∀ i < 8*m, G.coeff i = 0) (dh : ∀ i < 12*m, H.coeff i = 0)
    (dg' : ∀ i < 12*m, (G-T (8*m)).coeff i = 0)
    (dB : ∀ i < 10*m, B.coeff i = 0) (db : ∀ i < -(2*m), b.coeff i = 0)
    (eA : A = 1+U+2*E) (eU : U = H+T (16*m)*b)
    (eP : P = G+B+b*H) (eδ : δ = Z+b^2)
    (y2 : ∀ i < 24*m, (2:ℤ) ∣ (Y-(Z+G+T (16*m)*Z+T (8*m)*H+
        T (24*m)*(Z-T (-c)))).coeff i)
    (eq : (T (16*m)+2*A)*L = Y+E^2+U*E-A*P+δ*A*(1+U)-T (16*m)*δ*E)
    (ll : ∀ i < 8*m, (2:ℤ) ∣
      (L-(LaurentPolynomial.C ε+δ*(1+b)+(b+δ)*(E-b)+b*G)).coeff i) :
    let R := E-b+b*H
    ∀ i < 24*m, (2:ℤ) ∣
      (R^2+H*R+(1+H)*B+LaurentPolynomial.C ε*T (16*m)+T (24*m-c)).coeff i := by
  let p : ℤ[T;T⁻¹] := T (16*m)
  let q : ℤ[T;T⁻¹] := T (8*m)
  let t : ℤ[T;T⁻¹] := T (-c)
  let e : ℤ[T;T⁻¹] := LaurentPolynomial.C ε
  let dY := Y-(Z+G+p*Z+q*H+p*q*(Z-t))
  let dL := L-(e+δ*(1+b)+(b+δ)*(E-b)+b*G)
  -- These four products already vanish below degree 24m over the integers.
  let tail := p*b*B+p*b^2*H-δ*p^2*b^2+(H-p*Z)*(G-q)
  -- The rest of the cancellation is modulo two. V gives the exact quotient.
  let V := A*L+(1+H)*B + p*(e+q*t)-Z*(1+p*q) + p*δ*(E-b)
      + (2*b*p+E)*(G+B) - H*δ*(1+b*p) - E*δ*(1+U)
      + E*b*(2*H-1) - H*b^2 - p*B*Z
  have pq : T (24*m) = p*q := by
    dsimp only [p,q]
    rw [← T_add]
    congr 1
    omega
  have y : ∀ i < 24*m, (2:ℤ) ∣ dY.coeff i := by
    rw [pq] at y2
    exact y2
  have l : ∀ i < 24*m, (2:ℤ) ∣ (dL*p).coeff i :=
    moM (moMul ll (loT (16*m))) (by omega)
  have dδ : ∀ i < -(4*m), δ.coeff i = 0 := by
    rw [eδ]
    exact loAdd (loM dz (by omega)) (loM (loSq db) (by omega))
  have dp := loT (16*m)
  have high : ∀ i < 24*m, tail.coeff i = 0 := by
    have low : ∀ i < 12*m, (H-p*Z).coeff i = 0 :=
      loSub dh (loM (loMul dp dz) (by omega))
    exact loAdd (loSub (loAdd (loM (loMul (loMul dp db) dB) (by omega))
      (loM (loMul (loMul dp (loSq db)) dh) (by omega)))
      (loM (loMul (loMul dδ (loSq dp)) (loSq db)) (by omega)))
      (loM (loMul low dg') (by omega))
  intro R
  have id : R^2+H*R+(1+H)*B+LaurentPolynomial.C ε*T (16*m)+T (24*m-c) =
      dL*p-dY+tail+2*V := by
    rw [T_sub,pq]
    dsimp only [R,dL,dY,tail,V,p,q,e,t]
    subst A P δ U
    linear_combination -eq + (2*b-Z)*hs
  rw [id]
  refine moAdd (moAdd (moSub l y) (moLo high)) ?_
  intro i _
  rw [c2]
  exact dvd_mul_right ..
end Offset

namespace Offset
set_option maxHeartbeats 1300000 in
theorem aligned (m c s u : ℤ) (r t : ℕ) (hm : 1 ≤ m) (hr : 4 ≤ r)
    (ht : t+3 ≤ r) (eh : 16*m = 2^r) (ec : c = 2^t)
    (sc : c ≤ s) (cs : s < 2*c) (cm : c ≤ 2*m) (dvd : c ∣ 2*m)
    (hu : 0 ≤ u) (us : 2*u ≤ s)
    (W A D : ℤ[T;T⁻¹])
    (wc : ∀ i : ℤ, 4*W.coeff i = if -s ≤ i ∧ i < 32*m then
      (((32*m-i).toNat.centralBinom:ℤ)^2) else 0)
    (da : ∀ i < -u, A.coeff i = 0)
    (dd : ∀ i < u-s, D.coeff i = 0)
    (we : W = T (16*m)*(1+D)-A^2+2*A*(1+D)) : False := by
  obtain ⟨Z,G,H,B,zc,gc,hc,hs,dz,dg,dg',dh,hh,_,dB,cb,sH,sB⟩ :=
    dyadic_data m c r t hm hr ht eh ec
  obtain ⟨Y,ε,form,y4,y2⟩ := binary_y m c s r t hm hr ht eh ec sc cs Z G H W zc gc hc wc
  have eq : (A-1)^2 + T (16*m)*(G+T (16*m)*Z-D)+4*Y = 2*(A*D) := by
    rw [show 32*m=16*m+16*m by ring,T_add] at form
    linear_combination we-form
  let w := s-u
  have uw : u ≤ w := by dsimp [w];omega
  have sw : u+w ≤ 4*m := by dsimp [w];omega
  have dz' := loM dz (show -(2*m) ≤ -c by omega)
  obtain ⟨b,E,V,db,dδ,de,dv,eA,eD⟩ := liftedShape m u w hm hu uw sw G H Z B A D Y
    hs dz' dg dh da (by rw [show -w = u-s by dsimp [w];ring];exact dd) eq
  let U := H+T (16*m)*b
  let δ := Z+b^2
  let P := G+B+b*H
  rw [eD] at eq
  obtain ⟨L,dl,el⟩ := secondShape m w hm (by omega) G H Z B A Y b E U δ P V
    hs dz' dg dh dB db dv eA rfl rfl rfl eq
  have y2' : ∀ i < 10*m, (2:ℤ) ∣ (Y-(Z+G)).coeff i := by
    have d1 := loMul (loT (16*m)) dz'
    have d2 := loMul (loT (8*m)) dh
    have d3 := loMul (loT (24*m)) (loSub dz (loT (-c)))
    have d4 := loAdd (loAdd (loM d1 (show 10*m ≤ _ by omega))
      (loM d2 (by omega))) (loM d3 (by omega))
    have z := moAdd (moM y2 (show 10*m ≤ 24*m by omega)) (moLo d4)
    convert z using 2
    ring
  obtain ⟨dr,ll⟩ := modLow m u w hm hu uw sw G H Z B A Y b E U δ P L ε dz'
    dg dh dB db dδ de dl eA rfl rfl rfl y4 y2' el
  have high := modHigh m c hm cm G H Z B A Y b E U δ P L ε hs dz' dg dh dg' dB
    db eA rfl rfl rfl y2 el ll
  exact dyadic_descent m c t hm ec cm dvd H B (E-b+b*H) ε dh hh dB cb sH sB
    (moAdd (moM dr (by omega)) (moLo (loM (loMul db dh) (by omega)))) high
end Offset

theorem offset_exclusion (r h s : ℕ) (hr : 4 ≤ r) (eh : h = 2^r) (sp : 0 < s) (sh : 4*s < h)
    (f : ℤ[X]) (hf : f.Monic) (lb : h ≤ f.natDegree) (ub : 2*f.natDegree ≤ 2*h+s) :
    ¬ f ∣ ∑ i ∈ range (2*h+s+1), Polynomial.C (((2*h+s-i).centralBinom:ℤ)^2) * X^i := by
  intro div
  let u := f.natDegree-h
  have hu : 2*u ≤ s := by dsimp [u];omega
  obtain ⟨W,A,D,wc,da,_,dd,we⟩ := offset_bridge r h s u eh hu f hf (by dsimp [u];omega) div
  let t := Nat.log 2 s
  let c := 2^t
  let m := h/16
  have sc : c ≤ s := Nat.pow_log_le_self _ sp.ne'
  have cs : s < 2*c := by
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
    rw [pow_succ'] at h
    exact h
  have ht : t+3 ≤ r := by
    by_contra! htr
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) (show r ≤ t+2 by omega)
    rw [pow_add,←eh] at p
    dsimp [c] at sc
    omega
  have dm : 16 ∣ h := by rw [eh]; exact pow_dvd_pow 2 hr
  have em : h = 16*m := by dsimp [m];omega
  have pm : 1 ≤ m := by omega
  have pm' : 2*m = 2^(r-3) := by
    have d : h = 2^(r-3)*2^3 := by rw [←pow_add,Nat.sub_add_cancel (by omega : 3 ≤ r),eh]
    omega
  have dvd : c ∣ 2*m := by rw [pm']; exact pow_dvd_pow 2 (show t ≤ r-3 by omega)
  have cm := Nat.le_of_dvd (show 0 < 2*m by omega) dvd
  have hi : (h:ℤ) = 16*(m:ℤ) := by exact_mod_cast em
  rw [hi,show 2*(16*(m:ℤ)) = 32*m by ring] at wc
  rw [hi] at we
  exact Offset.aligned m c s u r t (by omega) hr ht
    (by rw [←hi,eh];simp) (by simp [c]) (by omega) (by omega) (by omega)
    (by exact_mod_cast dvd) (by omega) (by omega) W A D wc da dd we

/-- Beyond the excluded interval with the binary pivot still below d. -/
def H1 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 2^r ≤ 4*s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → 2^r ≤ d → s < d →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j)) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), Polynomial.C (((n-i).centralBinom:ZMod p)^2) * X^i

/-- Offsets at least the candidate degree. -/
def H2 : Prop :=
  ∀ n d r s : ℕ, 1024 ≤ n → n = 2^(r+1)+s → 2^r ≤ 4*s → s < 2^(r+1) →
    Even d → 4 ≤ d → d ≤ n/2 → 2^r ≤ d → d ≤ s →
    ∀ A : ℤ[X], A.natDegree < d →
    (∀ i : ℕ, 2*i+n < 3*d → (¬ 2 ∣ A.coeff i ↔ ∃ j : ℕ, d-i = 2^j)) →
    let f := X^d + 2*A
    (∀ i < d, (f.coeff i).natAbs < d.choose i * 16^(d-i)) →
    0 < f.coeff 0 → f.coeff 0 ∣ (n.centralBinom:ℤ)^2 →
    ∀ D : (ZMod 16)[X], D.natDegree < n-d →
    (∀ i < n, (((n-i).centralBinom^2 / 4 : ℕ) : ZMod 16) =
      (X^d*D-X^(n-2*d)*(A.map (Int.castRingHom (ZMod 16)))^2 +
        2*(A.map (Int.castRingHom (ZMod 16)))*D).coeff i) →
    ∃ p : ℕ, p.Prime ∧ ¬ f.map (Int.castRingHom (ZMod p)) ∣
      ∑ i ∈ range (n+1), Polynomial.C (((n-i).centralBinom:ZMod p)^2) * X^i


theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1.H2 := by
  intro small large n d r s hn en pos cap even hd size ge A da piv f box pc c D dD red
  by_cases le : 2^r ≤ 4*s
  · rcases lt_or_ge s d with lt|upper
    · exact small n d r s hn en le cap even hd size ge lt A da piv box pc c D dD red
    · exact large n d r s hn en le cap even hd size ge upper A da piv box pc c D dD red
  have hr : 4 ≤ r := by
    by_contra! h
    interval_cases r <;> norm_num at en cap <;> omega
  rw [pow_succ'] at en
  let F := ∑ i ∈ range (n+1), Polynomial.C (((n-i).centralBinom:ℤ)^2) * X^i
  obtain ⟨hf,df⟩ := degree_candidate d A da
  change f.Monic at hf
  change f.natDegree = d at df
  have nd : ¬ f ∣ F := by
    dsimp only [F]
    rw [en]
    exact offset_exclusion r _ s hr rfl (by omega) (by omega) f hf (by omega) (by omega)
  obtain ⟨p,hp,no⟩ := missing_prime f F hf nd
  refine ⟨p,hp,?_⟩
  simpa [F,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_pow] using no

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H2_R2_H2_R1_H2_R1
