import OMAReductions.R_oeis_a225759_R2
import Mathlib

-- Credit: @jdehorty
-- Source: https://oeis.org/A225759
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/295738
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264644
-- Number Rosettes, https://doi.org/10.5281/zenodo.24490947

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/381263
-- Source: https://mathoverflow.net/a/507674

/-!
Young A225759. This proves the first clause for every n and x < 5.
It also proves the decimal test for both signs when x < 5.

The first clause also appears in the split by @Lelbry.
The orbit and certificate lemmas in
YoungReturn and the indicated portions of YoungHarmonics adapt the work
of @para1lel in PR 295738, crediting @Aranduil and M. Alekseyev.
The certificate has been regenerated, repacked and checked in blocks.
No conjecture or lemma from the unmerged reduction is imported.

Subtract the opposite orbit and translate both sets by a difference
of independent uniform shifts. Group frequencies by common divisor
before applying Parseval and Cauchy. The resulting discrepancy estimate
forces the centered index. Three different primes cost too much in
the totient, and projection excludes repetition. The last pair uses
the sign argument of the reduction and the decimal return modulo 4.
-/

namespace YoungReturn
open OMA.S_oeis_a225759
-- Binary division and first return adapted from @Aranduil,
-- https://github.com/lefttosolve2/open-math-agents/pull/264644
-- See also M. Alekseyev, https://mathoverflow.net/a/507674.
theorem oddPart_one : (1 / 2 ^ (1 : ℕ).factorization 2) = 1 := by simp

theorem oddPart_double (a : ℕ) : ((2 * a) / 2 ^ ((2 * a) : ℕ).factorization 2) = (a / 2 ^ (a : ℕ).factorization 2) := by
  by_cases ha : a = 0
  · simp [ha]
  simp only [Nat.factorization_mul (by decide : 2 ≠ 0) ha,
    Finsupp.add_apply, Nat.prime_two.factorization_self, pow_add, pow_one]
  exact Nat.mul_div_mul_left _ _ (by decide : 0 < 2)

theorem oddPart_odd {a : ℕ} (h : Odd a) : (a / 2 ^ (a : ℕ).factorization 2) = a := by
  have ha : ¬2 ∣ a := by obtain ⟨k, hk⟩ := h; omega
  simp [Nat.factorization_eq_zero_of_not_dvd ha]

variable {n : ℕ}

theorem rzero (hn : 1 < n) : (2 ^ 0 % n) = 1 := by
  simp [Nat.mod_eq_of_lt hn]

theorem next_rem (n k : ℕ) :
    (2 ^ (k+1) % n) = (2 * (2 ^ k % n)) % n := by
  simp only [pow_succ', Nat.mul_mod_mod]

theorem small {k} (h : 2 * (2 ^ k % n) < n) :
    (((2 ^ (k+1) % n)) / 2 ^ (((2 ^ (k+1) % n)) : ℕ).factorization 2) = (((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2) := by
  rw [next_rem, Nat.mod_eq_of_lt h, oddPart_double]

theorem large (hn : 1 < n) (ho : Odd n) {k} (h : ¬ 2 * (2 ^ k % n) < n) :
    (((2 ^ (k+1) % n)) / 2 ^ (((2 ^ (k+1) % n)) : ℕ).factorization 2) = (2 ^ (k+1) % n) ∧
    (((2 ^ (k+1) % n) + n) / 2 ^ (((2 ^ (k+1) % n) + n) : ℕ).factorization 2) = (((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2) := by
  have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
  have he : (2 ^ (k+1) % n) + n = 2 * (2 ^ k % n) := by
    rw [next_rem, Nat.mod_eq_sub_mod (by omega : 2 * (2 ^ k % n) ≥ n),
      Nat.mod_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n)]
    omega
  refine ⟨oddPart_odd ?_, by rw [he, oddPart_double]⟩
  obtain ⟨v, hv⟩ := ho
  exact ⟨(2 ^ k % n) - v - 1, by omega⟩

lemma digits_aux (a d : ℕ) (hd : d < 2) :
    (Nat.digits 2 (2*a+d)).sum = (Nat.digits 2 a).sum + d := by
  by_cases hh : 2*a+d = 0
  · have ha : a = 0 := by omega
    have hd' : d = 0 := by omega
    simp [ha,hd']
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hh, List.sum_cons,
    show (2*a+d)%2 = d by omega, show (2*a+d)/2 = a by omega, add_comm]

lemma quotient (hn : 1 < n) (k : ℕ) :
    2 ^ (k+1) / n = 2 * (2^k / n) + if 2 * (2 ^ k % n) < n then 0 else 1 := by
  have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
  have he : (2 ^ k % n) + n * (2^k / n) = 2 ^ k := Nat.mod_add_div _ _
  conv_lhs => rw [pow_succ', ← he, mul_add, mul_left_comm 2 n, Nat.add_mul_div_left _ _ (by omega : 0 < n)]
  by_cases h : 2 * (2 ^ k % n) < n
  · rw [if_pos h, Nat.div_eq_of_lt h, zero_add, add_zero]
  · have hd : 2 * (2 ^ k % n) / n = 1 := by
      rw [Nat.div_eq_sub_div (by omega : 0 < n) (by omega : n ≤ 2 * (2 ^ k % n)),
        Nat.div_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n)]
    rw [if_neg h, hd, add_comm]

lemma ones_step (hn : 1 < n) (k : ℕ) :
    (Nat.digits 2 (2^(k+1) / n)).sum = if 2 * (2 ^ k % n) < n then (Nat.digits 2 (2^k / n)).sum else (Nat.digits 2 (2^k / n)).sum + 1 := by
  rw [quotient hn, digits_aux _ _ (by split <;> decide)]
  split <;> simp

theorem travel (hn : 1 < n) (ho : Odd n) (k : ℕ) :
    (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[(Nat.digits 2 (2^k / n)).sum] ((((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2)) = 1 := by
  induction k with
  | zero => simp [Nat.div_eq_of_lt hn, Nat.mod_eq_of_lt hn]
  | succ k ih =>
    rw [ones_step hn]
    split
    · rename_i h
      rw [small h, ih]
    · rename_i h
      obtain ⟨h₁,h₂⟩ := large hn ho h
      rw [h₁, Function.iterate_succ_apply, h₂, ih]

theorem earlier (hn : 1 < n) (ho : Odd n) (k t : ℕ)
    (ht : t < (Nat.digits 2 (2^k / n)).sum) (hh : (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[t] ((((2 ^ k % n)) / 2 ^ (((2 ^ k % n)) : ℕ).factorization 2)) = 1) :
    ∃ j, 0 < j ∧ j ≤ k ∧ (2 ^ j % n) = 1 := by
  induction k generalizing t with
  | zero => simp [Nat.div_eq_of_lt hn] at ht
  | succ k ih =>
    rw [ones_step hn] at ht
    split at ht
    · rename_i h
      rw [small h] at hh
      obtain ⟨j,hj,hk,he⟩ := ih t ht hh
      exact ⟨j,hj,by omega,he⟩
    · rename_i h
      obtain ⟨h₁,h₂⟩ := large hn ho h
      rw [h₁] at hh
      cases t with
      | zero => exact ⟨k+1,by omega,le_rfl,hh⟩
      | succ t =>
        rw [Function.iterate_succ_apply,h₂] at hh
        obtain ⟨j,hj,hk,he⟩ := ih t (by omega) hh
        exact ⟨j,hj,by omega,he⟩

theorem final_carry (k : ℕ) (h : (2 ^ (k+1) % n) = 1) : ¬ 2 * (2 ^ k % n) < n := by
  intro hl
  rw [next_rem, Nat.mod_eq_of_lt hl] at h
  omega

theorem ord_iff (hn : 1 < n) (k : ℕ) :
    orderOf (2 : ZMod n) ∣ k ↔ (2 ^ k % n) = 1 := by
  rw [orderOf_dvd_iff_pow_eq_one]
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2), ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  change 2 ^ k % n = 1 % n ↔ _
  rw [Nat.mod_eq_of_lt hn]

theorem cycle_eq (hn : 1 < n) (ho : Odd n) :
    (sInf {k : ℕ | 0 < k ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[k] 1 = 1}) = (Nat.digits 2 (2^(orderOf (2 : ZMod n)) / n)).sum := by
  have hp : 0 < orderOf (2 : ZMod n) := by
    have hh := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
    have h := (ord_iff hn n.totient).mpr (Eq.trans hh (Nat.mod_eq_of_lt hn))
    exact Nat.pos_of_dvd_of_pos h (Nat.totient_pos.mpr (by omega))
  generalize he : orderOf (2 : ZMod n) = r at *
  cases r with
  | zero => omega
  | succ k =>
    have hh := (ord_iff hn (k+1)).mp (by rw [he])
    have hc := final_carry k hh
    rw [ones_step hn, if_neg hc]
    have ht := travel hn ho (k + 1)
    rw [ones_step hn, if_neg hc, hh, oddPart_one] at ht
    let s := {t : ℕ | 0 < t ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[t] 1 = 1}
    have hs : (Nat.digits 2 (2^k / n)).sum + 1 ∈ s := ⟨by omega, ht⟩
    refine le_antisymm (Nat.sInf_le hs) ?_
    have hm : sInf s ∈ s := Nat.sInf_mem ⟨_,hs⟩
    change 0 < sInf s ∧ (fun t : ℕ => (t+n) / 2^(t+n).factorization 2)^[sInf s] 1 = 1 at hm
    by_contra! hlow
    have hstep := (large hn ho hc).2
    rw [hh] at hstep
    generalize hy : sInf s = y at hm hlow
    cases y with
    | zero => omega
    | succ y =>
      have hit := hm.2
      rw [Function.iterate_succ_apply, hstep] at hit
      obtain ⟨j,hj,hk,hj'⟩ := earlier hn ho k y (by omega) hit
      have hd := (ord_iff hn j).mpr hj'
      rw [he] at hd
      have := Nat.le_of_dvd hj hd
      omega

open Finset

lemma sum_rem (hn : 1 < n) (k : ℕ) :
    (Nat.digits 2 (2^k / n)).sum * n + (2 ^ k % n) = 1 + ∑ i ∈ range k, (2 ^ i % n) := by
  induction k with
  | zero => simp [Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]
  | succ k ih =>
    have hlt : (2 ^ k % n) < n := Nat.mod_lt _ (by omega)
    rw [sum_range_succ, ones_step hn, next_rem]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]
      omega
    · rename_i h
      rw [Nat.mod_eq_sub_mod (by omega : 2 * (2 ^ k % n) ≥ n),
        Nat.mod_eq_of_lt (by omega : 2 * (2 ^ k % n) - n < n), Nat.add_mul, one_mul]
      omega

lemma sum_one (hn : 1 < n) {k : ℕ} (he : (2 ^ k % n) = 1) :
    (∑ i ∈ range k, (2 ^ i % n)) = (Nat.digits 2 (2^k / n)).sum * n := by
  have hh := sum_rem hn k
  omega

private noncomputable def r (n : ℕ) := orderOf (2 : ZMod n)

private lemma ord_dvd (ho : Odd n) : r n ∣ n.totient := by
  have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  exact h

private lemma ord_pos (hn : 1 < n) (ho : Odd n) : 0 < r n :=
  Nat.pos_of_dvd_of_pos (ord_dvd ho) (Nat.totient_pos.mpr (by omega))

private lemma ret (hn : 1 < n) : 2^(r n) % n = 1 := (ord_iff hn _).mp dvd_rfl

theorem cyc_digits (hn : 1 < n) (ho : Odd n) :
    cyc n = (Nat.digits 2 (2^(r n)/n)).sum := by
  classical
  have t : step n = fun b => (b+n) / 2^(b+n).factorization 2 := by
    funext b; simp only [step,oddPart,add_comm]
  change cyc n = (Nat.digits 2 (2^(orderOf (2:ZMod n))/n)).sum
  rw [← cycle_eq hn ho,← t]
  unfold cyc
  split
  next h =>
    apply Nat.find_eq_iff h |>.mpr
    exact ⟨Nat.sInf_mem h,fun j hj hm => hj.not_ge (Nat.sInf_le hm)⟩
  next h =>
    have e : {k : ℕ | 0 < k ∧ (step n)^[k] 1 = 1} = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [e,Nat.sInf_empty]

theorem mean (hn : 1 < n) (ho : Odd n) :
    (∑ i ∈ range (r n), 2^i % n) = cyc n * n := by
  rw [cyc_digits hn ho,sum_one hn (ret hn)]

private lemma odd10 (co : n.Coprime 10) : Odd n :=
  Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 10) co.symm)

-- Sum adjacent base-2^w digits in parallel. The mask is the geometric
-- sum with low w bits set in each pair, computed with just one division.
private def stripe (w h : ℕ) := (2^(2*w*h)-1)/(2^w+1)
private def mergeDigits (w h x : ℕ) :=
  (x &&& stripe w h) + ((x / 2^w) &&& stripe w h)

private lemma stripe_step (w : ℕ) : (2^w+1)*(2^w-1)+1 = 2^(2*w) := by
  have h := Nat.sub_add_cancel (Nat.two_pow_pos w)
  rw [mul_comm 2 w,pow_mul]
  nlinarith only [h,congrArg (2^w*·) h]

private lemma stripe_mul (w h : ℕ) : (2^w+1)*stripe w h + 1 = 2^(2*w*h) := by
  have dv : 2^w+1 ∣ 2^(2*w*h)-1 := by
    rw [pow_mul]
    exact dvd_trans (show 2^w+1 ∣ 2^(2*w)-1 from ⟨2^w-1,by have := stripe_step w;omega⟩)
      (Nat.sub_dvd_pow_sub_pow (2^(2*w)) 1 h |>.trans (by rw [one_pow]))
  rw [stripe,Nat.mul_div_cancel' dv,Nat.sub_add_cancel (Nat.two_pow_pos _)]

private lemma stripe_succ (w h : ℕ) :
    stripe w (h+1) = 2^w-1 + 2^(2*w)*stripe w h := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^w+1)
  apply Nat.add_right_cancel (m:=1)
  rw [stripe_mul,Nat.mul_succ (2*w),pow_add,← stripe_mul w h]
  linarith only [stripe_step w]

private lemma stripe_lo (w h : ℕ) : stripe w (h+1) % 2^(2*w) = 2^w-1 := by
  rw [stripe_succ,Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt ((Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega)))

private lemma stripe_hi (w h : ℕ) : stripe w (h+1) / 2^(2*w) = stripe w h := by
  rw [stripe_succ,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt ((Nat.sub_lt (Nat.two_pow_pos _) (by decide)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))),zero_add]

private lemma split_and (x w h : ℕ) :
    x &&& stripe w (h+1) = x%2^w + 2^(2*w)*(x/2^(2*w) &&& stripe w h) := by
  have a := Nat.mod_add_div (x &&& stripe w (h+1)) (2^(2*w))
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow,stripe_lo,stripe_hi,
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show w≤2*w by omega))] at a
  exact a.symm

private lemma merge_succ (x w h : ℕ) : mergeDigits w (h+1) x =
    x%2^w + x/2^w%2^w + 2^(2*w)*mergeDigits w h (x/2^(2*w)) := by
  unfold mergeDigits
  rw [split_and,split_and,Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,
    mul_comm (2^w) (2^(2*w))];ring

private lemma digit_head (b x : ℕ) (hb : 1 < b) :
    (Nat.digits b x).sum = x%b + (Nat.digits b (x/b)).sum := by
  by_cases hx : x=0
  · simp [hx]
  have nz : x%b ≠ 0 ∨ x/b ≠ 0 := by
    by_contra! h;have a := Nat.mod_add_div x b;rw [h.1,h.2,mul_zero] at a;omega
  have t := Nat.digits_add b hb (x%b) (x/b) (Nat.mod_lt _ (by omega)) nz
  rw [Nat.mod_add_div] at t;rw [t,List.sum_cons]

private lemma head_lt (w x : ℕ) : x%2^w + x/2^w%2^w < 2^(2*w) := by
  rw [mul_comm 2 w,pow_mul]
  have a := Nat.mod_lt x (Nat.two_pow_pos w)
  have b := Nat.mod_lt (x/2^w) (Nat.two_pow_pos w)
  nlinarith

private lemma merge_correct (w h : ℕ) (hw : 0<w) (x : ℕ) (hx : x < 2^(2*w*h)) :
    mergeDigits w h x < 2^(2*w*h) ∧
    (Nat.digits (2^(2*w)) (mergeDigits w h x)).sum = (Nat.digits (2^w) x).sum := by
  induction h generalizing x with
  | zero =>
    simp only [mul_zero,pow_zero] at hx
    simp [mergeDigits,show x=0 by omega]
  | succ h ih =>
    rw [Nat.mul_succ (2*w),pow_add,mul_comm (2^(2*w*h))] at hx ⊢
    obtain ⟨a,b⟩ := ih (x/2^(2*w)) ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [mul_comm];exact hx))
    have l := head_lt w x
    rw [merge_succ]
    constructor
    · have t := Nat.mul_le_mul_left (2^(2*w)) (Nat.succ_le_of_lt a)
      rw [Nat.mul_succ] at t;omega
    · have pos := Nat.one_lt_pow hw.ne' (by decide : 1<2)
      rw [digit_head _ _ (Nat.one_lt_pow (by omega) (by decide)), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt l,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt l,zero_add,b,
        digit_head _ x pos,digit_head _ (x/2^w) pos,Nat.div_div_eq_div_mul,← pow_add,← two_mul,add_assoc]

private def ones (t x : ℕ) : ℕ :=
  let d := t/32+1
  let a := mergeDigits 1 (16*d) x
  let b := mergeDigits 2 (8*d) a
  let c := mergeDigits 4 (4*d) b
  let e := mergeDigits 8 (2*d) c
  mergeDigits 16 d e % (2^32-1)

private lemma count_packed (t x : ℕ) (hx : x ≤ 2^t) (hs : (Nat.digits 2 x).sum < 2^32-1) :
    ones t x = (Nat.digits 2 x).sum := by
  let d := t/32+1
  have l : x < 2^(32*d) := hx.trans_lt (Nat.pow_lt_pow_right (by decide) (by unfold d;omega))
  have a := merge_correct 1 (16*d) (by decide) x (by rw [← mul_assoc];exact l)
  rw [← mul_assoc] at a
  have b := merge_correct 2 (8*d) (by decide) _ (by rw [← mul_assoc];exact a.1)
  rw [← mul_assoc] at b
  have c := merge_correct 4 (4*d) (by decide) _ (by rw [← mul_assoc];exact b.1)
  rw [← mul_assoc] at c
  have e := merge_correct 8 (2*d) (by decide) _ (by rw [← mul_assoc];exact c.1)
  rw [← mul_assoc] at e
  have f := merge_correct 16 d (by decide) _ e.1
  have v := f.2.trans (e.2.trans (c.2.trans (b.2.trans a.2)))
  have y := Nat.modEq_digits_sum (2^32-1) (2^32) (by decide +kernel)
    (mergeDigits 16 d (mergeDigits 8 (2*d) (mergeDigits 4 (4*d)
      (mergeDigits 2 (8*d) (mergeDigits 1 (16*d) x)))))
  exact Eq.trans y ((congrArg (fun z : ℕ => z%(2^32-1)) v).trans (Nat.mod_eq_of_lt hs))

private lemma ones_ret (hn : 1 < n) {t : ℕ} (ht : t < 2^20) (h : 2^t%n = 1) :
    ones t (2^t/n) = (Nat.digits 2 (2^t/n)).sum := by
  apply count_packed _ _ (Nat.div_le_self _ _)
  have l : (Nat.digits 2 (2^t/n)).sum ≤ t := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < n)
    rw [← sum_one hn h]
    exact (sum_le_card_nsmul _ _ n (fun i _ => (Nat.mod_lt _ (by omega : 0<n)).le)).trans_eq
      (by rw [card_range,smul_eq_mul])
  omega


private lemma return_multiple {n t : ℕ} (hn : 1<n) (ho : Odd n) (h : 2^t%n=1) :
    ∃ j : ℕ, (Nat.digits 2 (2^t/n)).sum = j*cyc n := by
  obtain ⟨j, hj⟩ : r n ∣ t := (ord_iff hn t).mpr h
  refine ⟨j, Nat.eq_of_mul_eq_mul_right (by omega : 0 < n) ?_⟩
  rw [← sum_one hn h, mul_assoc, ← mean hn ho, hj]
  clear hj h
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, add_comm (r n * j), sum_range_add, Nat.succ_mul,
      add_comm (j * _), ← ih]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [pow_add, Nat.mul_mod, ret hn, one_mul, Nat.mod_mod]

private lemma excludes_hit {n t : ℕ} (hn : 1<n) (ho : Odd n) (ub : n+1 < 2^20)
    (h : 2^t%n=1) (v : (16*(Nat.digits 2 (2^t/n)).sum)%(n-1) ≠ 0)
    (u : 10^(n-1)%n ≠ 1 ∨ ((2^20*(Nat.digits 2 (2^t/n)).sum)%(n-1) ≠ 0 ∧
      (2^20*(Nat.digits 2 (2^t/n)).sum)%(n+1) ≠ 0)) :
    (∀ x : ℕ, x<5 → n-1 ≠ 2^x*cyc n) ∧
    (orderOf (10:ZMod n) ∣ n-1 → ∀ x : ℕ, n-1 ≠ 2^x*cyc n ∧ n+1 ≠ 2^x*cyc n) := by
  obtain ⟨j, hj⟩ := return_multiple hn ho h
  have exclude {m x b : ℕ} (hx : x ≤ b)
      (hv : (2^b * (Nat.digits 2 (2^t/n)).sum) % m ≠ 0) : m ≠ 2^x * cyc n := by
    intro he
    apply hv
    apply Nat.mod_eq_zero_of_dvd
    rw [he, hj]
    exact mul_dvd_mul (pow_dvd_pow 2 hx) (Nat.dvd_mul_left _ _)
  refine ⟨fun x hx => exclude (b := 4) (by omega) v, ?_⟩
  intro hd x
  have ht := orderOf_dvd_iff_pow_eq_one.mp hd
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 10), ← Nat.cast_pow,
    ← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff] at ht
  change 10^(n-1) % n = 1 % n at ht
  rw [Nat.mod_eq_of_lt hn] at ht
  obtain ⟨hu, hw⟩ := u.resolve_left (not_not.mpr ht)
  have bound {m : ℕ} (hm : 0 < m) (hlt : m < 2^20)
      (hv : (2^20 * (Nat.digits 2 (2^t/n)).sum) % m ≠ 0) : m ≠ 2^x * cyc n := by
    intro he
    have hpow := Nat.le_of_dvd hm (show 2^x ∣ m by rw [he]; exact dvd_mul_right _ _)
    have hx := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans_lt hlt)
    exact exclude hx.le hv he
  exact ⟨bound (by omega) (by omega) hu, bound (by omega) ub hw⟩
-- The product of the primes through 1024. Only the coverage property below is needed.
private def primecert_product : ℕ :=
  20832554441869718052627855920402874457268652856889007473404900784018145718728624430191587286316088572148631389379309284743016940885980871887083026597753881317772605885038331625282052311121306792193540483321703645630071776168885357126715023250865563442766366180331200980711247645589424056809053468323906745795726223468483433625259000887411959197323973613488345031913058775358684690576146066276875058596100236112260054944287636530

set_option maxRecDepth 4096 in
private lemma primecert_covered : ∀ m : ℕ, m < 1024 → 2 ≤ m → m.gcd primecert_product ≠ 1 := by
  decide +kernel

private def smallPrime (n : ℕ) : Bool :=
  if n < 1024 then decide n.Prime else decide (n.gcd primecert_product = 1)

private lemma smallPrime_sound {n : ℕ} (hn : 1<n) (ub : n < 2^20) (h : smallPrime n = true) :
    n.Prime := by
  unfold smallPrime at h
  split at h
  · exact of_decide_eq_true h
  · have cop : n.Coprime primecert_product := Nat.coprime_iff_gcd_eq_one.mpr (of_decide_eq_true h)
    refine Nat.prime_def_le_sqrt.mpr ⟨hn, ?_⟩
    intro m hm hs hd
    have hlt : n.sqrt < 1024 := Nat.sqrt_lt.mpr ub
    exact primecert_covered m (hs.trans_lt hlt) hm (cop.of_dvd_left hd).gcd_eq_one

private def scan (f : ℕ → ℕ → Bool) (a : ℕ) : ℕ → ℕ → Bool := fun k data =>
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ next i d => f i (d % 131072) && next (i + 1) (d / 131072)) k a data

private lemma scan_sound {f : ℕ → ℕ → Bool} {a k data i : ℕ}
    (h : scan f a k data = true) (lo : a ≤ i) (hi : i < a+k) : ∃ t, f i t = true := by
  induction k generalizing a data with
  | zero => omega
  | succ k ih =>
    change (f a (data % 131072) && scan f (a + 1) k (data / 131072)) = true at h
    obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp h
    rcases lo.eq_or_lt with rfl | lt
    · exact ⟨_, head⟩
    · exact ih tail lt (by omega)
private def wheel (i : ℕ) := 2*i + 1 + 2*((i+2)/4)

-- For a non-minimal return, the digit count is a multiple of the cycle.
-- If the divisibility tests are inconclusive, verify minimality directly.
private def returnCheck (n t : ℕ) :=
  let c := ones t (2^t/n)
  decide (t < 2^20) && decide (2^t%n=1) &&
  ((decide ((16*c)%(n-1) ≠ 0) &&
    ((decide ((2^20*c)%(n-1) ≠ 0) && decide ((2^20*c)%(n+1) ≠ 0)) || decide (10^(n-1)%n ≠ 1))) ||
    (decide (t>0) && decide ((n-1)%c ≠ 0) && decide ((n+1)%c ≠ 0) &&
      decide (∀ i : ℕ, i < t → 0 < i → 2^i%n ≠ 1)))

private def row (i t : ℕ) :=
  let n := wheel i
  if t = 0 then smallPrime n else returnCheck n t

private lemma check_sound {t : ℕ} (hn : 1<n) (ub : n+1 < 2^20) (ho : Odd n)
    (test : returnCheck n t = true) :
    (∀ x : ℕ, x<5 → n-1 ≠ 2^x*cyc n) ∧
    (orderOf (10:ZMod n) ∣ n-1 → ∀ x : ℕ, n-1 ≠ 2^x*cyc n ∧ n+1 ≠ 2^x*cyc n) := by
  simp only [returnCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨ht,h⟩,test⟩ := test
  rw [ones_ret hn ht h] at test
  rcases test with ⟨v,u⟩|⟨⟨⟨tp,a⟩,b⟩,m⟩
  · exact excludes_hit hn ho ub h v u.symm
  have e : r n = t := by
    have le := Nat.le_of_dvd tp ((ord_iff hn t).mpr h)
    exact le.eq_of_not_lt fun lt => m _ lt (ord_pos hn ho) (ret hn)
  have z := cyc_digits hn ho
  rw [e] at z
  have out (x : ℕ) : n-1 ≠ 2^x*cyc n ∧ n+1 ≠ 2^x*cyc n := by
    rw [z]
    constructor
    · intro u;exact a (Nat.mod_eq_zero_of_dvd (u ▸ dvd_mul_left _ _))
    · intro u;exact b (Nat.mod_eq_zero_of_dvd (u ▸ dvd_mul_left _ _))
  exact ⟨fun x _ => (out x).1,fun _ => out⟩

private def Packed (a b : ℕ) : Prop := ∀ i : ℕ, a ≤ i → i < b → ∃ t, row i t = true

private lemma part (a k d : ℕ) (ok : scan row a k d = true) : Packed a (a+k) :=
  fun _ lo hi => scan_sound ok lo hi

private lemma combineParts {a b c : ℕ} (p : Packed a b) (q : Packed b c) : Packed a c := by
  intro i l h
  rcases lt_or_ge i b with w|w
  · exact p i l w
  · exact q i w h

private lemma wheel_index (hn : 1<n) (ub : n ≤ 131072) (co : n.Coprime 10) :
    ∃ i : ℕ, 1 ≤ i ∧ i < 52429 ∧ wheel i = n := by
  have h2 : n%2 ≠ 0 := fun t => Nat.prime_two.not_dvd_one
    ((Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero t) (by decide : 2 ∣ 10)).trans co.gcd_eq_one.dvd)
  have h5 : n%5 ≠ 0 := fun t => (by decide : Nat.Prime 5).not_dvd_one
    ((Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero t) (by decide : 5 ∣ 10)).trans co.gcd_eq_one.dvd)
  refine ⟨n/2-(n+5)/10,?_⟩
  unfold wheel
  have e : n%10=1 ∨ n%10=3 ∨ n%10=7 ∨ n%10=9 := by omega
  rcases e with e|e|e|e <;> omega

private lemma early (table : Packed 1 52429) (hn : 1<n) (ub : n≤131072) (co : n.Coprime 10)
    (np : ¬n.Prime) : (∀ x : ℕ, x<5 → n-1 ≠ 2^x*cyc n) ∧
    (orderOf (10:ZMod n) ∣ n-1 → ∀ x : ℕ, n-1 ≠ 2^x*cyc n ∧ n+1 ≠ 2^x*cyc n) := by
  obtain ⟨i,l,h,e⟩ := wheel_index hn ub co
  obtain ⟨t,u⟩ := table i l h
  simp only [row,e] at u
  split at u
  · exact (np (smallPrime_sound hn (by omega) u)).elim
  exact check_sound hn (by omega) (odd10 co) u


-- Each row is checked by kernel reduction. A zero entry invokes the prime test.
-- The independently regenerated return times are packed in base 2^17, low row first.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows1 : Packed 1 3277 := by
  have p1 : Packed 1 205 := part 1 204 0x4800000138000000530000000d200380000002880000004200120000001380046001a00108000000000000001200000001e000a0000001280000001500000018c00000000000f00078008a000000000011400ae0022000000168003c00000004800000082002c000000054000000070000000a80000004e000f00000006e00ab0000000300000001200000000000930005000700000002400000011400480048003500230000000000000001980000006400150021000b40000001800220007800000000000780000000c000000000002c0000002a000900000006e000000148004800a2000000000009c0000000f0000000000000000c00048001e004600000016800840054002100000000000000000000480050003c00000000000740000000900270000000000010800d0000000180000000000054003c001700000000000120000000380000001400370006000180000001200000000000000000000780000000a00060000000380000001b00000003c00000000000580000000600000000000240000000400054000000000000000300000000a000000000002400000003000000000000000000001800000000 (by decide +kernel)
  have p205 : Packed 205 410 := part 205 205 0xa00000000000a8000000150000003a800e8001e000900000001e000000268011400000012001b80000008a0000001200000013e004d8033001180000009e00090000000dc00000027000000136003f0000000cc01a4003300000030c019a0000004b00000002a0034002300108019e008700054000000000000004900000003000420061801100000001e000000000000000c6001780294004601960000000b400a8002e000000000000000000003000fc010e0000000000218005a0021002e00000003c002a00418000000fc0023002d00048000000080000002b800240000001b8000000320000004f801ec000000120000002940000001c007980000001800198000001dc0037002700000025800240000000e80050001e000000270009800000071000c000000000001e001280268001800000000000240000000f004880000000000000034800a800d200000012000b4002100630000000000000008a0015000000042000000000018c000000620016800000104007b00180000000be000000000006c000000140015000000027007e000f0000000b40000003480164003c0057003f4005000000000002b001cc0012 (by decide +kernel)
  have p410 : Packed 410 615 := part 410 205 0x16c000900000056401fc00000027000d200b4002c0000003ec015400f9003a8000000a600000034800000000000000000007000d200f50000000a800a2002d007980000007300000000000840000001200208000001de00000075000000000000000150008c0024004e0052000000042014a00748000000460031809f0039c001200e600000049800d80000001300a680000014200000003c027e000a0018004ec00e0009c006f00198011d0023012e803740000003f000000000009200960031800f0000000000000000900000002b000000000003c0000000f000000000006300050033c00b400d2000c0000001a2010b002280000001c004600120015c0000006600000000000cc0000002d00478000000000081000780118006400000016800120000000b001180000004e00000030c0212002c0000001f201840000001f80168008400000000002fc00b40015002880210017a00ff00150000000e700000082802e80000004e00190000000b40000005b8013800000000000000294000000ab003f403d80166007e00060000000f000000000000b0000f0036000000000015c00de0056800000078000000000024c009c (by decide +kernel)
  have p615 : Packed 615 820 := part 615 205 0x16000580a9801380000001800ee805480000000000660028400300000000f0000001a4006f000000268000000000000001680018000000a50023400000149000000024037a0069000f003a8028c00990007800000000009100e70050c011400de00000000000d600e60010000700384013b0000000a80386000000d70000000d200438016800780000002400c9000b40000000000000000000420000009480000030c0135001200134025a00000024003120264019f0045000000122002a0000004bc01a800d6803f0000000c6008a000c800000030012b00ca8018c000000000000001980094000000930029401a4002d0023004940000004b00000033001040000003d80000033c003000000012000240082000000000023a0064001c806580000008e00c3001440000000000000018c0232000c001e006680063002a0059404580000000000000003c004e0000003f000a80030005a00410044402e400000060400ae00b400000087000000000006900000042c00000000003900000003c00000082801f802a600fd0000000500000017100a500000020a00000041000de000001020000001cc0000000c0000000840036 (by decide +kernel)
  have p820 : Packed 820 1024 := part 820 204 0x1aa00000031800000000004680000014a000000658025000000069005580658000000be00d180432010e0030006300000003c0054011a8022804ac024900cf008e8033a00c60000000000108019b000000668048e00000009002e4007e00618000002b80000008700000021c00780207006500000032401220000000fc0000002d011f0018c04050000002e00000031c00000007800000000001e0000000a80000011880c4804500312000a8000001680000017a00000008c00000000002d0000000240044010b0089800d20182000780060000000000060003c6015c01ef000000000044400120000002f8000000b600528000002f4000000000005a0048004b002d005dc00000102004f8000002e2000000000034802100173008200048000001da003d80000014a021c8000000000023007a01fb00070009c01ef016c8082800f2000000744020803e4000c00f5000cc0000001c00b38000002ca0033003f00000000000370000001d40000000000b1003c0012c00a2003f0000000000012000a8057800be0000002b80108002800000000000000000002d0052801cc0024000000270000000e40046006e00000036c (by decide +kernel)
  have p1024 : Packed 1024 1229 := part 1024 205 0x5c4000f0000002a80000006300fe8008c00fc00000073005900000002e000000054004800ae007e0000001d40000002040b2c00000074003c0007800000000001b00168014c00d20165003a8010e000f0039007bc00000000002680000008a029e000000000054c01eb00690004801580000001b809cc01e8015e0000003a8004d0045000000184008c000000120000003c600de000000a3c04c201dd00000026c01ce000000330027001a4002d015900198000000220000007680000005a00090000003b2014c0000000000534006e001400758003c00000027002a000ea0562009600000000001d10000000fc000000000074000dc01320042000000a6c028800d20000000cc0032001b804c800000186000000a500348000000cd00420016c0000000000e100918038a0000002d00000000000150000000d00024000000230000000840000000000000023d00cf00000065400000034000a80000037600000000002f4007801b90000000dc019e002a00db00000036c0253013b0034800000048000000108017400000061804c80198009a011100000000001af0063000780134000000d68033401ac005b801e00244024c (by decide +kernel)
  have p1229 : Packed 1229 1434 := part 1229 205 0x4a8007e00840000008f8011805f402510000000000168035a00270000000ec000000000092400000109000000000021c0178804200000049200000181003e4008c024600000064801f20000002980c58017a06af001a4016800a5004200000000000000000004800000047e00540000008f4030c005a002d00b7c00000067801f80cb800a2009b018900210000000bd003cc000003340321007f8044400540000000000468031800e7002d003fc00000000011880048020a00000000002e802cd022e0062000000000001800270064a006400000000008a80000010e00000042400000069000e80000016e0000000000138018c008900a500c1801ce0030005b0003804420000015d807bc012c021f000000000000000000055805f001fa007380c3003d8030c0219000000ac805b40000003f00000004800ea0000002c800000078003900bdc00ff00000109800000424000000aa0021005d6000f0000000000000007e005100078015e0176017b8020c02a000ae001f8000000180032006f00bc8040e000000000081c01d6003c000000b2805cc02970040801440406002300000024c0000004e0000002d000db (by decide +kernel)
  have p1434 : Packed 1434 1639 := part 1434 205 0x1800000000005080294015400c300000005a0000009f8013806ba01dc00208007800000030000000000027603a200a8001200726001201e3002700000029a00000000000cc0000008e804ec0000000000000008c0072025d003300000052e01aa006e80ec800f000ee01ab802f40000001e003a00ee8052603bd006d80dfc0000000001a58025800230063000000000007800000146800000000002a000000a2c0000028a01d780d080048004c00a20000006b400dc000000204000002850044403a801420000002d0071000fc0000000000a040000001e00e440d9804fe0000013f00444009a000000000018c06c2000a0099006d804da0000002d00e3800000000004a00348021c001800318000004ea02df0139800000000038e00000042c019800cf001b80dec009c037200070000003840000000f001180000002403930000000ae01c081350000000d2017b8000004c8000002670000000f004cc000e0033004680000000000000098c0120005a008280000023c00d20026001b8030c000000078097800000102000000d5c003c000000460056400000000008f004b000000096004500d9800b400000004801200348 (by decide +kernel)
  have p1639 : Packed 1639 1844 := part 1639 205 0x82a021c0000005cc00120000017e8000001080159000000be800480031808600f4805f2000000750000004500069005b001680000000000d9810bc005800ae0179810d803c902f10000002a80000000000000103805d60000003a8050403fc02ed0000003e41146006000000000005d403de00348083000b40174000000b9c024c0000002d0000005ca0000005c8000004200054000f001a402ca010500000000005be0016807a801900000002a00120014408540000010540000005a02120079800a801a400f30000001cc0010006e0000001ce05ac0000016a805580000006300af00b4c00000000009a803480024000000208081801ce02cf01fc80b3402b20105000f0037001660000015f004c80000002a000000b240794008a00000000001da006400150000000000069000000048012f00aa00000000001d4014d0052000000000016000ff000840000000001dd8000002940025815d80000004800e900e04008c07ee004e003f401f800c60000009f002a0076200e701ef0002400000000000000378056400d20159000c80000012600000051000000000001680768055c03d300390000006de029a01d100aac0000 (by decide +kernel)
  have p1844 : Packed 1844 2048 := part 1844 204 0x2a00000096c01860000003cc00000000008d8120c035000b58000002100000034e00000018c01cc013201a58133800180000012300654000000b400594066809b5000000318086a005404c3005f0000000000165012d00d080000000001a10000006820000024d8000000a5033f00000003c0248047a001380000005c000000000058800dc007e0000000a80000041a000c00000021c02300000000000000008200bd004440024000000b90121006640000020d000000444018102528015c00c60000002d00120021e003c0000011440000010e004100ca80000000e01948120c00d200ba0249012280495001a00ac80c840000016d006480138064601860000000000178007200f78032000000000000f00000021400000000000000042030f0046001f802dc00e100a9802d005ee00000241802a000000317023f000f001ae03f600838000002e200000237000000000014a008f00c440030005c008280000061e007e000f0055800000186003f001bc000f0000018580000060c01ce02190000008d60061000000564000000000183000000018000000000011801a4030300a50008400000172002880f6c016c (by decide +kernel)
  have p2048 : Packed 2048 2253 := part 2048 205 0x7540024001e00000005a01d4005500e9c00b402aa801080408074a04f600a8004500000037b002d00e88000004aa00c300000026a00000291000000a92002400000039c003c01bd0096802100736053200150139c0000004800000062400000000009900a68033e01890000000000000008a0147404c404c8019f00488000000fc00000000003480000038f0034804bc000e052e006a00168035a00000273000000000007e0000002d40000014a00948023001140000000000000090c004b00000006401ea0000000c000000702013c0000003000000019500d38018c010400ae0095006b806fa009f825f80a280000037b00000019800fc013b006f00000004a0148811d000000138037200330029402840000006900000005a017a0000006b400b40046013600dbc0000000001b780000009604ab00d10067800000049005dc0330027e027600c30116406d201860000000000000007b000000d9809b600cc00cf004b0012000000023006040459036200000012009bc0000000900276010400000067c01ec0000011f00000035c008400a501ab8000000c800870000006780270003902468065802dc00cb803d006780354 (by decide +kernel)
  have p2253 : Packed 2253 2458 := part 2253 205 0xb00db00ab00000000001fc815b8009c0000006900fec0000001800b9007a80598000000ee8010807ec0000000000fd8018603f500000171c000005760066000000142027600b880060000000a801684000000000286800f00000019200a20000003480b1c014d00e701554035a0000004780000039c002c014100534056403e6005b0000001e0000000f90078c00b401aa002840090004203e102d5003180000010e00a5003a8011a0072000000f7402b803db0241800000000002f81ed001e00036005802b9806f400000069015a000000b3600ee000f0130801d40000000000f4804e90099000000000003c0000001680000079e0000000000f38000001b30000005400132024c00e70000007920000027880228000000de007500000033c000000a100050078a0000026b80504000000e60000003a80226056a0030000ea003800cd8297007080a3203b10000013380000000000778000000540082002a0070c057003b9001f8000000c4000000d7006d8076c00000159004ec000000870000013c4000000c600168021c003c05620000003b004bc00240000000000000000000c900000005a0000000000eac038e (by decide +kernel)
  have p2458 : Packed 2458 2663 := part 2458 205 0x3b40000003d8016805d80012008501148000000a501050162c0872064202278000005f40184000c805bc0000002300a50000002dc061501fb0175c0b04062e0000001500000004e00000000003de00000445800ea0c7e00000000008280000016b00348178802d6004500e8800000c6c0172000000208037201f2017e00814004802b800f500420006300690000000cc03e4021c0000000b400380000021a80000040c01810069008680b72042f000000000006602f4003f00c380104004c8105000cc0000042e000001554014a0596010b00150040c003f01830057c00000429013380000021405be00b1000000111000000fd003c00000009600000000001440000003f0071402d0000000ba000580000041f00f30000000240000000a80302000006010000010680138005f000000000083200d20082800b4000001fe008e801080000003c000000000003a0000020980b18000000ea00678104400000208030240b70010e02e68052800000b34000a80000056400000012000000a62081400000027000000000057d000f0101c0b84015600dc81758008c0000006e003de00a50000004b010080bae01b60000003480042 (by decide +kernel)
  have p2663 : Packed 2663 2868 := part 2663 205 0xdaa04aa003f0003c000001a401aa40000031a01fe0077002400c76001e02fb809480000000001a2000000054064f0250808880000023100000126c017c00ac80d7002280228022e00c48012000000015010b81268000006ae007e008c400b4000000178028001d4046e00000061c0000023500870035a00d2000000c30057000000491000000168046e00d2035300000091c000000090000000a8004400000085803e40000011280000044c00000034800000000048600660003c000000000041000b4009000f78241803b8030c048200738030001680000002e4000003c600000057008c4000001ef0069008f81a960348000000b8208f405ee011100000000000120000005f4196200000052800f00474033e002f8000005b800b60000007bc0000000000000192c0238006400bd0078c0c12046e0000011b404140123000000000005a0181001200000000000e100c30016801e3067200000000002ee019600bb802d80058010202fd0027c0c8c00000000002d808c200e8822980ac80000045f0165011780000018c00000000001a4005a00840000000000459019500410000005eb00000019800240196022b000000000 (by decide +kernel)
  have p2868 : Packed 2868 3072 := part 2868 204 0x19b00d50000009fc0000000a004e00e8e00c6002d013ec04440000027d00000034e00000331801c00dbc04f703950029400000384027a802940196010f80000000000e60094039f813c400000000009d8000001560186000000000039c04c200bdc09d800000000005f003d809d200000000003180000021900000065406e80000001800000018c004c8000000dc00fc04e300000007800900000002a0032c046a00000000008580000019e00000095800780078012480490033c00000000000e00000023a034d0135c0213025a00630000009ac018c031b001c800b401350000002100000012980cd801e009a2003480d5000000da404ce00e18091c02940256026680708006c0000038100318004800b90106800fc00000000006180624098e037a018100000000000ae0056004c400000696004380df2098400000000003180c2400870000000f00d94037201038000004bc015e035b8040e029404bb0111012d80374003c00910000004b8066d0000000000684003f0000003c401020000001680122047c000001824000000000129000001014017a035a0257800000228004e000001978048a012b0000012a802bc (by decide +kernel)
  have p3072 : Packed 3072 3277 := part 3072 205 0x183015500d9e0a8c0000001201cfc00000246000000714000003de02a78051e00b40046000000ef001f202a600a5c152c0f740267001f800000a92002c0000001680000009c0052800480000004202a28000001a40000000000f680000054200f50031801200000003800988009e000001af4000007b0053d0135008f4011800000067805080a74005a03bd00118039c04bf0000006f400000000001a00618002a0276012e80000030c0533011b814c40ede079e02988021000a601320014000000eb200bd0009000f00000000000dc81c080a5603a400000000001fe00a500000033c03d300000015003c00a4407030000004680000029201e1006d804bc032881298000004ec0000000000000073800d200000147804620762006c00000051c03ba8082800dc0000004200e6002e8017c00000146000000186022e00000025803ba0132013b00990075406ea004d00000044400000381009d800320051004b0143c0264004c0286819f8018c000000000000000e7005a00690026800000276028480168035a075d000000000005700cd000000a0802bc00de005b8000000780000013780888000000910000004980000 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p1 p205) (combineParts p410 p615)) (combineParts (combineParts p820 p1024) (combineParts p1229 p1434))) (combineParts (combineParts (combineParts p1639 p1844) (combineParts p2048 p2253)) (combineParts (combineParts p2458 p2663) (combineParts p2868 p3072))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows3277 : Packed 3277 6554 := by
  have p3277 : Packed 3277 3482 := part 3277 205 0x3c600d2000000378000002d400000009002ac000001478000004c201ce00000165c000005a3013501eb403f800d200e88000001ce0000041d0167c021000660000000000000020a004e004ce04ec00ea0000000b40e6402b2000000000029401810033003980b2c000003ff0019800000033002d01ed80000039482c700ad40b2203ec0415801680000001200000000006b403f002c6800000b1600000072005300000058a0073820580f140000001d80ff80534025e01e90052802980028015901c3802ac006202c100000003c000001e001604102600ea00d200000000003ee805400d9800ea00000000015880000012c000001f140ffe079202bc802580578004383f9015cc00b40576000000000100401dc001f8000003a200be0000015c8000002b80141007f8000001bf001b80f5003960291014f0010800c002b6000001d8801a4001a014d80000028800000379803480eb201cd00a80000000000000004c800000032022201e6000dc0000009900000058800000177015800f620186029a003f007280000014a018d80000000000000069000900ab4000000000099c05320084000000a4800b407d1008880924001a (by decide +kernel)
  have p3482 : Packed 3482 3687 := part 3482 205 0x2c402e2000f00000005a000002fe8000004380452004b007f80000006600000118800c6000002fb81178023101a400000008c0000017a000001e9c02fa017200730004800000000000b00590000002f800a2c20580114041a02f7000000f3c00000433800fc10220024000001158015c02da007e005100444006902280179c000000ea001e000000bca080700408000005c40000000000b2c050a05e100cd0000002b800f1803c021e800230000000000078000002ee0000000000bb603f4005100898027602b203c180168088901f200000000001a40000016500550009c013f8000003a810ac0087000001de8005a0000003900000044400000043807bc004800370031806cc02e602ca007380fc8003c0000020a01724000000cf043e80108053c083102e3009d8000000000000003d8020802a60437000000b82085e006900000000001ef0000000d8003000ac0000000000b7a075f00528106a0000000001fb009cc056a02dc04310073002bc000002db8000010c200eb03a6803a80f8c004d000002058008a000000f3000600000004e00000048c000000460000000a80b5c001e001200000103e00000011816ac0000 (by decide +kernel)
  have p3687 : Packed 3687 3892 := part 3687 205 0x5ee04a600738000000000186044e803d8001200e400c300318030c00000325800dc0000021a048300ac800000000008e023b805b402b200a1000001164007e0093006480000088e00000013600d800d1007500000000003220000008580000092d0000020280c8200f6003c0000001a40072024900bdc02060000014d0052801fe0186001b81190080102130124818e410c208d30091000000c6c0000010900f180000015400000063002dc03fc01238000005d600ff00078000000900318002a018bc077a0000043580000041e090a003f00bac000001e600000007804580000000000000041a015000bb00b5810c202f7009d806240000000000000000002a0042e0105000000000003f0000006201230046200000027000180000001900000017c00de042900bc8047c00000033000000c2a00fc002700f7807cb061702394081c0000086a00000000001d60000001e001a4113a00de000000b2800000717017b8000005cc046a014b8071c08880081000000144029701c20000000000c12000000118007e029401820179006e4119c0000007981fb80c0a001e0027000000000060301ee402d0105e000002260000001b6 (by decide +kernel)
  have p3892 : Packed 3892 4096 := part 3892 204 0x6aa009a002f4062402700079800000d4e04880032003cc0000019a04df00c84277400ac807f800000222097f04dd012b00000007e0000001c405ac000000790000002340000043f803480000018c00678039c00000000002d0000001fe0169802d0269809840232005281a54000002fd0118800000024000000c8c000000000105006180150012800000347810da045c00000000025d8000002cd004d008b811ca048600620233c0d1200000000002220219022d008700060038e00cb0075002d0064a00000000000a8026400960060001bc0330085b01a0026280cfc0494046c8000011ac067d000000ca800ed018c033d812d802120000009300ca80000019e0082801a400000000002b800000cea001204b7803b202080225000000528000004920338808e8009c0046000000000007800c600f60066c0000096f00a501080060c000000000259c000000e70085000c002f40000011100000001c0000018b0102c0294066300000088400000048015d800000b9a04a6012c005760000009600000087c00000069010f800a8032e0000000000bb8062e065a04538051402b5000000558000002f80000009f00000126c (by decide +kernel)
  have p4096 : Packed 4096 4301 := part 4096 205 0x135c06ff026201bf81406000000df80000007e0000005a00000006900c6017e81be400000000008f8056401a4033604f080990000002fa000001bcc03ca0a320379813380de40a2700000000011d600b4000000d68000000738027028080dda000004b7805be000001620000001d800fc005a0374800000db60a42800002788000006e6000000c6c0108000000dc827180dc60a1e0236401200136010e000000bc4142a000000c6014280dbc01fe050700438023e0249001401b6c0000000001810135001f2035a012f0000003440046003a81b4800000000036a8231c032401340000002a8035300f9000001b44069c095a007c80000062c0000000000000117c0237001a41abc09f4005a00348000000b400000000005d004c800a5049e801081394045a8363027d80d8a0000013b00ccc00000241008a01b0805ca04f80048001b802400000011580150095406bd00000015003ac00c300d7800000d6e006900000000000000186026800168000004bc002d0000005be01860124800000000035a00b7c033c00640000005e800a8065c010e003b800000000005100000026c001e00000189000000108019e0000000000276 (by decide +kernel)
  have p4301 : Packed 4301 4506 := part 4301 205 0xc90000013680000006e0000025a40dec0000004e000000a500ab100aa01b9004c80054031e050d0042c000001c204f8809600a48053883a500000003c035705598034815540747018f0000000000000001200d680e4c0000000001d0c149a0105000000e3801cc028201c0801f804d4000000dfc1cf8128a00690000000000000010e017b829c80e74028c027600e580000039c00d500000000004a28133812480e6a00000000000f0018c0732000000000062a00380007000000264005a00b8804680488072e014f00000002d0a8f00e58148a0e56014a00e101ca4000000900286024cc0000017a002d00000020a0381000001c940000035a00c3c0cf8009000a800690000001c8014d8000001b801b80186000000000098401ac038e80612001e037b0537009780921071a000002748000001ef00810008004ba0000000000d5c0000005a00c080a6814d201230389800000348000000000056400000388005580000060c0522038700000023c0000002a00e100a5c025901b301458132e04fe004b0296801140181800000d98015e005a0000000840a3c000001c10067800360000001b8012006d401a4011100d840000 (by decide +kernel)
  have p4506 : Packed 4506 4711 := part 4506 205 0xf005a301ea4099c07a701cf80de80f4e003183d300ec403980000059b800a80a5007a3000001638051602b503d0800000000009c005941e7815d403af00000000006840a5f00120000001a403420000001300000014401090270c028803ba01ad00b2c000003b1011d00370026400c200cfc0b280306000003c900af0001e0b1a000000a140000011100160067801d401d600f18022800000000058b01e2c0000010e00750000003880b13003f01592075403a2005781e18005407850000000000f06001803c180a3c161a038d0531001680000039100230000006cc009a013f80a9015cc000000c30077c0000077a00000000002220000002680dc8072204560000009f40000017e00750265800c6014a01b08589c00000000000c00078000001320120c288c036c000003a3803840261015e000001db40078005a00db00000071c000003b500cb40ae00000054180ed00393009402b90000004ec02850087004c801cc0000000000060065400630101804d00ec2097b03af800000228035a000000b7c00000759000000e54075c002683ad80000030c0a87002700e380000005e02a70000002160000006602b0c0534 (by decide +kernel)
  have p4711 : Packed 4711 4916 := part 4711 205 0xae605e1000000ffc000003fe8036c000003c6000000528029400cc00000000007f8005a00c300000000007f702c10021c06d2000002ce0089807f403c301de8000001a4004e000000d7415a4000000bb005d603b803660020803a80240005a00cf002a402920b5d80000000000600000000c82db8000000fd0000004ec07bc01ee004882898074403de01f80037000000048000000e4c00000000003f000000024000001e300b98030c009c001180a7c017002b80000000000f9c02ad03ed00d74079407d9016200198000001428000000000fac0000008e82de8166e013b01c701f4c025805be016d000000fa2000000fa008841554006905bc800e4005a000002cb000000e2e04c2003300000000007ca00b701f1400000a9b00000009003540132014b80000000003b20000001e000c3000000000061801dc02bc01ab8050800000237000001efc00a2000001a8813c4003c0000003a01ea809f003ba00eec1ee4099c0000000000b28077a05ac814880d3802a8037f011101ed40000006300000000001b6000001a5800000784009600000008c00a80000013b0000000c6023f03d680e28000003d60000000f00000 (by decide +kernel)
  have p4916 : Packed 4916 5120 := part 4916 204 0x61f8067c0000002a00240214800000b820428802700276062e02ee000000aad084e000000048026c005a009780000015400000308409f007fc084900a501090000000d6815f00000029a0c2b030c0000005b801ec00000210c06e40000042100b40084001fe010f815a8000001fe060b0018c047e0000041e80000041e008a000003028000003bb0000006940b98030600a50091800960000002d00000000008310012c0834000003fe0012002a00576000000ff00000177603810000001a4078c000001fb807b0009c03de007e00000032a00fd0000001f80000000000318099c00ae0294000000df81722013e0000002a000000a7701d880000056a025a000000e88000003de000000024037b0000040f80000103c007e003302bd401e800ad00000037800000be5040b02e6801a4006f00000000000c802b200ee000c800000582040a80000024c000005bb0013800000812024180f300000006600ac00348101e000000000000005ee002d05ed007680bc501e4040502bd407a602f200000000001a4015600750201c0a32000001b780000053400a8003f006de162c03a20037020040000020d040082d6c0018 (by decide +kernel)
  have p5120 : Packed 5120 5325 := part 5120 205 0x1f80000059100a280872001e0000001a40000019800b283258020a01d88046007f8063002e10000002a8065c0000044e80428005a000005f7002d0000002df000f0019005140000011380b1000540000000000168012c002401928014402ca0ca202150194a112c03de00000000015fc041500000224c0000008a00168000004240000021880756000000f30000000a806080afe0069009cc01e6040b000000ba40000088a007e0056403a8000000040000000dc000002bd4000001d40885030d0039c01650046016b00300110403a50190800000318087f05ca8055801a40000043f000000252015c0000000000854015e01d100b4c00e0002e0169806180878000000000000000000135018b00348049c041500090000010e60000003180000004800c300000081803e4000000738000010da0c1305b180e1c000003f900be0219c0420056880ac80000020a00000000008280000001e00000037000900000010c800000432000002afc0f780492083a020e804c801a402f4010c02f88005404dd00e70000004ec085d060b0216c00000c2a01e5006180114000000af000000000010b00e4c04c417e400000076806cc00c8 (by decide +kernel)
  have p5325 : Packed 5325 5530 := part 5325 205 0x113021c02130034808820b8e047e8000002e6022e0000000240c6c02fe0000008700a6e0000017e819b211ee0d1e003480210000001590000000000328000004798007411dc001e00c30009008a200630000003a80000000000860011807a400000000023ac0d2002f9004c8000000000000015f0000008e800000000008a00604006900000346808340c9f005b0079e00b400b4000000bd816d408e1019700c480000045200d980000085e0068000000210000000ae005b4304808ac01ce046c80000086c000000b980f240c3808d3022500000078c001e00428000003fc014c806f00bc4000008d2018e007bc197c0267001780000081c03c6067c82304000008cd05ff02d3c0000044e003a8103802820c970000007f819e608c70159000000450003c04630000005d6042600000228c0000006001110000017de0000046080150023000000029422f8038403de00810073801680000009d800000418000002cb0016818240174000000000199a0166845b805f0116a0000031200498087a022d0325000000a92006b802d005581162004e059580b9417ac08af00000000000c6000001158000008ac050a0627008400000 (by decide +kernel)
  have p5530 : Packed 5530 5735 := part 5530 205 0x125a0cb7004600042000000000000001f8092a016e014500d9801c2000000a981248065800000073002d0009c08e5000001248063205f88241811940ca8068c019b002a00d9c01db000000000128a0000023f007a81a8e006900ee802d00d8400d700000057007ec0366018a80888000003f60142802d800000171002682f7c03140cc6023700c940000000006b7024e4017c012702ca0000002940000008f0000003c6000006c7824cc09060018021f01b1200b80d4a0082802a01a160c850033024bc0000030f06bd8349800fc033c000f0024000000000000000558019209290000031ec092405be003f019d0000005ee0000001bc18ec000f00b8835e81246000004908000018fc017a00d6812401aea0912000000000039c01ef021900000000000a6833600c2403d4046b000502ec80246011e0061008e80000000003414102c0668030700f9001f8091401ab81830353800b4000000000034c0894000c0000008c0121e0000048700f8400000000000000118042c00d20689003f00606000000a50000000000000003c0008407b6090606a58000002e40b970079831241a7c007e000000f6c06a40222000000000082a (by decide +kernel)
  have p5735 : Packed 5735 5940 := part 5735 205 0x4ab041a00000006002760384005100000134e000001950000000fc02300000009a405aa008401c701ab81344000000f680108093201860000005e80000062e81860000006660000000901bc80000099b0000011580126000000b0000000908000004cb0000003fc03320000010680dfc0000000001c081326011d0111000f000000483062581294018c0d9200000095800ae011a003181af0000004c60011804380e140000000000738009000780196867fc0000003c000002618000000000015c000008a206f680f3809000c39010e035a0020808c4045100000000006540dba00f3010441be4000e0105025ec0358061800000000009060000009d80000000000ba000001248014a000000000007809140031824a808b80000004e007bc056419be037b000000d5012c6001204b7800540000016d060f003240000048d006e01228009c018c04b4800000d5c018601bc0096800000000004b0182a12cc0000005e00000092a00720000007bc0000067e00690000004b00000012c000000528095f0369001680000000000bd00dc8095c0cc1018f010080000095a06db025641b8c0bfa0120c003812ae0000001080000015c (by decide +kernel)
  have p5940 : Packed 5940 6144 := part 5940 204 0x4ff8058800a80000075f013981bac00d50111012d80000000000c3007bc13f2000001ba00000012c02d9000000d480c6c000004fa80e8806a20000000000230041404830000013e00000000000b58000013de00000016805ac012c00840138009ec0000065b81a70000013d4013800000124801ea0063000000398030c0e9100990052813c2000000f900000056404ce0000000300678013404f080000048c05be0723003a000000195071182774033c0000010e037f802ca00000000004c8000004ce010e026d4000001f204eb8015000c6038e00000359800000435012fc01f80000073c826180000017c06ec0000000000c9c09cf002d007d800000d0200b28000004b4073a03930059406b409c606ab827240000007e0272039a806840e020000000000dc809c502610270c003304c600b2819280936009006450000000d20138006e0029402a80000019f835e8137a021600000126c0000000f000000490098a0000023d004c800ea0000031d80000097609b602148022800b4036c026d00c7813660e32000000e38000001620000001b80de10000003f03924135c000000000072201e0002a0720826ac0000 (by decide +kernel)
  have p6144 : Packed 6144 6349 := part 6144 205 0x1e5c0d4700690088804d80000014503cdc05960a4d01ad014a0002d00f180bc80a1e06de0e0b007e0000001c8052600000012c051000000255800000344005a0000003a00000019e0000029180a0204f6006d8000002ee025e000000dfc000000cc00bb804fc033c0000013b004080924000000000000000000459000000da4050700d200c303a1402ec000b01e301dd81a46028e06f6828dc0348076200b880000146a0000003c008be0000036600000136c00000d1a006601284033c00000000000000000012c0268806c001a40000006c80990008c0000008400258077a018100000116400000e6a0513009ce06c4030c002d0000000000048013b013781d0c0000051103bb80024000000ac801fe0000013b022b0061800000762050e833d8033e076a0000012b40668007b076b828640000037e01ae83ac806ba06e000000000019ec028500b60010801dc0108005280000140a019f000001956000000380069004b000000676804380000141a00000272805281bcc019e0000004e0089a0714005580000091a0087001a404ec000004c201d9005b80000048d00cb8000002dc03f60000000000e34019e00c0813f80000 (by decide +kernel)
  have p6349 : Packed 6349 6554 := part 6349 205 0xe000003a2014b81b66027c000003af800000000002d03a0c035a0fb20000007180a6c04e60000009b000000daa055083d78022005070000001f81cf2038a07c583cd801980000010f802f4153600b9010b005280f0c037b0053401b80000052e004600000011406720299000540000054a0000001a40a44029a01c300138090c000000000038400000a8f0034800000a32002a0025813f801ea004403e402a2c00000018000000000000000f50151009061506052e0063004f01b0c0a85006900c6c0f34008200600021004340000000000654004801a700de400001e14069a809483dcc0104000001ef002b80000037e03b20000003de000000d70000014ee026a035d004fc000004bf0000000000000000001450000014e6047a025f80dec1eb40063028b00888000000dc0033001cc00fc002403d8004ec1eae029a005f40000099c0000053500eb000de000007a580a441c5c023a072301cc80000000001bb80474013802d50000029580444006601e500c181ea40ebb005280000028403d300ea02978000000d200000387c00000354052d80000005a00000729005e809e2014b00000000008dc000000d68000000b4 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p3277 p3482) (combineParts p3687 p3892)) (combineParts (combineParts p4096 p4301) (combineParts p4506 p4711))) (combineParts (combineParts (combineParts p4916 p5120) (combineParts p5325 p5530)) (combineParts (combineParts p5735 p5940) (combineParts p6144 p6349))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows6554 : Packed 6554 9831 := by
  have p6554 : Packed 6554 6759 := part 6554 205 0x5640afe001f8000000480000001e0000005a6080a800002bec206c002d00a2014f803a80f93005501ae80f780000017e82bd4040c005a0000000000aaa0000003183b4c067201340000004081c2303a504030158809ec070680a8015840000050a02040045003720aeb0087007f814e20000002d00000078c0edd01c080e880000003e0000007bc095401f800c3000000a9c04aa001e42b8802ac039f03d6001a401d000000291000000aa60000000002b7400b405490129c3c1800480000056d0155405940522000000ad40000001e000000000037a00dc01c380948038e000000000021009fc0ad10179800000a6403f00015003d00000000003bd0139c0942018b01fa0013800900118856580fdc0e9c000001fc8062400000564000000c78158e0000009900318000001fb808a00a680f6d04dd0087000000312001e0560800001fb6000a812480e5403080abe01f103738033c0000028e83a8400000fbe000000e4c00000264002d014e4033e0fd200d980168008d0000000002ad40000017a003201e301566000005590125400000e9200000034800000223000001f68155a0fa20034809e21e4e013807c500e34030c (by decide +kernel)
  have p6759 : Packed 6759 6964 := part 6759 205 0x33c052e02d50000001dc03c6000000050000000000000008e8169e000005a7841680a4604d7042c00f0c00000154006300000169607350159000001d040b490000003a801a4000003fa000000226000002b5004d4066601200717001d40000039c00000000000a8108a00cd80c4420c4052e04074070809a2056e02c1003480a3200000589814b810710b3a015e0133800000f4b02a780000166e06d5059b00170021002cd0733803bc0000000000000211200fc02060041000000000005400000152410540210000f008ac0570000005958850c0000003f007e02ca81e6e0f720030c034800c40000011d815a80e55050a0000006d803a8000000750069016440000059101308000002b2000000ec40ff101c980f2809d8163c00000043802680f3c02c70069013c409840816000001ed0163200000063000001e3c002d00000021c00000000080300000003c003c02b100000010500da071880b1004150549000003d3804bc000000120000000000b0d07878161802530f5d000001c62075c055505848029402980192000002c1c0a2c000001b300000010e0000008d000000e280b0303cf00eac02ac038e000000000038e (by decide +kernel)
  have p6964 : Packed 6964 7168 := part 6964 204 0x5a01ef006a80000000000508000000d804fe02a5802680000002100b400f840000108602d502238018c112f015e00000044401f0013ec04380000080a01ef03bb801d400000000008300654008d0000001c8015e112205cc843ec172e0fcd0000001d40ee5015c014d02e440000000002418000017261096042f013d420040b9100510017c0000026105c7002d000f00000000000208016c00510000001600378000002b9843380a6e03c607698000000630b870000001a4023a03ed015a00ff00b8404ad0420000000000059b07d7803b8035c0000000f020700984000000000078c105000ea013b00b7c0ef402c605bd808e816ec03fc00000000021c604e90168c02640190000005bb04248034600000000000900eaf001e016500928000000000043800000b7000000299000c0040803cf00b402db4000000c602db0061816d40000013b010d8216c0b6904060146404e3000005b38434402a00000000f020a804ec00990000009300000000000e70000016c2069f00000219800000b5b0000003080132009c0278815f401140000010bc0000218a0b5a0381003780000015e00750092416ae0000000003dcc207c (by decide +kernel)
  have p7168 : Packed 7168 7373 := part 7168 205 0xf6c0bff00000008401d4046e00db0000005580230011ac1be4000003fe000002fe42324027605f5805c80adc000001fa016a40000004e000000bf401a4104a00690000017e2118f07ad007b0000005f80822801202234000000b90038403d4028e021000000000002cc000002fa80000027600ee840ec008400000000045b803840be2028b00fdc014a0000017c81e9007ec0573000000000000000c3008c02f7c01f8014a01fa800000b8e0000007300000026405ee0000015d80000118500660175817b2000002dc80738000001e302bb009d800000eee00b88059000900000089d0228801a40bd202e6802a00051000002d080000179e007803cb400000000009f00000143400000000002d0171c07dc00c600990034821c600c90000002880b94000005e30409801a411620000002081098058e00e700f9c0000000000e703c6c0aaa0000000000000000001ad021202ef400240fe600d68451807d201e602db8000004ce056a07fd000b0112902da014104284029a0000000000a02000002b2000002ec80000003c005b0060417620000000000ac821cc00f00451003980366000000f9044dc03c600000093000000000 (by decide +kernel)
  have p7373 : Packed 7373 7578 := part 7373 205 0xbac02b20300823a818a600d7046a43138040c009c00000000000000000008e80048083400e60000031341f9e0c4b016b00190233c09108069007fc061e048a0000000b421fc0c47000000c1808a80fc600ff023f0023a121900000010811dc0c4200f78120c02a007ee005a00bd6082a05a6003b430f800000057013100000000002b5061d800001872053d024180b180000061c091901f5623540048007500000019e007400000104400000c33029d002f8030c0000030c007f818120030000000b7000000195011e0436823cc000002e680a6e014a000002c3830a80138059a00000450c11e90000000a8212004dc000000fd0102c0b9a02060112017680bf407cc8009000001842000c8219014c4210c0c1e007e000000a6211a6060e822b801d401ef007c8306c00000c1a0070000000000016c02be800a8003c00bd0175c3054112805c202f7000f0000010b602010221003720000000001758025a00d2014ac23a000000000060700000052811ce02f6807bc000000a500ed023580000019a02018033c012c0000043e01008005405d700f7823580bac000000db000000802000001b480348000000630000046ec0000 (by decide +kernel)
  have p7578 : Packed 7578 7783 := part 7578 205 0x1ce094b0087000000195000002088005a0000002a000000000000000000194800000c9f03e8822f8194400000103017e802880046000000604000000d20000000000c9c000002dc80ace254408c408f28323402e804330105044ac032611720019812941284000008b500bd00096007e12bb80000061c005280410000000e003180000002641201020a01db000000066016d021781728092400000408032280000042e01fe000000aaa045600f780000033c055e00ec416580000021600000052800a8092a010300000221a00000000000fc00000306006900936083a0234063f01824201c00000000010a400690267007e0241818f40000018f00e700000126d01b3016f81234042600000000018ea115e008882058030205be0000031c8004e01fa01490126001e007fe063784948044401860462007080000003500000000018d60000005100000239410ea07f5006340828007e00000182c038a092a00b400270000002a780000318c245c017408df80168008400000048000000c2c05fa0000031740b2c01e60153011700c5c09060009000000fe1000001d10316403cc00150307800000302059b062b015240000 (by decide +kernel)
  have p7783 : Packed 7783 7988 := part 7783 205 0xc4e097e00000000019fc059100b88008c0000005a013b00bb0016c0000010b8126c00240000008500e2400000cf60000033d801ce092402fd0429c03de09920105000000000058b0130832ac066002b201f2002800c840000067680000213c0ced000000be8128500cb8000000000308130f000c802c4079e044d03250339c0000029a00000006400d2009a00a50000023ac0ce300000112800f012de0021c030c0c2a000001fb0053012e405d7000001608000001ad0000000000c5c00d2014901854000000fc0841819b000b4000008b380168009c00000148824c800000335005a007bc000000000963802a0018200000cd0800000ba4007504bb418fc0108064a08130000000ea11710665804281068020a08d90332412ac04b6049f04b48088201830034815e4249c05e208b3805ac00000834000000240008a000000e8807f8243600330000018d80aec000008e50000002e408fc01978005a000001860000006e404b400b900000000003e400e8817e0000003660205082b001b0259400a80075019080570000002df000000168010802580018c0000118e00000029400d20000065680000000000990000007c801a4 (by decide +kernel)
  have p7988 : Packed 7988 8192 := part 7988 204 0x4e6407440d5301a40192c01d4033e01aa009d800c810c20039c00000000017a09d58078c0000066d03048499808dc01e60096013a800000d4900000351c1309000001050000002460000003f002d003440351006900a9c0c3c000000168442803020000000000000067800240000034f8000005e1069e800000546015e000000000110101860903801680c8412f300f1804e00ce41366000000378270c0d35000000d3404a8087c0232805a0032c000009210006e0000017700f7402d80f5a000000160197802040666085380000000005fa026f00774033c00000323002300d2802d188ea8136c00000d260109802d8003c024606918000003a2094400000000025a40cf9007380ac8000012a2068f821ba08be0000000000000026202ca01830346803d40000068d000000318009100000000001380d17000003458000013560069019b400b400000999000b40cbe0108007603444000002b200d1000001a1606060193c472c0000032a000000c300594064a004f801080bd600000861000000000022c00870019800000424001b007b0032c0033000000000000004560430811580444000006808000003b4 (by decide +kernel)
  have p8192 : Packed 8192 8397 := part 8192 205 0x91c0159034d0000000000036094e8369c06b4004e002a00000019800000082807d200b40da30000008580d4a000000f9049e80da0000004ce016f80000022500c903674076c02ca0339000000912000000000133025a4006900000091001d4000000f8800001b2404f60043801e026ee00cc00000003c2744000006c9013441b22007209fd8100427840082027e000b427b606ae006c0096003de0000000004fd8003c04830052803b81318000000c3008b21b0c049c04fd40000000000e7033300900063c0000005a000001b04000000000000022b600b9004fc35fc0000132900f1808f01afa0000000001f6827e4020a0000008c4046e115206bc8000003de004c00ff001f8000000d2018101ae801ec125706a580000069001a701530197413e00d7109290170400000000023d00d1e0bdc00d20000027380978022204ed00abc000009c606b50249000240000034480000015c0d670102005f4074e128a0658844dc06b20231004100000135c00a50069000f000000000035700000067c08e5091c80000224a011d031500d5c0000094c016e004ec0444000000000106805c406ac01a4c17340294089286ab000001aaa (by decide +kernel)
  have p8397 : Packed 8397 8602 := part 8397 205 0x4aa000000b8800000000003f00000001e000001b5037ec06e401a402fe80000044403cf035480914028a034e00420129c146401fe098300060000006ba016500198012000730000018ec056a005a01b6c000013a8000002fb8000004a40000029100dec00000deb000000000120c006901a2027e0037a008200c3001f82922064f00240000002fa0000025081a4c04440148015903788000002310000000000000041a06ef811581ba2042c09af802f828fe015901b3023a00000099600d7000000114028e8000004500c94022e02f700d580a28146a024d80000009003c50a2f0374c01380015048300000045c0000010b803f01b9c0000009143738015c06ae000e0039800000000007e0000004621447000000168006e00c4000005118000008da8046800000140065a0000003a800000d4a000000d260bca008c06e080558092a000000e1c36fc01ea023500e10000014200000008700990035a08610000004ec0d3c0db90a250468c0654137a00c30000002b800000000036d409fc0db3003c04bd80956011e06d90024000b40000026a008dc000000d200000000000000000035300bb801f400000467836a81191 (by decide +kernel)
  have p8602 : Packed 8602 8807 := part 8602 205 0x6f40000018100d382a24000000a80131800000e51000001a04015c00c6005601ba80000003f012d00e4c26fc02620000012600d2c017a0043853bc14280000014d01be4000004c2000600000041409ba0722805d8012c02840000003180120061201ef053e8010e00000390023580de407020000000f02a2606ca0000050dc06e4000001038000026ca04ce0000038e4009c071a00000000002bc0922835b853ec018c070200000081c0000014a0502005401c6200000111000000df2005a016083888000001ba00ec852080078000001b304d44000000de0530438a800000714000000b280cda09fc071380000000006f900af0389400000342045905268007e00000711013f024421342000000b4c068400810063027881c3c00000016801440a5c000009c30024401cc06ba000004c7c1c3214bb0304800000000143200c6012c800d20e1501bc01b7406f604860709819f800000000000001014002800bd00000000006b4001e07068000000000532090781c180000033c024900000009c0000070480000000003018141c197805cc02450045002d00702029403810000005fa00000000037f80000015e017f406e80daa (by decide +kernel)
  have p8807 : Packed 8807 9012 := part 8807 205 0x144c04e3039d03aa403240037055e40000003c159a00240000008ac0ea50acf803f00e46056a000000000019600ea034f829f0000000ea04b3003140e34003c000000618042c000001d380000084c04da000003a6827ce0aaa052604b0c0e040a8e001e002640000007801c7009240d740000018f000000248072600cf0000005ee0e91028501d200000000004a8855a4007007290746801fe0000023a000001a6802260052821582b081d0a15760109804b0279c025a0555003180c7200000000015000e8413c90741000000703018c0000018d80000000000000000000e40636002d001880000013501fe01cf804920000026102982010801c2073c80c94000002530555013441468016e00e400bac00f0153a02688ac480aaa00690000006a800000348018c00438010800a5036900000128d0e6a0a830070c000000000000028b00daa000000a5018b4030c025600000399c0000007e000000fb4038405140051000000000026601aa41c0801a402eb000000000018c06a200120087a0000022b0000008340a6400000000013e0007e046201068000002880e5a017b8030c0000000001658000003120000072a81ab81530 (by decide +kernel)
  have p9012 : Packed 9012 9216 := part 9012 204 0xcd80e7e09fc00000000005280000077e0000013f800000306077d00000002802760069000000ebc0138013b01d1c0ca2009100630000000b403af801800000000004fb0a2f808882bf401d403bc000001ddc002a0000013b00e440eed0b09013d4000000d2027c851540cc60267000001cf8000000700198c1b7804100aea877284c740e540b06000000160000001ef036f03b880000000001c20000009ea00ea005281178012c00a502b70098414b8056a010f855f81db601c200000087c00000ed90000001cc08d9026280de003de0e7e01b600000000000b40ed3000003b4c0cb400000769003300762143201e780e8800000ecf0375802ac0000000000c3009bc0766047400000098800000eca0000007380da40000072300ae605ee000000000508c000002760039c1d880264000007618061804740000029e85758011800f603a383aec00000046075f000001d7a0000000000d98030c00c604ba03ae800000000010c8000004e80a8c80cf01938057004bf0ad180dd004ec12de01d685028006000e70ade8000000000eb1000000318111c0374004c853641d5c000001e300000000000370097401f80000 (by decide +kernel)
  have p9216 : Packed 9216 9421 := part 9216 205 0x85c000003ba810f8020a00000000016a800000037002a00f500222076200630275a03980000053701cf800d200ba0000002f80e04078707a501d380f4801ba02b200000139b0f4703b1009240b0c0000011701dd407a21699000000930085200960aef807740000139b0099009f804ec05320000002580474072c016840ea806870000037500f08039c0735000c01de82d0603ce000c0088800000000079b059880e0404b78000029402b2c0276002d000640ab80000002880000012c02c600000166c00000f2d0037804c80000032a0026027001e4e01fa0000000000000067e013b00318017700000793814d01e4c000003b501d8826ee014301bf0039c0000164d0087001b801a40aac0abd80cf629dc01ce000001428083e031b013b0597c1e360000056a000000000005a00000141c033c000003ae82ca01e2e06f60034800000508050700000015c141c00000133814b81e2406750b1f000000b1c078600aa00578000003b6006f00ab0016e0762000002b88082a0f0b00a5000f001bc0000028184d4c04de147d000002be8000002220b0183c14000004fc00d9800001e060000000000000018c0126038d01e000000 (by decide +kernel)
  have p9421 : Packed 9421 9626 := part 9421 205 0x39c0000016f838f42e2607d4000005cb800000b52029b81c380a6e035a000001f480000009c00000019e146415a200c300000007e00000171c09d80000025d04c502b900674000001f380000030c0000038b83e640f14023700240000002c0079a07c9807440ede05c20b5b01e78062405310000000d22da4161d00420000001f200000000004c801040028000002c9a000013fe0297800000eb209ba0000002f4000000120000059e806a507a9001e000001f0e029404fd43e1801a401b901e005438000000000381000000a5604ce000000e90000007c0059b00c840e4c000007bf016c001fe07860000007bc07480529008880d980000021c00678000007a6000002c583ddc0000002a004600000000000000078002a61ecc00ea05af01c0c05ac0f7100000048016210492008d006181edc05b60aad01ed800fc03c20000000001504018c02910000004bc0000000001944000006f905aa005a000b4008407b2809f004ec0b46807f83d8c00000f620000000000000035a0148009d807380696000000348000001b5000004efc000000be07ad01e4804620000001201d8801fe0288003f000000000000007ab00000051c (by decide +kernel)
  have p9626 : Packed 9626 9831 := part 9626 205 0x6db000d000002f3a0306090603ff02eb80588018f000001b3c00000fd2029405dd81ff20000001201e3c00000bd2006901cfc00000ff500a800000048c07de02a880000020806d502d48153c175c00cc00000064807bc000002a78000007c40b3c009600a3c07bc005a036782da2008c000007f48000028e60bae022b00ef00eac00f9000000000054c0000014b82508000016c6057f03f840f5a07ba00000b7f804ce1722005e800002d120000000003f74281a05490166000000058016f87ed0075004b0159a00960016800000fd70b750000003a815ea005285d880000017200294004805340032013f854740084005407e785d942ed406c6000003f382b16027603a50513c0fcc166e07e582c9002990297000000f68000001f901b0c00001f8c072b00f500000288c000000f70094802940090001181ebc1f84000000a800480000003a201da009880eb200ed0000000000a7e0785035e80000279c002d05bb03ee800a803d80000001680a7a0286813505cf80000000005c7008f40b42008c000000b9a1f6600000067800000000000000c3005080000053a00000009000b4000003bd007bc0000005a00000011816e4 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p6554 p6759) (combineParts p6964 p7168)) (combineParts (combineParts p7373 p7578) (combineParts p7783 p7988))) (combineParts (combineParts (combineParts p8192 p8397) (combineParts p8602 p8807)) (combineParts (combineParts p9012 p9216) (combineParts p9421 p9626))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows9831 : Packed 9831 13108 := by
  have p9831 : Packed 9831 10036 := part 9831 205 0x20aa0000041400dfe07e402820000007f8071c14fa030205cac01d0000000df80ac817c400a50c0900f5001b900000000000000ac2179201488134c00c4029e000000108030203d402c602eaa00c006f9041101ff80000082201ae81d8800000000002a0000001a40000000d005582c4c07d100000026803fc01c200000535802881621081d81804003006f30000009d80000000001bcc5dd80eb2000002b38012029ac015000168206800000bd60bff05ff4206400000818802d00b3401cb003f415940000035a02ed00000009600000111000002f9403cc0b7a802940dda005a00660000008140a92004c807e00000102601e600588000005fa0000059582046016200bb800002f9408100a5d81ec4039800000000005dc049207a1014d05ea80000007e03f9015780a140ba60000052c82032004e00a505eb42db4031b059104058000007c600dc816b0080a000008098000014a900d20000000900ad400000af280000201c0b540807004380000100d00fd01cd41fe40a4b80a2000c8053217a70042000002bb60402000000a480dbc00b280ca8000000b415d603e88007e169803330000009240fba07a6000f05dcc004e (by decide +kernel)
  have p10036 : Packed 10036 10240 := part 10036 204 0x35a053700fc010740000085380000214e000000000628c01a410a1040b021480000187e00720089807c80302020a005280000085000000427809060aaa007380000102c018600ea0100e1890078a0be700d480e3a02060058803a807fc0c3c800782ed01056029a0105009780000000001e90000007bc071a0000000000334014c0000001e002640000015902fe80e1c04df0c21000000906015601c5c018800000000084300d5c2112168a01050207c0000001e0c2300d380ba80c1201e0000002106009f800001e7815390813000000af80064000000d20000020fe000005b5025bc0c2a107d009d81f7400000a980054005d006cc0000000000000000000750181041dc0e1c1545083b030c0204c0b9c01ad0056a018c1073059b004b0000001ce02bd800000f8a0385800000000100607ff000001e480bc6000002bc85988012c0000013741f141728083400450021c1554020603f900d9820b20000010280000168c005a0172015d80000000002bb0000020c2081603b880000150c0802000000770010e07d2001f817e8057403c6000000120000001d10000002f8000001a4020b05a7820ac005a000005dac00be (by decide +kernel)
  have p10240 : Packed 10240 10445 := part 10240 205 0x5a900000034810920000087e8192001bc03a38c0f00000094210fa0323021f00fdc1923043e0640800480af506414000010bc01560393000f80000035a03d682b9221e4000005fa063880000026100000073805340417887700000218a0000000001590038110eb014d0168c00000c7e01350600c0f5a0000060f01cf8176401fc0064003480000006902b98000021c60000062700000000000e70b81021c014c10000041d0000021ba01f20ad700000108a010805a9004c817c8000002cf0016821b2039c00850000000b410d700000082801d60bf4004e013ec04ce00000000002bc00000762039a803a80f840231010d00690005a000003d18634c315c07320c7100ac800000000086580000219400b4013e02cdc0054014a0637006040000018c00330000001cc0000041680468030c10c20000005280000158a03ff00000026416d50b97060e805d810be0000000cc03961887002d000000f6c08160560400002ff410b905e601ca401a40000085500000056a0090000005b18313e0591000000fb00c5c0b8e04158000000b400000408800002ec210af039180048000001540856855bc0856000001b9000000000 (by decide +kernel)
  have p10445 : Packed 10445 10650 := part 10445 205 0x11116470418821cc22a400420091009d8327c11510021000001554000002e282f30229c08310b1f003d80000010419c9810b8332c000001530000010dc03b40ccd82290027611430000006f0009c004d042f0327801a404b503180450c0000114203b105f881858000000f78000006e60cb000000028832dc0018000002cd818b5019801020018c2274193f0000044e42c4611370000021b810a4033003af8000003de000001dd020d400001133005b000000168141908988000007ec01840000009cc000002b50bb580000075c03de044a00fd810c40000058440730085c041a042f00000015617be089380000224a0aaa0000016dc0c18086100cb004680bae00000075800000e9a194e0000003a8318c07c60066000000000050a0073810e002da00a00ba902058078c00cf0012000000000000004460029403cc000000000006006f61115040b00000084c0c0c002700000222400a8043700da40f820888000000c9600000372006900210221a04a60000000a80000110a0c7d0000002160000000f0327800d8000000e1016b40000081f006182e680324000000b5864240046074a00b6044040a1405ab0000003480000 (by decide +kernel)
  have p10650 : Packed 10650 10855 := part 10650 205 0x302a013b0c390178c000001c40225019e010c219110142800000000000000a50468c0777019a000003432234400ea020a020880000000005b18078c0000007800000000010f4061800118600401f8000005a841778058e11990000014dc00b419e608cb833680000054c000000bb801dc046500a5001f82326000008c881a08000007f3000000fd019cc01e603c303408044c044e009d800002d1e0000000000ac800000783032c0030c00b41923044480f06000000120000017582fc61185062e00ec408c20000006902208183c00000000046040ab302ca00000000002a803660027008a019c800000000009fc0a5a117b00988000001d4041c042b000000a3e000002ce8021c08a005d20000060a80ef400000043817102f9401110000045c800d2007200894039c01f000000111022380000065e0630045b401a4008701ddc000003de0435801200e4408f40cc2014a002940000006300000000003660000022c8288c00000000000000b28188802b500000000007e40000000f0100800000000000001728026404140cdd0000022b601b608ad865f807bc17a7042f009b40000087d0000030f00084000003ed021840000 (by decide +kernel)
  have p10855 : Packed 10855 11060 := part 10855 205 0x5da0000053e8155405c400ee000f000002e3e047f03390021c350c000000410000023f2088202fe801b601e011f7003c0087034a6170d00000000008a403de004b0235832fa05fa0070017ec006906540d328000000cc083a08f700000000004620c378018c000000000652001f823d407ad08f2800780000045e05c1008c403500453843c868580348000004790000000000069013380a38008418470cef05bec08dc000008ef811a0000007a70c5d005f40cce000001e9c000002e400000159000d02de400120d2d808ec00000000023102eb80be40000000b000a80d20042c0d350474c04920b74844e8151811d00000014580000038408160192006780f42030201710651c0834000002f700168000005ee011881e7819181a2b011d0006e238e0b0d0433865ec000000bd0b670204419b418960000000000048000001c68000007bc04560693002b80000034800000039005b4182e007e0000000000144002a00888045c064b00a20690c00d200c802280000006b411b503048179c341c000006874000001d4088e001e00a50000011b10333017941a2c0246028901178100e00ae0040801f8042808d6000000b880f24 (by decide +kernel)
  have p11060 : Packed 11060 11264 := part 11060 204 0x54e0357002560000085203ed02358363e0681011f05e2c09280d208c7b0000005640066046c8493400000000091f8242801f800000000008702f04004e000000f78000008ea03e5809cc248a0000002a004ec09f608e500000185400000bbc892100f1810d418e20cd9006600000123f0000048f80fa20000016080120091e017a02ee001b8000000b40000001a40688064e044e8000001bc018f023f0634c06ba1235000000b280000035b8919800000e2e089d000000000000002f70033048bc020818c9045905d7808d400000000011ee00fc029701fb8071c00001a0a02220000003061b12835a00000174c1226011d001440d4c087a014b80b900384006601ad02c580000122100000091009e20078090d832280c14066400000000011aa00690000000fc0594000000a500000090c000001ab80000000002f20465014ac042c0000046700000121403df8000000000c0800f3034d01fb800000000090780000003c000000000000004ec00ea00ae0120c01e61a82090580ee80c06082a0d5902148000007b90000002d00000000004178102c240a0354818f00000077a044c005e8480811ca043c006d8000002c4 (by decide +kernel)
  have p11264 : Packed 11264 11469 := part 11264 205 0x11a60000049b0000000000122000004a9c0ffc0000095100000254a089a0bfb817e800000636000000f180000000009508034807f8014a0000000001b24129e0000012900000030200b7024b807f80000019a00000000002470555003b866fc0000017582fca01fe00000000006300000002d0000004f412540d9c802400654063008af00000000017dc00540d6d04a340a1e000001de80000128c017e8da70013834aa086b000004a240578178b03168000012141b7601ef00900351c007e000000bac0b2800000941800000b6400000061824180db004a00249000780000000001160000024fa00fd83690000006040629000000ec802bc020a031381a1002a0192d0d1d005781b450462002580b5800000000043080bdc05ee0d0400a481ab001cc013b016b0126c010300000312834da24dc000000000033407440936000000ebc08b8000000a800000085c00000000007e019f8061e0d31049983626039309328687c007e0186008fc241801c7016a001e0126000240000048c0652808c4000001e301b280000061f04830027000001b360006018ec24b407dd0181000000000009604578495c0b7c005c005f000000534 (by decide +kernel)
  have p11469 : Packed 11469 11674 := part 11469 205 0x76204a60000070a4000001d6007380000032a02940d23000ac0000018604ae8000001e003de044e8000005c40000000000024000000e4049b0675c081f093e00c3022f8018c00000c2d00618378604bc017e80cb002140d1a097080000006e02070375025d80000064e00000184801e8040b0483004920564003806f904b9c000012e600690000000000000008e0000011dc018c000002238021002b2037586fcc094b022201e30025825bc00c60000022c8307e007e0de086f7819b40000009306c1c0324030c0000003240df2088e005406b0400001836096a80000013600000cc880510091400d10000037c8081000000075009d80c8a1be2060b44b3808d8096600000162c08ac0000008d800000c84013b000004b2401a4092d00d4007680000008e8963000001014051e018b84b0c00b400f605bc8000000001b7e00b40000009601bb502440034800000072000003318377c069c02490100e05ee0000067b0040c301212b9000001bc000000000014d006300294015e0d89003fc370e0186000000d68000003a200528655808c800000d458200400000213065e00000100219da0124800000c72009a0006021841b6c (by decide +kernel)
  have p11674 : Packed 11674 11879 := part 11674 205 0x9241bb709a98696418d800000e3e808e838de00ea000000000008c000009a780534040b023a0e4f04d3406eb003c000002618018c000000f60000004441a4a0db1813440843134700000129812de18c600a5000000d980e420032c1080000003060000008c02682000004d0000000000033c00ff0259c0316133d0deb00d5001ce00aa0085004380000083d0000000c00000017a070f018b4266e1a31033306e2c06d2032a00000266808dc002a0598837f8057c0000018b0381809de00000d470102c12e4014a0362002942652000001990041a3444000004b38198c0000066301830000000900000015d801681b750969000004c94020d1167000000000094c0024012c000000000000000de80aec0284131f013f00134012c0000032f80410127a0e2a0621c197400000146002d0000000d20000010f825bc00000be5025b000a8121204c5000000138098a0000098981c30000019ff023e00bb80000031700bdc018c0cb4038404538000000fc02ee007e00f3c06b802b50000067d4261400000100800ae1a34006e000004c1c033e04740000070080cae0965009f0000000000666000004c0801500936000001a9011ca (by decide +kernel)
  have p11879 : Packed 11879 12084 := part 11879 205 0x12813aa000004ea40ce4000000cf00fe412ec000001f7000003a2c02cd00690026800000e8800ac80000045c0736047281568020a048600af0093000000000000007188119e02e009cd8007800000689000004e680000029400000079402220000010c800000000068707380043802191bcf00d2000000030073f00e38703c000000cb013100af801ef00000483001040168085e04b78731800000342032404e2c1aa40d860000000000054010e0099024fc134c01c20039c0300000009a600000645c00de04b780cc002301bf9085b0db1827000000070e05af016f81314000009bd02664078c0494038d02364743c00000df7000000cfc0000046b0042c3516137706de04ddc385401c98e6d8034812fc03de0076800000000018c0000019ec02580000000001ae8096c0132018d800003732136e069f00498391400000000037b00654085209b50152c0000019e0c798041408f404ba00000049000d21cab033b8258a0000009201110041403301a6d0187863a826c200cc033a80000000000120000025bc392605be02124000003b21cb1008200be803fc066f000004d640e5400000192801680294097e09ab021241b48 (by decide +kernel)
  have p12084 : Packed 12084 12288 := part 12084 204 0x11409ff000000268063600000000003a200bd000000c483a9400000138075a801e61b3a000000678000013f7001504fd40000018102440034800c800000075000001b9c00f3000000ff400000276026701d88137c04e6003200974333c0321002a04ee805e11d0a00ac8000005fa049203ac80060075009f400000044404b6014a04bf804681374000000000000009d404ac06c704f88110a000000bd070ec027c0000019441d74097f0153000000b581254000000290341c05ac0882000000000000013d904d700d380ca8015e034e8132e10fe00000000039f83a9e00d200ab04f4c1344000000c6065e8019e09ba048080618000002b5000004f380e54070809e68095000b40e828db300000083413ca01d5003fc0000000001698052800b40df4073500b4c022609a600000130802700cb4034b000ee014a0037000002568000013bf071444efc10e60daa017e800000d2600000069000001bd813bb00000004804e004ce09dc80000064604398262035c0137613b6006604ed40000000000828172801860000074640000363c0054030900250000008f209d78039c275a007e0e9700000133a086d00a501a280000 (by decide +kernel)
  have p12288 : Packed 12288 12493 := part 12288 205 0x67c045a800000d8c0000024902028395209f60dd90513c017c06870a278000004ec00000e0d000000000033300000512c00b404fd83618049c022800000d098000000001446000000b941a040000027c0783c012004578262000000000006e0723004803b84070201440730804560f0200dc0091000000054022b012a8000000000a1b80840287400000ed3000000ef4005402550075800000ee20061875d80a1a000003b100000003c143306c48509401ce0000003480000050c1b8504fb0059409bc023e04fc850b41c78010500c30000009a0094e00000763c0000005a0ef30285008a31dca025e00b2800b4000000ff00d2000000a12000000b7c000004fa00c3038500492009d84e88261c000006b5019f0507804a41aea01ad0000005be06b40ed301dbc000000cf0096000c800000000050600cea046e00000082800000000002a01a70262800000000008706d7400ee00000e850250801f80a0800000503c05780000002880000281a032a0231031f805dc01d1016a0003c000019c20a048000006240e7e0da70000038e214060000006300c3f076800cf013b028060eba066e409d83b1c02390000004ec01ef (by decide +kernel)
  have p12493 : Packed 12493 12698 := part 12493 205 0x29520000074a028780e4c08d900000000000000000002403288013609c603c3004381a7f14a30000002d80f140483017880000142a04c2079e0527c3a9204a40e0d800000000018f0285000000dbc00aa0000007f800000a0e0ee701d1002f10228008700000023e00330d3b009240f3c002800120000006180000036d826f40db6004684f882920000009060ebd010380000030c026a0000005d604fe001680d683cea025e04668000000000000029100ac80344000001e0003483b64007501ab00000000000000a3b0231c290402640e310520403fc06d5000007278033c0000046380000032405960000004d00183147b0288079143c6e1a52005500d9806a60eac8f2d003e40968147601e1003fc114607140a39800b0069c060e01500256801cc02eb073600000000000000a3780000128408c10000051b4050c051b003f00d2006b4059100c900000117c1e3a06eb01a940b4c006901ef00000000000480a068000009f400000000001681e3c00690f1b800001d38014201460189000b406ba0f0481b2800b4145d0276000003782000000ba0000004c8034f0000002940000093d000000000141c0d128063000001394 (by decide +kernel)
  have p12698 : Packed 12698 12903 := part 12698 205 0x9ae0000008700dfe0ee80262014b80000000007c8053e8018c0a03047e8057805fe0000029e8144608b200000741053d83926003f00000000014f40000005a023e80a0300000f63053c4069c006907930000004a40492017e809a800780000000001be408f7042f00c081d6429d4008401ae80000000000ec0f810056400f00276007e80000066c1ecf04f08000012fc000006b640990000014e104d10000005f400000a6f8000000000024000005364029101e51f1d800c614640f70837980000000002850023013381edc14d6019200000144e00000a6a87198357c0daa000001bc4032c08eb000000a480168000000a6811d6399c00000080c0d68000006ef01ec405cc01ce0eac0075039a80a441c570f270280808e806ed01ed07a58298e022804b781d5000000a32003180b7c1ecd14c3000001158084c0000017b808c0015e00000111005881c48007e00348000000b4028a0a5d80000000008e200ea052e8030c1491051f06a8c290a1c250a5b879780000077e0e55027881d380a5a05f28000029640000037307a5c085e0a0e00c30254406ba0084000000000295c1da600dc802b8385e004600000271804ac (by decide +kernel)
  have p12903 : Packed 12903 13108 := part 12903 205 0x1e000781bd8fe8803980a6e06da41c680000023a007701ed812420a17038d019280a2f154e029902748000000000000036c00e32000000f781f480f1e03060000000800150000000e7000dc0e2e07c60aa280dc80864055101f740d5c0e7e01dc000007de82a82000000870061200700181000000a6814e2046b01c20000014d20270009180000000015390000054e4048c03de0e768031809d800000a9b002bc0000153500000056400001eae0000000002a640915054c005e8399400ab06cf054bc138c0000000000000060c1cde029100ef0051e070e000f054a81c8c00000000009e406b400000a93800001f140054026702a30000000730243c11280a5c00000385834f8365403660386014580a440532000000000132e037b027f00348000001c20000029681dc800d2000000000011401600181800003e94151707a100d98120c07d1038100000015e0000002d000000000151200000008400000492000000d700a3c0906021b000000f8a0a86022b006783962000000000000000a2076c0381814b80000003700000012000000000052080f6c06d41f1200d2027cc39e402220f7680d843b4c0f5a061f800000700 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p9831 p10036) (combineParts p10240 p10445)) (combineParts (combineParts p10650 p10855) (combineParts p11060 p11264))) (combineParts (combineParts (combineParts p11469 p11674) (combineParts p11879 p12084)) (combineParts (combineParts p12288 p12493) (combineParts p12698 p12903))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows13108 : Packed 13108 16384 := by
  have p13108 : Packed 13108 13312 := part 13108 204 0x15aa100b80e700930026400d5009d82b4e0aaa01644760c021c15a500000251409fc0a8e039a8403209240d7a002500000402607350fea8567c00001d790acf000000078000003ff00da4000000c601428565800000000039986ee80acc03f2079e027d8000003150fed800e000000000001500b2c2b26037a077701e70044403960555001680bc2000000b880000023403fe0000012783fae024407b9456280000046e014f000002b120a32003c000000000002d02a002a3c12721dca00e580000148a000000dd47fa8033c15810000005280738000000e1000002af6035a00660000005dc157d04f500240021c000002860000012661d470000000000984055e0054005e8000000000087004502aea03d88000014be070c01050fb900e04000000000ab8800002ade01bc0f39001681b8d156e00000283800000000018787698067c1fc60fca801f8042400480000002a0028a00d20069009060e44000000e707df8050802ac06f900a6c02ac0a8f0ab100000029400000dbd80000000000dc078a006183d461f26038f812480aae007e0fb100000000004c20000006b00b9a0000038e800000612000001f8009d80000 (by decide +kernel)
  have p13312 : Packed 13312 13517 := part 13312 205 0xc900e7057f81cd40f8403a3800000afe0000000000534044400a50000011940000000004b48403806f600000ef880618103e03230245003a80000070e0af980000052800a203330000040b60ab102a6c02a812cc067501b90796802640000011a0045603fc007e010400c7803341038050d02058021601ef000003dd0000015e6000000708141c000004f88000004b0000000000000004ec0524012c029c40000000003a50383a2bbc000000000008c0000001e000000d5c202c000005598000004ec0a9e0538807381c140aaa000001d1c0f680771018f000000aea00000f1b025680000074604f10574404f11c0b00120000006b40114013b00000204c072600000026c095700000ae581bd02b9200000073804c800000a4d000000c3c05f004ce03a101248071c01a401f802acc012c00e6000000a08149a02d601c08000000fc00000ed3000000395073e00b7056f40000081001bf803840e7c1f72000007c9c007809450555001a402ac000000198000006340000000000000016801cf00ea0043800000000017b87f3814e40366000001296000015ae014880a3000000483027603bb8158400000000040101f11 (by decide +kernel)
  have p13517 : Packed 13517 13722 := part 13517 205 0x9900000090620ce00540288c000001b606f781a7c00000ae20b27800002baa000000000038400000261019d03ff01432010800af0018c065e000003db0591c1ca4003c00708000000000000002d00750036c0ff6822b0590c00910aaa108380c90000000480590037c82c7c000002b7c0cb407540570000000000034802760b1d80000150600000e4900ed01cfc03930000000000000057e00de003a80ae40cf30feb82c68417c0762006900b6a01fe083101428106a021c1076056f004c81eb400e600c3006540fe60000058b000002c56023c01a3401201050032a000001068000000000031807980406028e0000004d000541623082b40ab40264018104bd800002c3a0a7a040b003b00a68011403c5041280340048301ad000000b0e00000fff00b7c3eca161a03e604158017400000b05800002c2e0000024900e54000003ae105b01e903c3200000026840882c220d9e057300c9c0000018600000092a071c03e4054380dec009c00000f0782aa80000027304b78000005700000008d002d00a9c0abf00990581c0a870321000000000415402210581012de01980000000002b0c088e029a00ad400002041 (by decide +kernel)
  have p13722 : Packed 13722 13927 := part 13722 205 0x210c0af50e9100758000005a9029d000b001140a4b00df02ae40b0c04da000002d4842f20b16013b03a322d4200000b508000000001038828c80ca8000000ea04d7000002d3a0b0d02a60000002940a6e000002c4c10c4007e0059421481592000001d5026b801380000016500e88000000af02c7c00000f0c00000015003a800000fec03a705a3c09ab07850000000002d1c1cb60b4483b4c400e213100000006015cc0783042b07cc8051e000005868423800000000073d40e34104c0a62000000000021c00000b41808e821390690035702acc14c4004603ba01cec2cfe058e01b3000002160000000f9002680000027f04d1004ec054805070573000000b8e00000000059dc0f5001860000000000b3a07ec059d005e80000000003f7059b8405e077b0000000001670003c008883f5000002143057b059b400fc00e700190000006e40e6881c8800004284206e00000115803b1009b052b019740eee00000199841781d740b1306c6011e806a400ea000002b48132c08280031800000000099600000052805080a230000010682c4e20ee0030880380000019e00c305964000000180264c000000b400000b2b079cc0444 (by decide +kernel)
  have p13927 : Packed 13927 14131 := part 13927 204 0x124801e0000005a300000052816fb059b013381f5410d8810a000002dea0e8f81cf800000000037a076141e9c054c00001109004c800c600000b790000021fc03b10fe100730440c220b0fa283ae62dde0000059b800002184002a106f814a0011000240724800002dd2016803d182a480474058e006cc1e8402841092040a00000056a0ed303d08139e000016e3000005b88000005e2043d000000138042e00b282a54000016da007f82ba80e1c0000000900000161a00000249000dc000016d9103980d0800001f9e00000000014be09c900360407000000b6a07560034800001f1d000000000068421ca05b402cdc428400e4086105b384166000000000753c02880558010900f081f8c09c30046005100b0402970059408480774086201ad00000093602cb0429016c41d38043380000000007620150011d004e00000029410d1004c800000241816800768048c216a019f842aa000002ca000001224137a10c2074b8201005ae000003c900f780d7a02bc00000003c14f4000001d8800001634036c0b59003d41ef0078f023d00b580000000000000000002221eeb0016008e80834019e0864003a80000 (by decide +kernel)
  have p14131 : Packed 14131 14336 := part 14131 205 0x27fc00000f8a07f302550114800a81751112982c58000022560000000002e9c0000003c00354102000c30fe105d2c16a404b60371800000f86111200c300514000002ca000000af013f200000168089dc06ae055e00a10000000001742011401a940856017c0894405282e7e09f603df82c04434400510eef82e780898002308320047e06a200000278800000270005a107d05cdc1554113a02260120c02b80b5203d50432816f404f8080700ee8030c2142027b489ac077600000b95889981dcd04ce000005cb40b7000000000000000f7201d401650021043ec03bd000002d64000003b880c3006740f660ae601a7001e641be01540000029f413d40000000000000044400000b8f800001504171f003a0018c00000000002701b6c171c02b20b8d80000212100db009905c64209807fe0577844400696216a0b8b0000005aa03c20faf0070800000000017b813382e24000000348192816b20054000005c3c0000031b04f08411004ec000002e180000048c01290000008fc167a07da086b000000f5a020801c50065404441706000002e0815cc1d97000001f482e060a9e005a0877c00001701000b0170009c3 (by decide +kernel)
  have p14336 : Packed 14336 14541 := part 14336 205 0x900bb504338000000000bd4074d00e4c455c042c03f1079982f4a000005a6800000294007e0000008980492000000090000017a0203505d700e88013b03c6000000b981fb6000000c30000003a822f6082b028740000002305cd01f740000026e805c0860405700000085200f78044405e5000005e4c06ba00000bb5044e8055a011e0f2580850000007da000000d7405d0014a01e5011582f1601ae915500658000002c4078f004c800000894017884500050a22ba0000086ec0000178500210178400dc21660bc10120c02c4000000000172810440357000002de801e0037c859b800000276005a05ba800000150038e000005de40000045900960067c0b7c0fa200230021c21a502da000005dd422cc1e2703e880510053603de000000000000005dc000000884033c0000055500000027600fc009c0000004420b790000000e4159c00000016800002ed20da70447007b80000059605c705d98029205c40aa2800000984005a03690000000580066050101f2c000001bc02ec0098a2ebc00000000002581098016e083e05d3c02a4000003e4843981536000000a500000033c014c085e4009000000a9b00d5022740264 (by decide +kernel)
  have p14541 : Packed 14541 14746 := part 14541 205 0x23a00ae600230000011cc05da05e10000017fc019e01ea01ff8000017fa00b107b48113000000bfb882b401b601c7000005fd805340b52029042e54000000000bf9800000294000000000052815c200cc11b2800000bd000000bf700ef42fda0078000002fd004ec005a00000087000fc0b6e00c302d4801fe00000234c5f9c000017e5000000c9403b81e6f02c100000032a000010f680da4000017e105d300000030c000002ce00f78044c0096023102fb8000003c305dd884180000022b059b800002fb2028e000000348175c004e082003d4a102c024e0bea8000006ba0434000002b480ad417d2051a80000000002f200bb0177605d6000000540165000000366000008d3c40e20000006183a4401d400001185004800198010e0000000000000230100cf0409803f62266103380524468c16bb007e000000000012c03f5804240be02370800000240000017be000000000028b216600258000016dc0000006905ee8102c02f7057902ec4000000cc0bdb80bac02760483118500f78106801ee087f408b211720462004882170144c003c000000e88000003de0513081240000228605e80453801b80576046205eac0000 (by decide +kernel)
  have p14746 : Packed 14746 14951 := part 14746 205 0x40e013b030a800000aaa00000000003780000081b01c701fb017ca24060c2100000000000fc0f9f02e68180c00d2000008f5800de00000c250000000000148811a8309000b40064006883e58102c22ce00ee012e80000000001590025823e008160532803a80b0400000c1f890c00138000002ffc60f845860372004b014640c1e000005bb00198000007bc01ff00138461c0c1c000000000306c10c202418000023640b5b000002d90078c081100000016800cc1f1a02040000011dc11c608f40034815ea182d003300000305a23af030588f4423dc000007c4460a8000002f7020a02f24005a0afa05ed004780000017a11790076800000bc5034a80f8403c80bef0c0f02db4477c0b22000002bd400000b7900d68000005e405ac0c0e8000000b41172111f0202417ac00d200000000008040000007501d1008a3000011e08201c0000051901c708d3c0c0a02e901b78000023a9000000d2060440a50029a00c8c853801500235803f0832c00000000008200dbc17760b16000000000074400000037000000ad4000007b90600c07c81806000000000041a237f04008175800000e01084f02d6c0000000c0000013981800 (by decide +kernel)
  have p14951 : Packed 14951 15155 := part 14951 204 0x30600c080f7800001faa086100000048c05d6002580000228818a50000001680a8f00000069048d23144009c0c508000000b4189306150012c0740110a000000000041a02df06270184e000003fe07e8400900b2c0516000000000015005fa041882470490218960861007f8182408ac05d181f981062000005dd8102c44040381048c00c48238c017c01da090e40276000001e302fe83f1e062311e502f9400000fe600000000003d80b460027015000bf403de0915003f01842064e0000021f00c42000000ca88c98000002f7000006204034e0906000001aa400fc245e0273022900000187d046e0018c1eb4000005eb08b1404ce0186002b80000000002940261061dc000011fa00000000006fc000005c880000229703ba0872020980000000010a901428015000000c3782d1800000a77060b00ec42278000000ef4000002920000040f80000097e025a000001868000022aa000000678074421430c3281e78120c03de00000618c47840fac80e7016f00012000001bd80000468c016f00cd0207c00c621ba000002e940c2e008c0c2d03e940000007e0069001980e74000002fd0907815ea0372007a005080000 (by decide +kernel)
  have p15155 : Packed 15155 15360 := part 15155 205 0xb5208550000030fc01ec23d612890807c033e00000c7d800000168007e11370012001d921f202acc000010a40c120c7b08f2c402c0b820000063cc0000000000fc000000138000001d88034801a4062e000001770000003348094085ac31da000005568000049d418ea0000063a800d205dc126b0000000240273009b0902823b5005a0629004bc0000000001020000031c6001500ff00c18000018e102970308404b6226e00528000004f8000001ff009d800000849000000528020a0000124b809d818d80000013e004ce43bc01ad0000020e80000243602a9030740c6a21d900a68461009cc0c2b09270186000000c210000007e8108a2476016e02a8417fc05c405a2818cc091003300000000a81086041a01b901b0800000c6408be063180714050700000892805a00000063000828000001fe02490087c117805a00913024c00ad4054d8c5f8000024bd01fe00a50305801d4000000000000002520000011f80534125a18b900e7020f403720000000000690316c0000031680000061c008a118b062cc10d60c1f000a818581814010800c5807981fbc0b3102fbc62b84946000011db0012c09de000002e602a480000 (by decide +kernel)
  have p15360 : Packed 15360 15565 := part 15360 205 0x967005a01248000032a60ada012c0018c000006120627007c84a8a05f40ca78000001ce251b0000089f800000ca600690651c000006320609814dc16c6000002aa8000005940387093d065180000089d01fc824d802f84b6a003c00000010819351137808400000255305688000002b200ea00be03e580c7c193d0000004144aa201260c9d80438327400000000005b047a6020a0000064dc1d6a0000000f00000326a0186025080000000002940000001200b9400000c98800000c960565912b0953824ed024a00000086400000000064b04678157e0318002300000000003de02b200924023800000c57040aa083a000011b3805280db6013202394034800000000017a000000c90211604590000005340be2126b001f803ac0c6e026e82370039c0000000002afc000002ca0000009d817c420430c8b80000182c11b400c6001181894191112770085c0abf22b6061508e7416bc0108101d002280000018602530022800b422290c870305802bc07ab80c6018ae0168190b03ed0642800000000008580000072600000000030a822a40393013202fc8000024ff064101374058e0c5a02490943c0ec401b30318004b00da2 (by decide +kernel)
  have p15565 : Packed 15565 15770 := part 15565 205 0x6080ca5000002bf845f600d2000000a280048013601398000001e606fe001e0102c000019a312d702358000000000174800000148057d80000667822e400fc00ab004ec000000000205832ac03a8042612e2866680000001800ff000000000245a0ccb814f80294000011b5002c400000af5097904830028806f904430016801d425f612f1822140555061a02cd84a8812080000007382f2802ca0000000000118000008820000000001914010200600000011040976000000e944bcc03210000090fc1dc400000440897780318000000a8065f400b60b950861031f80000000000ab0000001a4078c115f8197c468c197a00000418200000c960cbc88ae806f6027600000057000001976002d00000000001e0065d00000085400780000010680f7803a20000030a401540191843c802e800e010c204b7800b8414c02d3023e000000000000000c303234196812380624810f0000003a1000008a8405dc20a6043b8100819640c6312b1004d40000031600b288c88057008f4006900000049c0000029101054033c003600000969c0000024e0cad8111010e60add122d0656400000063114681524000000000439000000048 (by decide +kernel)
  have p15770 : Packed 15770 15975 := part 15770 205 0x2f4019980000115402e2059100d5c19ba134a934100a2816440439000001870003c02b2022a004d0000000001270804ec000019f505fd000000330000000b2894d80000235f10ad03258000001050000000000762131a004600000000001638000007f8055c031801e503b4c11462616045180000061800660000007f82350032e058c8000007660c850ceb80000018c12440000004284c8e002d01110000019e0234605f700ec4263d000004c5002d000000cee02cb00000113a03d6800f0000005700000091b004b0204c028a00828034833ac028e033a80000177a0198000000b100000007e048e00000113624ab033a018f625bc255a08490016805f40096000003154004800000192800000cc40b0d01590014400000165133d4424819440044063f00d9818ec049e800003294186619c201d70000007bc00000ce0810b0423606420000066fc4c040afe000004920187e08e802250160e48f4118a0000066e4085e052500000000001140000001680000043d010e0226066d40234063602f7005a0336610848218825304bb401ef000000eac034819af000004c1a01e600000cd680000098412d282aa800a812fe (by decide +kernel)
  have p15975 : Packed 15975 16179 := part 15975 204 0x23e6001e0199801d41a5200000694800000000000009bac118200de021300ce409481a4e047b8228c26d4056a032dc910834960000003001cac4e0c02221345834900075265206810000017de00000d228000000d008c1000000150116402d004d300a280690059e81a400528064600a50297068e8137c1284099701f2c0384013f01ef00ccc000001020000007382674000004620146401680339029f0028808a403b1000001a34477203e4059d000000c4800000d188000043440596003f0016819740cf3000009ac818240654022e0166e4d1c08b90000068a8000021a200690960c199a000001668495000001a250000005f002cd0486000000000343e00c6029d026c800dc062413458049800000000000004cc8087a01860343800004a2e064a002a000a4000002260000099180a920000006b84d78483c005a11c880558126826a6000000ae0342604c400270029425bc0b2b12b1022bc00000000001f8000017ac0c06045780a1442fc1a0d000001a0c000023820225002d000c611ca0d04804980000068100000681c0000035893358000008ac00bc02850134003250c4e000000840036c06581325009741a00 (by decide +kernel)
  have p16179 : Packed 16179 16384 := part 16179 205 0xb40b6d005a0007800000d54089102388000005ee000001c9816d400000d518010e08f8032e03f480c48489e12ea0000088ec06a800000229011880cdf01b3000006a740000033e02d9c065c085e000000340268002a01a990000006300000000008c280000352c03480057002640000016d0000030480000101400000082808ac007e00e700000486c1a8b04ad0236816c20000095e0126019440483046c800001a0e0173000000f24000009c0139e800000c3802460d3c81f7c0000044a0769835080138275a0348033bc078c0099000f01ce80000018f004b069fc000000000000088380bf40906014c812b04b3c00de00d100bc41a0a120c0075027180268022e0d3b023582205031c09cc007bc0000000013a480f78197c0000013382d480fb4008d04aa034e0000010fe032101cd4081c000001e30000013440cf900000690c007800000027032f834d209ca046684d7200000bfe139082d3c0604248a000001f2c1a6405a782270000000000075026b8103800000cc10023018d002820000064b801900000018d0000007f818f600000000043c219e601dc0d2a800000b0402b2066d0695c000012e285a4825680450 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p13108 p13312) (combineParts p13517 p13722)) (combineParts (combineParts p13927 p14131) (combineParts p14336 p14541))) (combineParts (combineParts (combineParts p14746 p14951) (combineParts p15155 p15360)) (combineParts (combineParts p15565 p15770) (combineParts p15975 p16179))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows16384 : Packed 16384 19661 := by
  have p16384 : Packed 16384 16589 := part 16384 205 0x140401130000008701722126602130000001a406ae00474000000540441126382e3818e40984047e8022635ee007806a58000000000459013c408b8088200000d7980e3800360000000009bf8000006360084023e803ac04ec017f015cc043827a60000018d80000053713fd01588000000e7017e8000019b2022e01fe010f4229508f706a08347802f409f6003484fb00108000009e7020701a9c1ae102490102c000011460d6f81a9835bc0000067b0000004ba019400000157c21a205d60d6c80000003a116701650000000001aca0000000780000275a00c300000004804c20039c000000000451018c0018c25d8000006b40000001d400000000044e84a341acd016f83598000001860192044e2008c0000066700000000003d2011446b1c000005370d630091035820c5a000000000225f069000e1023ac4cbe09e1004c801f81ac0025c13dd02dd8000008ea000006af41a4c04e9041d091c83576021c0000001e000000474000003570003c00000d5b84de8045009e2036f0000001f803020000004ec000001bd8033006181a3405b81231800001a6c041a01e20327c4f1600ee011100000079e139a04ec011880000 (by decide +kernel)
  have p16589 : Packed 16589 16794 := part 16589 205 0xa6819380cd82601000000c244f1401ea000000000000002b20235800000014000009a202ec84d8e036909c940000044405fa008f0206c048c00001189808e800001b4704470000000000288010c800001a0a00f0000003084078c0334050f00ac8000000aa048a8339c03e400000000001f800000d9e00f1824704a42281a01ab80ac8060c0192009d835380000005a000001020266800000d9b02e98366a134581c7009e401e3044a09f100000069c00000012094480d9800000000008c0054e090f1419835b817c4002103658000036542752000000f8425081b2900000259821fc27ea0d9382854364c02e402b5003480408021609f3400000156000000690a03c1a2405d00000003f0029409090000004380f8e00000d8e800000294000012c306c6c06181b1a0075000005054000006c60000000f0000000000018c000003db098e00000000001ef0483001c81a9601e3000006c44459604561272816f8140605ee05cb8272805b20d2600000312400000d3e0000013f801cc015c003f0a0780d840000000000f6c0000035200ff000003f2a279f0333013103606000008ae46c0802940c3f0000008281a8e (by decide +kernel)
  have p16794 : Packed 16794 16999 := part 16794 205 0xaec25b7000000dd40000059409ea41238374e000001ef02f64000000000000037480000035a0000023500624000000f18340800000000003486e7c04ec0d8f145581e7837320171024180000000000000369000600000043e000000c601b12259e008a000000d57000011bb03528087c030f03c2800000150050a0685800000958087184c503214000000660000046da371a00000dc68a3484b1e092406a500c3c00000d7b004f800001a4c0000003f01968235b0000000000cf003de001e0203035b40120079e0dc182f280000064a08ea824ac515c0dc00a1b0000002ac06ce00648958800000000000006dec0144057f023a0000018f6235206db034080000000000aa016f80000007e0000000000ce80a3206dd000001b2c095b02c7017b800001b71015901458029a018c063b0000027b401ce00000003c00cc01710024015541af4068d8db4826b0030c0a1e0000036d003021b6305dd8000012440000063f09e98466e00000000005e80c7601ad0000001981b600c7106ba817764dc40000026a06cd800d21b5d03bb006181b5c000000e700000000000000356007bc0108043200240000036ae118e0dab036244a56 (by decide +kernel)
  have p16999 : Packed 16999 17203 := part 16999 204 0x28860000047fa196e002d00d2033a80000002106db0089c0000262505fd052e001ce000001bf800000558007e000001254143c042000000a05c02dc0000014502fe800000366000000384053023eb00a5049ac37de14b401fc800000000049206da80cb0209426a6002d014b806340a4200730122852e600b4000000138000004ec000002934355e02fd0253000000000049200690252c0000017a00be0000017e20416824180ac8018c046513fb01950001500000000047a00d180000019b0a57c0ca800a8000001b3808ca0000022b010680b2210c202c8800000b7c06f5000006f3c1b6c0000016080c1837a2000006bd02190000001ea006e0351c000023be00000000000d2000000ee80f280000021c000001b08039c0000024a8015e050a00000de30024003d4015c001800fd8000025da00000000006cc0be5049f8148a51660222023ac6efc0318276906c48000007ec14960142800a8288c0222036ec24f80000286e036c0155402e2000000268000000000bdf06b3012780924000002f7c4e30198c0db60237034740b8e032500000376028e10cef066301068375c003c06b7017b80000093913a7002f80000 (by decide +kernel)
  have p17203 : Packed 17203 17408 := part 17203 205 0xc2400000a6909cd812e2070201aa0084800001c2900a50004804ac000009588000012de0c21000a8176813f80e260915c111c1a1c0000023b80000183c0a24012d800004cea096d009c0123414fc000004330915c01b82689024500000539a004e000000630000000000306c0000387600fc0e1f04b78489c06ae022380618048d13ec06f90030c06f029ef0387041dc5346002a029c470dc06ae001e04fa00000012c0492060a8000000000966000002598228c0023006f019980468146602d1800000534049500000055814e409c0006300000385601b900f78000053ac1c2902eb019f80dd40dd20a6901eb401a400000e1284f70538e0708000002584265c142c8088890a804b000000384000004ddc0294036fc7074000009fc007bc28b00da4000000870a13804831c1a09ea07064000029a313268000002f40cf601b90302408580e0a000003304065800961451018d812b400000201011b84c860704000002568230a14b68000005781b6c263e0e058372c28380dc613ea82fe8033c0000000002750090606018007000000000095700690255c0de0000000e9c1758004213c40e0101e8c000000ae000006e1c0a3c (by decide +kernel)
  have p17408 : Packed 17408 17613 := part 17408 205 0x23400000000000b400000063000001af003e8126a8e530a9681ca405228000009d800000023000000ca803fc018c0385000001ca00000008e8000000001c9e02a70073800002a3f00240000000f00c420a83000001c540987002d067fc2a7929b20e4b8000000780d8914428129803fc0725030fc7248000000000e49092e8392226f2009a001c25124005700000723851e62a120679800001bda069615330509024b105b515038090053e4037a061c89df8021c294a06f5821482a6006b400c0806180000125402310000008a20000000000000000002600000016cc01d4127a0195054781b74000002d480000540c01e6003c01044066800be06f900e100054061982a0ca3480000020a0000071c40000038400d6012980c300a87021300150000003290302438e0497a06e0024180b7038dc000013ad05360000003b10a8d071ac000000000e35050b8017403fc135d8000005cd1c67000001248016829be0052800000e3200000000030a81bde1c620000000780000059a06cf052f800c600000000000000488049506b7008b8009301420e2d8054001d412a203a500000000001ef01260056410cc0666066f8a75806f6 (by decide +kernel)
  have p17613 : Packed 17613 17818 := part 17613 205 0x41a027880000000000000e7e8013e0090568b0000004ec25410384153f800000ac3000000510000039ee0000028e073d400001cf502490ab3c0744025384bf0aa3839e4015806eb001f800000690000009fa818c629190e77007080e7604c600b400b54037f008401c38000052ee039101c709d440d5c063194eb0268808911ce60000005d00000000002e381c9e0084000009ff0126400b40492004800000051800000e6f838b802f412de07210267c1c2a0c5d00e40a3f8098409e201860079839b201c6953d826642514099d00690346c000027ea0009005280de4000000000734c00001cd10000000000000250b01cd000001a04026400000024c111c1ccd0267037b4048307da00b00a8e8399400001281036300c840732139e80000000000000e6100e40132e12030000007f8026809960000049f2032a00000e608a67808340222000001bf854d21cbe0222015544e5c0a7a039784d580e04000000000264c0000011d000000e3804a1000001110106800780000009d872d449ce0d89000000000054c0144062589c7c1bde0000025d80318552c0d92000000b58000000d204c7850f004ac000002a0c04144e2a (by decide +kernel)
  have p17818 : Packed 17818 18023 := part 17818 205 0x1c04000003aa8378c56f40e2e015a875480a9c06e4010bc0ab03a9e27f6026103618041400000349875240000003303fe852b0098c144600b2810bc00000000016a819280ab4049b0000015c001200000064500000029400000ad10750c1914006900900000002702553006e022c400002b720a950029400000154039c000000e9e2b3e04de85618067800000861035e8000009bd038d00000042c14f28e9b09f4c00000054004d0126c0e1f0073000001848005a00000e988000014342b45009a00db053b404c5001f800003a5a038e023d00000060c13e2004ec04c80000015f0187000000e94296a031d831f8000000000000074940ac904bb0292006183a4400000214804c854542b2a00000067821a2005a02210000006d8256e026d0ad0815900726000000c7800b41d190000000001c64094c01d1807380000000002df00e381c621d1500208069c02c42ad20e89813b000000c7500000052800000de10000002223a1e000000bd00d68069a0000000003924000009ae063901c163a14019e0e84809900bdc0dbf00d200e44000000f000990000000fc149e0720818de2a6c0000000c826ac14781d0104c5000000956 (by decide +kernel)
  have p18023 : Packed 18023 18227 := part 18023 204 0x4ce0307876a455dc00000000000c800480e6a019e0000001a4013400000278450d2035a000004c203b442a7f01230118014e805be0000039185804000000840000001d00daa076700000006301950acb0388c15a40a83142d051a83b2e2bed00cf001a401e31d96156901950000026070000007081bfc000000b282b780d701d91000003b2003e406f400000aee40264284b0ec6837f800000e6a14730087054bc000001ba057003a3e0195004380000572401f200168761415e001fe00000000000a800000031825080000038e15bd0760400000000015e04bd81acc00000ebf02ba82bb004350000012fc0000131f06510000002f40df50ebc853300c240e79000003924000015e2940d0abd83aea0000011d0120c10bc06ec0000075c8097e00d200910201c013a074583270aa682b4409cf0a6200168225600000057800000bc4039f0eb50000000000d0215d9810bc029806f68129000003acc0c99038703a380294073a025c81c980000000013fb0000002ca000001ad0000000001d5203a30355c05ca0395050700bd0139206c60ead80420500a007e000003ab0099c000004950a2781cd4003c04e300000030c (by decide +kernel)
  have p18227 : Packed 18227 18432 := part 18227 205 0x7ee1dff0000027fc011e07b6000b4000002c40186002a0000000001dfa0af503af80cd82a9300b1011d009cc000006eb000002a4800d502788088802b22976016401da8096c02910ef8809d800000ef804cf8124800000727873c8000003de04de04fc828c800001deb000000dd0000001b300000090c0ef41614804b0ab882964088b0a9e027dc2bd8002400ccc02e413ec062e031b02c680c7e1de100000777c04ec00000a8a00d200744037204f9800ea0000027d00000776c5136133080000a548011804ad0105000002acc04830000027c8199200000000000001dd0000004f880bb810f21dd20589805ac1b6c0ae601ef039883b9e00690ee682a1000001dcd02f1000b40e7c000000000008402d60000004b0000051360084075f009c0578c00000a17001140ee2289600be81b78585c0cb7003800d381d0a000000198aaac0440000004f5000000c6c013801b0876f402780000000003ac809240000007a8115800000063075081db82c29098d06db00000056408b700c300000052e0e91073f004c8181e09060000053d002942bba0ed1801ea000009e50139407c80000000001d40a89c01a608f4015903ac80000 (by decide +kernel)
  have p18432 : Packed 18432 18637 := part 18432 205 0x3b50b0e83ca60dfe0b1e400004df404ad000000cd008fc0000003d853e81dae0000059b8016810861e4b0b410792c049208c401bf00000142e294a00b4000c000000eb2000000d7400fc000003700abfc1e440000018f01bac2c7c0a160000033d800000ea103c7859a002d80cf60000007f8000000420000003b80000000000840b214014a0578001a037c804740f1c01050783c0000293100cf89b34032e0000035d015500e700cab0525878c800000ab900540b28c01a4059602cdcb2480c840384007f804d40000000006768a424010e2cce0000033b40ee81e2900000789c107202fa05068042809ca00000000039180000014a0769837980918058200cf03a483c4200000025800000000013806f30113400000eea038a0228c040206738b2802cb029ac1e1a00000369c590c00000043854f000d200000165003a8041a013b048303c282c1d0000072304d52076400b40000000000000016e03b10783c000002ca024680d68098a074401db000000c2a1e0b0000011280000007e01fb000001e080edf0b28046140a981e06047381c681bb4268e00cf000000302000003a0c000000000efa0a9601e002514 (by decide +kernel)
  have p18637 : Packed 18637 18842 := part 18637 205 0x1a4600c6153900a3800000ded032dc00000d04007e8f528b62c0348079214d701d88570c04530000000001e5a00000f5080ac8146a0000039a00d9c275d007816b9801685a2c0a98022f800003d362cfe0b13028c80a6e1e99005b0000000001386074880e7c3d2c01310183034681e3a00cc03870b4781a3400e8825080000033c2c3e00c603d2006b41e8f01e1801900000090601b282d641e8c068b8000004b01dce04d101e009d0801b8000002880579201a40e16000007a185ab4028b002d0000009a2085201320000001a400000775002240000010814ca82d1803c60179804b03444077a000000000120c09cc1e7b0000000000e040000022c800000a2802b01665039a802401e72033680d98530c032a0273802d8144c0000000000c305a3c005a0a3f80000009f0000022c800003cdc0ed902f5803600728027616808000000002b35074d002a81d0c0684054300f3400001e66014a00b280b2c00000777000000024000000000288452da015902610ae4800000afe007f801200c2604240000004ec00000456000002d18000001a40249011580c242b87000001d884e060a1d014041a0457d40000067b02ad009ba (by decide +kernel)
  have p18842 : Packed 18842 19047 := part 18842 205 0x5780f2e0017000001a8e2e0e013b00000547e020a00000088808140744000001fd43df200d201450000055bc00000b8143cdc09c602cb01a882bb03dce000001ad05be807f50000050f014a00000002d00000016803c6000002358120c00000f3600000143c00000a4d000002aa81c162dd2007e0079e0498165e168907b9c1a7c00e4017e800001ee427b707b90589a0e8813dd0000003840294028800000032c01ee16a407008000000000ae400c307b74000004e616e08056400b409210f6d00000000000f18000003a00a321ed7028b019c8033c00000f6a838e806040000000007b4816dc0501069a8000009ec001e01488541813ce04fe00e047b3800000177006e0000004bc00000f65813080000000015b580dfc000007b2038d0000004c802d000bb8000014fa0186079e80ef40444019e0000059b83d840084013b01e60000016d602d6c04082d7c0db600000b0583d7a0edd07af015b000000e2e02fd028f800481eb9023f0000008b20ed2051e829e00d5c12d201df80da45b040507000004ef001a4169e00c30000000000000053603a14000004620693000000016000001e300000044429d1000001dd82b08 (by decide +kernel)
  have p19047 : Packed 19047 19251 := part 19047 204 0x534003180000000005160ad70088800000b9115590b9ac1f500157806e0000058f20132141f001cc00002e7700000b80800fc2e36001200e70005007b000a1004ec0000009f8b980506a1eae006e03e703d080000017d000007d0c1e3c0000065881248099c0f5a07d0059a20a0b1f3e154c80eb002880f46073500000029a00000f9d8120c00000f4b000000a440318003c03d8c00001c5c0000011d0076c00000e46000001cc813742a8a0b0201ee814cc00000f988000059760a6500000047404ec2e5916dd82e2001380357016a8000000541f2b0a0207c08000009420b2c01ab8044400000033014881e9603ca000000c1854ec000003c3c50101ea40e52075d802a0000001ef05c7014c00000000006ab05628078c000001e9800004ffe01d401a407c680000000000af002943e320f1e013b01aa65c641f1705620387c072c064b0000000000a5c000001aa05b881c3e1f11158107c4402580000000000000010e152c052d0000000000e5205a9005e80f570f26019f0000009e20d3501f08024016ec052c030487c1c0000000000000579008dc038e03e080348000001ad006302958000016f8000009f6c00b4 (by decide +kernel)
  have p19251 : Packed 19251 19456 := part 19251 205 0xa320b2c0015002a8516600e10000013f80000175205e10000005be0216002200618002c07c8000007e840000002d027f007080fd007a580240000001981f9e000007e740d892e8f0b5542e5c022e07b6007a80000000007e600000120c0e9400000000011303f1202ca029703e885dde00c600c300ed01586000000c0800001b0c00000fc780000000000d2000000c6c1de2164400000039c0f341722804103a38000000c00258002105ce40000005a0b3280c9c0f8a032700938510c1f850000006540000000003e405b380048000000d38045629a40379000007dfc5d5c143e8393000001e142aee069a80bb05bd4037b000003dcc1afa2b92034100000030c0000010c858d00f3703de020a802b81f2c2caf0000000003ee60231053d0224c00000764143583ee01eae0f8a005b0000003de2d130324800000e04050a0b0607dac0000021201ef003483eca00000135013d4000006ba175080ef416282d7213f080000047c073e025f83d0806901f62039187d840a5c00000000003483ebe0000016d035c40000079e1723814e801a414238000003b03eb20000023d0ba58173404bf00f280dec0bdc16da005e800001eb4 (by decide +kernel)
  have p19456 : Packed 19456 19661 := part 19456 205 0x2de4001504c207ff8009c000003a20a47c0a5c004816230000000000db3000001dd01f74000002aa000001d7c0f8a0b910ae4c522c1ff5017c01ff40000168c002d01ee61d06000005ee008dc064a0507000003ec8021c05be0ff7000000aa4056a0000000000000053605708139827e400000ff48b70c04d800000177000005aa21fe601d7036a8000000000550801681ebc0daa01ce000005844033005b70141c11620fca0fef8000000fc05230000059f007e00e790369c0e285eac00fc07c5801501e6c0aaa15b5817485dcc00cc000007f581f6207de032e80468017a0000039a8000028e90a9b002d002e400000000010b0bce80294000000000367808ac07860000029c414b8147000a685d4200dc0a5007df0000000000fe40000014b8044a000000d20b958152e0000146b8bb242f10019e0000019c8000000000299002d0002a024480000052800001fbe000003f7800000b3603f782eec00d20564037b0000000000522036600a685dda06f9054900ba6009c016b07c50096806220486028c87ecc0ad4178e0fd902eec0546000000000000001981faf0b9502a3c000003720034839941fac00000000036480539 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p16384 p16589) (combineParts p16794 p16999)) (combineParts (combineParts p17203 p17408) (combineParts p17613 p17818))) (combineParts (combineParts (combineParts p18023 p18227) (combineParts p18432 p18637)) (combineParts (combineParts p18842 p19047) (combineParts p19251 p19456))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows19661 : Packed 19661 22938 := by
  have p19661 : Packed 19661 19866 := part 19661 205 0xea040a804d0072c050a17fe8031801d62051000000f18000000c801fb800000228144600cb00a6800000f6d011700ff800000030074b80000021c099201e6040901ffc018901f80b00417e416ec000f001204086035600000810c29790fdb00000000002642fd3000a8000004920000000002afc000001840b8f058f80a920645101d014c807c42f770000037381f7204da0af5002301b9c0000101b000001eae010e035703a8400002033000005ad816b8000007df02648203000fc164702ae40000202e0000008c457bc0be201320000000b400000000014e40a9c04dd012603ee40000000007e902aa80a32056a15978016817d0008d0000000000000163e1011007800cda16ac05eb0807c0ccc201f000005f3a0000000002370be7800c80276022b01e30578a0ab301da00000178a2943020180000402c0118008c41254037820150000000000dbf0f7a07490014440240000034f8034800000402016a0aa285bf40096033482f20155e010e16c381f680000200705ed0035a1730000007d10000000d200000000013c400000f2706dc8bdd82f8c0a3c009c000001f140000000002a9c17ca0186002d00000018c (by decide +kernel)
  have p19866 : Packed 19866 20071 := part 19866 205 0x307f023a012a80a9800790408c0000414c000000ab02b20000017de003f02b74102c07ac00000000000d20000015c0000002d606fd80000827c1826052200000069015be000002a981e180000038e0267082680000068504fec000015ba2d1e002d0305803cf0000000001524000004a702b083b381e0c00000012037c82e44000000000104858ca0ada0783009140aaa008201650000016d8000000000148801200682000781658103e12b102b60c0f4047c16f40bed40078000020850a75826ac10420000029b800000000156614e08037000000a9500000000004a4027600e382f0806cc037b181f8207c02f8067f00000538201080401027f007da000017de0000081cc5f3c02f304e60018c40ea000007cb004920a6e00000a8700fc004ec002a000002ce801e80000103784bb40faf01560000081b40000077a00000b8381d6a02bc0250800000000000017e981284044403f400af02018009c29a6002405b700000029900e7008c400000acb00000000007ee0bd603a704076000007aa0a67481785fc603f9000003ad409361734102d83bb80000023a00ea01590583405640000002b2063c047a102a800000000 (by decide +kernel)
  have p20071 : Packed 20071 20275 := part 20071 204 0x34200000c26441f4021c001f800001f8a107e17df000901c44105730210000041f20000001e0186809c00afd167880b4c03100000006044154202a0387034b81cfc01c80afb152d040d800002ecb000000000005a000000a200000600c053e186780750102c0ef60c1f003661f26014400ff00000000006ba000001ef000000618070c8ae4841ca0000017e83e4c2a3f20df000000818037400dc0000023dc00b40000017e838582f9420de01758155405282a3f02e60133841b6056a00948000000000ed3012300ce40e1330660205800000268054b034882d480df2010200000708c01340000165f8000015de00bd040301e48206c056201ad03b8817fc000000000c21c1c1a000000a805c900168056100000832400000bf407ff854480a1401ef02040000060cc01140000006e4000030420111000004182101d008700000543601fe029e07d4c185600ea029580000417a0000002d04c68309c20bb000000f18171806cf0000000001dba17ae01c080ca8102c0ae607ff082d40e040edd0c2740000017400000573000005a8401ef0309012a82cdc00000807007b003f0041a02490c0281f9a02b9036a815381eba (by decide +kernel)
  have p20275 : Packed 20275 20480 := part 20275 205 0xdf201a41784076980348623404c206270205800002f52010500c1c429c000003da00000559e0b19018c0852c2d640000000000000018c004602c60031800f00f1e0c4d4021c00002a7e07ad0316810a20816004380fc030c9010217d9085040e400b82020f80000200c057e109f000000000005a0163800f0311500000000040dc204c145e109c800005a96010501b900a38107405dc08388c0481c622d460426000005bec04150000015240000187e0bb60aaac2130053d07a7000000000025e002302c3c62840000020d0000000d80f4e1095024180d6e212907df02c34000002bc000005bc81e1e30d3084901c6200000253083103d745f0c014a000000000424200348718802d0620403ae0000015540444000007d7009d8423600000052806900000014c16e9012d8000003fe000002418422e052e05838000004e6051600d20422802e4173998830607806cc104d108883d0800000195019d02c140b28000000000a9f80234000002c105eca312007140000084241f4a0ffa09a3800000f3c00700580820a02a750156000000e38207c0c120b0d0075042060000108103894082a0555188580ac8310c (by decide +kernel)
  have p20480 : Packed 20480 20685 := part 20480 205 0x1e960549185d0c80800f0054f017c01aec00000276059b800000daa000008228000063fc21a200a5001700a9e0000008401c0810ce02ca00000106802140e67000000b3400000bdc043381ab8433618920422c0000038421990000042241252000000bd00000040c302b18d501cc800000186000000eec1efc070210c90000000a80c4f013b020760000218f03f903f6c018c0000041500818042064330012021000000001e0000008ac00002fa3015c00000430e020d0c0540570001e218100000850c0000000010c180000007e2daf01dd02768000000fc0083485f860140000079b8ac381ee40000000003f6c000000c300000034800000000009300000085e18ce000005b40157e06b10844815a82f38077a072a800001e3c31ba18be829b820b421710073006d80000090600ea00c6006140000000000000000000ea0a7d006901ca4000010b305e5016460012157985ee05c7c0b220000013082f94041310b283cb4056402040000000005eda2162187b82c4c2c2e108907f880000072601b600000c5ec621c01e50393009d80000000010ad01a5842b4000001e5042181658008700000026818aa018603cf00000058e (by decide +kernel)
  have p20685 : Packed 20685 20890 := part 20685 205 0x52e0861011f81d2210ce087f01710024400000aec003b807bc0b5200000c2e800000000087e00000007800a80bc1087d8000021f508490ae9c0000093d05a8800000474046d0bfa087b418c0087c09e700000638c000005a7809d820b4019a19278148c000004d718ef0c7d40c942ef2042c01d0a16920000181502d340e1c0154000000000071c321f00630000043c60000007bc8784215c073507d10033010a415c6040b000001694000003d903a080bb80b490000016580318192610ed0589801d4000015bd00348218c21d7031d800000000000003fa0061810ea0072010c40ce45c3a21d20000001680594000002b506482026a0127000000ccc32340360039f03240000003de07170000000ea008c0000087240000039c003a816580a5c082605a1039e40d8200000000003f006f9108a000005d78000017fa00cd842d80622014d8000041880be8052e00000000061ac0078080e80000038432260c80413440000056e00e60000002df31c202c10000001a40c6400d501464203a10da00000000020c40502909c810980a5c00840000041c4633c0b3a082501b485bd617a4015e02c58099c00000000086ac0000 (by decide +kernel)
  have p20890 : Packed 20890 21095 := part 20890 205 0x44aa000000ca8438c0000176600000894814b805b800000000022500583829900d98000017760000000c02ee60204087d8bb0816da000000b40161c00000096160982db45d7a0b6d02c700510018c32820891000000bdc004c8000006180000223e01450b02800de2eb3013b000001090190a0417c10d80cb810b60052842d44476000004060000000fc1035000003d2c000004e300000bce8446e000005b383aa40118000000000434465720150028a0000044643246000f02798000003040000020a80090027600000c88801322bef0445800000c9f1086039300930087002470caf043442228041502b5003840000000001308889465840b6110ff063d80d3e0000111100048653400ea00f7821980fa4221f0c0a0049e442203c6006a84308144607bc00000091800000099074d000000138073507698000015ea00000000015f418ec019e07dd03df42214180c021783a6832a9322f010a08844090610c5000000738441c0000038102fd030600870000000a680078220b00000000002bc03480075030d0191407da0ca5009240000220500ed8000016ae00000440800005e2c0c9701b603dcc0000103e080d00578033c (by decide +kernel)
  have p21095 : Packed 21095 21299 := part 21095 204 0x22aa194708aa40000337b00000000001040064005b03b64313800f302db822a40ffc01590290000000210000000de04398000008a817f7015cc2b7a0654000000000219c013807d2800000bc803c60120c3b4c000000000831025bc2298076980318052800002295163b02e1c1f5e000000000448802763196008e80000215c03ed0000020700000000000f3058da07f8000008a300882000004ad0cab021001110009c00c3000001706000001ba01fb8163210d10cd503ebc0ae62fca0c2e032580594000000d703b28030c2282000000168000001ce0cd30c40810380bc202610000004c403d50000044f814c1000000000083403c6000004140000017dc00ea177f009d86674000008688142805be076203bd00eb0000002c60b12489c4044411120000000000474004e113103334000003fc0000089b4000001ef003f01ae844d631d2087180000000004e900de0168c0c9410ca075f021b8013200000064062a8586e0899197d02dd80b280000000000960212400000274803186444225f00c3089785db62c2e00000c99c0048032e0757832f80000001e0c3300b280eb8000001cfc17300dbc0000036f00fd8627c (by decide +kernel)
  have p21299 : Packed 21299 21504 := part 21299 205 0x5a059e80f78149e076200de00528035400fc117d80000306c22fa08750078c0000000000b4059e845ee022200a20ceec000004fe00000152c04ac32fa077d0000001340408117880a64007800210cf3005a0091c000000000c16817462f9e045d804e0000010860000043f800000747000000968111c00000063000000000112f17bd80af000b4000000000000045c6198201110260c33cc05d00c09013ec000002ec193d0c624021c0222116e800000000080a0b3402e6821e4008205ee0cf481ddc0000007505bc8227422d719a888b580894000000000b31c0418088e01950cef8011301a701fb08b4400000ccc03bac25f800e400d2005781140596a1122000008b2c008c01f808070000021f6000011628054062d40fcd0cb708b1c000006de02cd8000000ea0000077280000669c015c089780a682afc33ae0241800004566000003798c1c8224622be007e0120c0000044e0000001ae45760ee2115c80a280744109601c2021780310000000000148209ea04920801019b200000b91014a0028800000899867100294023a100202e400000000002610b5908aa80000000003b6400300168106b003c05ba42c91 (by decide +kernel)
  have p21504 : Packed 21504 21709 := part 21504 205 0x3c9000008d50c0a846a433220039cd21c00001026006e009d81342068588b101a40469c00d201a4002a022aa0082000002130653c053e82c706828039c343603b10000019e00bb5028500968000018e411a2809d8039c10b3000000000003c0f1b08868155400000d1a02f00cc18467e000008998000000b4233d06890070c000003de00d6822880848300719f50585c00002337008fc0048000016a287f3000000a0e19be02120040a68941146081f02eec0a0e000000f3045c40b6e0000009845a5030b4232e00000099c0a640d08081f01a0a1ff40f1218fa800000000008419d9044a400000ffa016d000000504040e000000798219a10a1020d0053406cc196e1191003780422000000d6806540000050100b888c781758000001590bf7c231c02e68000000002d212316000001c1415540816001e0c76804440000000003c2400000181000008c4c0000074d118980c60462411550b9c844e8000002b20000043981ddc0000007804308114418bc168780258000002b20109806cc67ee00001184800000bac0781983f0d04803de1137191d8078c0000316e046080000024c17de0000000001078230103c0046001104 (by decide +kernel)
  have p21709 : Packed 21709 21914 := part 21709 205 0x17c406740000015cc000004750b3100000147416ea85f100a10474a0000068d0030c13bc0118015a8025a1e8411aa11ce8000001f8000005b98052800000bdf000001530611c329704738d2c40b8e0096019208e6869cc00e60000007740000025205ee80000026407750c21017b8008c019e013b00000689c054602bb0c1fc17b600000000046140000026404680000008341a5802eb02bf817b200000d20005440dd405b908c2807500000000000e700000470e04ba0467016a4000005760000034980c880b6a013b0000047040000000003bb865d60171044acc1981e6c000000b20000001b0035703810237c0000113a0000000000000335a0451064ce01a4027608c908dd8102c05cd00000012c692c09ab00fc05f2800a21904000008dc8000010e3020d000000754004e11b7844e846da00000000001e000000f2d0000022880000000005e7004c80e2a05d600bb0027c01c80bcd02f70000060860000028680000012e0000192308d8c00fc010e05ee0000002da2d7202e381734179400000c0800318000001320000033300f27000000690303421c600ae16b90096c000011ac069940000013203fc0051000000b94 (by decide +kernel)
  have p21914 : Packed 21914 22119 := part 21914 205 0x105407b60000063a847fa0d4111fe82d1809ba08b3998f0018c0a2800ea00bd0000008dc310b00db000006aa400000d1d08fd804bc02ac04e7000000460161b8235800000000000000ff01be4000003980000064f017f406a805fd00390178405ee171788fac04af119200000461c04ec000011e084248660607b18555005c80000104a08d48b89807fa0c6c01fa067e8000011ca04e4816a40000072d03d80000001d4000011ef861d00738045c06a380bf4017200d2014d000002094000000690147c696c030c0000023d8000023d3000000000231e197407ad03364691e30d906a5007b01eae072a00000d0f823d0076208228000069b4108600000036022f2111a007e01be423cc0000022b00000318c00001701003842e0e05be018600000051c11bb021000000669c0b2f8000047880d4823c3011b81c8c10c8061805f5800000000004d08b908ef800000bea0052807f804ec043400ee8d44416f834c60000040ec0000004208af0000011dc34da006f81590616210e90000045b820f401c20d4500348474c0000028b00000234c0232862d02f94047400a500740221e475c2dde0475800001a0408d602da01e900000 (by decide +kernel)
  have p22119 : Packed 22119 22323 := part 22119 204 0xf780550000000f900000306c6a8e0000009902788048a033012270237000f000e00000091340bf40648007fc47f818321aea00b603e3435e810770000000a83409075908f700000003c0000005e80000003805d708e3090fc00240000026700000112806bd88a300000645c05ee0000000f06bc60000000000000243c07c3885b0313862ca0c0617490221000000c7600000000003720b5e0203000000000019319b78175800000884000001c08025a0d4e013b067d00000052b00ca823a000001ae2057602aa8181e05fa0485827742e80242a035703038042c000008e5000000f7800ea08e703df8000005ed0393007bc6a7c06f908d180000027e0a9a005280000056a01da1add823580f7b000000f5023b8483c0d1200cd004b000000c091a550033c0ba40000052d826d4012c05bc8241800000000087c0b9941008626600a100f3008f0005401c988c2800006a7a01ef043e02358000011710429003c00bac01c81207000006aa405220000048180cb831e60a84862a8180601ea00b8800005ca6036900000034800000000000000000480a11b2009481ed82f9e05250000046ec04ec2e4a1a0f032d00900 (by decide +kernel)
  have p22323 : Packed 22323 22528 := part 22323 205 0x4954122d092a0000063f61232006903eac0000341106b302b98235401a400240691a06cf00ea0bc6492880000000000000182c019e1b26003a043980000249e0214830cc000000000d7500f18493603da061985e3833a8053a1b01802f800000000013b0476c030c0000124a8d8880ef4124819fb007f8000031dd0309000001812000000180034801ef248f00ae00b70000001ce0346c0e2412460240025f800001a04023c0000043680fa80294000000d4823cc02e2124300000000005cd0000014dc639200000ce20000003de053703a68358c0fe405870bbb030a80bf4014200000d15801381aae02cd000000000035100330450c05161b1e02418061823d202b2123b847e800000015000002120698c0000013b008280e9400000613006300e2e01fa01ce83084009000001b170d8240b9a31ab0309007ce0000022408e301768030c01860000000000bf4000007cc800001b120012014a091981f02351600000000018420000000c809ec000004320325014c40c1835bb1aca80000210c164d122d010c807b000fc03cf0245c0000319200000ce940a62000008d300032000024570000022b800000000000000e70057c (by decide +kernel)
  have p22528 : Packed 22528 22733 := part 22528 205 0x116805d6000000ac800002f8e09018000011d4000000000034836b124f9000c0035c04ec049208d48000049d400000be14000002940206000000270013136f612798217849e400a500000dbb869f612780000093bc00000c9401ab824900024110a0902800000000041a004b003980000118f12748073849ce01c300000046000000fcf08af0938400000d98016b0000000c800000485012485ed4119e02fd048841104008700690000003fe000000de01f980564092d192081228000017b0926d0d184005a0000000000d00000010fe1b3509354171c3552126a82058060c000002f5805586d7a04541a6783f180c300db000ff0000011f805be0cbd000000000011d00000486435440000126582396018c0000190780000000008ee01f80310833e8000000f78bd18090600000000000006d440150000001fb815d6041a010e000000bd601ef06bd000000e4c0c3f00000169800000d920076867b0497407f3000003ef41a16053f02d3004140000179581310000001fc04240245000001968061e000000ad41f7400001258848b84962000001ec020586b0424ab1a2b014f4244235ee02418000010a4026a021840e880678 (by decide +kernel)
  have p22733 : Packed 22733 22938 := part 22733 205 0x258046402f70004e05240000000001260030602d002f0833a8060c012803ff0695018de0000021e8494833640222057e80000000017d480c300118118800000000015180a140c6d00000240e1ff20000004f8648c0c6c000000120950c2116254101d88126400000000095006bd8014415bd1a74894f8000011ca036a0bf7c000000000875031f81fd403b100000129c0000041403fcc43a8000019c2003f012484a6a124e00000182c000001c500000015002d0000004950033002d0378c80000027007bc252e0c3f000003478185602a7800000ede121200000318c66e4122e195500000000003d680ba0dcd8237e060b0000001686d6e00c600b00000001a400001291000000120063617dd84a4000e006160465003180276367202fd00828251c0b3400000945c00000596000001b3c000034b300f302c24054c35321948811700000128a00a5c00000444000004830067c006c00000dbc094441a080fe100000034800000000128705cb80744000000000942c04ce01e60d120000000000000001f849680c1e0a1906a38941c000004830333001686dc42f9702cd800004a04092a0ccf015240000250106dd043440108 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p19661 p19866) (combineParts p20071 p20275)) (combineParts (combineParts p20480 p20685) (combineParts p20890 p21095))) (combineParts (combineParts (combineParts p21299 p21504) (combineParts p21709 p21914)) (combineParts (combineParts p22119 p22323) (combineParts p22528 p22733))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows22938 : Packed 22938 26215 := by
  have p22938 : Packed 22938 23143 := part 22938 205 0x37410000019a005b40000042f0408c00000b94059882490000002ee375a1bc7819181908081008af000004b3c0000017282e261b3c0000000003228000003fc000006ae04b3a000002aa81b806edc372a031d81158053405cd0000011100966007e00cf009d800000456000001578000003b10df9000002184000012c900000042011ca1825819080000258f01d100000029436c6002a000001be415bd0591024a80000061208e50c1084b12000008868000003881ba400000320800000235020280618007e364e12c184a58303901e41b9300c180e9c00d200000165009360000062b80090000006f081d8808d005940c7e000006b820c120cc6080700000000001ad0105031f4201c2576051b837b018f630270034800000000014a01bc0099c0de400fc0d2604a24120c000012b7045186612000003e5895b40000095a0db940ed8073801fe12b503778000004020369049b400000366024d81ed80b7c00b4048d06e786a3e09378c23831c800002562002d06e584ac20000063a80ff00fa21bc202c104578000001111b0b00000102c000000c083ffc378c00001bb1016f80000095608d78246818e4126b0013800000000 (by decide +kernel)
  have p23143 : Packed 23143 23347 := part 23143 204 0x1ad0039c1146094b022e405c4021c04a1032a40710000019e380180032a033c04bf0000015fc08220000000b400003876041101c3812fa0258007e02cd80ec40ca61c35097c42304070808fb800004bde067703cb003480cb812f601a400ca41257004e00000e1544bba000003e880000000008be043083288039c00000278800004bca0000030900f78000005fa000000510000012521c07037f8008c081d92ef80000000004831852897740264026c00000000001a4000003c9037a86f0c25d900ff04ba800003732031201d644bac0e02089580000000005670e0404a880000005a00a8014a0118807d208f282d30309c25a70000005d00eba0000049200000193200000105040c80000112b0000012e40214309302288000022e40000004c83550689404a5000002508102f013b0cdf0074e4b84379f08b5000006ff602f40d890012c0c3c00000000048d800fc0eee12bb8702866b225bb01e6024a8702e0000000003438014a082a00c3011dc016c0c920000001c0353800000da5030780630129612d90000000000099040b0480400b437e60813000000414123901db02918135c096b1a13002640000 (by decide +kernel)
  have p23347 : Packed 23347 23552 := part 23347 205 0x12f0079201c70241000d2123602bc829cc7134124e004c01788083438b2030186ee822ce0d84022080000029413260967020d038e001ef01e48dba84c9200438048001ce063c004503f909918000000001bb304ab40ae61c2200ff000000240121b0000000cc25a40000037f009d84c7e05e2031b0000016bc057600000263c0276000002bb069d823940811131c80000624604560381023f000001c42800003648131a0000001686018000026330db241248023405941a09000002630000000dc8388c12ef025a1a5b002e4105c12ed035e000004c5636be131500e8819aa05d600000074402841c4a00000000011e8023a065b8466801a401b306210183c0000362d00000de7820ac000000a2025c8093812ca08a9802a00000064a00000c3fc01d40000032100c30710a02b804a60986425bc38a301410000022741bda130b0180c03fc00b4005400420369d01fe016a8000009600000003180ae070261308005a0463805e40c390000000004c1a12de005280000000000690e0c432b816f80000093f019284c0e000003cd8000034a4260600000072c67ac36870000000004c06029100f9018fc000000d203ed026000000 (by decide +kernel)
  have p23552 : Packed 23552 23757 := part 23552 205 0x4d5234b7000004b7807c804d500000337823ac0000003c0026825bc0000000000ac8000000870da20030c00003162030a80000067009858e1f034a804c80be21bb18053002ac065f04b900956230a00ea0093011d000d226991c9d016080000062c066e80000035a10890114000006d9e066e1a4c89a4c0660053709450000001a4000003840000016bc07b601a70185400000000134680f0005e8000000000021c38ac10830000019b015040222002d000004d0e08cf0d5e0e20c1026116700000016825e60000007500cb84d040000042180690000002910471024c86f7418be933f00000133e0000094e800006a8c00b40000007bc20fa0e460669800002678095a01f740000010412c70000002a00534000001218000019a20366038d0000000004ce302db019a0052802ae02e90217800ea0000005280000000012ed041dc18fc0000000000420c5880c941c160000006b800001026096f0999811ac0000003a8363022e2010e000000000315926610d0b004281c88063b041a0000004141b140000041c4076c11b21a1a83324000007c504ab00000096c00000000032880000093e000004b482ffa0000066180a280306 (by decide +kernel)
  have p23757 : Packed 23757 23962 := part 23757 205 0x71c4097e015a804200e74021c137e8000026fc00e8000009be86a4a0591069302698000003c5022982f1000460550039c09bd81056005a08fd03948000008e5013b0e1881188134d04bf002d8116413780000046c826641906810b800000936000006de0004839e426eb000003758215a0000018f014d8071208fa064089b9c000026e2073a0000000000a9b09b90039819ec177600000039c0000092400a500fc0268e07ee02fd00000214e39d3000001734000009920429c6db023dc00ea01050e5fc4db20000000004db00000058b000001ad00c0800000130821484c02003f00dec0cc00c7802b20000000000ccc000001f200000014000000034819081b9026cd1cc70393037a518f01363869c819dc00001ad9042781c5c0ced0e524000001ce000013630000005f4008c040b04a14233c0197000007038096c1c8c0675800901360169e1c7d012300000130f0000027d8266400c6002580000016205aa00e100f3c36a80ce705fd0d32c0000000003250000019ce04c81c3b005bc0000029a01920000000000000135904248003204c81c8d804ec07a4009a00000000035040a8700a50000026ac05c08000047580000 (by decide +kernel)
  have p23962 : Packed 23962 24167 := part 23962 205 0x59400000183009c071dc10da05fa09d38000001ea05d70ca2c27500000068d047543a740000074289d340d68018c0435c13c80122000013a5038e00414000009b0813a40000009c0000024181a2e074d13a2821a20000358900f509d08243c0d161ccb86ed026ac0000013b000006ee2384a0d95019b401d4005a00000d5fc139e064e09990000000000e860000000b46af4065f1d1684d080630090600760034826e40000192f0344400002733018c00000056400d2027304c3801d808658e0d016640678272105578c9780c0c37a703278000000001ba400000472c0cbe272900a500000065409b21393800000906000009b302490000002ca1cd4873c80c941cb4804f80ac800000000000000108250e05eb0000000004e3c00000861009a200000906001189c6c029407d206e6001f80d0807fe00870679808ac09a800000019800000d071d0f0000008481d1000510e54800000000191d007b0380804c20e2300000006606e4138702e7c26bc005a00000270c0654270b000001ed81a04398a043086e3000001d0480000115802940222085c823784e0a0e6a138180000321f064a000009c0830fc058e002d02e5c0c4e (by decide +kernel)
  have p24167 : Packed 24167 24371 := part 24167 204 0x12f300000078c00000000000006ff0027000d203390000000001366197b827a4000000000eb3071b201bc0dfc09c30e57800000d351af689e7c00003849000f0cbb813ce1d42012a0062c2714087c01a2434bc74ae36d2043e0000002d009ba02610000001f827960e7904908273c35f7000001248006e000b13c90055800000465000000f7426ee00ba0000000000444000003d6827001b6013c604728021021e400000000015900cbc00000183005c80000066604e30429c6bc61be40000000c8278401ce003b806e8000005fa196501378000039f3023e0da280b2e02fd00cf000000000277d1d5384b48000000000681065820118000009de0000003de05a30000047540c24000008730000009b6000009dd000000f5a0d26046b0084c000009a0002840658044435c5000f017d0398402461d1f09da4388c00d2031c804b04ed63aa200e8809180000094408f48276810e300000413000004ecc019e096902af8000026eb0de60039c74cc00000000004b00564087009d80079e270c12a2041d09d741bc8199109150e97c21ba0000068e80f780000275a00000167c25440d9e04e0c042008be0000009886c48260c (by decide +kernel)
  have p24371 : Packed 24371 24576 := part 24371 205 0x10c227ff04c7c9ff87556049201dc038702732000001d100b0400000d53000000d2024e4331b0723004d80c96023c0075000000000033e0375027f02ea413c2000004dfc04ec0000009604ba826a210c200000039c0000007b0000000004fda0223816d00d6812c8017a040b04eac033c3b2e1b350eb2c03c6000013f3800003b55066d0000018240ed7009a0ebb4669024cc3b56023700000091001e60000004b00533075d800c074fa09d419aa03fc80000667e27db000003524736401140749000004faa016809848088816a405b11b28808280cf63336036603b4027d43b290091869b400000d4609a1001f81110391b00000000001683a6600d1000006e34035103b10034800003642025b000000fea110d030f00e440ea009f20015000b400000bcd0349800002214007e024181c101d7c0d4104ed09f080ec83ace1d930007809f00000019e000000e8800240000034fc037a0bbb0441c00001a7c000013dd04eb4103e05e1002409edc22bc00001d330000004ac027603f4802d6754e015e1b7b09ecc37c80069014a070c84f621d060880800003a38018600000481c22020e9d000003af800b400000321001f80a64 (by decide +kernel)
  have p24576 : Packed 24576 24781 := part 24576 205 0xbcc000006b8867b024a439d6000c0000038e805c10000028500cba00b41427877881adc000009bf009f610bc068f001e017b81dae1df880690393c5092000009d482286000009ce094b012f0000033c603330db9c13b40352826800000120c02af00000a10403de0e3404e30ef88507c0000029640000044409240987000d803653a3e141d80ac80d1200a80055026e8000006b4011b802b80d4c0b6d141a82c88040801fe00000271800000477089d00e9c02140ee809450ceac1962000004ba0000000b4113700000282c1af4399f011880000010405550ee44357067320d630000026b800003a9200528000001a43b6b00000313e1ddc003c00000a08c000019cc9411000002814086e0000014280000281f0000026e8226204e50472800002472000001fb0000013e4281a09b2844943898369201ab800000c5402b51dc881a4c72fc03570348028140000000004a60000005b804ec0000000000924013b0c930199826f40222140701590501a00001dcb81dc00000041a000000b8815d604f10a02000000d26038800000000033751167024f00528000000000892800001aac1d42002d0449408dc05b7001509ffc0000 (by decide +kernel)
  have p24781 : Packed 24781 24986 := part 24781 205 0x27b6116d000001ab872e402880f1f0021c3b74072c012c03ad803de3c6a1e37828a4000028a300120000004b01e3009fb072b0003c00000e910362427a600a507850e0e800001aea016500ad413180a0804f6ca268036601860221003d43a390000022c80000512403ed004801270781e13f5008f00000000002ca144903c285122000007050039c0000066600000000017ac3c4e036002838063c01fe00690a22c000000b4027f0ef8800fc05490a2202568510c05ca1ba08a2183bd001c300ab010500000381606c086e7822b613c50000008ac0000013f0456c000039280000143e839a850fa0000000004ca424cc05a909570018027ea0000011e065dc1afa0b091dd3035f400842876099480b280000000003ed0000027e40000000001878018c0d7b00000dc8c784a083101188f088046e01a40000045480596286b0ea100ac82274000014350e7dc03de000019f980130092401fe0a050000000000582003f00000286408a780000034801b803021b878cfa8252c04fe0a170000001ec000009e98495c000027e10186007083b350000142d800000690000000000069c1d3402a601a040000038e0000032e8652813e0 (by decide +kernel)
  have p24986 : Packed 24986 25191 := part 24986 205 0x3c910daa00000000002b23ca2034d036780a280d9805ee036a4033c28fa03cd000000144092a094e800000000067200000369c1ce8035a1e1d004ec009c0000002a04f380000004806090a3c46fa4026401590513803e60000008280000692a13e6000000fa43ce5005a000000e7051d201ea06d1833362792135f1e4501908000006a505938000051ca008f00f90f2a479a412de0000049e8230a1470000003ba028e0069184ce0141c111c000002fd016f805540a37000007920044a000000c90f2bc39a800001a418a35c0d4a03b60000079680594000009ab00f78784e03fc05910a34c0a0e048900000013851a2089d051a00ac8000000001cfc813301e5c12d2045e43b100276050f14658000034710000019281b30030c00ea01a700000518e000002e986408000037960387028c4000028b6000e00a1809ec000000438f028000005fe0000001e022ec137700000378c01983456001082598018c000003c3000b46cb613a200604000028b8023406c9000003a6500001a2b01344069028b30507cf16800e4377d09fd83970000002e8000001004000013c201ef00888030c0000027e04f68000000001e3f000b40000 (by decide +kernel)
  have p25191 : Packed 25191 25395 := part 25191 204 0x8da86c48009001a700000a548236a0000000003a5003c0001b832d03d480b16026e0000003a80000024901b507ab85296003c13ef00000000029491a8981a4c00003d620e26872480bca000000460000000002943031200558288c000001228201c1b7e00000a50000003a3803870000036fc33cc0000046b03d2001ea0000034f8000005c401c205b50a4e43b20000000000000014200e46149b046a40000010e1ea380990029a054c1c0980000035a0000043080618187e0a4c0f0f00ec423460e4c007a875000d3c000006dc800007044144a02250468c1e4413ae0e8600474065404ce09bd0000013e704921a730a4940000000000f304f6802b80f4c007500528000029211c098a47c1464002a0f37003c609fc0f46148c82cd80000007803d2c4bd802643a650cb70000009560000008f03810006929160000002400d9604ab000003cd8021c0000148984668120c04d41e8d008dc000034cb0000050a8521e0000006904dc40000290d073e0290c11973c961d6f0165852140972148480000000013f204a880bb80348038e02850124805dc0465036b0620c0f2708cf0d2e4a3f8000000000000000002322 (by decide +kernel)
  have p25395 : Packed 25395 25600 := part 25395 205 0x444000000a401eda1eb402b20a4d0a6983de40000000901c700be61e8c034987bda0d6229a30508ca688000039a21c610514414d000bc020d047580000299d0f6c011583cdc0042000007b1852e600000216000000924135f03de008e811d31412007800dba28fe38b300ac877481b1803660000023a001f800000000011881bb6014584cb000000000050a040b01278008c1ec000000ec1c01140996028e816a80000298a000000cf000003db30000010680c940f73011700000395205ee000000d58288600dc02f7000000a2814850a35050b86aa40dd100000a5fc264c000006f6007080090000001e28238e0000145e0ddd0a5e400000867000002d3c01380000001f800000000090602878a5d430660f1e01e500000045c000014b906f780000064503cf003f0000000000a050279e52d4038d14b681b9000000245022b037381ebc00001c3b80000015c00000357000000000001c1d68803980000000000630223806e6000014b18034870da00fc02160a58400000e52046e03d5c046204920a23800000444295d00000016807080000051f00000006e13950126001a41e3c00fc0089851180000045000000f5e852aa (by decide +kernel)
  have p25600 : Packed 25600 25805 := part 25600 205 0x41029ff0064037f807b8000006ff8052805c400000a4f00000076829fa000f0a7e416e43c33003f035f41bfa01b90176800000000002d04ea00dfc135c000001b5000001bf603f90e4c078506bd603720519006900c441e5a02fe8000053da00001ef7823ee1104022209fd80f3c0000021c09fd80000048a3dbd01f2c4d5816da03cf0a6080d3819ec053200420ef581bea1c8e020d0000078240a320000007f818e200000983003de003011f102968000000000a7701f101ae87c941ec6042f0000000cc000000c60e4340000009008f7001cc7c7639ea14ea8118825621eae8f4b07610297e02b500000043800003903036d80000539e0c6e0000014b86b7c09d40348010b800b4146602fb827f6539400000000034681cec025202290a71c00000118829100bf406f63dd2000000000000029c31df30a70416f8143214e08f60c29c009a20d6b000003ce409060294001a40834000004e602e3813f0028e1c728f79c0000053709e100208000002b200c301d7002f406db000000000763c14910477c4bb426643b3d00240d64453621d6c0000000000794017d05160a6b80a44000006f1800000d2604f100000f14808ac (by decide +kernel)
  have p25805 : Packed 25805 26010 := part 25805 205 0x122101b8054a829be270c000000e1006cc000000e602b98000002fd09f40a1700b28549c12211f7704c7c294a0e19000001b307dcc09360a5d80bf00c1200001f5d8549029cc2a47090f0000073463d320a1900000031800000000038587d9a0069009c00ac83dcc0000151f8007e06f0000006c201b7402940a710000000003d2400000243073281c2605221f3b019f80000151c00000efe8297c08d6151b0f22c546a137a01920303c0b36001402630000034d40000005e81be8043804a60d8f0a8bc0000035a0a608099000000000000f01be4544e00f30fb04a8a800002a29002445f2806d807c9829900000241e032005230544877be038300690e8c81f0a063604da00000092406f60000005440079004e039c028be000002df150e8120c543600e380000382436212a1a1cb380000000000000301839a80a0e1db40e9104c680de402e6036900a6800001b07836780000011400001db9802d000000a8300000ecd8311a0000014a013680e0400001b0780e040e3802fd00000000028aa3a3215048000015040ce41ca70a7e800000e02076a0d81806660536020d020bc0bfa3da20f9f006e8063c06d500b1014d00000 (by decide +kernel)
  have p26010 : Packed 26010 26215 := part 26010 205 0x3a3e07938553807bc004e000000000554e1b46820d007087614006e078604914000006b70a830533c29f609b00063000000a6403f7023941c083c282a9e05cd07dd0040e02760aa700000000012420107c052800000a041f61021a802a00000154980000092400000a8d0aa5400000222048fc78301c620000037c8f43c6d7400b4000000168392402c100000544c54cc1fa407178123c00000000011d014b87e2c01d903570546829043eeb001e0e7f4000000001f788aa1800d20a32010e0000026a2089d154184e781c8800000a8300378000014c1000c0520854fc05e2030900000000006cc1b4f854f000002a7b1e77029d605943e7609a3800000a7c0919813b027f0141c2a7503870c68454ea00000a9d029b80b7c000000fc01be473be015e017b8033c1c4a0000071280000368d0000000000d08000008b203be00a24293439d5001f834f8000013920000015343e5c0e22002f8000009f800000910800001d581c9e000004d080aaa2a6200000000010f2044401a10000000f0149a00a140204003a00c60000051f413c40000152d004d0190200001b390a9647a9c008700a80ea7800a200000297000000000 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p22938 p23143) (combineParts p23347 p23552)) (combineParts (combineParts p23757 p23962) (combineParts p24167 p24371))) (combineParts (combineParts (combineParts p24576 p24781) (combineParts p24986 p25191)) (combineParts (combineParts p25395 p25600) (combineParts p25805 p26010))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows26215 : Packed 26215 29491 := by
  have p26215 : Packed 26215 26419 := part 26215 204 0x5550000055fc00000483024d80000034e0330054481fe2058686658037055f23fe200a8027a80a640e52000001318191401ef00000000055e60184072881bd80fb406810000008283f7000000feb00000018c12660102076980aa606ea1b9782aec00000000015900000007e07c4012d051481e480ab91f9b04df8000001321fdd810f80e4c1f5e055c80000071c04981e7681a5803de0000048c0fd2c02f43a7500ca8000008c414ef000002850000000000a758000055b60000014d04974099c06f90078055b00000044402cb011b81c8c14490006003980000156a0a9d0082824b4000000ea01524137413c215678000079a40176053bc02580534096f1efb076380508092b956580000000000c6011d00240000000000000008c40c24000001ef00000000014fa1fcf8021c06540000009002148558400000390078b01fb008d61d9701bc8064a0000035d000000e0400000aaf003201b7800b400000544c000002760fdf032dc28bc0000155b80b28000014370f0200dc8000036e700528fd6855660000030a8000000002ab11e9d84d9401f83f7e000007d88099c0000011f800000b542aab0000001380000 (by decide +kernel)
  have p26419 : Packed 26419 26624 := part 26419 205 0x80840276000003318063013fe008700000384a0084000000294000007ff8000001500da43b0b15a6901c80000128d00cccacf800001f560d15800002a0c1e8c02a4851fc37a42b47018d8ad1803540000000000ca82b4400000516065040000147f025b039ac7bb4379b003fc000002941572031681c8c3d080186000001c08363c13a6000007c02567401ef159a84fc8024c07340000001f83f3400000000010b8566a02eb01f680000000001c20de2414502a2a0000000000ca803cc00000064840187ab22b2e0a6b01cc875bc0ebc04fb037800d5215360381000000e4400d2000000bac04473bbe034207faa1cc440331592800006eee00c6007381a8880543f8d0de30042000480a6e021e824f600002b1f1ffc81a042aa20b160fd0000002b1c1eea81068153c120c05320ab10ac641260004e053d00000562e3aa7027c01430000000bd0000011880000038e038d00000041a02d600dc8fef80a64014404308ac38784e000000410ee6805ee07f8812482ef47d942b0b00a20ac28000000000000004ec05960aaa1583802d80000018900000395c0d68138d049bc000055fe00000357010a46e940a980771029b81010 (by decide +kernel)
  have p26624 : Packed 26624 26829 := part 26624 205 0xe5202c900a50056a00002ba70000003fc0372000015d3000000d5c01860aa68000006d82ba3056404f380000090600898f7ec014a0206065d0000007ee042b069602b08043800a815c78700e2aec0edd00000000040e002131036004b03f1c000009e700c080e1c000000000000004920aaa0087003180000008c031c8000057220000080702184789c06391f3d01500206008d30ae3033cc27920000206700000154b2b86000000b9c06cc13c90381800000318019e0dfd4000000002b850e71818d80000080e95c1804e0570412a50f5a05268000015c000990adfc19b400000039076980c6c1566000001eb00000005a01e300188369c02a715bc8df8c073e1f2ca055000000ce403fc008a01cf800000000012482a0856e600001d9e800006fb404c21ff1053040000204600c600000038406db054b005b800000e79000000c943d481be415b5000000df2407e04c502aa836240aaa0561039cc0daa4092051a0000002dc073501650000003c901c800e100bac3e380000003c07a702a7400ff0000008f83fe404d10a950ac480000019e02aa8000000d20f4c00000ec6880d615ac00edc06a80000000015ab001200690 (by decide +kernel)
  have p26829 : Packed 26829 27034 := part 26829 205 0x7d0404e300000000077f60126039d000001d520a260000006482aee0037038b80000019201dc0abc8000057ee00000447001680000159a068b0254415cc000000240357057e412d500000115800002bef0000003a21d3400000acf8000005e8073e050701c8c27ec056a0139879980000400e15f4800002be80bf90f7e00984000000ea00000000020a8000009ee80c8a14f8000000000af8870d400ea00000eee80dda000004b305688049e1569013b01c68207c003c000003c28010401a8874f015c0030c080a80000085800002bd7000001ed0259202fd057a850e8074e02db8496810982b3e0e8e0069000000ee809ba0af4082581d3412c6000004f9c06cc0aaa02130202800000000052608228258600002079054180ad40a8e007b000003bb03e31001e102ac01320000050705788792c00780000000000000000001c7012c004920ef400b901ae801a42bbe00000000006eb0000018f007a8577606ba000000db0078c072601298000000000492026d08168117c0000000000bdc1bf80e9100000f85806120000028503fe82bb00bea1c158576000002baf0f6a02b5806b414e204a8801322ad212360000002a00000 (by decide +kernel)
  have p27034 : Packed 27034 27238 := part 27034 204 0x57e058a837c8000015ea02310508c0dfe2c51000000c5c04ec1562007380000399400000fa201d88032a013200000fbb858960040962480a3820a0000001518061803e806ae1fc1081ea588c3d4a029e9046820d00000044e857580000008c00ea0000001ec025803a3874b80000003f00000b0c400000ebf0a3500390008c0000075f0000001cc000000000b0e400002c3700c302a481d7a015e161b1048c018c3c46000000d980e620186000002aa8018c000004ba012f083161d2202f70b0b800002c2e00d6807bc585a00000325853ac0198000020da8b0a8014a075c0491000002a321c6200cf0000010500f94050b81938000002b8000001a401c7a140f0ad18000081cc000004830297000000276004b03cf025bc0000058380000000009738000050282ae4009000000e2c801ce00000ade820a80bae000000d2009480a2c08d101aa000005826209a16098000011dc15d500690031820b4088e10330000006e80a32004c84b7808bc04a60200853643fc42c0a0000081d85814076401e3024182bb2204c80000b01c25bc08ce0a6c80000014a08b2012e801e000000ad40000001f87e3e2c01020c00000144c (by decide +kernel)
  have p27238 : Packed 27238 27443 := part 27238 205 0xb9a159a036f01d8800000df2084903b880d402ca6000000960594a15d501c2084da000005cd00120b28884ce04f504c743dc801d40000005280000395d15210000011780f18009600000f348014a424502b704c74000015ea000001c8c38040a5c0000000000ad40000010f82a3a000000000273055f807a42c9103af829f0038400690b24000000000000004200087c000008e90613041281db24182076c80678158b152a0015005642bd408d9001d40000098a1ed2029a00000143c02628519007bc420415bd000007272036c0b061640908e81f68203600000b1fc4114005a01771039858f2003701da80000128a1f64061083b4c20b4065a00001074c2c782112163b067d48442072b209d003300ff10b130000000002864419d01e7842283f24077a000000e8812f32c6f00411082458da391e03758000004ec3c91010f402ac00000ece07d60000058d2000000c300000000002340e45409bc82460b1900240f21c08e82076163180a4841a9065700000098879040b180000022c81d9404ec162f0fe8c0000019a00000073815cc06d209810084058b43c5f156907d30126c00000000015cc279c02f7000f0000006d2 (by decide +kernel)
  have p27443 : Packed 27443 27648 := part 27443 205 0x2cff00ff0066c000015b6038d057d40e7e09a3877d030fc848a2cfa04b78b3e42bbc426300000077002940000167b00000843c167a217380efc01dc3d4a01e30738009fc0104047e8000000000306101d03be800001f1a09a08000059da023a001e0000039c002760000003482a8a42c60113010542ce8203483af070d4054801380000009d87a6c39b7014500d5c0e8e000003288350c7c440091081f00948063c000003b5106a859bc0000002d085580000075f0000000c0000000001e93800001de6017a0b360000000000ef10e694517c0b040064000001f0804440ae60afd011583d0401d402bc059a007bc3fab01fa07338599e1e8c1665000000000002a00000599806b4424e015f0589c09d8109603910000012842cc702490584800b4000002c4000001dbe00000b310102c819c00d210a703bac000009060000041d028aa0000033181d10000002670fe400dc4132c3cff0000000000e7c0762165d07ab80000015008430198c427c0000000000ec80dbc0663010400428000015d500240b2bc000004b782940f0b4263a152a0abf1089400000b0600000b2b81c9808d60b130e5bc00b00967165580000141c (by decide +kernel)
  have p27648 : Packed 27648 27853 := part 27648 205 0x86e4080a01e38000015a81ee60b0f8593405640509084f85aa006540430802d000005a9c079e1d1f10d681ff80f150424006788324013216a50fac82c2e010500000f6f403740b280ffa0b51410d80000037b0579400d22076823f05808809a0f1609b280a10018c01810283806d85a7e0000000000000000000571ed70283800000294169d800000e6a01110000000007446052e000003c482cdc20fa033a878142c7c0000206b801f800000f1100000163818a6096f0b490421802a80aed813b000000000041a082d03c3c058b000001db0000001bc0000018604330000002ac10ae008942cbe00b603b102cce5a4c13590aeb07f7000000ae200000105407bc1f3e169090c9802940198000000000083400b409ab0037803a8403d168e812481e123d8110c8058f8414c1353029101d3484a4085e0a3e800005a2e00000000102ac04740afa000005a280fe800000111000002c0642df20df0034800002d0f0aab8b43c0b161cf6827e000000a3214ca00000000000002d0b02bf83c0c269a002d0280802700b42434a801e000000a502d061eb1803180000000001b9000000e340d740580c0860214207800000003c00a5c (by decide +kernel)
  have p27853 : Packed 27853 28058 := part 27853 205 0x2d060000000002da804c20018039a8417c000000000333000005b4a000003f302da47c740f360000087d2210800b40b3101e180e0409e20000025bc437d2d9e01310000006840000052800ed02b2c00000ea8409d821c6005a00000f8ac865a3f1e002590f780ab8002a00000b654030c00510000004c80000000016c900000012c000007a600b1842d82d8f0060001f88786010902cd801682d8c076900000b61c0c9c006f1f0b8439841500000009900660005a0000000000ca874fa00e4069710e9c0483000004e010bb85aea034e0000007e8109816c010b0480700f82098a0795000001232437e0090019f8813c02760000000001b7805ee00630000002ee0069046c801c400000f27000000000030c0000029a03de05ae4067e000003c98820c076a05a3023584321047e03b10072c26ee0177000000f247bde037e04ddc0000000000000073859945ad207442041859344350032a00000000021bc4356003700cf601a4009a028502ab00318157b000000b402c4c4293033d8000029dc00000b41815a840080f1f06af00000156004b6028501de8083e0000058700c6c000002760066010e026dc097e0b2f90c6c5aa2 (by decide +kernel)
  have p28058 : Packed 28058 28262 := part 28058 204 0x42e09db00e385bfc0b360b2f80000763e1fb60217010f8000001050000000005bf2036c05bf0155400001536015a016a888d62df5016a40000014a0000002a0051002940000000002df00378011100d710c080ec41d8681290000015063d7220ef84eb4000005640057800005bd416b6053702d601b4e441d0ebec1cf800000069000000690045c05b00b7900000000013aa0000008e8143c0702039f0ebec0f0e058c16ef000000000434b000001d38005416ec0e31000000374013b02b2000001794000007ef00f482d1e139b078f088685baa046203b10073800c800000b2f01b6c21c205860000000005ba20000011702a487cec2054036241dd411ca0b730000008c42d32048616e58589842cc02d000dd0093000000429000010428012c00000aef80000882c07920d368077400000f410a8f00000273610e300990f9882c4209cd8000009f812ec027608120eb380a640d9b05b78000003180ad40000002580000023a0044400002b08000002d0806040eaf05be06bd02bf8000006870000000005b6601580375004387e840000000000f080000056a21830f9240e6a0000000c080f0000002b983f701de80aaa (by decide +kernel)
  have p28262 : Packed 28262 28467 := part 28262 205 0x2e5300000fca85ca60000009002aa8000000001dc585884143c049211230000002340cd200c30000082ec09eb81fa0b92800d205b602dc0ede42ab401810b910000088a416620000001f801f80b460069000002e4407a61721800003b7910ea113702a08212c018c0190800001ecc049707b50033c7de6000005550097843d501070000005705c7401c20328800000000002a00000b8dc279c14eb00000000016a83b6700b4000000a5c42e2021980168000000840000000005c5e09ba013e01f7c0000111a1daf009d82bbc168d00000000001fe000007b1908dc015009e2800002e2807712e260000001685c4c036917128000000000ec406db0b88c0000035a0e79043f80f600000013b0000009840000000000e700aa4069605b803d18170e0000013b00294422107471fd70b8640104051f00af110e80a3e000009df842b82d640000086705c2813bf00be03de000005c1c02fd03c90550822440000223b008c489240f5a051901e680048033003b10000088a444860ecc403fc00000798002f8000000fc207c1703855c829d613b90b6b0b81400000b8101c5012d25c0404c201c5040f00000000020ad81ea80000 (by decide +kernel)
  have p28467 : Packed 28467 28672 := part 28467 205 0x87c05ca09ff0000005340f8d000003e34073805550b8088aa80eb2000004dd0090609d82ea30000002f48a0e221a0b7903bb017500312000902c2845242e9e0138059e8143200000000102180d4a069403d49117c2d1400b421198174c000044a60000077ca1f0e1719014a00000000013f521b70ba482afc000006cc0171c01a40000029582d48025803c0101d054382d72098a000001ebc07c21ffe174581a940a50070200000ba2400000bf70000000000a5601ef026707ab8069c2e85000002bb03a7443da000008a725d0400000ba00124800000b36003480c84000008340000000000e4c3b2e05cf832b400000f7e025bc16c000000000013200d9801fe08a203c3114583fc42e76000001734000009ba0000077700748000007bd8000000000111000000d98000000000e3e822501ef40000010e10cd8137400cf013b0b9ac102c44b500000065416f20000009483810807c058b11454b99403de3ba60000000002e640000003f005080000008c22830b984027c0000000000dec1eea1566172f05b442e0400f007ee0054c00000b360fcd080585c6413da00750000001700b5e007b0542401380b760b748000005ac (by decide +kernel)
  have p28672 : Packed 28672 28877 := part 28672 205 0x3c6c01ce0b6d03ea83ffc05cd016f80000556e000000000061800001713229b81f5021b002490bbe10ae82e5c000005370451042482ef50f9d82d48141f225607d2888f80e1c00001e2d0000000000537021200d68000000001777009242eec016f80000000045902eeb058e0075019960084177480000019e03de0000000000dd40a32004b056880000053400c3078901f4200001ff68089809f000bd07cb05dc0115c000002e38000004ec05d000000000000540bb7037c41c5c0000008884c50000015c845be225d8043800d2033a0000025780000016501f38000007ce1d6a10860192840cc018600000257414100000038b825085d9600000f0b442100ad4078a0000008dc00000000002400b685d94140d0000005640000016001ef01e682b2c0000175c8000003a207590000087682e44164d000781708000000ff0b5b0f06c0f3c000000000227084d20312031b03e4c07f8000003e500d6800d222c4000001590782416d20b6705874000008a1804203f985d6c01ee205500678000002eb10bf4bacc065e1e049759083d002640000087300000000000820000001e00d5600001756800002c9a083c044e80f600682 (by decide +kernel)
  have p28877 : Packed 28877 29082 := part 28877 205 0xad40000039585dcc0b7c177600000bd488304144600001020c0000000017a78510c03dc000002ed01bd809f0014a0000000000000042c0048059940046005a22d581ebc00002f46230f000000000014a17a28131007e003e286b70048017742f422037911a80510038401d10000007680186079681c988c7c0759000008748017400000163800001f7c005403520bce400000fbd0069012a83cd222a283c28063c0d7a458e0b6a85e68000013ce0a1d00000000004a60016918d816ec0000201e83ee843340054000000000118f000001ec016081f72455e1053001680186053d22fd0429001c00000028680bdc04d40000118505cf83dcc17920099115f842881e4c87db00ae0171c0cda231181adc000005a1000002eb805be052200d200000178e8cce03c90173400002f1922cb8807001ef00000bc60000004da06ba03804bc582d8c2f150add0f21c00000bac178980000030c109c230700f1815241788073800000166c0cd507d7000001f5e000000000009007c4005a080490b54000000001784828500ef40ada082d007bc09782f0600000000000000000002d004605e06000022f6803488b740b7200aa00ad4078a (by decide +kernel)
  have p29082 : Packed 29082 29286 := part 29082 204 0x146d11bb05b180f0c0afe038543d445f46230a03d68000046e040f6000005cb803a8032d00c910eb45bfc16c6013391b487a642370801e05c8817a002370000001685f3a00000b44800d2000008cf000003f781d382f9908d5009d85f2e22ce0a06857d88c821689000003f6c1ddc02cc0123800005f26005a0042046782e040000000000b7c0f7a2f8e02990219003a80000012c0000000000bcb83d2056682f04012c00ff0000000b4000003f600000819c145e11550be14000016ea045b8f45c17c2460202be080640000000005cc057a88d2c00a50516000002ec4000017bf0000004c8005a0519005c8000000a500000235800240000014d06edc155402180000002580000027f000011aa82a3a000000210000006300000003ac01503abc2f6d0000000002eca1e798bb50000002e41f4a0bc501b1817700bdb1101434685ed423460ac585d5421ae000004fb01d880000074a10ba10284289e458a03f305c8800000a27a313059b81dc42f6102eb009d816481176014c88b580000000000a800a5c0f460979019985a94171c079417ad800003ce1000000bc017ac000006c30089800005eae02b517a9004500000 (by decide +kernel)
  have p29286 : Packed 29286 29491 := part 29286 205 0x102600000009c0db60fff068b000002f3a1ed800c180000051c0000046b02418173417fa000000000175c000001621132c00b416b6026a0063c01f82ff3000008cb20d9e000017f885f280000035a22b30bdd8034805282379809782eec000007fc80000000011bf06888bfa8000000240291000000f1e000017f3820a809cc0196000002f482c3400d20000087302b7a000007fb00ccc00000e4208490bf7c04bf0150017b800005fbc0000036905d180000032a007501f7829040ff30250846a45fb23d83008200eb806ac000011cd01b54000005a9000000c6c1fda423605d70000008180000046380330823217e823ba415ea0324000001ef017a02f44039c000002fcc0000054f0b0707ae21fdc0adc01f1114b887c6001b91ac02cf00000012c00ff000000f5a016501ef0000009f90000000000168009006cf0000017482da211a30069051d80fdc011a00000bef400002fbb07f205ea85f760bd58a398000084240000223982eb8069c0456000011a841668095a03ab007e0000022fe822b003e445c4032e004b000005f62056403f91041411a900000f534beb8000002970bbb02aa81284458a17d5810508dea (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p26215 p26419) (combineParts p26624 p26829)) (combineParts (combineParts p27034 p27238) (combineParts p27443 p27648))) (combineParts (combineParts (combineParts p27853 p28058) (combineParts p28262 p28467)) (combineParts (combineParts p28672 p28877) (combineParts p29082 p29286))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows29491 : Packed 29491 32768 := by
  have p29491 : Packed 29491 29696 := part 29491 205 0x1b8047403d0800000fe417fa080d076980000050a0bd082e9800001f0e000000000609c00000a59058f80000304b02eb801382964000020df0885007bc00000bd680000000016da117900c6c000017aa000000b7c1644039c1821000003ebc30421f0501f18424e11ee059102838037220e402d60000000000405000006078023e02b206eb0271860720000181c80000220814a920df009d82ea423c28f2d00000606a0000001200e383def056a05f50c0c80bf40000001d400002bca000018178012042b4302a02f082d50000001d105eb04518201c00cc008711e9c8b74302900000c09c14a302ac014d0000003f4058e0acf80000033c0ff200000525c000017cf087e0769802881e3f0019013e847a007cb0f7745e9c8336000008f480ef403180000080480510462c15db0000010082c64000001f041428602e000003db04798000006de0507005940000000006f9000c8032a468704ce80af0141c005a000005758000008e80115812980fa22276001f8043883040b4c05f10266411d4035d000004728300807bc01248000046f507dd05a601e9800f0000023ac80000003c45820bb9817580da4007520b981b6c0878 (by decide +kernel)
  have p29696 : Packed 29696 29901 := part 29696 205 0x6154112c000008e58096a06f3059d05dd80000000003ac84254614a0000000000000099c10350000001201a8600000a6b0241802a017070000079d420a8002d08f00613812013e7f040d0295817ac166e00c080000450c17fe112605ff414d31806081908688206401f81f3680000015e3093059b002d00000000002cd11e680ac200a68000003001a7c00fd0000040bc0b34042418468000006b44231000000158000005da0a668c224000008030070801ce610e240e2278817e800000222000003084000017ae0be50302807980000000000618140416f50861007bc180c000003768483000b411e9002a0298e000000cc01490c1e82dea096f060f0000015240000006300690000001cb0339007e01419180d0c1d11358204c00000f9240000000003cc025b00588471102b81837908240bf402f708f28000000001836000005958069a0bb588118000002c410c20000000002ffc0177003f0c1982228479a0be5009d83060240683f70000042fc14bb000005c4c000044bb00e611da860be47fe0000000007c5c305d0000005dc8e820000036d802200f4201260b8f0290a071c029a000005ea80e241f12982b0358800fc (by decide +kernel)
  have p29901 : Packed 29901 30106 := part 29901 205 0x121b30ff020a026b8000003570c3c047e00dfe0231000000fc8176b0282072600000000003ba0c3e0000003fc0000000000e38308c14fa0c21011b800000b840302078242e56000021e100ae011fa0c3c00000000042b8000000df8055005640184800002f88918c01ef050f01a7c00003ee20c0905a4816f817df2157006e417a730e6000002cdc14f400ea061c90aa461c604ce005a0408c000017920000048c017c4026201488610809a614f10bf300188853e07da0339000d290ec0000186d00000018c1f770000006040ad403d40a75800000000000002c6121d82eaa48a9239d001808aba06f900910019048a012180c330085e0ffc00ea11fd0c3387d7c0822000005d541138074401ae922380ec4000012210c32400000c32000002f300000096f002a00a44618a00cb830600348000030c3213180000066c000000270000002ac0c0d84f085898000017730000014b82f940000061780000039c026408b9007f8000001c20bfd0fa8c84da0000185b8000029ac000022ef00510901e16210537c910802760e79081d800000c02467e05190006010a806f3000002d481bee00001856816bc0ec4000000000c2ac1464 (by decide +kernel)
  have p30106 : Packed 30106 30310 := part 30106 204 0x838822d00000497202970c548069007c50b61125ac0e16000018a7803180444036600000c534481c08030000014582ffa433518a50000000000000005a01e48913a05e30e6280000628c000008358000009fc0246004c459884588009608ea0000062820000026e87c383b4c0c1e000001f1430120b942435000003138090780450000000000e9300000021c15150aaa10a108af0040c1fa283f9049482490000006b580d980000310b00000883862640168010290c480000000001068c4bc2f940b4600000000000b4000001720904a0000151200000418801d4106300000039c0c4a000002bb061381158430322050c49410bc312307ad00000102c244c83b8861741944021024318624018240a86248f0fdd4300c47a6188e806780000009c000001650217a0087040f860480fa410fe005e8060c000000000000017e82a12082e000000000078c00a51889807fc0000173d004d0012000000311001e124080ae6000001e3013740000027e051f008e8000009cf073f0000003480000062102058067c0222010305a780000310201240288c00b405940c41000000a5c169e244685dac0000005f05400000061fe (by decide +kernel)
  have p30310 : Packed 30310 30515 := part 30310 205 0x9be00000c21001803102093204e90c69c920c048300000000002ac0000038b800008d0c00000253004982a8a108b00000600406340ff318c90061849dd0000118200d5c00001089013b047282d1406de010500618918c02761fe18207c023009eb0bb09244400b400000c23000000000048301d880d38000005d402dc00a681824466b01e0000003134000024dc8c638105631890f9d81ef0027e000018c5800000fea48af000001e78871415390000000001026041698c3054e401a416da2383820e82ee60032091e802a0630400b900d2000002244188700000c5fc2a6c317d06bf8465020fe3f9f05b508f48459800000000025bc0000061500000000020fa0000009d8000086e200b41fcb01f74000018ba0201111d81530075a80fc048b8310c00ab0000005d000000366000007f1a02ac014a18b682f3a249c0000057a8c5ac2d9c01fa0a950615802be11e2018110d740a4400000888041dc8db6070e116e000002a8a494a18b1054a817e300000177030c006153072125b125e81738000001ad004c8105400d2000000ad4152700c6012b02f0862b2024c059b008e800000000230d00e10000010720000109dc039c (by decide +kernel)
  have p30515 : Packed 30515 30720 := part 30515 205 0x936c035a0492029b82348182e055a4000007e00000041d00000137431fa052b0c7d49344000000000452e63ee22100853801208a5431f50000063e8638c00a80313802f031460000006901d381d8e31e3055c820582acc00000c64925b810a4081c027f036740000187e00000039030ba0000030484518044c03e885d60000000000302201301050947c16ad1291000000294001218f100840466818f0026280c7843440000000000a5063b40000024181db016a40aaa01650039c0000049b0aae8091063b223c0040b0000010050186122d00750136a2472000000000100e000006240130849e9169e125a05f38000005040bcb8000013ec0000038e824f8128a020600000084c153f000001fe0000001d4181505fd0000030b2187900000003c315c24ea02df006b41768037b04158000087b4029a0537008280cfa44e200000000004bc43d518df8040c189c31be000000f482f1c03b40621c7fce6376000005cd046300000071a0041031b8000000000aa711a84636c029200cd007bc13a403e400000c6cc189023a48000121f802d00057809902a9618a431af114600ac824ec01ef000000e8817f40b76038702d8c0000 (by decide +kernel)
  have p30720 : Packed 30720 30925 := part 30720 205 0x1d412a800c600e7002642384224e8082800000493002d00ac8084c000002cb8285c105a00000000000000000011a1209406180c600000192300000649200000000017280d98014a246500478175c49560ac5000000ffc448922cb01f6800003242085e00e580000409b0b6a894b02e5c009a128f40c780000183a000000bb0002d0249191d0000064740ef30547911e80000009900000072c4aa4015c0c43806cc00b40f67a50f927e4915c3233129401ed800000b13040b000002b0204248c71017c40000322e048305fe830cc0000085c8070817984ab6027d812288ae40729000000348000024ae1913884f863fc000004360000080ee0c89000000ad401f424de00480000064421722092403c90000016c625490627c8fc640650859808e810b400e10b630000000000bc40929018b80abc000005c7000001056497e00bd1294c11ca321504130016800f00000085880000102215750000126881b4e0c84253285d8404280bf79906800000e4601a424df800000000003601c0842b8076c0ee200aa1014c215a03de00000042030d6156f00000320400000000009182f1006e400000573110bc8094320104a1403200000 (by decide +kernel)
  have p30925 : Packed 30925 31130 := part 30925 205 0x21c64aa704a70126c00000c4e00c6125582dfa0000195300000654a02b68c8680ad400001702007800438000012bd043805fe82982000022830ca7c0564083a0fab00000000011cc065381ab8652e000023f2807c8000015ae000000f7800000000086e81e90108a03c600000042009d80b520000000002594000001cb04b4017c80af5096001948938410da00000959a07bc40fe002d000006516000005f200e70492c010a096500f50035400000ca20000000b40000103d4435c071c32850084c0f18186f000001050000001d615a50c1302fd0000001d400000128a000006e0027d8000004ce000000000327c0000327b0249011d090ce001e0057800003278000000210589800000735000003210045047af007502b3e0f8400000000008c481b4064e000000000898a000000d2043f8005a0ee70c2b00f84254407a3024e00000015e00c60c6986414315c0000225d81cc895dc18e20000000002b324b06040b008d43264016c08190c98c096010cb02e808f280000190101930000064bc15930000002d0021c027c0000002a018e70000059b80000005408610000005280bd80c6e0564c62b80000257282418000064aa (by decide +kernel)
  have p31130 : Packed 31130 31334 := part 31130 204 0x74900de801f821f60ab3197e88f70000001fb8000003480000084900000163865f21909197b832468aca00000555019200000029a24e3046780e8e4b1e0c0f00000977a031e11fa043ec2eec04a10000020be65dc00000323000000f24226b0555065d00b9807ee0ae9010d832460000043e115a882e600000000064084a74002400630000015ea00000c8280d680000000012aa4cb880000085e013b017f002ac466e0393000000000455b05dd802e803a201d100000976806b420b08b8386054945c4b46000005724499c10f20bbb002f821e4064a05fa00000973e25b205268638802b232d20183800000e4612d20cb40000047b815c60000007380c84029a000002aa8105e01ae1965063d800000084078f0cb240000324f015900000658e026d996312e2c05040000003801590000003810c8d00000658218e2014d001f815cc096e0000043a401e410ea01db00d9818fc000001350000096e4045205598600c2b7a07ad11e608c28195c053e860f000004ac4000000b401cf825760bb20c01800b80be804f300641147c00000000207180348044410e5042f0000000d20024082c800000c940019a3130caac324c (by decide +kernel)
  have p31334 : Packed 31334 31539 := part 31334 205 0x31ec00a0015fc00002ea40c69840b0487083f40000249100f184c6c026d25bb000000048000019a680afe0000027600000cd2c0000334a0000000003348095a00529317405c4194a00460079808ca334502851179c19a220ef800c12ef80000085700a280dec0348333f000001970102c0000199f063240000196e04b48109800000c0c000008dd8009c06a9008b8070825140af980c30ccd8087000a800a280a5010dc0000051d8000007ee0000245e81f04438c08880804c4b780888000003259286803fc0873236d0443c0000037225e08172804ec00000042004c825e600000cb084434000004a6000000000664c079e0015004f82418000001680cc8c2ba4331e00000000031f40a1a033211224914402e400984042c0000331d000000000003c49fe064f12538000012ca20d9005100000088405e5000000384097808838175c00001dd30278866283246081f060c041a001864aee05cd00000000009560ca1006480000330e07b60459c02d648870c848006e0a7100a20000001a48b2e074a0439063a402d825da19818577846a400b40c9f0142800001101124b4013466061054006912b5c0000086e00000660006ae (by decide +kernel)
  have p31539 : Packed 31539 31744 := part 31539 205 0x2c46000019d280cba000019d40bbd021b810c8000000001097410a409428198038540000075f11df044d800004c4a0162000000b9a4cd501b8804c8022803ba00000627c0000465f000003090673618f619cc80d68000000b60325003f803f01095044100000016811ac0a0c80000000011312667016ec2c34259e00af00ec407ec0cc000c200000016c338f000001d64218400000be500000338c0b0b815a81e280308176b055f8ce24000011d6000000000075c000001ef04a98000019bc000000fd84bc40f36118f001ce324c06540092800000df216110000015900ae403de019389918085c00000627009f6030c085e0cbb8cde80c840c1c0000019880156462d0bdf07e540990337500000449c00000222048a0000066de17be05550207c31c43371230504494027324d6006302e380c181324043082d640000019624870046800000000028c865f80bae0fea0cda099ac06b402c11085400880bdc230a04c2400000e9a03300ca700d3000003362237f003a8000012e4023948418318c06150ba900000033000cc00000335c00000000102480578223c0000028505ec8053402b5121e010e044520000000012948088e (by decide +kernel)
  have p31744 : Packed 31744 31949 := part 31744 205 0x1144011100000591c000047fa0418865b410e6003c000000000000033f609680010819b0000000910000004ec06270000000000000193e00db0cfcc000026ac00210859267e40666254111b4805580aaa00000cfbc0078000008a78634c17982618000009a8842c033ea1252020c494ee46af0b1f132cc05c40bfa2643058ec190c33e6236180c301998057019c991f58085c0000000000000000019960000019f0163b00fc03f911ae467bc000005418241825d4194a000000ed020940c658ccd84ca433d801c9899c000000000013b00000cf2400004ce619ea80000037800002355129580000004e082b00134475e0000042f08538193c0000001e017e89804027607b7012d4000000000318003a822860000006909230050a0cf200000cf1800004c7103b1019b42fc446962677804c818c00c2c19478cf0802e602b200f78000008a025762661065b800000a590472832c0162c11e80cef066b803cc19aa10a0402440000196e2609000600920007e089e80000166c1626000000000327a18b5022b006600000467d0306133f800c600000000000000b7c113a0304864fc01e6000019d680e706756051f0000004140f3c (by decide +kernel)
  have p31949 : Packed 31949 32154 := part 31949 205 0x195434700ab11d64044a26f000000039c000002e8046e1368c06e44a521a27800000444000005598223807bc0d1300000175815ec0287832f0000018c01e5a0000045b49b6400d21342003a295f624e40043800000eee198300000d10c000005cd019988e8000004d5b04358127000480000121500e44326c047a0000017e8000000000661003a805280000135c007bc86341a1c0000000000cf021f2003180f780b9a0000011e068689b6401b3089d000000000014a1a18800001a1618b713470288c0000342e00000000084ea00000d0b002766856136c0048c0b28250e0c440c09026b88e3a0000040f8000022c4165926cd0d094012c0bd619fa80060995c04d11a1100000003c000000af01008930a341f0b2b033be0c3800001a0e8864c341c230a0000017289b0a0132020a81c0832dc0000020a009063374030207668d058144634110000000004d7d079e00db0000022b6014a0000065f8000003de01d880000300c21768bd38087010bc24bc0c9681d1c00001159000002aa801c213350cbb8136034080cea0429c30f019cc0042098300000000000000680811282f1c041a00000218401f8340103b4c26340000 (by decide +kernel)
  have p32154 : Packed 32154 32358 := part 32154 204 0x134225c5011381351013b130f032f0694e074a0b47848304e6000000106834a4168f34a309cc80000056443aa1a5091f0806880000000001e0c271a065803090000001864e57002d00000957c000000540648c335a199b2723000000f0600001a4b80000000007ad25b9000480ed80542000002c34230425b48bf180000000018420d0c8461400000c5c01c680de80762137706919352814c4000001d50d22c060402760000023f0110405fa060f02d060000000000000460800000a81000000000690617de05598679800004d5f00000217801a401e00728922b868fe21be81fe0000000000882000000d9831b6004e000009c180450000006720000006b80f8900e70d1dc306c3476000f0951004fe1386029680c08000007ec12270d1c400000131017102b98068e00b2807503330000012fa01310107000001902059dc020a68d60000028f883b8155418b726c5868d04dbc059d000000000010e001e022802ce80daa00000000045d80ce4346200b6134e83054199103bd00000000006f9009c0d1782ce2019508a3000000b8821a80be509ba848f4067807cb0044400001a2c0249028c868ac031400348210c0000 (by decide +kernel)
  have p32358 : Packed 32358 32563 := part 32358 205 0x1c008340000004ec980618720693001a4235227481a7d89590968a000000000153010a4044a10a7000000cf000000c9180000882c0000092a0644434860285000009d92234c02941a7880b58015c00d212ae046940000014a110d0000069d2000003bb82f88993c0000000001338010834e90d0504ec03432019e1a7312f88119e0690028f003a827440c3c027500000104400001a7100af00ce8000002c1034e000a80b630c330253003c600001a6e80000000003c60717005a0064234da0000014e869b200000cb702eb825e60000068f018600000006905a902ae430024db2007e09a88162c181200000d344198c16a112f0400002334263a016385a8405b801c200000d32c00000a8f138a139d40a6e00000087007d20000038400000679801d411970d0c82ff819b443d70d310000000000000000001530461434c1000002e6811940000007700000000000000589811949b6c014a00001390800fc03de1a5c80000342c102d8ce481a5c185434b3005a02bf80d0400001a5a863d826f40000246901fcc33cc0a8a01d1065b817b80000067300000041a0000256c816c8000007860000000001a040c640339000a80000 (by decide +kernel)
  have p32563 : Packed 32563 32768 := part 32563 205 0x489e020d0151810ce04920cbd80000000035512245808dc096849ce000009b882d9c137e0c198102c00000cda09d8062581194263880000297c238600000354834e60000002400828470817844e2a05b504b30071a00001aa19319801a403de069b011580000008213d440d261a4c0c7c010505b389c9c353d000000d20000022381225000006a74005a0072134380000088e0cfd060b82d9c00002601126a805e800000d4d01f720f78353304dd005102774000000000000000a806360111004380000022e04e18192c03fc000001ad00000028800000d2180bb49b1c0069011d0032000000000032580ee808a000000550801680000035a066d0d47c000002580430800000c12068d08da8310811131a0e277c8d4789d46243612be130bc343a13081a8d80ec4000002be0000022380000023a00000000000780000014a008b81398351500000d44c026400000c3f039e40ccc000008d78673800000d1627750091804a624ba278184b600a240b5c822f025709c5408070165002b804f026ca0000096b803060000003f137384e750214028902358000002760294022146a06275601710000092c40792095a060540000 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p29491 p29696) (combineParts p29901 p30106)) (combineParts (combineParts p30310 p30515) (combineParts p30720 p30925))) (combineParts (combineParts (combineParts p31130 p31334) (combineParts p31539 p31744)) (combineParts (combineParts p31949 p32154) (combineParts p32358 p32563))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows32768 : Packed 32768 36045 := by
  have p32768 : Packed 32768 32973 := part 32768 205 0x27619f509f900fdc0000026701a700a3801e0267a802109870308e092405a3000000d1e19de000005bec0120049206a5000001ad021a200cf933a8000011df01ec811a00000000006b393c980f4e000001a904fd8122818ba01cf811dc0ff527ea0333829b86b2c09da0000062b8000007a7092a0d64c074e0276022b09f0023b60000094509b1802b508160000000d0000006890b7913d1c002404fc248100ec400001a5b000001ac400000564011d800006b0e000000000656435240462000002eb816ef4a1608eb000006b040000059b80000007800420681000a80000046a83480000019080528019d000000d3c1a6a04830474c000000000124932cc2dd2000012de016584a04089d0b748151835044e6f0d5c016386ae6123613a7016d09e94028b062a802601a5b4f9200e100000102c2406000009ed8056a03240675c1368000048d503d0927c806040000000002dc6000002e212340651c000044a6020d0000035640000000000000341e11ca27b78016801384f6b06ac004600bdc06930270c000000000231000001e781d1a0d02064600000345620be25bd800009d86023a0000000dc0000000008e380c30161a (by decide +kernel)
  have p32973 : Packed 32973 33178 := part 32973 205 0x7f835ff0000016f8a0d608ea053e863a80aaa08020d6700b88000000ee09860311000000222000f0663c15960000000005c7c00000d7d0d471413c171f13f5033914128032a064a015a86a1805941af8063900000347411440041000006bda0b8e01ab0d7ac0bdc0882093088aa20000000008fb81e7001b600de8000003c0000011f70b8c8000011040000003c09588043818de13a70694c0000170d00000000092ea1a9608fa85c586bbc06a80082033d8168c03de00000000000000000004b01ab811ac4fea017e865f41ab811ee000000d20027c453600701259823e209f826f7001a44ef9065400ab12a08049802490d3280000044e0000114b404c8006e083a134b00f3000004c6e08f713c78072c027600000d72400000462000002292003800000c378155400c6000004a706b88356435c3035e9253416b2000006520000000fc000000000d6f819ff07ad000000c60a0041a651ad780e28003c000000000d6e88a240d1a27fb0313802f4016805c1000000462120c0000006a0000008a7249c8000000002284843c869b4342c0000000000690000035af0c63000002e0207da0d6b02c681ad6087908a00d6ac02e8 (by decide +kernel)
  have p33178 : Packed 33178 33382 := part 33178 204 0x66404870000015540000040b000fc000002ca0000134ac06ca000000a5020d000004a0b28710d93400000d920000000002432028381ab80000a014000003ac86c90078c3647286d0430811ac45c60465008c0000012a2132603e0424fe02160000000006c8200530d3509ba2507c0d68116f4d8f808881b1e00001431c0f7e49f21b1d80000018b0051030901efc11940604048308b6801e60000034d0000000004fba01c085f280000022b0b9b84a500f7c00001b16801f81da6000000000d8bc0000001e0000000000c0a03060d8b02e6e00000000013b0d8a811ee0276136c04f38057c081000ae06b8800001a3103b10120c0f5400f3063f0a0f8350422c81b109273c031812de07ff80ee80000060313f002820105450460d59005080000098c02cc421484f24361a0000136680f72000004820000099b404ce0025802d00000120700001161c361400000c46800004adc19b227c30102c0000360f01ee526d80d521a63018f06aa40594000001fe01204936203bd00240000019c80000005e844160000282e27690d818344408e5000012a98087803de014889c68a0bc00000674cd8082e440162075d01ab805da (by decide +kernel)
  have p33382 : Packed 33382 33587 := part 33382 205 0xc9c0230044e80b9835b2046e05bc8da9c120c029a112b00000031e0000023f0269000dc002d00000634c34da035d0000118ec6d3e0000091a9415847a41aa9000002178a27400e9086113ea80d6e00000919800008c64193209a2036980000071708110362e113a00001b4a8130812e4000007710da4c0f6836920120142f805ee0000003300e1035441b1214034da340f9601040000138fc319211880d0b06c480000000009af85d78120c0d3e000000bd06d0e28321b43050c850b800a50501023dc0000007e002d0a1b80f8a4eea01fb8000000000bad9434015541254367e000002a6c34140149022200000356c035a00c30d9e8948e048901f2069646c4a0000035a1448800480000270f0489c14470ba60000000006ce44a3d011d004c81038266c000000144000006a602788000010f4020a014b89f3800005101000000b90095401c212bd0000000cc45f301ad002400e7e0000000002c5800003665042f0073824424d461b3181af4000008f722f501b30a15404f1266200d4c00f0012e9b28834080d7400618769832280000121e275908bc20cc81a4a1b2c9286800000c8a00000d95c497a08d50ba4800000276 (by decide +kernel)
  have p33587 : Packed 33587 33792 := part 33587 205 0x2772054e04da01ab8100e0000000000318025600001b7d86c7800000852000001f684d98000013b6400003504035d0d8f80000008c068105af01ae801a4000012bb000002f1606ae06de0000000001a412607063d81a0400000d9c80b106dda1474015909f0895c40066288a823640000000000bc418c06dce00dc01d48652811a336e603330daf40000000000000130812140000007e05e14000036e1030c06dc01a8b08d180ec820b2043851130bc10918c26b800ea00000db6c02c40d9201951468807bc00000db600ac8000008ea0d9581f2c0000005a00000000004e6226e1b6780000a2ba1246059b801500000146a28628000002764f5a027d80000000008e50a0502488012026ac000002aa8247e4e971b64810bc25ec17790000049084ab00000041a00000078c00000435000000b7c18e209af866c802b8104a069f027f003300ca21b5f822380000123f0d630daf40ebc465f2550818486d74000003e880000000036b900000210c07d100000d9500a96009019e9024789a7031ba017a050dc1770120c000009e60000000dc0663007d0a2c20bf4021c0555048e8a07600000000004c800d20d7b81a2020800000 (by decide +kernel)
  have p33792 : Packed 33792 33997 := part 33792 205 0x142e009d8165005ac0000000000f780ab40dd100000040c000005ca1ba78648c24de126c0000149384f4c1a6d06db0dd280366008a1ba50a4886e92000023850000000b400cd083b00e88a2e602eb049b13d1c093603de25ad02db802700b0d003301170000000000dd00520807e000000000028a00c6c373d014a032281adc1af6093488e026e7414320000036d81e1401f800bb033f000000000092d0a42834c4045627378000046f81266000006c4c290c26f401c984c686e5e0da5833305e9800001a1f2901800fc000046ef00c306ce8047e51d6000012cdc0000090606d80071c06e40000021f000000078009a03390517c00000dc80000000480000190f1b9104e5412300bd009b200000a434194a06158118800820000092f80000078c0000008fc23d01b0406ca04590dc6400000000092e82aa8120c08ee060f1480c1068009c002d037141e0a0d520d9b035280048000001068a11800d2063b28c2849689df44e3903ee946b8060400002587808a0000012590a238dc2826d802b800e100000115e0a3a28f500000000012570da8816f805e50000002e000000474000011ae422bc0f003701008401f380000 (by decide +kernel)
  have p33997 : Packed 33997 34202 := part 33997 205 0xa1e066c14b80dea4261803bd000d00000049205fa1bd305f6437a400a8000000bf401a41b4e00be014a00000000000270000034aa1b270000065045124379e0000000000a44477f1bcd837380578000006e6c5e2c5154128709a2c4cf840ec273c1bcb86df8363c000023bb06dd8a3ce03de000013bd800000000012000fb0351c046225e1801f81ae012850da7005d600000000017592ef80b28020802430de2c000037890be513ea8000006e406f100000222c19e9025a0de180c9e00c32933051a852b4041a0483003a80db004830000037800240049204968000000000c7e002d000006efa505600000377c0000068404790034800000b52028586df86eee00000000007ec000006d2007509c9007b65247024f823040604518e110c449ec9984377100000052809c8050a058b0000002bc17c104ec0082800001275013b047409efc000003420410c02a019920000064b400001a3a0bdf06c2c0000000000af00000368a0000083d034980108004b036c001e007bc0000016b089281626271400000dd788e5c086104950000001a4039c017b8000011ca000003ae8341020ee01490000131e8a4b42392835612dcc01cc (by decide +kernel)
  have p34202 : Packed 34202 34406 := part 34202 204 0x8d3000002b9825542784049b0000016f2053200000dfec262a37fa11a3024f806cc0a68037f8123047f40d0729508dfd4123607fe09ab0528037f400961bf305fe8095a000000000dfc4a1fc12a504a882148113429220bfb80000a6a40000032a017e80bfa37eb0ce700000254447e202268088804ec0dc98da500f184ee803ba0469940b86fca00001bf1a9c680000000011f64034800000bf400000000002944f621bef800000000014a09290df74a4540d9214cd416506fb400001bed130389aa409360000037b0090137d70bf702142060414c100b70a6408f8e286a0000024b8034e03fc298b852a46fa20000019a00168a47c130614034df38000037cd0000030a80daa00000555036784da81b75000000b2801fe337e1476530386f8e23da8175800000000275c000005f94461400ff06e4004886f8400001be0800000d741a6702c100630000037be000000000010e0276025280b54000017df000000edc0000092a000c91e8c36724ea2002404a280000527b000000654517c0318086a01de8115e07b61bd9000000ce452c600bd037b007430bee000000d5200a800000d6d00f0c00000000052ecde9c3624 (by decide +kernel)
  have p34406 : Packed 34406 34611 := part 34406 205 0x234f011d007442190258c05ac1c29000000ccc040a000002028376e051e000009be8062e1bf21c2489ef00000057f057a80168000000f6000006ce816f20000038481d880bf408d600000e11800b41b7e0d531215c087000000960810ac537900000462012c014c81bb50606c000009104fe900690000001a44cae00000707813d80156000000000257c14c10663003a800000000000006ef80444069c0000095240924031e040394e2437c40000147f023940a323831000004f5019ec120f0184837c8000000000000060240000382b067b13df4705600370378000000df200002419838280000382701ea000000534000000c600000a63e00a80dc300528a01a015e008e801f836240426017e800000398020a000006e1c00000186060254c1c1c0e000001ad00000162c026400000e064031803a2000000c0803de299a0cab0052837b40000005f034b000003813000000fa4351652da0400931c80000000000000e03c300c063901730190819780e5b0701897981b1c00000dc382004000019da04ce0000004920a609c038a3e81b674c6305ad818e433b4009a0de18a6200018536d04308000000000c001359036d80000 (by decide +kernel)
  have p34611 : Packed 34611 34816 := part 34611 205 0x11dc000000c60309029041c5413fe066a8a8a4012c00000000002102a26015900ab09a4206eb000006fcc0b28034e0d110000012964d350111147e800000b52003180258000004e6053e0000025bc081600631513c0000389902c1022c800000000000000d50307e512b00bd03db82a241bc10d8586f781bd805400dae922e819b4096c0e24025740654012606ff06c1c000012ca0183c0000096c000001860000016ec388a00000032436fc000014e240af00df2013e0447001384fc800a8000006b0452ed245404a102f58710402760c1b07038378212d500000191c3f2a1bf30d608000003a200000e1f0a628a7941991000000f300d081c0a00000013409140c198139802a0000038760033037c8000006a4267c8000008101b4e05a501c08a80c00ea0000009d80000287a13ea003480c8a00000df10130899de182d0a6f8e1a81ab801500c168536408d84cea0e190a1d2244212cd00370162c000000002871019e008ac04921c31860a801500351066804b2c000002f7022b04308258c0000009d848300000385d000004b24471c4e0614e90000001a414e60496820f84e3401a82919007680000088900000000070aa (by decide +kernel)
  have p34816 : Packed 34816 35021 := part 34816 205 0xa50c03b10000037c800000000032a8087038520d26002d0000003db38fa00000075800000000015a8088825fa283429f881c3800000195054640a500000124e0d2300000010251af29c7152c81f0e071e0d7b8124807440e1e04ae8000071da4d9e249780000067800f0000000f7800000d0b044e853e81c740c3180000000010d108a6009c0e394087a1b850e3900000001214f5138d08c2810a438e10617403901c3b0000049b0089a33ae0a8e275d06bb8a93e081f0000024f8a31c123400c300000117c0bc2000000000248a00c613600e35837f200000c2d0000009240532005f001f800001bc30000012f0a93402ca017e935d8065853f20000000000000010a0ddd0346815ea28bc1c518701c719408f7016e00000000000a5068d0081c0000296a037500d2038c4030a8ce681970031838c3000004ba8000000001c60951ec0c2400d229e5150b8376600f40c288102c00000000048302f9404921a2e011ac0000263e081600b4000e00000000006f909d0825ce4d5300000000017340e2d08728e2c80678053d00690000071621aea284580c24000038af0a7d8e2b800b448de01aa01eb40972000029c7003c00000 (by decide +kernel)
  have p35021 : Packed 35021 35226 := part 35021 205 0xa9c4551707150aaa8310e111200c304c5c50e8131b018900000030c2a0c01e9009d800b4004d00000e53438ea0069033e00000000000001ca500f180cba0000013b025bc24d205350714000000000067205f280974096c00000000000a815540909012906ec8000001ec07278a802262a000006d7c0138270604c50d350000007bc00001c9d8a19072720186007e01c30279c1c9c2a968000020d400000cff8000008f80621000000bb803fc13110e2502c4c00002a2404a29538805ee04c206ba0018c0000130e0c40951f8024e025601c20088033ea0000071904c380000007e0d89000000000252b01770139801f8042e2a2102db492ee035c03cf0000004440d02015a80c947242000029e9867d40000391e000000210a85602671c8e86f180c06000000000015c55110d1a02058716805280000003700000722e000012594e4540000019f000006f740384000006ae14a887224187202fd070081a4c0657000002e440000000004b2800a0027c000000000390c0000390b0c39029b800005466033304b480e420038087f04c0833d600a8000000000000013bc049b030de00d224bd2a1681a9092821aaf0000000000000 (by decide +kernel)
  have p35226 : Packed 35226 35430 := part 35226 204 0x7852511005e801fe0e1e099c035040c5a03641cd281c68000003c60a83068c4008c13320197094323716000001b48023018240000087f00ca80294399e120f00000399c000002371560404a106d214a8401f838fa0b310000000001bfc0000015f062b854b4031003020e65405b809422a6c93ed81c0c2adc8277939fc000000000a6b0732022c81a8e0000156e40816030604b90043800000dfe0e4500528350406c402c880000014a54f31cbd86cfc1110064a01230e618009409962a4d01b10041a29038d1100000000018a5146d0e6040000096700000016826522a2e9cbf01a882ad255a200000198c4ac403060c510000072f40fea00240703893c60a8215510e5dc387c083100000000000b400460dba8041a13781c560000025a40000397104831542c72de00000106951180ed6144400000d0d4189c1cb601c8003de72d60bfa06f9053204e48032a038d00090000002580df50000072cc06181cb285254aaee0d3e024c0e58c12fc01bd0d969519805761bc100a1000009edc1896029b8e5740000027e0276007f8009a517e00e109c6810bc0000071b0e564a904131d020c4000002082982049e800001776 (by decide +kernel)
  have p35430 : Packed 35430 35635 := part 35430 205 0x73306edc2b3439f900000000034b2030c0636050b80000007e0000019c404f81c7d000001f68047405dd8e3780bb002bc4f06000000af8000039f304dd0000073e400000069025f800000000094f8e7bc141c39ed011309df8029a1590020580000388c2481028e008e89dee1c9e000001860269a0bfa0375800b4000006ae0abf000f051b81cf20633c0000130c13420063071f405b80000291d873c0000001ec00fc8abba269400000111018cc05640000089d0692800001b6300000a3501ce6000004218a5f203d40000015604d1c303c02c1006905010094c252c04b78000000000000000006318000003de000000000268a0000036600000522015340168039081aac00cb000000b280840544e1ce493b2826d801fe27ff00c18000000ae000003b640460072209a080000390400cc00000e70838fa1ce002b5070c404d055b61cdf86a984a3d1a3602cb00cf00d3401fe000002aa8386a0c9600c5891080000000000000e6dc00001bd60000068ec06a80000015a80a1822560e2e02afc02a80d7a031e009614b08021c4a2b0e6c000000000044c010e020f4123639ad00000000001204ea2099c83948558c (by decide +kernel)
  have p35635 : Packed 35635 35840 := part 35635 205 0x215400000cf65686035d02a38187e04b60956004c838ee000000000000012a24fc21d26813740e741b99022b04db806882578800000d201a7c000000930000000001c8a00000e91800900cf30519000001d220e1786f6000001cd4032a071c0214835c40000016580cf0747c18f602a5856980000036d05c10067800000dec000009a8831e6148c0082800002a78047a073a012e834da000000000027026ce54460092134580000013b0000072acabfe000009450000026ca1cd70962800000bb83a2e0000006d81ce052a727a88ad400444555a0187863b41c5c0198039b069b40000255d82af0736c061e00000c750120c01b83a2300000033031d4283e0000150a826be4f4200ba001f8157b3a1f000000048000004fc042b000003a1c03a204b7959b81c1b1c93002d016f815a30000027600000109200001d0b03f5ca0d4058b0000072c4000010f200000955206185677017d03948000001fe2b1104d340ad007170c7094d18741a196209ac8732c0c21072a00000e828ab0e5676026405058064a0000002d04590a4e203de0000025f800000bfa0000000c826ac000004248000011400da40a69012480294 (by decide +kernel)
  have p35840 : Packed 35840 36045 := part 35840 205 0x10bc117b000000b2800821c4d0069073180f4c00001d5300bd00684078f09e7000000000064800000ea8415c4000006a9000001b0c052c0e5f026b817c43a9e2ba18ea7400000746001500000021c000000000882c000001320000024fc000001ce04d3038ae0a8c00002a07000000d6800e700000030005944fdd1d4900000134c0000013b0a8023a2c3a8f005a0645c2b10000000a695c3c12de2442033300000510c0198000000230157900000dfc93ed410b600000000005d000001b630191475001fea292c1d41830a80e1c0456000000e6aa7d60b5e2b1a816f81bb4000004c5143e810b600000d4a80000030c3a6e0065826640000000001e3011b81b78000007120643815a8071a00000236435f4041a1d0f0000074e60000029415afc07f81bee0000074e0190b0000033f0000074dc03de258f01790082608d60dd58042c0b7c2af60d458a21474ca0c828acb011883a040dbc04d104ddc010e0a5f0e1500ae007260000286b00a3c00001cdb11eb00348000000000e3d0961807bc0000000000000aa4c00ed02e5074b8149800461d2d800000318559f00000283817ca1d2c27c684dc4000000d200960000074aa (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p32768 p32973) (combineParts p33178 p33382)) (combineParts (combineParts p33587 p33792) (combineParts p33997 p34202))) (combineParts (combineParts (combineParts p34406 p34611) (combineParts p34816 p35021)) (combineParts (combineParts p35226 p35430) (combineParts p35635 p35840))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows36045 : Packed 36045 39322 := by
  have p36045 : Packed 36045 36250 := part 36045 205 0xa35c13aa000000000092410b31d7e941b875f603870000019c814883afa01d412f4800000c8d00cf018c807f20912151d07188283213a7023a057a8ae9200c085e50000075e410132aff0745800000867000000000000005d7006900840039c00000111075d84bb70e880000002d00d980ddc00ac8ac581d7400002bd701a2800000736000002e9839e44bb70472829700ab45542046140414af2c0486000000000193b100e00af025f80dc81be125d70eb74a8de0eb72820800000000000009cf0000038c4020a0066069b41b1202e000000974a000000001d688a8c8003c019e00000eb4c0000139b0c9a95e28053204560eb403648759c1d162b548eb381cac02940e97055c80000516609cc807e003ca073e0a050044497261d64000000a1057640000010c8336817820000085983ac40000139500c3072bc297806de073800000021c004600000086400b41bcf2a2180000192c56f700d2000007576271512ce401200000073f00000000050dc000002aa80000381e03de0e330ead400000261072300924000006120131007e81074296c0000007bc3a143aaf020e8a85a2bac2bb00483000000082000004db002d00570 (by decide +kernel)
  have p36250 : Packed 36250 36454 := part 36250 204 0x8a07350000000005866000000b4c08dc01132c27072c439e404fc1da780000000057a30555013080ea0013800000000019682bb609e104bf0543c0cb4022b001dc51fc00a50af8815c6006e583e1da284fc8aeae0000003f0256858483b420cb280000767a02ee0e28800004c2c1432028a04efc0000087304ad000001b54566a017e825080000018800000ece4539813b906d5142f8766e542100690752400000eb208d1876680dd40dec00000af3276620c3f1d9880ef4000001a200000004800000270000000630099c50af09dc80ea000001b4e13044eca8380a0969080e81d3810e6000002620026800a8195900a1035c0000009bb00000018c276c0000006601d104cea000000000ec7c580c3b1f0cab0aeba005c000001878057801f800002bfb01728000000c32a639474827661cd90e8c832a6afbc04ec06810ec58ad661b1e0012c000001f8057a8309009d81c93159a0000006f003e4010e002c0749811e425f69d8680000ae2400000a380039c00003b070aef812d200fc149e0e97000000000507d12f904eb4ae74099d0a6a0000010da0afe00a50112800002439000004e782bf43b010000088a40128 (by decide +kernel)
  have p36454 : Packed 36454 36659 := part 36454 205 0x1c08076206c70000001d41d1f00000ee9815fa088500000a2a8774a14fc023704938b0f457822c56870eca26c013e00001602c1dd0000003288a85000000000000001d740165097f024914a1807f200d21dcd01294021404ce000000b5858c9092a004100000772c152a007b0064aa9fc000000600341c36fc0882039f00000110400000ee40b16206041983069f015a808683b8d029400c847716000004d700000000000000ebb027a8386406540660d5f1802bc000009eb836d803180000081d8265c0b0c087f000001a707704035a1dc088afc000000002bd7039f800001d4f0000028e801a4000000ab00000000004ec16104ede401a409a20db91620c3b78098e80c600bd0587424bd0000065e803b100cf14c107498137404e88480800000208000026358061800003b6f000001a40103e000009e7826882c10015c2c1904f385104072a2c43931880e1000001db380000a47c0000154d409500000005a065d000003a0a50fa0db301c2018fc15d6065104f2c1d7c041a08188000076bc000001d5065b857a800002a2b80bf401d43b5b01ae0a45876b4000001698000035f2000000000052802a0005a0000000001be8 (by decide +kernel)
  have p36659 : Packed 36659 36864 := part 36659 205 0x3b84011400000efe802ca0da200001347c3bfc015a81ce008b8594c0636002a0efe4000011df066cc000077ee000000e8800dc19260237024903bf415282c4c0000020a8062400000ea50335aabf60efc0ea1009c028dc26868024000003ad458ba007980000073f1b3a00000efa8335a52f20abe01c30033c28da1df38471800003be50000000a8b264000028d4961b877be090c1df1160fc1b7e0181057f036600000000015e50000001a4000000960000019141dee0000003a80000058b0b21009cc77b201fe06e700000547800f32c688ef580000161d0205856a017ee0dce1de983a684ce902760244039a83b4c0ca5000001ab80ec400000e9d022ec58b004e60e768019057f401ec2b490000004ba00000ccf047180ed8032100000015001f803d4000000000765c000002f080000576c1d0a023100564389a590a1516000003bc00ccc047b80000b1d20492266701d6416210000000003354003055ae01d400930b1e41ddc0000027d0053c1cd20e4f0998a066615d6012d800002c7c014a0000071f4589c2bcc805880000023402b204dd015104cb313e500000eeb81c8c1cde00f00468c3bac02f5827506648570c (by decide +kernel)
  have p36864 : Packed 36864 37069 := part 36864 205 0x35a156d83b4c00d20000148fca704076f000000f1400000000006780e3002581df1000000000053e009603cf0f12c138c1b671e25136083c4809cc06f900000b1540675136c81a9400000eb61e22829b8020a00000000017e826b83c4200000f1040000111f001509fec069c0302002d0674455081c9e0ed303c3c4bb4135c1e1d8196e021c024900000000004fc1b5d00880059400b400001e1b159783a140000004b01248164d09420000003f000000000050400c3c1e18096f16680088803303c2d2b2980af0000007140f0b15c7800a2000014d300000010e3c2900b2850340000000001950328808c427ba00000000000000c7e000000bb8238c000002b98000005a801e60000000000ca5000f00000f078b276533a0ce100000783601a7953600f7800fc08960000024d800004d43073f023d0369c5632000000a5005dc3c15011d071c419bf1b4e1e090b0b803a40000267901660056404a428f2830fc00000e7e03b400000033c044a000000000b2a404ec00000f02400000000075d020083372050a06c4800000330027602928763812980000035580228780600000000000002364013b0a83007bc5611 (by decide +kernel)
  have p37069 : Packed 37069 37274 := part 37069 205 0xef401ea0000003f0022604aa00000120c33fc1dcb02c1072e404da000026f703b88559800c3000014ab4000000000ebb003f41e4e079e0333050d4000007620ab2032ac000003c2079380000003c035600000f26400000d89067e000000c0610861e3786fd801ce15ee00000f2540000006914a000000539a01a41e49067d40f2402ee0b1306e14033009f62d110b45a07ba006900b28223009bc00000b3d01ae8000009f913fb0000050be0c961e43813f81c785a2e0751c04140f3c049200000000019d700001e418b1081ce0000000d202538b43603c80031800001d8800000ec7949ec78fa01fe03b500438b25c1de6000000c6000002af6050a15e3811462d0e2cf107728a4e204bc0451800000000000001650000000b427510000050985a0c01fe0b42000700120000001a40262878dc00000ef1078d81632050900000958814b80000044e9651c78d200000000013e800b40186000001560166c031e070a00000049200000063004ec000009d10b390b3b819e0107704c38000078be589605f70507c0000033e2927000005304595e1e2d0000004a400b4000006ba800000a0e2c7689b28000000001e2b01bd805be (by decide +kernel)
  have p37274 : Packed 37274 37478 := part 37274 204 0x3cff0e13045540cf80000045a8aef816a402c1165f0f3ec0a74145203c905a2428a6062402490b432b1e42990075b0202800001ca905070000013ec122a0dd90ac10b57a017a065b8f3b4000000be00000120c0d0e2d5a0a27875e406b412de0000079d8102c027600bb000f6289c00000e0d0000000000000072a0513404503ce6127f81e14066652ee01b10000002850000005f0f3842af8005a01a90544813f600000a24805580000000000000049c0000011400000000079b65aa50d098182427ec00002b3980588009c3cd7019d051d079a44e2d1e6a80e383c6a0b542a1b00b9400000d020f0a8000079a20786027c00508000002cb05eb0783cb33601b002fd164dc115e0000026204c6800001a0d0000022bc027f1e6402d08271202940d9e072300f1851485a8e02f08048000001dc20031800000e0400000144000009c36067c01d0c73080000022b0381047e81e040afe00dc0340e0000000000000091004ec3cb90e6100ac800a80000022b0b4c8000000000000012a8468c045600000000079660c4e1e5280000b28c041a0b37008401d10143a156a16764795c06ae0ed3000001b54058c1380050e40000 (by decide +kernel)
  have p37478 : Packed 37478 37683 := part 37478 205 0x8c1000009db01cd8539d1ea916c9c12301d0a01e103d50166c0c4311e6800007a9a0a641ea6871289d9e0000000006f183b4c08c1066c81ff87a922a5a0a36801501b121e1e000000a1800000f5100000000000fc5b1a01a40000005a957df2caf00d6806900591071100000032400529e9f026ac3c9c000009ce022f800001e3a0144000001bac025609f78a35cb67600000627016980c5800692d8d8340807bc166207a6800000000010200a50519800000048079800738784e00001e978000054b4536b000003bb800000f4b005a0acb07a560ef5802d000001f7409ea000003c780000013b055514d843c6e00001e9280d1aadbe0000000003a7029ae0142000000d980f48000003120000000001e5a16c500438346206ba0000039183c1210c20a2f166a80ac8035d00000016838643d1709d816ab809d809109e8b05aa000002b1c060906f04579d3d1300000000002e815b11e8883c60a6860d158069009900000034f0917939f87a1a5a5700f7838581dc4000000000f42815541bb71333812300364547e1e8380000139b1e0904290283813441a25029a0000004a40ec18a2b011d05a54000000000757813da (by decide +kernel)
  have p37683 : Packed 37683 37888 := part 37683 205 0x291c03c6018616ac8000004d4067c8f69c15040069000015fd411820000027f00510aaac002d007400d682d140f46051913cec3cea004c812f00000000008cd00118f674148816da11fd16ed82912041a0629000009e520522000000ac809fc0b688000035b809cc00001eca834c8a7ee03c00000009d83d2c0cea00000add03b6453f2003a800000000035616134f638081c00000000000001ec615241ec58000000003d6200a50231c0ee2120f0000076c8290425c501320422cb4fc1c6202538f60c1e3c5766000016d3403fc00000a3f86ee82b681ec00000072782d5000e60b21033cc033c00000f5f00000000008c70000051f82d8c0000096f00000096c2dcc82cb013684f053d76021000e700000000002970052803061de21eb8808a0000005102ba5879144fec003c2dbf002e63c6e028a0d2900000000001fe000000d9834a42c76037a0000013f200000eac800000b701e5a166500bac0000000029db01248096804260a3b0000054fc03c22775003fc238c580b000000be011460b63038a0000007bc3d590000000b07a5216b303c789dc2069c268e030700210000002a00f110256800000f1b8111153a801cc (by decide +kernel)
  have p37888 : Packed 37888 38093 := part 37888 205 0x3dfb2a37852a808ac0000074a000003cb41d5b00e7000001cd407262c7382364000000000f7e027b07bee1a8e000001c98580814a7017900c6401a40452002400000194401502acf000000f4c01d10236427180000127503c301164021c03d0aa379710400001a7f00000528c00005b4a1ef480000016c000000000000024a8078a0ef88120c00000df20469800007bc658c62bf68112810e01e3f15d601308125c27c6079e006587bba292200000b82800001d490105037b034d400000e0d800007bb20000000f00000ab3c3dd70ec78063c085e00b4028505b68149c0d3f8764014a00000149a05c2002a80000000001ee95e0403fc00c6017b800002d8a3dcd01f2c283858a51c160ee7018480e885bb70000000003c5202f12a1e808a003fc00000087028e811a6079e003e000000738035d01d4000cc0e401dce0d3b150cc0db600000000025500000079e0000001e0146401ef0012000007b760000079116bdc0000030c0b7501edc4c740f18036d80000137a0000013385178000006db000000234000005b804f88b7c03db00d3801b9026f4120c3daf000006c482b8806900ebd02d78081c0a090000000000924 (by decide +kernel)
  have p38093 : Packed 38093 38298 := part 38093 205 0x39c588f01140000012de0000048301d5000003e510063000000000090605190000000c600000b8800b7c00481ecd2a788b8e000cc5cb51f24802107c925a2e068d011582e680c7201fe0103e2d8c00001f229718805ee041a2de1008c0000000af00000327ca9c400000530000000444594a2df48109800000e2406aa400000a442bec003f07a5800d2000015360f8e43c32005a0000172c8083400000145002d07c622adb000007c684ff83e3300000ac38b82e000004710000003a85ba503b78f8b80d5c01860250000003cb44fe61ed9815a8147c013600aa06a8c00001485000007b84131400000e12800007c4a0000018907978051400610783d52e80000000003bf0273c39540354000007698b5440e9c0000033d8000016f50f87029b817ca000008d30131c00003e160d4e802d0000009060f8601482296403db000007a5cb634042f2a53049ec2aa82e080507004e0030c0a2f000006fcc9f96035d0729000002a542e368042000000dca00000f6683e0cabcc3e0a0f6302e38a92e4fc20ed300000037200168000002b800001c2f2d8180000044700000023000007c060204060902718044c0256000007ae40000 (by decide +kernel)
  have p38298 : Packed 38298 38502 := part 38298 204 0x352067b0faa406e41ad907c5001e004c800001f530015c1e8c000000000fa8caad209a20000001fa7d442c340477000001cd40e7e0f490fa7c01a414df0000000007d3a01860fa702c300000056a0ad100090000002810889000007d160b940148805e8000012a70679816bc1ef03e3b04f087c5800c6031b85190021055500d6803ae07b84000014d90297019987d1c06d21f468000016a42e9280ef40a14584800460d6680000099c000007b7005645064000008868fa082e7c0324054900f781f421efa0f3a80348000000000b898fa04032a3e7f00000b07038cc1eb30d5f000000000126200c3036a81ac73e7b00001631429a6505200cb000000000014a00d1023ac00000c7e00511741805240738005a000000e04000003480f9c80000014d00000718411d65a660e670b6a80468042f00000f9b45136020300000a080141c00001f3500000b61c2c0c017405334000007b10d5f0070802e6071700738b9f0a06e2dc6893303ab03d8c02be0011800001cd400000291035763ddc000000000715c0e641e4e00000000014040000023a15d7438ae0000038101bb41ab803da038e01e283d2c28128a63963c80000 (by decide +kernel)
  have p38502 : Packed 38502 38707 := part 38502 205 0x1b12000000ce426b80000043300c30000004380baa837f8000000000426000003ba003d40e4c2f13403480a5c0b1c1f7b01f200e1c000014f503ef400000f90022083ce67ddc1f26006304f10a1c40fa2000007824000008fd000005da802bc5967047e835ee0a64000000960fba82e040fb704a60571814460b47822c97218072955c316320fb94045c0e820000018487dc4286c8e498000000005caa0000000fc03183edf2ed90724c7dbc5cb2053d014d000000000031b0fb6c10c200b40b600594c11f416ec05018352c000008fa1769453c800001ec601f14087029e200eb01a701728000000002e17001a400000f261240800007d9e005a037b00000204c09ea000001248000002fd000007a9c04d40000001e04d16ab04005a00000fb1c1f2c3ec6039f0000029d65caf047b83e5815885d5e0000010bc4eb4018100eb02e980eb202df1f5f01158000001b400b680210b5ac0a17175905d6029d200001f5d02058573a1cf22851803b000001f0200000000002b20000003c07b481be40d6f809901d881f2000fd01ad142687d620000019b00000172b2abc000007b3c3d3209e1025e000001f56000004bf00000101d (by decide +kernel)
  have p38707 : Packed 38707 38912 := part 38707 205 0x42c07d214eb04b787ea65ad60f87077f400000ee40af5003481f3b07a82e73000002a3427361fa680000ac9e019e007e00580bc845d750000025080606564a032a03a68b61c1f4a2ed88fd142ca800000fb11455c1e840000051900000000009060aa281f440000000006c6c00000e04027f1f9f044fca29c020d0bc1000e42bd40000001e00310021c00001f9c83630b3041f9c0000054482ed600780322976287e6a08ec0010800005e20151100000124835fa177606890183805442eb081ae009d8bb920f5a0f7d0241800005a9f0ef5844e8194427e11f950000006d807c5289987e48ac3a000000000000008ac000000cf05a9400001cb104470fc8c00002e0e0000144847e421d2201f90b942000000f3000001db03e221e76126d857602a120eba0297000001a7c3f1a2ed1002943bc41644029c400007e2e00000024001f852121507000003f140150144602b216674148255ff01ed80f8a0fa40a3e2ba707c4813ec0000090b8000009d8000004f981768bbbc1cf22afa808880f5400000000000003dda0d81851184f383e761da6288303d6800000000052080780187e00001f81058f000000a80032507e000000 (by decide +kernel)
  have p38912 : Packed 38912 39117 := part 38912 205 0x7bc00000000008e807e81ced000000318000028ea8762014d87f4a5c262b63829c4059415360099002bc043207c40272859d07f3e0000034147d8858143f9e00cf0102c00005ebf0fe703e083d5c099c04bb4120c54e23f99000007f300e9c03a81fcb00000122a014a2f2b0150004b01fc806cf005e8000000000e65001f8015612f22f4d8178c59b80d9e0bd68fe34094c0ed304e3000003f8c000000000a3d403573f8a0b360fe243aa45b2301830000039bc0000000009fa800000522023700ef0000002760147800002a54000000000b630bc76001e2b4a854a8366c03bc0723000007efa179228cf80ea000003f7b0bd3809e4000000000507073640fde044a2bef035983df61527096b8fdd4229c005407c50000000a8000005cd000001c9e04ce036607e9000005e561fb781a4000e600000082000002e44090f07cb01128b7a404c20297017a07ed25e6600000165028c215210000034f8000000000d950000006cc0000000006c9c544c070c00750145805ac517b02910bce80a642b3400cf178cc093c3f5d000007eb81b271f7a0e628b5c206f6013b28b900000000004fe178f0034805702f3282e1000000a8c (by decide +kernel)
  have p39117 : Packed 39117 39322 := part 39117 205 0x3f8c000f0000000000ec40fe401bd805c47f44069e05bc807301af40a6e000016248ae7402280db4800002a9c00002d708ffd85a48023a07bc05f400d1b291c0077000000f6c0000026c0248400000a1700ea0000036cc1fc3038d02aa80c945f1a063f028bc029b154e000003dd6142e0a8e02990027e13a4017a00330ff9cae423fe603ed02eec0000044c02a983af81b6005cd00000552c0000154b142f9788c175c586e00f782b500fa400002f9701e3c2f940912176d402d0053200001fed06d7400c012f20be5002a052143fd7006300000149612de00e700000006e000000ea05514585c07c62f7f9786825cc01ef0aa28000006e400000000010c8b70c0ff300d987a481b57027603ee8000006ae075c290101cfc000001dc2faf000000fd200001fe316dec3ef4048d8ba90ff0c00003fc3052b019b01be400000195000000612010e0000000e0bdd2048302df007e014b85d870fef0151a0534073615b3029c40000046b00000583803f0000001c200078197c0000000007ceca3bc027000000000000000000009184bec197a0a05000007f6039e43fab2dad03d780000035a1fd68bae02a7214642c1300918b4ea (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p36045 p36250) (combineParts p36454 p36659)) (combineParts (combineParts p36864 p37069) (combineParts p37274 p37478))) (combineParts (combineParts (combineParts p37683 p37888) (combineParts p38093 p38298)) (combineParts (combineParts p38502 p38707) (combineParts p38912 p39117))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows39322 : Packed 39322 42598 := by
  have p39322 : Packed 39322 39526 := part 39322 204 0x2b220298000000005d220000101483e3a404d12c787fc4037813260f390000000cc0000011f001683fe41b8d15bd17b38809401d4202506e3411121e7205fd078a800000cdb000000000808c5fca01878b5700000000000000769850e209ba0be7019883f8c0d260fca80000166c1da608c2801f82fa8021200270000000900000201d8579458ec5e3f019e002a02e10014500000000001a42f3a013b0af380000009000000120c16a8156601090a5122acc131a00e707d58000057852d9907df8bf5402840dc0963681008000006f90033052800000000001f443f2a01560fe700550151e00002013015fcbf2200002ecb10094030c03de2f7c80000804602220dbd96ffc00002fae0b1900e40057f401f00000bec805280c7b078a00000027600002f3d0124800001ea308bd800003e4c00000aae83b285a7800001419012482fb4100502fc0000000fc01ce0fb100000535c135c00000249c000006680f2b8a4b80984018620070000000001f26098581410000005cd02f70000080140e970aab8bb58a4a65e5d02e91001c000003090535818b82aae1fad01f809588000000000000009d800004001169601758005a (by decide +kernel)
  have p39526 : Packed 39526 39731 := part 39526 205 0x7fc53192054960a800001e9f00fd012783bac1fd7100c819980d981f450f72800003f1c5fe60663102780000158b053d0075008dc2d9c03ed000000000096f0000102743f84409b00000a62014640000003c005402fb200000c09040985ec940970dd7021e8005a594602a00aecc1adc0604000002a3c0046093900000b9c83b94000000e5808e8bff45ef601321023805581ecf0abf0000015841d5601ba8000000000000000007fa84e18019e08cc800008106297aa043000001da6000005fd005281798039c300b000008104000000e100000afe60ee214bb101fc09244071059b8b61006b40000006603eb807080312000000c480ff002ee0bff0078c80ee000004f505f74000000000232802403ffc010e06e7c000080e60000079215f7c1b1e0f708000020385d4c093303d0805283a8e000020368120c030800002f61101ac000004c20ffa800000abc0276005400000000013c4000dc05e8087c1577000000000203206c4819500000000000002c9100450000015750195008980f62000002ed0000000000a9e06a50297c1b12038604b500000020a2fb80fb9076c8000000a805c4c0e043e9440560b5a0342c80aa (by decide +kernel)
  have p39731 : Packed 39731 39936 := part 39731 205 0x40fe00000805c0000033600000306015a80000024c00528000002640034806a828d41f1100000300604ec0000207a8564006e40aaa0b7601644166e000007fe000003b06059100870ba502cf415a50a6f81cdc0d181d830000009d8128a07da027f0000000000a8e00000567c00000000305314dcc40320efa02490269800000d7a0c0300128000060b702df000f02b4200001009800001a8e0735101c87f54b0ea022600000bd482b3e0494206e801a4bf8e1d7900001036802700d0b04830000081b20000005a04026202440d7074701ff8288c5f5e2c268000006d20000067b800000b7000c6000000a140000177601810000081841bc60acd01248585c40cd00ae056640000000000000b9e237740e6a081902698268e03f2069303cf016a4000001f800d9813ec000010310be881f5403150eb787f6c00002db4011117f4c015010158aca82350533d40be1015001f80000166805b600000059607aa0ac986ee80b1c037a0bfd03bb8000002851804000000f380000011100000b7de0ac20b2102aa83774000002418000000b4000002f087f5cb31c40af05fa005c40000000017a70467840ac00e701a70b6901fdb (by decide +kernel)
  have p39936 : Packed 39936 40141 := part 39936 205 0x5c385db70267000002b8c0f78185700000196e049217e302aa81e241fe200d20000007e058f22fa3001ce1a820ab30000002580000033a81590b7d08292000001bc0c2780000028200000293401ce1839016b01f8015060b84053e81068401e41420000001f83074181e1050006183b4c049505a30000011040125000000e5408101da60add0000002dc0000172b000002cd815bd03cf0254402640000040800d9814fa1fb62fd780000000000e100ee01cf8c24e5a420fb91638c104c000008180c02053cd1f2705fe000f05406000004a28000015540a8218444124826ac013b0f090055804c40984209383ac8006600002c5d85f981d342092000002538129c00002091000008242302001590c1e2c05415b52eb5002d02f24000002b684d4c03a802221824000002382010e0f5d056cc0000000010461687811ca045605be00c2000001fce06f907d5800005c7601b30124882240abf01188b7b0c186094b014d1043c3c0c000020850000005220ac20be500b68539707a40000104280000081402419836c09d80f0a2feb0119400000eee00000811800000654104117b688206000017f701e000c941004055507c442748 (by decide +kernel)
  have p40141 : Packed 40141 40345 := part 40141 204 0x171c0aeb106a40000106a0708c00003f842d720af102bd404ec0dd2000003db00000025818010c378102c0000053881c2015e0000000001067c241815de03c900000207001450e0e986c42bbc08f2000010668039c095f1726174cc607c06d2001180000832c000018600016800000577186f433183834024a81ab82418202c00d22a258106400000ab30000040d800002e4420c6985380ec4017a308702a7800000a71000000dc8155411df00e7005f01c140064000002aa8174641851321806800a14309c03a3980880f68000006f901dc40000031e0000009d8153c2f6a20bf0703820be0000003c082f82a181e362ef70124402e4185d04ad0141c105e618d000005748186009e2000000000bd8c0db620b98000009e20ad6002d0702c0000006c00000000052a4000004ac82c9c06b4000029eb004500000027661d30016000000c1e20b50b0b8204c02418000055c83b7441670000000a82b985a8a00e88000012ae006e17fd1058cc11a416104ab87e3804df081a037a0000082b6000000c310578000000e705071647c0000000000990700812ac07f2000002934015c20ac17a7010360000000004968000005f0 (by decide +kernel)
  have p40345 : Packed 40345 40550 := part 40345 205 0x83fe0084188f40324000001ce00001869c1c47203620fd000001cd4000006d383e10000015d530f6976e80000001e20fb185ec0afe029405b502bf816a841f30b3d836780000623a00a680000044400000000007bc000041ee00c600000c4040828023283cd80ea602911874507a820ac09692fb71854cb3ba07020807070f806f600000571107940d5c1df1000000000000001f000c300000103e30562ce9825a40000048a013b0b73800000378015f0087020ee0000000001c38012c15f300000c0a800540000083b07cbc05285e721529402882b3406660000000000000000020e98000040b6009600ea0804c02920a9b00000a9264164000000ff00ac812cc60ca3103819d40000037204b30779c413a00000f2d003a8026410399778d071c20670234054d8000002640000011580b4603fc0c2c0000005e8092a02080000003905e5111ee018f000000334000004e6040e02ff40a1a0af500fe65cc82a40840b0000006420ade2ec9007bc000041b70828000003852000007ba0000020da0ab1033f106c8000041b205a900000b32416c600e10825c141c00d2020a106b8c2641dd30c3c951bc61b45d4e20d58793804b0 (by decide +kernel)
  have p40550 : Packed 40550 40755 := part 40550 205 0x41c4109502b2000003ffc0000044e800001eae00000c1807d941c6b161a18af0b0180f98553e082b00000000000000621c02e85a64424a059b97fe88442016c02c3041280000023a154d4585c0000424518a300000092404bf055f8bb105bbc0483000010904065c0b0a2b9d02a96416c0c4803d20000000000c3c8000078640000423b0e31005c201ce0000081100000003c101a0078108cc2db40d9e000016ea815cc00000193800c6c33c074e0000108c80398018631551782c16100000024a8838841060000024180e38045c03e4000000f783f2a2a8881bd968dc000000780b730013801fe0469000001e303c1e00000fff0000041ba0063007bd088c008c027300000833812de0000084401e786108269d000000ae0305c421d313700dec069c03ba005a0616c00000000000003fa800000abf0714d681402640000210a9876c06a80000000002a1cb4320963013b00000842400002108801f8000002842fd3082a80000022100d200348420c044c04b780000419c20760bb080990002a160309010000042082a7210248000060540afe00000111c17ad029a008840000056a0c1201f1061180dd400002a69081040000 (by decide +kernel)
  have p40755 : Packed 40755 40960 := part 40755 205 0x1cfc000001c982c70ab6610aa007710a9c40d4046a2fcd98cd8854a000002bf004c2000005342f56803a80f6055aa310100dc820ac000006798052800001fd701ce0853829c70000023f0071c417c63460b1300000000000d20000016d42aa80422b0350bf0a01fe02400418828f8406a0285030e420d40000319e000000000021c621a083b0000025d40ade0000004c8000013ce2d5f01ad01eb400000159040f827a20186000000654000000000231000000fe62ef421430000019e60b16013388508624d07620fb280000850201c2011e01c800000068d17d9003600000088c807502eb8105004188195000001f4801172d5281068525c000000000000042782f7006a5809105c04006301ef00798000000000837c00000c121c770147000000000427106f900e7009241e3200001886400542cbe21348000000b020ad000000ab4000002ec0000008280264625600c0800000000097b180910998418200000282004ec84ae0000053d01c2855500816000000b1002940000103398bb80a681068008a025ec0000078a05be0412800002aa818b800000034000000241815f83138035a31651095c38dc0f1e075d00000212a (by decide +kernel)
  have p40960 : Packed 40960 41165 := part 40960 205 0x1655001e035982f48082d00991587c217e103398e70b1e400000483000008338000000f00054183d814460000063000654ac1a42f50fdb0148800005b4a06f785a100d3e0000100b8031810a001f8150902b8800000d922176884f885da2f3c000000000b94c417f01ef10ba8395a079e217496cec01c20000038100000000042e6109c80984247c1866019d016181ff8011a18b647eb404f80a19105300420161a0366020d0b92800c603b10b65820580000098d0a1a059244224033a03db157c885aa0000000000000c5f40e520000000f0168c09f6007080000216a2fee80000000000d242d20c7110b44c17c07dc00870c37803a8089d031805478000001b6000007fb45dcc2af0022b0000085920c6e000007b18bdc60091106f87ff8393c108610838000006480000065116c24000042c3000000120099c000010b0000001be4007800a200000211c42ba102490af42fde5aff056f80000065a0000000005e30318c03aa26fe815c000005c5e215b8ab8a856c0adb0bd9041d0000001a41825009d80000105a0b1d83b4c0ed20c5a800000000156f0a830f6310ab8245e03de0e4908274163800000000072485c4c (by decide +kernel)
  have p41165 : Packed 41165 41369 := part 41165 204 0xb3887f8c86a6030c0000026780f3c21a8000015a2c00000000001e000000666212104c803f50c85e10d30735d6f083e1c027610a18000015ec06ae000010d1c1fa8007e30410ba480000140a015a85358006410b6000010d0c567903720b8e00000153c12570e688c5d815660000000010cf832102142005f18ffc210c0ace103702b988674022b2d8d01158c6f603b10858c228c080a0bdc00e88000014ac00002b3381974428416650c8480000b70c614a219882bb00666042008200417862040eba0fe895978000017400589800001b180000059b035b8c68403520399083240de403de007505b902cc4000017b202b48014a099607bf06414000003520414073140252109830258864003fc431f000018f240000000004cb00000218e124d000000528c5ca0284000000000181056430f3480320862e1ef6000001068000042750c7b813b029f463ea107718fe8024613d32b1d0803840e2218804ff400000b88000000cf00ec4030c072f0c7b059640000430b0bbb01c082de403de000c000001326003f109f10c1c0000010e03e597328016c01d108608421e2cac00000000079cc5f34022231b5063600000 (by decide +kernel)
  have p41369 : Packed 41369 41574 := part 41369 205 0x60e410840e5b042f0873605f8000003b4c0000200703e7187c8000056f710988505487466106000000060030c0ae600b1c04c8027602040b448000010ac219901c207cc805c807ad1879021780000000021cd00000161a046e0f5c84238c677439701ea0adca0000000021ca9709839ea0000008140e3464b908260e7a8000042846393053104308871e09e2000010e385c1c032a001f882b459342f8c21c5873c82d06126b0863008e800fc213918c641e7800000f8a034805f500d5c20d60c8d0806400000a6200000b7e810b056ca0069000000ee80000192301cec0d2e437d0000031f810fe60cf02c70000014640000004210de8000010b01095062700ae1126621bb991c803e40aaa00000073800000b3e2dfc81ab8030c02df03be83e2813440000109c804ec000007ec0e73000000000007802838000015cc000006f9059e4000005c7000003f700e2420f901678073804a60ff60000059dc1b9607a80f8d0636017c8000000c300e442cec023e16bc10d841d6410d70831042f000002b4e83f6057a81674000031ff805e842d4435b00b280000133e000021ac8064a0fdc001215a2d0d283d36202f0646021140000 (by decide +kernel)
  have p41574 : Packed 41574 41779 := part 41574 205 0x1c622e05003d42bd402d01d2217fe00f180b045c990b548747c0000087005a1043ecca1c053a094480000005800000045086c4c774000000000292c00b4053a0be5000001572036c02c3006185a64002403bd01368000043ee00ac824a816a4193210bc8b5b000000000018f02c5800fc02760000000003a32631221f18034800002a96074b90f94000016a10000015d287c6177621f11723c166c31a603fe081c4193c0519055501c9812fc000021ee80000ae7e00000000003a85fc809ae03ea0648c0c5660da21eb83a2600001720191942c34311c0fe400d2012ec43d4000000a500000c0ba00000c88829b829a3087a000002b7016262b9684310000000000a6e10d6801f8b8e201650a0f0419610a40000102d800002eec0000072490f1c00000afe100c8c648135c1ecd004e0000000001d0a00fc05a58166e02ca093d15c6c0744604221df8000017e8000006408083400000b1f02acc06188776000003c3016dc0d2001a40000087700fdc002a31af0000001d4000021da8ab0c00000000000003fb004ec074e000000000875a086604d58000000000000071705a3c3a0243ad000004cec43ac0700a1d502184205b (by decide +kernel)
  have p41779 : Packed 41779 41984 := part 41779 205 0x6567000004b78141c0000222906070cabc049b000002184ba4a09420048043de10a40000088980000af8c0e9c187e0219c20582f460c5c0000088926472044483a86000003b103de00540000000692e8b183fc047417b8009c0000000004442021881ef0052818f600a5c0000434400000099010980e4c443d0cb70120c43b6065b80000000005a003fc00ed01308000006d2057b485a80000070e000004030067e1f7a10aa800000000443305b180b2815cc029a0000035e84430012c06cd81298000009bd0000043080fa40000074d000001d2e0000040200000af4408850000022141f7400ff0000000002d6c000001ef0126c2eb806bd01ec020d0000000ac8013000008842658600078cb1800000a7a3064910783a6220920000018c407620cb0031887d88064b214e106f00db002d000000000027d8882c04c5007a986ac00000f782bc385ab464241004057d0000008f4203d016b00000000011040000026e46508000000d2004c8881a000008818167ac15c0333000007bac31c45e3203a501a54010864bd011d000002562041a0510006780000654f00000000021902e5e00750749400004401323584218652c (by decide +kernel)
  have p41984 : Packed 41984 42189 := part 41984 205 0x2dc6005a00000ccb0cc6608952ece9129860e80000225317c280bc410f80000194a41f4a087a0eb511288c96e664e004e03408085c3138800002d4800000165000002a540294000011270c1b0891c000003a5c0000b06400ff0000082f800000000038703300892c183400c3056b8000000120000036dc000007261093800008922000000c600258c9b4049202aa800dc1386211622469953c8916220b01ad02d482be8207300000271808e500000891000003f3c280532988000000004485001e00db45d840000052f8c912139200000000087d842e201440756c407000002f6a223f001f816d40000327780924c7d40eac330b00348cb4e0b840b69800003e3a14690000007f81cd4447603f3111d40a1e5c2b01a1000004394647200000a818bd842238160f82cdc02350aff90a10066005580512000008688cbee10c2000005b383aa40de310598048888d20b8e0372197740000446731850753c254e04ba00a202f580ab004c20651c2eb020b30636000000f080000019d07e300000138600002e9c82b2ccb94008c0059405100b7c000002c103948052e21a50000087d80a140165032c00848000031da01dd0215c10c4 (by decide +kernel)
  have p42189 : Packed 42189 42393 := part 42189 204 0x44ff19a5000003b22000004ed8000009241734162c003c0000016fe0ccb087480000064505a3003482dfa0132000000a5032fa44f12f031629c00005f76059b00000099c19a2000003ea830a821b10762187c800000666010a0182c89da0000316f9137c00001d1f059a0c9180b0e041a01cf8021c07a832ae03691139c03e40a6e00000cc601fe203020ec2800002dea08282ef680a9842a444e101b6086c443ce005411090b7840264052e199b0018cc30c226e00000000015540000226b013702de600002c41843f8bbbc03b1192d0866c000020ea0fe1000000ac82832196e08818657c220b0099161e82e5c00000fa282b743ae60000020605bbc000044cd012fc13380000041a059b80000092c013807ed843080000007e000018e5832f6332a106f875e40a50043c8ca5002200e790024000004286000004b0072480000044c00002f97112ec629d016800690c210411c585f0b748cb2a152411100889008e80000058e111300000298821c200d9802102dc600002c2b005080000109200000000009242f8e040a00000896201d7000000ad400000ed300000b0880334000003d088598139e02220287912ac636c (by decide +kernel)
  have p42393 : Packed 42393 42598 := part 42393 205 0x112802b2335480000009c044e22a882aa80aaa30ec2f41884841d220291322d00c18000000000099179f82e320000339304130000007fe0750800002184014a05778000022200000066c027840b18216a0448800001daf00000b8b19ca80f642ca606cf00b5400000b46030e00000000002058faf000000a8c013c80000171407e0453b043980ac819b40000017b87fc8099c00000000114d8065417120ed480000000001d4009d800000c94000000a902d64120c0054000000000000012de229780cf08a5a0000016a914b40738031b15bd19c08000006db04f083f9820880a1e3121809d8bf7c4527000000000000058e608a4800000b8603661866009186699037b0000000000b7c000011480199c0d7a1fe6072302cf4000007da008f1995c00b4015e086b066e81ba402b801f685c1ccde6020800000b1a80000000001c517868032a64060000008880000451215348c09001982252228880000450c21b7040b02b98bc521d97044100f78613865f705c1006780fa4009b19b311424b1840a9e0117199ec00000000010e0892843be088800001141400001701336c81054cbfc0dfe000b000002280662e07ad0270c0000 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p39322 p39526) (combineParts p39731 p39936)) (combineParts (combineParts p40141 p40345) (combineParts p40550 p40755))) (combineParts (combineParts (combineParts p40960 p41165) (combineParts p41369 p41574)) (combineParts (combineParts p41779 p41984) (combineParts p42189 p42393))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows42598 : Packed 42598 45875 := by
  have p42598 : Packed 42598 42803 := part 42598 205 0x2706072008708928094c0000015c083e83392173700d2000001554214d089d032f01c8c0000000001130000004830012000000828229605a9077580000088e00ca81ea863dc10ca0000010d616f400b4027c0035c000000000444040381dd303ba08a0019c8030c597610a10c4700000100e0000027b40000226b0000000001662000005cc05204c09c5ebf165b5160441e222660cc2033d83b9a0000026708748228b1dcd01fe11624032c45870000000b40b7005c222c30244400000000000008b0808e8458304f683e580f720a5c00ea00000012c0000000000b28000000840cef0000043ec0186059b809c0000005fa0000115e80804220b01ef062101728000003b88000063a5000003db00618017d019d0000089782e322c808573000002f580000000000d38000000f331cd0000041be65e201fe01248000032420330115ac00001f7700000000013d40fa208ad0016820a80138001b915980ad40de10000164dc0444146a22b18bd38675c187c07ff9157444340b90024900c08150405ba8b8f9972c05be00000000001d0000000630000089dc8ab4652e22ac81db83234090610ed0013801e606db000000ec4171c (by decide +kernel)
  have p42803 : Packed 42803 43008 := part 42803 205 0x679845ff167f517f80000000000690684013fe102622fd8c590223b174f18db01fcc646021d9000000588095400000229014782fb200540000117cc0000680a0efd0000044a65f5f10a119b881d7c05d4030208958408c68190d07198180f8a0b0a08bd81398d05c45ea0177117a831582982022748ac402d00000006a83dccc6a2081033db0030c1ddc000002d1400003f84000022f08b89800000b520681012d8652c5f2d0000060100dc61df104fd81dc00000174916740444844ac0cc6108a81b08030c314c00a28294a000045d7000002178000019c8014d0362445d422b3041a00000216309f9000011744be64007e077ac047805a00000113b99fcc14b8035701ce0157800000889184c80000078c000022e481de832e822e4000011718069c00962f9180000045005a009f782968c12c042b33a6805f03bca228605c718c6c44a2000000a519f183f6645bd0000027d800000834082d021582e7a0636058080000000021a22cd180144000067ce189a0c1083bbe0000116d000000000044c2f850008c0dd40000000000e8820c80a60011f8b838c9cc03510000116b810140fff01ddc00001da6113ba2d5867785991 (by decide +kernel)
  have p43008 : Packed 43008 43213 := part 43008 205 0x294228d08ca000008ca603de06f300000000006630000006780c68000023278d01a15541e2107fd1a0680000119310a580ec400001162007e0d0b0027033920d0503368000046470f0d8088400000eb205bc81c50232201e60000000000cc600ab345f82b3842d6320a119000000005a016800001930cb49c463d00a8118ec00000d1586d380000111c1a2c00000021c309c01ee0000118dccb540034886100000171c0000000017ee4631846320000005240276343202e21a16c7f9e1032168f0228c0ad4462e0c5a01308000004a6002d184980da40b16000000000cdec4629012c000b000000eee0099045b814043072000008b38000007cb0783d188c40bc009000de0369c231000000000000000f5404c5013b11868263e0000230e80000050200ee000001a205a2100961887021300000096900b70014a20f80b9a0fed86ee867c845ed00000054800002d0c23098cc782eb6223501e606874000010e6192042a6c3c0c00000bad0000002940000038d031700cbc460b05cd00678000008b101f2067e042f204831a19000006564002433999181429a40c1e054d8034809fc21de01fb1a11cd0bc089d03c0004c8424e (by decide +kernel)
  have p43213 : Packed 43213 43417 := part 43213 204 0x34ad0052800000b5e00000ceb8cf5c0eb2022b000008d420b7c0a0980d74000022aa0000000002940011e00cb02eb846a0689516b300b10d0920f1e11149a2080000000001cb000001c3e1e4230228225063a802f10000033d80a440e9a08a00c080050a0000348f08ae8000011a5022201f6804ec000010dd811588d220986118885e145e060042000000000189c08c408d180b2800dc133d00000859802104686045c00000000018e402419a37402c40ba6027011a1845f4468510b3014c806882d5402e500fd010440000336f02814000011a000000000009ba081611370208801e00000026281be400000b3704578cc1845ba0762233c8000002762c5698de0016800000b75300996a58000006d1119d000000150000000a802aa80000177b006900d20000000002335800008cdc0433000001164009c012c1941590386004000000cf804d40b7c21d2342183e885a7b0046000000350d0160000004380000434a01ce06db022380d02466200000000063585a7b232f80c5822cc02c700000789ccbc417730000015a81e27035a00a219df80fa20000075780f7858f208cb1a2e4686440ec0000232b000008caa (by decide +kernel)
  have p43417 : Packed 43417 43622 := part 43417 205 0x9069b2000002ed4127a0867013b00000d2c262460bd4889588df40b2c19f508df000000e9a11779a29810ce0000055c8ae48455c00000d1d010b016ce17a60c03182f4d11e00000f33000008dde0000000011bbc0b280b4d00000000000000eee11bb00cf8029411880000001f8000046e90206000001e6313560339000000492082e00ac91b94000000120249000000000000023710000017a0007f8000080d400000bae03e902472466200fc01d1034820276036d82ed02d48452e46da0f2d00000047400000459018301fb61a651a0d11b5800000186000003108000000002369818480af801c2018108bd80ec410560000043b8459c0000050e9822c8d9a00000c7e001a4ce940b9a0000020a0d2fe5aba0bcb8000046c830ba30ff01374c10202280000000002c7c14eb10c0811700570003c16be51b08070810a41a59000000bac0a8c01ef08268044404ad1a5801794d2ae0bca000002670000001fe235c8000006ba000032b98235cc8f4463e16428cf8a31e834b6089d08b38100e118fb48f0047810f41e4b015c000000cad1347010a03c968d5e0000054245e3806fc178f04b78000000000d0f81ae80dc805d0 (by decide +kernel)
  have p43622 : Packed 43622 43827 := part 43622 205 0x230109b2834da033c34b4881301ef000000f480000017c400002266191a0b75a40ce227e01ed800000000046801bd08d1800004431051798ac801f8236911d2046865ba4178e000011d18d316012c0000000002f82061c0084813442213000000000474041c446e10000184988e7e000000d80041034aa000007c508e780b7c17be02418cfd88e745b92239c822740000234f000000a2c000021660d310000001c2032a08e68bfe80000000001320892800000e3d09b508b0401a4626a23971a2d8226f019b000002058082808e5000001ce015e4000005d886a180a3200000ce108e50000000cc004b0d4288e4a6996017580000077a0a3481e300ec4000004830171042f04614000001ef03cf646640eb6033b820d011ac05ca10d70000043fa11aa022c80b682344010e0000022e41e78046200000000003660e6a042e069b80fe433fe18b5028984566003c0000000000cec0f1e05730000010b860e503ad51c3c000003de000000000144c00001024845d8071c1554000011c28166e228600000016846e0000008a708c2800000bbb110c80a5012de057601165939811880000238080a48b6940000008e88e000aec (by decide +kernel)
  have p43827 : Packed 43827 44032 := part 43827 205 0x97e61b723d488448000021ed000000da4000011c63555800008f4a0283a3d18329000000ba6006911e8843da230a000006ac8030c000023cf817e866bd10d41a3100f78d58c19ec01a703a140ce40000004b003f0d3a404620ca208f2803f403c00010800008f2c22a101e188bc8078c0bbb00000841808180000348382aa82fb603de011585988000021a5000005f68d4c65bf5000001fe02fb20000014700000204c478a000000348538e65a3000001810175c2382007500258000010400d0b07a9400000000000000000102c01a40127000000000477f03b111dfc00000d5017d918be8142e0000021a02d24d2b4477b0000081d800006a0e0d5216f8c0ad4038ba3bb009382dc80a35007511dd441f41a22028d400002fa2615301790000000f0046207dd02eec6a6c6a6202a70000005d6000023b683d32451a00a8103b042f005102de8916e88de88ed209ab01b30b0b8d2e44767000008d3c3d3210cc00000000040e2348223b19a3080ad40249026703a440000615303261a08801d41e9603f7000000000230a2ddb00480000004fa10770179201980000019519d38000008eb0000028c400003162003a812848eaa (by decide +kernel)
  have p44032 : Packed 44032 44237 := part 44032 205 0x102c11d0000002b9800005c8e00230000023fe000000000000058f208e600000176805706b4311a3000008fee169e172140000356a23fa000000678237f085e01ea027d82ff41ed51a8200000000008fe010e45fe8000006b400b1004203da400000000183942a6c0898028091fa817f4000023f283b88415a018c331506b14000000db00000071c000020ad11f9067208fc4000000cf06928b8d4029a3101087d80d5869ba052084718172a69eb357f00978034805fd19c551f6c01d42e30a3ec815548fb2000018d508ebcd5e403de195a11f5814fa000023ea9983c0294115f8b8b0000000000ae1354f803300000018711b2835168f9e0a41008700820000005e833fb08f98000003e40bf700000077a0000115d0350c000047c700cf001e00000023023e31711847b8337a000000000271a0276015900168000032fa23e088ea4043803f70d5c00e400e1c007e357982db82a94072102490000016a46aea032a07af4ce2c00ff018b017e800002e1a04699a6c48f6a0156336f002d046ca23da007211ebc147c000023d900498064a00002e158cf98471c01dc11bb079bccda6104a02c106a3817e40f5b91cf000002184 (by decide +kernel)
  have p44237 : Packed 44237 44441 := part 44237 204 0x56408b90b628447c0000314e8606cb9e20bd60d6d023f022fb23ca006903ebc30340114320d1213400000c0600001af280000022224250232801d40000000001d10c51c08a302f719ac43df206fe242288568478213b503cf060540198484200000d36801341902028c80000071c2da5000008d3cd2cc120f0636021840bf40000017480000149a223500000604c000023a901ad0000000000000241b0000003486b920000120cc07e00528000008cfc0ac002e403e7002760646000000000853801e300a83135813e800006a5f0235832f000fc214e00000832cd704482908f7043081ad40796a41382d6c02080000000000dbc00000bbb05390000054426b6d058b06b08904219de037209040d68c0ae634eb0000010a40000240e8056002940f73b129060240000056a000000390d484005a0180989341ee40000000012024d6ec03e407b900bc8444600000c031acf8902406f933b1120445e9c020d1aa04caf00e4c000011bf80a20300613a60c780175802e5480b1a5901eae10280000070080000213c000002cd82d6c6b644806000000c0800005c97001200738099a69ee00000139800000c0003690000004ec (by decide +kernel)
  have p44441 : Packed 44441 44646 := part 44441 205 0xd89e0000122a03626026c2df6000002984000048a2013383aec073800000861000000906030401b312288d25411b207c800c08029413ce05ad801a4913c15770000088b0000003c6318081ff8482400000c1982de400760b7600000016803a80066011b80000000000000f8d00000183032461a8b060c41d7608ee0c7e00000c5e45d4b08e31b09423d01abc191d0034800000af500001a9dc1f17000024438000000cc23b5070f922240a1e182d00001a7480b5401d411d7801682442052e18f708f44231411ee05fd05d300000643e0c158ccb03e2200900a4d060a8134c487e0f888000032670000017b80000082817ca01bd82f240000002d10b90000023f435a0057d07c38471c00001992004781ca4243a02fd002942250004800bd02ffc45e400000000016380000486f00b40d61a00000ed311a79aa280d2a056a11f900f841a7c05ac0000000001f0813bf05f78000090b40000174542db4d58423be106f806902b2a000005910000090c4046e0d6082bd4d6e6060805b685d0c1788035a1135868c8035a0a9600000485c000008d6052b04158c54e336602d60000090ae000000000607467c5005a0000047b80000 (by decide +kernel)
  have p44646 : Packed 44646 44851 := part 44646 205 0x235031c40000004ecd9760615000008fd41854000002aa886b800001b2e07ab8614c0000123e0c2a0bdec0534020a0c2900000000005358000061441374038e0d838bb920fd833d205f2890d8d9560a76800009018d33448c602670000014d6175c091d8d8685dc0234608eac03f000001f3e09f10047817341b12060302c10000000000041009d864e603a50903c000047ac00000037800000c6c00ea02cb048e01f3b48de36410217830940f4b246e800000c9c0000062e00a442ac4023506ca1b19818480000002d0354801816b260717004b00a4800d10000000001f2c00000c210066800000e46351f08b3800000594004801cc809740000246700000000023d60000048cc0bbd02b20f99019b0038414e208f800000bb26633d000002058432c0a6500000000001d4000002c101f2c000002fd192f12308013448bd00000844448606c2a004e02274695400000000122f410fe0bff00000d57891742ec09161843081488235e33a9829580000009603931ad840a320906030783c2836240cd40111122cc00000b7609e98000000cc0000048b0d8c26bd00b5e000001ef0000003fe015900c18009c0000118719f140816 (by decide +kernel)
  have p44851 : Packed 44851 45056 := part 44851 205 0x90912db12318cc5c42a434da028500000cb0401f834158061c1f6b060400000000030de030605a303210000024a60000029dc48840000000000000182c026a01d8804ba0000113c035d125180a9c0aec000003d68077a0b9124a18478810c203db19da061ac18601ab835fa81ae830ba0000249f0000006ae04bf003181c380be815d20fb10000092741b3a0927004acbc460927006908aa80000243b31e98d9c8926a348200cf03ebe48bc03a21a7f0850c0000088e00b406710925e060483cf0871863b00906000000f780a74000003dcc1f20925600640c3181568486c23c2364987d642394368a000000000039c1f5602de010280000001b025f861840000000004380000006f60000016804fc46738234608d7c11340630083a000003d6803340000040f800000000006335a3086e8000030b6028b19e2430ba365605d28000004441245000000230000000000d8f80000921c000007d283ea0021004910000001f8d9dc0294000004ee801a400000033019980000073a056f5242802b211d419c6000000bf410da120f1a30824470af5000000dc8d73c67bf00001945805b8002400a1006e40000490103d8018540000 (by decide +kernel)
  have p45056 : Packed 45056 45261 := part 45056 205 0x311c0000000000000bd5403c61a6a42fe8000033920fc78000024d2006e000000348000023ca08b808ebc33f8031b0c45800001fcc000032f7000000000499e018303ae42d9c010e00f600000168c6d9600c31b5bc000000ea0129815000000000002fd002d007bc00840000000000000122a0000003f0000032ee06108c8a00c9c31ac000004578369618850327021f0281e0000031097a3c498c36c200000d9d004ec0195043e08c9800000fa512621b0a811ca0000322088e44004849850000062040000000000d380000120c00001193014d600001260010a01aa404442f3e803f091d848bc01560000035c0001e04e60d89822905a3c000024bc802e892ee642d171cc0000d0c208dc06c1004a4000019ec07ad0092092e62e591b3f023b80f900bd6000008b1421e4000001338da88030c234600001907811b801050086461e4000034a8a4b500f780528000000000d7726d2c04c211c1125940000081624b29b27c23f40c21020a05dd85e591876320792584dacc08f201bf08f4892be0af01965058b000000b910000092b805782f28114b82c74165c0c27361500000091410e40000061c81b12060ea4ab0000092aa (by decide +kernel)
  have p45261 : Packed 45261 45465 := part 45261 204 0x30600270000004fc6b2200c0800001734142d040b062a4666c1faa03ac9aaa800000000086103f661d9606540171c0918be2c05d61b22060406b14000000708492093e4088802970451036fc18a506e9400000b522f86a4f70000000b41a83371b82a3c04f849eb00000000005be0a1400690084848d203a217c1062880000009c0bd6092d84434000024f18000093c6051900000016824b849b911f7000a86cac0dc386150000000966d6334fb00e800000110a027f0480864b4022c24ed000001d8a245a11dc8189cdb2402df3575000002a5e05a9062700330184e00bb80c31274c0f900bfa0dbb014c8000000000fd08648c0048000001b48165800000516000000000160117b824e588838939400000196002a0431205fa0000000003f3c103e0c498569c1238141e2f6b892041e8418961b6d0018c125436f008610000003fc008b800003048494608ac016b00b7c36ec1b1e05d1804c80fcc0c2a1b7b020c401a408310120c22b0000036ea05dd80000081632fa01490880800000a8300000368a68080032048c014b806242202000004718018c017c191e000000000000001da0000048720000000000ec40000 (by decide +kernel)
  have p45465 : Packed 45465 45670 := part 45465 205 0x8c05070c6c000005d4200000c630000044940762079b00b40000018c506250dd9a466215ea12900892804140594374101b04000001fe0da917e0800dc10c202490db92043e07620000022f0000005a0005e8000000006c5a091300000126003910654015a834680a9b02c1091e800000000251e808ac947a00000dc5092f41d3405fa00c6003f000006a7a00a51ba184884000035bb003a803484a36000008f980000078609468dd4894661752000000dec000018bb36ef00000014d345c035e80000029a1ada00a5024b400004a2b36a899488180c000000e7068b0316e0fe40000006e400004a270000014b8111c00002512891c80348366689361288809ab4a220fe28205811ee1432094383638943e06e8005a00c380000008a00618000048f60dba918b0b4789432052b0000021ac1f2c0c1f0000036c6dcf40395800a800000c2c06660cd20907800000108000000000c9fe5f3a02509acf803cc0000000003f78d272219300000d11007ef6def05f7804e0315c000000348928c00004a090000000000688667e11db03278009605221b5403b34341c12811a8b40a68000036c488b200b401524057806e409400166c (by decide +kernel)
  have p45670 : Packed 45670 45875 := part 45670 205 0x95521b99000a80000369c113a0000017e83ffc0306000000000954a07440c7080000ceac00000000014b868ac0c2105fa1b9cc04b66e821137092b80000000006d980294241812a700000000004f80000254d00288127a0ffc0de002fe800000276000003af8952c0c8c0c6d831380b10000034fb12a4c0000014a0ffa9b5b8020a1b6c12a401a5017f7038e18790925c627c0276062d091944a880fba25458ae246dec00003399009f0000002671bc64000043bc000000d68050800006be60d26095085e2c18ae000001bc00d8c5fca121b08988d31409f601d10154802d80c1d039a80000253e03f610ec8ddea00001bc107d10053449da118400c3d962c09cc24da1240826d800001fe900000493804ec061802b501d1031a2376e061086ce817f40000049b031a048ae01fa0ff300000319e0fff123b00000bf4c125b800000b700ec40aa10a258000017fc0d9208a60b8686abc1926000002d140000063306290000009106ebe0198000000ac8092401228632c0a0e002a1aac436f610862fce820d00000dcbc347c000000dc8000006c2002d1a69494b4000012960000000000000073c845f037164a52376599ba80714 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p42598 p42803) (combineParts p43008 p43213)) (combineParts (combineParts p43417 p43622) (combineParts p43827 p44032))) (combineParts (combineParts (combineParts p44237 p44441) (combineParts p44646 p44851)) (combineParts (combineParts p45056 p45261) (combineParts p45465 p45670))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows45875 : Packed 45875 49152 := by
  have p45875 : Packed 45875 46080 := part 45875 205 0x3db05a919f50215418c625420000042184afc37ca061f8808835d400f6000008f585d8413470000000004a241bd6100f80c306f3004dd000004af4201f00000000005c495e20000077e89258dce600b40461405e80000253333158589844dc012c0024018c8000001d903c6087c8d6ee00000ca50000015660000017f89438cc4218f636390304819c819ec014d0302431ec198711e58000000002016000002e086de16a6210098000095bc0000256c9b958c07e0c7a03ed12b6c486c07ab80000d35003f0000000ef8aed810bc009c37a892b58dd3660361bd30000016260d3400690caa41be400d21b5d04a28080400690000008e8959e228602ee00000376e4acd3523819a400006f3600000cf180250200d10b584a58065818ed03ed0213c00000a23061586388155a0000095880af01ad024ea000012af807bc0000018c03e88095801dd0c7506858000000690a59017700000000003b4c03b649ac24de255d000001e4e00360000009cc0000016c065e00000074400001205004e0000023b500000016816400f8a017601ce818a40db381c680dd643e418e5000012ab8155403b611af1ac7c040865d12555800000000 (by decide +kernel)
  have p46080 : Packed 46080 46285 := part 46080 205 0x8fc10c212d50c1b096a61a820016c000035820abf05eb096a06d0c000001651bfe4969c02311a3080000003c0276000002f886a4812a21021866a8968a702a00000408600004b4700380910810540fdb08da00000031805ca1c0800000000000460000031280093000025998105049dc370a01249b9ac0000064512ab02afc00000de7915b000001854048c00001c0780452239d0918c8868456c35f2808400000407403661286800002904008a05d312cc8473a000000c318288094c6685126f056481a88019e00750016800000000111484554321c00000956ccbb8c1440c16054e0106849fe0b3407ab837b00318000001ad0af8c00000c5702aa802d00596304c8c859b6780fb4000012a4801c033bc4b1e08e5064285e740604258e81298064224ab18240000000004b1a333380e4c0e4c106212c600000962e202e000000d2000000c2a00000454800000000055c81d3804c800000ddb80000000023d6013b00894213e1227927f83eac4b0c00000d3e02f64cfcc04dd049f8215418ae0000062d1ae8c0924000033270d3d01fa4250f000001d88033c0dd400d9800000c60229e0d7b00168000003841ae601b440000 (by decide +kernel)
  have p46285 : Packed 46285 46489 := part 46285 204 0x206d08b3808282d1e00240954c1de8db14000025d29c1ec1d6a0000000004ba42594005a103380000d8fe326925d080000326a06ac000000618049c04a1338d8d6e000fc0000032682f70159a00001a2b01ef0009c4b9901e00954400006fa20024000000b940000000012e5435584b9300001b5b80a1407aba5c900ba025c20d0206e402b2c4b1c22561aaa0938c17ca022212a70000049da00000af501b782274192e06d60000018fc05a003258c9181e36205e000012e1807440c96116d00fe40960354c08cf00000157e0000000000c60021c00460816c37f200000b2225bf064b096fa059b376380f786ac705640b410e0e20000000001248159002380024359d12ddc063c4a0a029b800a000000000102a813ae083a0000035212dc8000023670000000000000183f00a5010980db600000000004c8000008e5000000708018c06db006900000324600003079896d0000002f419b400d98e096000025b28000025b005f2926708458000008b20df701e300000000012d80000005340000000002f88000024d60b91c00003048000000bd04ae803ac00000165031b8000004dd11d78000048e40df8046e00438039c (by decide +kernel)
  have p46489 : Packed 46489 46694 := part 46489 205 0x12ce00000387001682d3c06db00001afdc042f0c3625fd8000032a63336334c82b68380402580000000000aaa0000003199e4c97ea359c0165048d800000c4e094500000071c25ae00f9095884a8a05220000017d013c44bed12dc84e18461470ef097d84b78056a0a5a1b7b0946c65884be9082206918000001d6113f034981e5c095a0000097c84a1a00d206b2089f86f0412da25ea8821432960fb20000018c830c6243900000000000000000029b88fb844520642348312f6c23940555388b8000038540294097b009600594000035e080e1c0000127a33b3025b0207c000025e900ff097a4000002aa822741c2003f91a6d00000000003f6049b0000008e8040f820412da800000078379d026fa61bc00000ca180f68010824ff033e12e7c70f5226f027f000004b3c000001080db6897860000050f0954cd1c40ad100001b2ac191a000025df82364081600003879003a8c2be017c00001beb8381e064607cb06ec80c7c1902383592edc02d04bb7017e83570000003f0008284ae84aa206a90000004980000193b00000259c05b80276008700000975c047e185352eb800004bad000019cbc22ec1bc300b61bf5847a6 (by decide +kernel)
  have p46694 : Packed 46694 46899 := part 46694 205 0x32dc03a200000000032e2707d0614882d40d0200000069002a82d82032300f78000032d60000005d038dee32e000000000054015cc10c200d21bd3812de01ef0045046680000000003778829805ca087909780939408f8699626218120c03fc000000fc13104000026201c6300000030c352c064680000e31c041580000987048361238119703fa81892718e065a00d20db94320a0000130dce2f40ae3105300708986a000011508960c016b0000000000bb8000020a6128719f8c32ca0000020100558000008ca1ae209858cf8a0c631b51470bc4ac4000001cf80000d2e4348f0000098502e08094238030000002ca02df11910000000fc000012d700ae070c008f40a61838c404ec000006580000000000000187741ba84a524c1d000002f700a440000061f9b5b81da6209d059100678e2ac00a2000003fe432ba070812d38902400000da48e25032b80ce4024e104d0000098220294022204998271e0000013b0656400000add07150000048b4714f0cac801681578000005ab5302800000063000000000451a24b202a488c2824c71ad43687130142091079a38048951832ac0f060cab025c8000067a2000000090e1aa (by decide +kernel)
  have p46899 : Packed 46899 47104 := part 46899 205 0x1208000026548000001d402b5367502f28392636fa87698000002ca000006630000006724ca31c2f0034800002512000000000265012a20cc300e70201c4c9e1c7d13274000013b3000000000191431650081025e0000000c0049f03310c4f5064a00000e0ca110408d604bb04b9000b4264a05fa00e9400000000026100b884bcc1812019085384124e19850813090fc3608386a0942098341dc400002645800000294198300000977846a4685b19e90c4b6031802b20cc1000000000015002a6131dc0000720602b080b9000b60000115f80000c4b610c20000031f8000000000e420535c98fa35fc01e98142802bc01561c4c465f814640408081b1b6cc01a4012d83c6025a4013022bf000004c7403720000002d80000468c00002637037586be806f30000083041c6c1c6202670175832f4010e064b038a200004c6b00ff08ae838ba34e600000000014e203cc013b0000065864c67000000570208a12a6010e188dc263268292631000000000005a124313184000008c4082ec387698be000000f001658078c0cba115a832e870546c7e1af20000018fc6d87003c0b25c0000262c38cd0313800001887018c000000f78 (by decide +kernel)
  have p47104 : Packed 47104 47309 := part 47104 205 0x2db4090c1cb10329460cc0000267e8000015fc00000000035a072cc22fb001f809d8727c72ab099f0c5e8051400001a3600000000000240643004d8019815de01398e53899e400000e3881c68c5d600f3081981bf800000000001e00000081603b2022b041ee641e4ceb0000133a40bf413c512d706c9011ac0efb0000048d8120c19a20deb13394303f25f5045d812fe1116364404f1400004c6c01ec1ca802bec0000088e037e8e33a99b430a201ef1a338000011720000003f0000001c800ab000000276383600000000002084cd700a2133580c023462061083ee819560c210e4f1c9d8044401d4005a010980000000012e281960999c00000000000001f264ccd092440120e4c2000000ff1a2d4999400d238d301ae84b72266400000916800d207bc2662811400a7c0c72000004b78000003de130b00c4841ca000011b50948401620000017e8000000004cbe000002bd446d4726f0979095d824180612368289714000001440e4981be4000000000cc90000000b411ca00ee1c43829d600ea00bf497d80000000012f198a68331e6892000000c302d3c055500000493848a2000002cd800002544038e3513000006291 (by decide +kernel)
  have p47309 : Packed 47309 47513 := part 47309 204 0xd620022038904af4098707ae80d9802bc0c7604c800000730c0000049e800009a9c212100000329438640c3308eb01c62015e733526a300000075c368c000009a90008403de02aa8dfc81866000026a2800009a86000034ad010b00000211b00001c698e5640000032100294015e23a60b62866fc07c8260237eb0060400003948057f04cc89a7400000000049200a3c24bd036801ae8000031a28474073180894150e000002c1c0000247a120d8997c0a2c000008c5099182698045e18cf134ac728d042f00000205800000894029281ca89a5617ca000001228120c008a013418ccc0c71709226938d9d0010e26493903134940000043d0843ce26819740703008700e60089800001aa91347c0000011a012e80000000007760951016080bdc72310912005a0631819b30000017340000721b1084817b819260000000002530e58c25da0000026482224079e00f7800009a246e8f096800eac000001a400000e17802ac00002686841149a1a0c2a055509834000000f311c70091006540b7c268480d84335a1081b95d1341c219c04c204c818c180f8800d212d2800000aaa6f8208e5001f82300097f0159000000000 (by decide +kernel)
  have p47513 : Packed 47513 47718 := part 47513 205 0x92204290136a0b8639d500c781e3c26470e3300000498c2695001684b1e044419aa1adf1368800000cf0091e80000000018f311a30000017dc1b64383100ec43990263d03625a748020439d0a6cd034681314000031e1802d000004d97000002d480000046213651ceb80b2c301200001364c11b819d7125e98ee84d1c152703d681998003c0000000006768735c02b800d21bcfc73a56e2e26c580000246c0000000000e1035ac102600000000000000e7003cf084e4020a08ea80000034801054d8202628000033cc0d4c01470000026be028e0000135fc00000bbd025b00000715c635700cc007d09af6079e01b300b10261019d300ccdb84c0c3f073800bd065b812380c9b02a4935d4000019d1099fc0000477c039c1255813c426b81098048e031ecd2fa12de0e5583d381432000012ad00000212418f6132900168000002fa10968000000000000004b000009ace00001c89031546df8002438ed029680000700e26b1884a812de0000022b13584c6f6066209990da700000127f858681eb405640000053e803cc12b603af00001cc1400a80f0f00b2803a899ea0000000004248e6820ca234b98000006f9 (by decide +kernel)
  have p47718 : Packed 47718 47923 := part 47718 205 0x95372760aa282370000003330075042244dfc00000cff06a5403480000000000b884d7c0b2201810000006ae12db866e885a40000001e04b409a54000026821b821cc740f3c000005910313835f46a45396f032ac429c4dee0000000000c38642f002d00000000070d2375a80ac800000cfc000000604026836fc26f380000000000003213067dc1a0424e101ef1af580762000026f102350000017e98249067d400000bfa00000320a9bbc0a6900cc0135612fc72c100001376c47dc042f02d79cff84a6c09a204dd8000004ec0000010e08d7c0000215a000000000192c26a20cf888568d43a0000129b004140d6809ba1c8c5ce189b9e000001d8833d819b400000e6104c68039c01a401ab8000033dc079e26e489a68134c12ea0a9b00b1c26a04dc601bd8db9003fc6e7f01571a8240000259e006900c60e64e03ca11f1000001da626a60cf480000000004c2097d09858267008a31345820581146358a0186000000f7469fa03c2801980bf44db710a70e60a0bf4000008d4000002e3811ee059b02628deec0b1900e380d5c9b627203058c8429608c436d4000003214d3d64d8500000269826d626160063000000000 (by decide +kernel)
  have p47923 : Packed 47923 48128 := part 47923 205 0x73ef1c1740f2800a81ab3003d9cdbc00001a1b00000089803cc16da00000c95a9c9c00001323098e819de05490be51392c07c839960c3f0de78050a000009af021700420241e0000001682eae020a00001c11c47223a5680ab000780000093439d509a9800000f2d000004dc89c7e25da015c00000e5a44e390dce013102187000000001d094009c000000529cc483a2c12de3a5302cac1ab86f2104830459c4ac463c90d06800003a144e331922538c814dc6c4200001cf2c007e000027178000002bc0bd637d683018000000001d19403f0115e0000014283624747c217e3a45868340000000016d2800009c4c08c409c49c4981ee41389378308e080e900000065b8000008943926005a00aaad50c0063000004728135000d20000000009c36311a00930000001884e1a000004e0c085e742b00001b0789c2e36090d0380cf0092408ad11be81ac40000261e0000000004cd6056a2708807bcddd60d021914c02f019c83946873f000000a1473d2026800000746403251b0303138000000a013351914c4e08387e031800000000001b602490196000001d1600ea000004c940000012e847e8123c27000000034000000 (by decide +kernel)
  have p48128 : Packed 48128 48333 := part 48128 205 0x9d540000006900000df8608c400000146400003672005a0e988067210da026f04e1e230a0fba12d7002883aa000000229004fc16266b3500000000075244e9e029701a346ef8000011dc820e207c8000000000270003840b3a0d890274c000073e60936000003464000006fa9ac9810681a3103a713a4c0000000010d1005f0218424420000043560000007e019c8016800000f4b065d01b3019e60564000009c18000008ba11d509ac80a9e26b10609000000ca80000050c49b64207c0d14000002cdc243c74461347005a034562fd30000032e806b827400000139f806900000273f000004344065400000e348000000d2008a0960c3a640000133380420273c264f11d5001f8035702cd12948495000001c9e09ce800009cde3962086107468c9a24e711cfc011d00f96045c016680000090c0e6c042c010ce1a0e02cd067c81c8402ec3268a72e80af0018c6aea04bb1d0740000053a0000026c8433208d60037000000c48ea7f0422402400000268b000000dc8000026d91398000009cbe061200240037000004e5d0d3504cc8261c1c1a065b8e718030c00000ba90dd30363c139502cc5395c0000239b128b992d825bc (by decide +kernel)
  have p48333 : Packed 48333 48537 := part 48333 204 0x23e6085705d540000658e001e000000ccc0000014f003a800004ef600000375801a4009604ef9aeb434a4000019614231800004ef51c51044e8759400002779800004dd617dc00000690c005a00de003f0657ceb6403d1821307378067234cb00000129017884eea10e909a1ce79e26b2047b89b2833d2255f369f04da81bd8056a00000cd64eb040000065b821cc48840000000013b8406664ee11bd600000027000000090091980e56258e000009c1809840222074e1d0e800000e2e1345898944ed805e13ab1801d4eb2c265200e109bac439237840681031c8276a00000ca208f34099c1a4602f70000000000000276781bd01f8621c608e5001a0da3408c100000510cd6e200ee27658994800a800000000022c8000002d018cf00000e204000004d30000005140d3e0c9e027600eaf0b3d3abb000004a9a3a9201a4024cc0294019e005400c8c20c400a5136c80000000000000297000009d5c126b0000026f835ac12840000000001554080e8997000000f960762000000708134c013f000001110436e137a01ef0000006660000082504eb00000010200ee9ad2437880000275680000039c0582138304ce80000 (by decide +kernel)
  have p48537 : Packed 48537 48742 := part 48537 205 0x1a702970c91800001c9e04aa027181a700e39020d09ea0db9c10fe00ce8e9e802d0006e032100d980e6aed360997030a805944f4a00000000005a0159f01e30e8b20a9200fc1d8d4268800000cf9360b07638045c32f427a1827609d921d2600d6800f0246c09e8073f0000043ec000000271d32c197c000032ef93cec6fd809ca1d740000007bc1d490d33800004d7210f99d8813cdc09d823fa0df203e581d5900001390812b4169e761211ff80c082f04248a043e0000000000000279786bf80f9600000183034c84c9a0b4f0000000001a3c1aa406750c4389e52000008e504f281ed2015f00000000013740000026b81450081c0118000013c8c00000cc1021b000004af408580023049080c6800001d1900f0c00004f1d1d6b1af7c21e76d6212e28000000c8000001fe13c64000004a70990c000073b407ee278b00e4c0bf4056a0000031ec0a504f13123f0cb520000005a27888000043c200000000033cc6d7401dc039a898f804440000277f820660a8a75e209cec1608000002b2026f402401d74704a066d087789e0a091e000013c14cb1c25c500000000031d8139a05a48000012b400000000008a00000 (by decide +kernel)
  have p48742 : Packed 48742 48947 := part 48742 205 0x16c2000027d489af84d122e5939ab04af0000004980dbf199984bcc059b02418ed080000000000000236412300fed0c99003fc1a0e0492022c80000665d1cd2023113e741f040b5b0706000009f36000004e000354000000003b1189cf407a64f9700000163424a8090b0123092e82f760223800013dac013207df0087000009f22009c02250000000000000000003b4c3af427c6017840828013810c213ad0e09068740000083b81a4000000cef092d02f58078c0dd6004c800000000110a3ab78007807bc073a00000085e9f043af8025685c180000042f065e00258e4141a7f1108800009efa273d09ef8d890218a24ae000013de81228220e3a910000023dc73f204830c43804740000000001f2c043d04ac0000000004b3c0000006f0000000006c52000000688220b08d30000038101a0a041a090609678000000001363003a81a4c09c613ba82148073807e50117014b60000000007ff93d88d88608d6000000000440a764a04aa0340800002205000004e600d7401ef00000660c34ea6c3927af000000578275a06de09d24272703de172c800004c74000027ac81188207c1b5401d1c099c00000b5203d6804140fb4 (by decide +kernel)
  have p48947 : Packed 48947 49152 := part 48947 205 0x3b5e010e091b02db400000000126f00000016805b6800f0059400004ffa02b509ff0000010c20000076c8224400000d531dcec00004ff513da817b801e3772e1371006189fe40d8903930091000000b6a015a86a9475d0000000378026c9fd2773200438000004ec047c000002628d9ee02490000000000fd2279f0189032882544244f1c3204ba8000010b6073509ed8354224de111d80000e7540354000009fc030480ec719c08dd2819ec2751023101f680be80cdf000001464e51c3b760000000009fb2111a8d4e8210848944fd719a940cf8126c76ce1d4a0259016ce038e00cb800000000042f0b0d13f4400000000137b843440270385404d0006780000015004f113f2c4b960e1d9119000009f94000002520322801a427e4095893f1c0d383b6a0000038ac230a000001fe861f870984fc21d9700d200000027600000000004140000004c876f000004fbe3aa70111c111600000933000009f760df206090021c1da61a9300000405000006e5e0000056f49f6c06d5010502f804c3a0456199e001f806fe02f413c689e38039c0d2613ec0000000002436000013e8400000000035a199bc12b43a9a0d4709d38087c (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p45875 p46080) (combineParts p46285 p46489)) (combineParts (combineParts p46694 p46899) (combineParts p47104 p47309))) (combineParts (combineParts (combineParts p47513 p47718) (combineParts p47923 p48128)) (combineParts (combineParts p48333 p48537) (combineParts p48742 p48947))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem rows49152 : Packed 49152 52429 := by
  have p49152 : Packed 49152 49357 := part 49152 205 0x8dc6747029b9bcd8a0a400000000000003ba00244009d9410c226b09fb062d0ef88a09c127a08719b5f8000014131d110897c363c7215034800000038402d181538ef7800001ac100000997c38a86d5b04f09dd9c01320000003c0773825bc007e012c0a0802fbc0000012e0672c4f740000072a41758003a0b76014d0503c099200000d5f066d0a074000037891dd8821245037000003498686a0000027480000315c389c077a044be000024723ad906aec4faa671a010e075005030000036ab0129876ad00783b85940b400480de006ae000003572019519b25d89c71280d5c00000007800001bee281380000a04a02ca09f601de006ae137a0342019e0000076ad04f1000000dbc357f00000e5e2dddc501f036f003f0069c0000048319bfc501c000008491d99805dc03b101a41406400001c4401bd89c6800cc24f6000002aa8cdec018600000346800003ac202dc02c5848c61cfc1c71044a000c6140409aec34d800000f96020d0000007883a8e000000000e9940c9f0da489e2c02a000000077027c80ccc00000102076840000500603b600f3c4bcc1da609cd0917813b001683af6870f0000004620000050002ba2 (by decide +kernel)
  have p49357 : Packed 49357 49561 := part 49357 204 0x73b70e53942a407da13ce0a05000004d9a0ee8040e04a581a9c15fe0ef41428c0000049208571e0b4000003fc06108502850a076d53ad10451800001adf000006dec41760000035300000a13438e404201426800000cf606d509d6427c300000d6e8000004ba22891d79012f00594142509e7029702e3c0465080e8000021a23b1e3b7d817580578508b1786800000000000028468000000ae01fe00000459c00c002ca0d6e0000013ec0000035b01428a10e272a13fd94178cf0c50850140400001f5e122d000f00000a1040000137909d68000001861d9b1dad80edc081c283f000000048000036df8130807bc00e700000012007aa17ca0d6980a50019c000019dd033cc0000031801a70ee5000000000003180c9e25d801e31d1f141c86aea0d6813f5020a00000000028378000001d4074e022206b3c0b2c141b013b00000eeac3bd6089d000004a34746e005b06b34000002df0000017e800000000141901de805be031800000061810a4096c1c4d0354807441bd211388000001a40bc200001417800c60cce000000dd000000f96282d80000a0b476ff000002dd84fc2045119410000007f800000d638000011da (by decide +kernel)
  have p49561 : Packed 49561 49766 := part 49561 205 0x140422b31db740ce44e5c1aff08f4840084cb627b6010e1e26817220ea83bb5049981420042600510000000003a12a87b003f001a40000000001ab80000011d0000000000302180628788456000541be402490110404c224c70000044e80000000005c70000018e4000007e182610ec1c1af7009d80000080700b400898430835ee035a1e15001e008280d4b000000000455411a60d7b0359ca1c2000033fd8342c150e04f11c8a04e3e0000282e01171d4580882018600001436c000050d901b3008880000000001c70e7f200a200003c4086bc8dfd450d5022a430fc0000018c137f00000205427750000018d8000001081dfb0033c000000000d770309003ac254a3bcb813b033f008fa0a08000004e2a1a8602b98000004383c24835609e98030c50c637118000027f010ce031b1e064a18600990390014dc783c27fa0e7b1dd6c078c01f40813027cca17c000033e28039c254408f71e191bf186e140000285d000004d16114c0000008b8000003fc0000000c6000004ce021e9dae8452a077e0561823dc00000d41114a83650760c000013ad0340802f400001bed027d8000000693bbd03a680dc8000009f6004740318 (by decide +kernel)
  have p49766 : Packed 49766 49971 := part 49766 205 0x1cc0d8e1de9000004b0c3a548d8d8000000000e46077700c300000514e063f0f05a01d4376e28a681dd43066116b9e480a0a8029410420b159a2081b180000024200a44000008a2035b401e01a365145031209eb451440000009480000065404b00e6e94504182c03db09e10000026380000289f08b4401a4000000000a278000001ef000000000362406f4003900000089400000b1089f84041a01e3140880000a26a1122289981810ecf478fa000008b2c00000d02060e0124849ca000002df000000d920000087d8280c4fec05ee017c00000172e000004e50000004fc2f6704c60222c0c240d2603ed0d0aa0c7c0000126d8065801ce0000382b1448c72880d3e003a8127036161d5e027f0f2b0684304c60000003980ac8015c1d1709cf400fc12bd140f00a68000078f709e6051180000040e000002db0a22e10c205c89de0cf1d4000000000a22806f309f602c38000003fc683a28888f1b83b4c00000280c7e5400ea279f00c300e1826640000026200000dd041e371a0c46c0c0000090100001cc8c457209fb288300000098831c21e0c00528000024bd0897821783602000001050000000000d2c0b0b8351cefea (by decide +kernel)
  have p49971 : Packed 49971 50176 := part 49971 205 0xa3540192002d0352800000d9c00000102007bc3ccabc75822382668000014690058000001b36044102e98de9e000000001cfeca33e117d9345800005126038e347701dac4b540af5000003c9003c61440022500e10000013e201d105198000013821bd00d1ca069c0f2628ca80000755c006c0000094480000791d11791e6a80d9800000519013981fc2518f026601a400000738f144300000054e1b300d9680738103628330000035b81c0868d30a050000017c414280010800000000146137938a30802d00000064500000a2fc000013a90d23ce9d60518000000f84102c386a0023006302508045da8bd8ef2a0f30517b0843025980000039305d80000021fc026413f500000286c1b270f2d0285400000000000002238a2e400000172000000d44056a0000009d8502e27c219c686ce80408379e010b02058106827cd0000145ac6f043c40800009bb8015625920a2d045c62e440276078c0a03c00000222002d049684e6c000002e81e4781dc451620000003f022dd79530ddb80000029400000d8d8000000001b1f3bb380438258c083409a204b780f8e22dd28ac800000bf4515704051455c507c3c5a0e5a0610807bc (by decide +kernel)
  have p50176 : Packed 50176 50381 := part 50176 205 0x214251ff00af147f800006ec300a6800000c9c0000000008c880000066c00f2898041cd406330a3f004c81236000000000a1640fbe278a0000016f82307090628f99bef4a3e47a1734ad000000b6e28f8036240ac800f006ca06a09e348369e118e032102f024f14001e12e7147a80000783609a2000001764028837d700000716426c70382828ec00000000139280690a3c60a17000007690514c022200d3417e84d8e78ea01ad00000103603541df100000090606d2000006d24000078a51189823b804746f81000004626000051d70000147540a2c693604470000051d40666000000000010851d2004800a2005640000010c9e168a39e000008731be2c00000d0506d2003c00000000028e580f1e48c619e600001e7d8000003c60000026703c4400e1050f00134056400d2000004b7800001b4105f2802a80032070c0d9f9a46c19ce00f7b88500198061801f21c7d06cfc0000289d0a378057800fc000009fec339c226e51b900000a368065e04f100f183cf01238000000000230403fc252100000a0682838012601ab84398056479ae014a051360000091203f9006484602286e009d800004fd403b11a40012b00000 (by decide +kernel)
  have p50381 : Packed 50381 50585 := part 50381 204 0x29298000005640df209f4c1458000003e73d5b0171c00003acd80c601c384ac400003d4714934d39e13da3cf09d3b87864077b00e700000a49214583d51800b4142000661c0c0a0ac065469bd00b8861b800900e84000001554771c0d7a00000040823400000068d80000a476005a1a6f426b0000001863c9b00000e0420000050f00000a474233d14290a4703498018101c640a92310c3bfa29148188017760000089d0523427c41b660636000003106187e29188475418fc00001e0f09e980000233700000000000000f42148b00048a45600001e4b005e85f64063b0000079e0182c00e400d681ea020dc009b04ad001980000291001180143c510c11460638802d050be000003cf02eec000026e200c303ffc03cc000003bb8000009a83b72089294688018c00693ae3800004dc4787b0dae800000eec232e073e0061878fc290a000004344516604922909800000ad404bc3bdf148443d2c290817f700000082800000dad000000d5800000f48007bc0000008400000156600000000064b066f6009000003d111481c111c1b57135f0e79002941e2a08c70f49aa40475a61e6e436240000252b0000071881298 (by decide +kernel)
  have p50585 : Packed 50585 50790 := part 50585 205 0xf07272295480000371a000003cb4a3487a55258f0000006780000061804920ed1a1a94236a0e1280c3c00001b8b130b054fc00007b1214388dd04013e01dd0f5714a7425140d2602f3452184fec0c4e294d1e85c00fc13640522019682382235b000000000f2660000294a8038a294a33ea000000cf06a2901ef012b00000000007fd002d0ef18080c020d0a3f035b4748800900e4f1c23c28d705c703cf04e30a51200001e9c02f281662294403a4017580ad4000003250000023aa0000009906e04000028ae00000e4780000004614a007b10286c00d20000149fc00000156383d8438c00000038036700528019200000623495880000527908d61ea8c1c8c28f60dbe8e8d0a4ec764b3915149c4000000a203c50145e0604000002bf8172808e800000c438527069fc0c7b02450f2880000000011a9032b852440000069a0340879d1526a01b51e9480000102601b782b9802a878ee09d9c16f83cd81b7706811eb7c684c0000003f0000036ec000034f514984e0a6135c09811dd18157c7509051900000525c01860f390a4b8126c0d960000021300000000004ad800000b1c00000f3c017b80000525600e70e0880968 (by decide +kernel)
  have p50790 : Packed 50790 50995 := part 50790 205 0x3a940000096dc472252fd13a70115814be1185297d9ee98e24a00000f7681650000027a90201dcb78091c1d64297a80d98009c000002eb052f479bd0b9a14850a1fc17b20000027080000724c01f9824906e941be452ee0196044ac52ec000006e91c444f4ec0000012c028384e8a109500e71eeac11a8000001891e0286a95083d000014b941b6c01e300001d7181a0401d42971015d8f4740b130000052e000000069000000000373e72ba013b00c5000000f6800000363c470428ab00000d7b40f3c68822965800000000005a0000005c424a40483131d1e63c52d40e7e296980000000010f9021614b44000006d20c508f708009003a22967000007b6008df00e7010f81d3852cb03c2844e80630000006c49eb68000003d2143509678f38c033c0cf300000a58a000006ab89ccc01a400001dae403183db82376028d474d01a940000021f017347b240a320759024b47b340785000000000a5767a8500540a014292028aa03c28142802370d0b0000000a8a56c6a5602561c3180000000000000438c79e4098a05070a2f84b1e0a4214ac1eb1400781ea31a9340198131405830be50000046da3b4c295381ae80654 (by decide +kernel)
  have p50995 : Packed 50995 51200 := part 50995 205 0xd700000075a1f008378c3df400480d128000001ea000000570052201c20719806180060296105f100000eefe29a61ee40976847341425899900000a6920d2600820000005780366000002f940240734a02a49ecfc377a00a505228eb100ccc28b335850088879cc000000000015e11d60000299e878880000018c1bc109da40000295200000d5f01b120000299c85ac8399c03f60132052580000000002b99dd78050a000000151f0241abe14461e86419983ab80e2e0c3d000001b7602be0ddd02f88f5b2532e00000a1b8319c6aef00c0825080db0000002aa836fc0000045300000a65006900000005e8037001ce000029928000000000272000002f7c102c00e60f77000001acc00fc06ed000000000049200a514c780000017300001d85c17be000009c607b6400000cc60000036d80924000000eb06ad408dc131f068e82658754805c70f27025bc0000000011cd00000a624000014c400000056428e10000033bc000007b6052807498198c08b6020d0472e18c01bae0a51000f00000085e0663000001adc03d882f700da4000053061c4d06eac033c0048044b0f3a84e9c0000011d0ddb87a5853010000015d817b8 (by decide +kernel)
  have p51200 : Packed 51200 51405 := part 51200 205 0x92400000f870ec3007bc00d213cf86f8416d0000029d30000002f4269a00000000035c4017c000014e8800001db505f8800f0105a000039030d2b405940d89000000ac800006b7600630f90008ca7afe029900000000027f602934195003d80000000a80000a72c00000abf039182d8c14e50000047a000640f8a09d200aa837b630cf0095851480000033600000a57c00000000032a075f003f014be000009a38000004ea19a7051a80000286902328d6c8a70e3af4096f04a880000045600000106852e679da0859800002184066614270f51801c20591000014dfc530402cb02df00a6029be000000000478803180bed0e3a94db40000042006db0000029bc04a6075d00000000002c10eba00c1823c4000029b980ec4a6e677b61ad2400003d9e286e1341021900474000029b7800000b7c0beb0000003f039c000dc003c0351c512402740de70a168477c000002fd000000000536711df009883d5800000034809d81bcc386a04fc0a5d87c5901dd14b680f281ee57b7b14d81cdb80ca829221e69000002076535d00000511870ec7aee00e700000a6b40df201ba023b8000004950297002bc063c014e83c78ecd0378e (by decide +kernel)
  have p51405 : Packed 51405 51609 := part 51405 204 0x28860de301ed83b4800000dff8754e47fa00003a23032dc0000002d11fe800000000000002760f93819d40000000014fd8f324002100000a3f41b12000006db003a80cea0000000006fec08dc26250a26ca6d8000012de05fd07cd829703b3c39378039c000053eb07c48534802946be2053e9c9a829f47d82800000ab00000017a058b0a2580d200000017f80000092a7d1a011ac28780618042013dd000000000000029ef9ec58502e06f9000001128000006fd076602b2010a4772503cf1e13817f426b20f2d0a7b01f11036605fd0da48f95618ba29ea8000001c2000005af00a607ce923eb00000000006c21d9400a50d2d824d60e70021314f3404ec14b40a5c0000026ac049205f580e7037dc7ccf013b14f2400000492391e812480000045606da8000013080a68000004128000026a600000000017ee0142002d014b80a5c3e6605ee0253853460a42000000248e42a0000015901ea0091405a90e790a5cc000000b400000561c7819000029db9f258009c18bf1c8906f9c26ac04ec08f7defd80000291f29d900348149a000000001403411d002fd3e5103b10529273da06f90034801dc0000000014eac2094 (by decide +kernel)
  have p51609 : Packed 51609 51814 := part 51609 205 0x2a2a000000000070801de819500000509c298200000120c01e01c1a00000000003b4000009ea00366a896385e046b1512c0bc229a300000063051fc0000132680000a88e241e0000005e800000cf60000013387c8d7db201b91e808181202940000010b01bd62a1e02d483228000000002a1f00c2c4c863dd0025b00cb05364009600001f1943df4121b14510120c0c6c000014ef0703810f85436131f0000053ac0000020104db808dc06fa1e324990cf93c150c1db600b58000001262a179f5b812b403483ec1046140000296d00000000003de00000e070000002bc07d8046b036d80000263e01951de443cec3b642a10837c81b9605d601d885070747c295200001b0a80000000013ea8073017f429be000000678524c541d0903000000000074e2a0d8000013a8020a3e670120ce5560c0300001eac87d5c3dda0015005c4a82a38130e7e0541406d21c050f93809d8fabe3e8800690000012ae0000000001bc00000540e0ed30e2e04d946c0f01d3800000bac7d2600000018c000013c43cd7006d8052507d58e01027cc0f46000008dd9501407bc00ae00000ed30290407a32a0100000a52a04800bef814780000 (by decide +kernel)
  have p51814 : Packed 51814 52019 := part 51814 205 0x534600000015000a814f407780b8b029c4000054a500000a1e806ae0132000f04b28f51c00000215c27d00a5654a104290a544012c08c2824900d5c5326796300000305400000e1a04e000000a93600000e1900460fc24735a044a02a4c000009661dda03de0228c7dfa001180000000005ee3ef7003781b6c06660000006900d3800000a33000c0000001981e534168ce6961c2f090f03e58053413e4024a80fdc216c00000538952247bac040200000a7c814e41b1204e006630781811fe0c91803185286548302e18fc12a902000000dc9f828030c00003ebb007bc1824547e0fbf0262853ac04b90e1480000047e000003b8017580000067e1401000000dd40c1e06e90fb480000000001c3853481b7807ad00a68000001a477fd2a39021840000029588d9151bc792113dc3e1b023a0538e14960a8c1cc780ebe02788000151ac094c1c23060783950265c1f7a142c819f81b2100000000004441aa6242a0000000000e1072de2a31890a83252730f013b01c2000000e10013b1de444ddc0000014a0000000007d320000036fc6ad4545713771cc14a8b411c704fe04e343b8800000fba007bc39800a2c0325000000da4 (by decide +kernel)
  have p52019 : Packed 52019 52224 := part 52019 205 0x69b406120000153f8101a00000336020e429a473e1139b00000231c1c53000001c087cb4000000001e2e806a827360109017e8f7ec54f5134e951ec0000369780000eb38029400000009037c800000256151d153bc48cc0000020a87d94256200000a9d83bf000001c4d1d9b0308404440b59000000848002a002582ed00000000009fc02190a9c80000789f3edc864c848ae095e066a8087000000d0e0efa0a9c00000000000000421808ee0a6e2a6e8043800000c1e00000289002a80000007e1e9d40e227cd2005abc48c1b45267506504711cfd160000000002a2802703d6a06d38915c07e00a7e0f1095344000011a60555004e010cc0000122b8000000000294000009a24341404c20541800001b3c1d1c087a8041ae73629cd0000003a81f783f2a3e7980000a98a01ef00c60000000001c410367953083ee4048300001e3a8183615122a5f80000016854b11ce3003f0037b798f0a8301b3c387c0000096f05c6cfc6c244e150881ab829340000015000000088e034202490f308d9ce048d024184fb00000737d0e971d5081be400000061848960000037800000a7bc000004440fb91f59c2a540000083b80000296b (by decide +kernel)
  have p52224 : Packed 52224 52429 := part 52224 205 0x1f6204bd8000018120000150f806f0525c2aa80018092f400007dbe03700db5a1b122a693b0d000000c9402dc0213071b8000000002aa51fcc84eb4744a0fd20f6f836d214d800001551800001fc80589800002a340000013b01ad07efc1c6b000015504785810da02aa1f188aa7c7a4a03855d0ec32dc142e0000008b86b64054381fe007f84d7601c236c901c0854b22a9c09d501734ef4601952a9a85030aa6a1240814900000ebec04921d0b002d0fcfe000014df02760014a09bc07a3400000000552e03a68552c00dc00000aa584254aa561c62000000fe000000c2a0000037bc09e27eae0e3102f28aa4c29310000000000888001e1429871840514000002cd0532051b400723a09806a2fa7414be1e0a0018c039c11432a8e848842a8e00000525807f87c2c551a14f28091035bb7a1306df9ecd81adc00001b59400004ca4022e00000024c00003c0c00a10fd38aa2218d81f1d047283f600150000000af8000000000951000000e9400001d67000000000550b1239154280000000000f7817b804982a3f151300eec1914040b053d021985304000003331f6384d3a000003c000dc80b9a29d63ea500dec0044 (by decide +kernel)
  exact (combineParts (combineParts (combineParts (combineParts p49152 p49357) (combineParts p49561 p49766)) (combineParts (combineParts p49971 p50176) (combineParts p50381 p50585))) (combineParts (combineParts (combineParts p50790 p50995) (combineParts p51200 p51405)) (combineParts (combineParts p51609 p51814) (combineParts p52019 p52224))))

private theorem checkedRange : Packed 1 52429 :=
  (combineParts (combineParts (combineParts (combineParts rows1 rows3277) (combineParts rows6554 rows9831)) (combineParts (combineParts rows13108 rows16384) (combineParts rows19661 rows22938))) (combineParts (combineParts (combineParts rows26215 rows29491) (combineParts rows32768 rows36045)) (combineParts (combineParts rows39322 rows42598) (combineParts rows45875 rows49152))))

theorem early_both {n x : ℕ} (hn : 1 < n) (ub : n ≤ 131072)
    (co : n.Coprime 10) (np : ¬ n.Prime) :
    (x < 5 → n-1 ≠ 2^x*cyc n) ∧
    (orderOf (10 : ZMod n) ∣ n-1 → n-1 ≠ 2^x*cyc n ∧ n+1 ≠ 2^x*cyc n) :=
  ⟨(early checkedRange hn ub co np).1 x,fun h => (early checkedRange hn ub co np).2 h x⟩

end YoungReturn

/-! When every lift of every point of the smaller orbit occurs, its
excess of odd over even entries is preserved exactly. -/
namespace YoungPowers
open OMA.S_oeis_a225759 Finset
open YoungReturn (mean ord_iff)
noncomputable section

abbrev ord (n : ℕ) := orderOf (2 : ZMod n)
variable {n B v : ℕ}

theorem modOrd (n k : ℕ) : ord n ∣ k ↔ 2^k ≡ 1 [MOD n] := by
  rw [ord,orderOf_dvd_iff_pow_eq_one, ← Nat.cast_ofNat (R := ZMod n) (n := 2),
    ← Nat.cast_pow,← Nat.cast_one (R := ZMod n), ZMod.natCast_eq_natCast_iff]

theorem divides (ho : Odd n) : ord n ∣ n.totient :=
  (modOrd n _).mpr (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho))

theorem pos (ho : Odd n) : 0 < ord n :=
  Nat.pos_of_dvd_of_pos (divides ho) (Nat.totient_pos.mpr ho.pos)

theorem lt (hn : 1 < n) (ho : Odd n) : ord n < n :=
  (Nat.le_of_dvd (Nat.totient_pos.mpr ho.pos) (divides ho)).trans_lt
    (Nat.totient_lt _ hn)

theorem rangeC (hn : 1 < n) (ho : Odd n) : 0 < cyc n ∧ cyc n < ord n := by
  have eq : (∑ i ∈ range (ord n), 2^i%n) = cyc n*n := mean hn ho
  constructor
  · have h : 0 < cyc n*n := by
      rw [←eq]
      apply sum_pos' (fun _ _ => Nat.zero_le _)
      exact ⟨0,mem_range.mpr (pos ho),by rw [pow_zero,Nat.mod_eq_of_lt hn]; decide⟩
    exact Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  · have h : cyc n*n < ord n*n := by
      rw [←eq]
      calc
        _ < ∑ _i ∈ range (ord n), n := sum_lt_sum_of_nonempty
          (nonempty_range_iff.mpr (pos ho).ne') fun i _ => Nat.mod_lt _ ho.pos
        _ = _ := by simp
    exact Nat.lt_of_mul_lt_mul_right h

def orbit (n : ℕ) : Finset ℕ := (range (ord n)).image fun i => 2^i%n

lemma orbit_inj (n : ℕ) :
    Set.InjOn (fun i => 2^i%n) (↑(range (ord n)) : Set ℕ) := by
  intro i hi j hj e
  apply (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj (mem_range.mp hi) (mem_range.mp hj)
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2), ← Nat.cast_pow, ← Nat.cast_pow,
    ZMod.natCast_eq_natCast_iff']
  exact e

lemma count (n : ℕ) : (orbit n).card = ord n := by
  rw [orbit,card_image_of_injOn (orbit_inj n),card_range]

lemma total (hn : 1 < n) (ho : Odd n) : ∑ a ∈ orbit n, a = cyc n*n := by
  rw [orbit,sum_image (orbit_inj n)]
  exact mean hn ho

lemma orbit_lt {x : ℕ} (ho : Odd n) (h : x ∈ orbit n) : x < n := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact Nat.mod_lt _ ho.pos

lemma orbit_mem (ho : Odd n) (i : ℕ) : 2^i%n ∈ orbit n := by
  apply mem_image.mpr
  refine ⟨i%ord n,mem_range.mpr (Nat.mod_lt _ (pos ho)),?_⟩
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
    ord,pow_mod_orderOf]

def lift (B : ℕ) (x : ℕ × ℕ) := x.1 + B*x.2

theorem grid (ob : Odd B) (hv : 0 < v) (eq : ord (B*v) = v*ord B) :
    orbit (B*v) = (orbit B ×ˢ range v).image (lift B) := by
  have sub : orbit (B*v) ⊆ (orbit B ×ˢ range v).image (lift B) := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    let y := 2^i%(B*v)
    have lo : y < B*v := Nat.mod_lt _ (Nat.mul_pos ob.pos hv)
    refine mem_image.mpr ⟨(y%B,y/B),mem_product.mpr ⟨?_,?_⟩,Nat.mod_add_div _ _⟩
    · unfold y
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right B v)]
      exact orbit_mem ob i
    · rw [mem_range,Nat.div_lt_iff_lt_mul ob.pos,Nat.mul_comm v B]
      exact lo
  apply eq_of_subset_of_card_le sub
  exact card_image_le.trans (by rw [card_product,card_range,count,count,eq,Nat.mul_comm])

lemma lift_inj (ob : Odd B) (v : ℕ) :
    Set.InjOn (lift B) (↑(orbit B ×ˢ range v) : Set (ℕ × ℕ)) := by
  rintro ⟨x,i⟩ hxi ⟨y,j⟩ hyj e
  have hx := orbit_lt ob (mem_product.mp hxi).1
  have hy := orbit_lt ob (mem_product.mp hyj).1
  change x+B*i=y+B*j at e
  have h := congrArg (·%B) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at h
  subst y
  have ij := Nat.eq_of_mul_eq_mul_left ob.pos (Nat.add_left_cancel e)
  exact Prod.ext rfl ij

theorem copies (hb : 1 < B) (ob : Odd B) (ov : Odd v)
    (eq : ord (B*v) = v*ord B) :
    2*cyc (B*v) = (v-1)*ord B + 2*cyc B := by
  have hnv : 1 < B*v := hb.trans_le (Nat.le_mul_of_pos_right _ ov.pos)
  have s := total hnv (ob.mul ov)
  rw [grid ob ov.pos eq, sum_image (lift_inj ob v),sum_product] at s
  simp only [lift, sum_add_distrib,sum_const,card_range,smul_eq_mul,count] at s
  rw [← Finset.mul_sum, ← Finset.mul_sum, total hb ob] at s
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos ob.pos ov.pos)
  have h := sum_range_id_mul_two v
  calc
    _ = 2 * (cyc (B*v)*(B*v)) := by ring
    _ = _ := by rw [←s]; nlinarith only [congrArg (fun z => z * ord B * B) h]

end
end YoungPowers

namespace YoungPowers
open OMA.S_oeis_a225759
noncomputable section
variable {B v p e x n : ℕ}

def Pass (n x : ℕ) : Prop :=
  n-1 = 2^x*cyc n ∨ n+1 = 2^x*cyc n

theorem long_copy (hb : 1 < B) (ob : Odd B) (ov : Odd v)
    (eq : ord (B*v) = v*ord B) (hv : B ≤ v) (x : ℕ) : ¬ Pass (B*v) x := by
  intro h
  obtain ⟨cp,cl⟩ := rangeC hb ob
  have bl := lt hb ob
  have hv1 := Nat.sub_add_cancel ov.pos
  have big : 1 < B*v := hb.trans_le (Nat.le_mul_of_pos_right _ ov.pos)
  cases x with
  | zero =>
    have hh := (rangeC big (ob.mul ov)).2
    have hu := lt big (ob.mul ov)
    unfold Pass at h
    rw [pow_zero,one_mul] at h
    omega
  | succ x =>
    let m := 2^x
    have hp : 1 ≤ m := Nat.two_pow_pos _
    have hom : 2^(x+1)*cyc (B*v) = m*((v-1)*ord B + 2*cyc B) := by
      rw [pow_succ, mul_assoc, copies hb ob ov eq]
    unfold Pass at h
    rw [hom] at h
    have l : B*v ≤ m*((v-1)*ord B+2*cyc B)+1 := by omega
    have u : m*((v-1)*ord B+2*cyc B) ≤ B*v+1 := by omega
    rcases lt_trichotomy (m*ord B) B with a|a|a
    · have a2 := Nat.mul_le_mul_left m (show cyc B+1 ≤ ord B from cl)
      have a3 := congrArg (fun y => y*B) hv1
      have a4 := Nat.mul_le_mul_left (v-1) (show m*ord B+1 ≤ B from a)
      nlinarith only [a4,a2,a3,l,hv,hp,show m*ord B+1 ≤ B from a,hv1]
    · cases x with
      | zero => simp [m] at a; omega
      | succ x =>
        have ht : 2 ∣ B := by rw [←a]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
        obtain ⟨z,hz⟩ := ob
        omega
    · have h2 : 2 ≤ m := by
        by_contra! e
        have h1 : m=1 := by omega
        rw [h1,one_mul] at a
        omega
      have a1 := Nat.mul_le_mul_left (v-1) (show B+1 ≤ m*ord B from a)
      have a2 := Nat.mul_le_mul h2 cp
      have a3 := congrArg (fun y => y*B) hv1
      nlinarith only [a1,a2,a3,u,hv,hv1]

def depth (p : ℕ) := padicValNat p (2^(ord p)-1)

theorem prime_returns (hp : p.Prime) (op : Odd p) (e k : ℕ) (hk : k ≠ 0) :
    ord (p^e) ∣ ord p*k ↔ e ≤ depth p + padicValNat p k := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hi : 1 < 2^(ord p) := Nat.one_lt_two_pow (pos op).ne'
  have hd : p ∣ 2^(ord p)-1 :=
    (Nat.modEq_iff_dvd' hi.le).mp ((modOrd p _).mp dvd_rfl).symm
  have hc : ¬p ∣ 2^(ord p) := fun h =>
    (hp.coprime_iff_not_dvd.mp (Nat.coprime_two_left.mpr op).symm) (hp.dvd_of_dvd_pow h)
  have he := padicValNat.pow_sub_pow op hi hd hc hk
  rw [one_pow] at he
  have hv : 1 < (2^(ord p))^k := one_lt_pow₀ hi hk
  rw [modOrd, pow_mul, Nat.ModEq.comm, Nat.modEq_iff_dvd' hv.le,
    padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt hv),he]
  rfl

theorem depth_ge (hp : p.Prime) (op : Odd p) : 1 ≤ depth p := by
  have h := (prime_returns hp op 1 1 one_ne_zero).mp (by simp)
  simpa using h

theorem prime_order (hp : p.Prime) (op : Odd p) (he : 1 ≤ e) :
    ord (p^e) = ord p * p^(e-depth p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  apply Nat.dvd_antisymm
  · apply (prime_returns hp op e (p^(e-depth p)) (pow_ne_zero _ hp.ne_zero)).mpr
    rw [padicValNat.prime_pow]
    omega
  · have d : ord p ∣ ord (p^e) := by
      apply (modOrd p _).mpr
      exact ((modOrd (p^e) _).mp dvd_rfl).of_dvd (dvd_pow_self _ (by omega))
    obtain ⟨k,hk⟩ := d
    have ne : k ≠ 0 := by
      intro h
      have t := pos (op.pow (n:=e))
      rw [hk,h,mul_zero] at t
      omega
    have hh := (prime_returns hp op e k ne).mp (by rw [←hk])
    rw [hk]
    exact mul_dvd_mul_left _ ((padicValNat_dvd_iff_le ne).mpr (by omega))

theorem prime_grid (hp : p.Prime) (op : Odd p) {a u : ℕ} (ha : 1 ≤ a)
    (le : a ≤ depth p) (full : a=depth p ∨ u=0) :
    ord (p^a * p^u) = p^u * ord (p^a) := by
  rw [← pow_add,prime_order hp op (show 1 ≤ a+u by omega), prime_order hp op ha,
    Nat.sub_eq_zero_of_le le,pow_zero,mul_one,show a+u-depth p=u by omega,Nat.mul_comm]

end
end YoungPowers

namespace YoungPowers
open OMA.S_oeis_a225759
noncomputable section
variable {p e x a : ℕ}

lemma neighbour (hp : p.Prime) (op : Odd p) (he : 1 ≤ e) (h : Pass (p^e) x) :
    ∃ k : ℕ, (2^k ∣ p-1 ∨ 2^k ∣ p+1) ∧ 2^x ≤ 2^k * 2^(padicValNat 2 e) := by
  have ne : e ≠ 0 := by omega
  have ho : Odd (p^e) := op.pow
  have one : 1 < p^e := one_lt_pow₀ hp.one_lt ne
  have dd : 2^(x+1) ∣ p^(2*e)-1 := by
    rw [Nat.mul_comm 2 e,pow_mul,pow_succ (2:ℕ) x,
      show (p^e)^2-1=(p^e-1)*(p^e+1) by
        have hh := Nat.sub_add_cancel one.le
        conv_lhs => rw [←hh]
        rw [show p^e+1=p^e-1+1+1 by omega]
        rw [show (p^e-1+1)^2 = (p^e-1)*(p^e-1+1+1)+1 by ring]
        omega]
    obtain ⟨j,hj⟩ := ho
    rcases h with h|h
    · exact Nat.mul_dvd_mul ⟨_,h⟩ (by omega)
    · rw [Nat.mul_comm (p^e-1)]
      exact Nat.mul_dvd_mul ⟨_,h⟩ (by omega)
  have nd : ¬2 ∣ p := by obtain ⟨i,hi⟩ := op; omega
  have val := padicValNat.pow_two_sub_one hp.one_lt nd
    (show 2*e ≠ 0 by omega) (even_two_mul e)
  have lo := (padicValNat_dvd_iff_le
    (Nat.sub_ne_zero_of_lt (one_lt_pow₀ hp.one_lt (show 2*e ≠ 0 by omega)))).mp dd
  have two : padicValNat 2 2 = 1 := by simp
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) ne,two] at val
  have pv := hp.one_lt
  have hal : padicValNat 2 (p-1) ≤ 1 ∨ padicValNat 2 (p+1) ≤ 1 := by
    by_contra! h0
    have d1 : 4 ∣ p-1 :=
      (padicValNat_dvd_iff_le (by omega : p-1 ≠ 0)).mpr (show 2 ≤ _ from h0.1)
    have d2 : 4 ∣ p+1 :=
      (padicValNat_dvd_iff_le (by omega : p+1 ≠ 0)).mpr (show 2 ≤ _ from h0.2)
    omega
  rcases hal with low|low
  · refine ⟨padicValNat 2 (p+1),Or.inr pow_padicValNat_dvd,?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨padicValNat 2 (p-1),Or.inl pow_padicValNat_dvd,?_⟩
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- If a nontrivial initial lift is flat then the prime cannot be one
more or less than a power of two. -/
lemma flat_not_adjacent (hp : p.Prime) (op : Odd p) (hd : 2 ≤ depth p) (k : ℕ) :
    2^k ≠ p+1 ∧ 2^k ≠ p-1 := by
  have h₂ : ord (p^2) = ord p := by
    rw [prime_order hp op (by decide : 1 ≤ (2:ℕ)), Nat.sub_eq_zero_of_le hd,pow_zero,mul_one]
  have hl := hp.one_lt
  have hg : 3 ≤ p := by obtain ⟨i,hi⟩ := op; omega
  have transfer (z : ℕ) (hz : 2^(k*2)=p*z+1) : p ∣ z := by
    have dv : p ∣ 2^(k*2)-1 := by rw [hz,Nat.add_sub_cancel]; exact dvd_mul_right _ _
    have pos : 1 ≤ 2^(k*2) := Nat.two_pow_pos _
    have ordp : ord p ∣ k*2 := (modOrd p _).mpr ((Nat.modEq_iff_dvd' pos).mpr dv).symm
    rw [← h₂] at ordp
    have dv2 := (Nat.modEq_iff_dvd' pos).mp ((modOrd (p^2) _).mp ordp).symm
    rw [hz,Nat.add_sub_cancel,pow_two] at dv2
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos dv2
  constructor
  · intro e
    have g := transfer (p+2) (by rw [pow_mul,e]; ring)
    have h0 := (Nat.dvd_add_right (dvd_refl p)).mp g
    exact (Nat.le_of_dvd (by decide) h0).not_gt hg
  · intro e
    have g := transfer (p-2) (by
      rw [pow_mul,e]
      conv_rhs => lhs; lhs; rw [show p=p-2+2 by omega]
      rw [show p-1=p-2+1 by omega]
      ring)
    exact (Nat.le_of_dvd (by omega : 0 < p-2) g).not_gt (by omega)

end
end YoungPowers

namespace YoungPowers
open OMA.S_oeis_a225759
noncomputable section
variable {p e x a : ℕ}

lemma demand (hp : p.Prime) (op : Odd p) (he : 2 ≤ e) (h : Pass (p^e) x) :
    p^(min e (depth p)) ≤ 2^x * (p-1) := by
  have pp := hp.pos
  have hl := hp.one_lt
  have hn : 1 < p^e := one_lt_pow₀ hl (by omega)
  have hr := (rangeC hn (op.pow (n:=e))).2
  rw [prime_order hp op (by omega)] at hr
  have hle : ord p ≤ p-1 := by have := lt hl op; omega
  have hs := Nat.mul_lt_mul_of_pos_left
    (hr.trans_le (Nat.mul_le_mul_right (p^(e-depth p)) hle)) (Nat.two_pow_pos x)
  have low : p^e-1 ≤ 2^x*cyc (p^e) := by unfold Pass at h; omega
  have g : p^e ≤ 2^x*((p-1)*p^(e-depth p)) := by omega
  rw [← Nat.mul_assoc] at g
  have rel : p^(min e (depth p))*p^(e-depth p) = p^e := by
    rw [←pow_add,show min e (depth p)+(e-depth p)=e by omega]
  rw [←rel] at g
  exact Nat.le_of_mul_le_mul_right g (pow_pos pp _)

lemma growth (hp : 7 ≤ p) (ha : 3 ≤ a) : p^2*(2*a-1) ≤ p^a := by
  induction a,ha using Nat.le_induction with
  | base =>
    rw [show (3:ℕ)=2+1 by decide,pow_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  | succ a ha ih =>
    have h : 2*(a+1)-1 ≤ (2*a-1)*p :=
      (show 2*(a+1)-1 ≤ (2*a-1)*7 by omega).trans (Nat.mul_le_mul_left _ hp)
    rw [pow_succ p a]
    have ht := Nat.mul_le_mul_left (p^2) h
    rw [← Nat.mul_assoc] at ht
    exact ht.trans (Nat.mul_le_mul_right p ih)

lemma twice {d y : ℕ} (h : d ∣ y) (ne : d ≠ y) (hy : 0 < y) :
    2*d ≤ y := by
  obtain ⟨z,hz⟩ := h
  have hl : 2 ≤ z := by
    by_contra! h
    interval_cases z <;> simp_all
  rw [hz,Nat.mul_comm 2]
  exact Nat.mul_le_mul_left _ hl

lemma shallow_impossible (hp : p.Prime) (op : Odd p) (he : 2 ≤ e)
    (ha : a = min e (depth p)) (short : e-a < a)
    (h : Pass (p^e) x) : False := by
  have h2 : 2 ≤ a := by omega
  have hd : 2 ≤ depth p := by omega
  have pr := hp.one_lt
  have lo : 7 ≤ p := by
    have h3 := (flat_not_adjacent hp op hd 2).1
    have h5 := (flat_not_adjacent hp op hd 2).2
    obtain ⟨i,hi⟩ := op
    norm_num at h3 h5
    omega
  have d := demand hp op he h
  rw [←ha] at d
  obtain ⟨k,hk,up⟩ := neighbour hp op (by omega) h
  have hf := flat_not_adjacent hp op hd k
  have small : 2*2^k ≤ p+1 := by
    rcases hk with a|b
    · exact (twice a hf.2 (by omega)).trans (by omega)
    · exact twice b hf.1 (by omega)
  have h0 : 2^(padicValNat 2 e) ≤ e := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have force : p+1 < 2^x := by
    by_contra! h1
    have hsq := (Nat.pow_le_pow_right hp.pos h2).trans (d.trans (Nat.mul_le_mul_right _ h1))
    have t : (p+1)*(p-1)+1=p^2 := by
      conv_rhs => rw [show p=p-1+1 by omega]
      rw [show p+1=p-1+1+1 by omega]
      ring
    omega
  rcases h2.eq_or_lt with e2|e3
  · have bit : padicValNat 2 e ≤ 1 := by
      by_contra! hn
      have g : (2:ℕ)^2 ≤ e :=
        (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hn).trans h0
      norm_num at g
      omega
    have g : 2^x ≤ 2^k * 2^1 := up.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bit))
    omega
  · have g := growth lo e3
    have hu : 2^x ≤ (p+1)*(2*a-1) :=
      up.trans (Nat.mul_le_mul (by omega) (by omega))
    have bal := g.trans (d.trans (Nat.mul_le_mul_right _ hu))
    have t : (p+1)*(p-1)+1=p^2 := by
      conv_rhs => rw [show p=p-1+1 by omega]
      rw [show p+1=p-1+1+1 by omega]
      ring
    rw [← t] at bal
    nlinarith only [bal,show 1 ≤ 2*a-1 by omega]

/-- Both signs and every exponent, with no decimal assumption. -/
theorem exclusion (hp : p.Prime) (op : Odd p) (he : 2 ≤ e) (x : ℕ) :
    p^e-1 ≠ 2^x*cyc (p^e) ∧ p^e+1 ≠ 2^x*cyc (p^e) := by
  suffices h : ¬ Pass (p^e) x from ⟨fun w => h (.inl w),fun w => h (.inr w)⟩
  intro h
  let a := min e (depth p)
  let u := e-a
  have hs := depth_ge hp op
  have ha : 1 ≤ a := by unfold a; omega
  have h0 : a ≤ depth p := min_le_right _ _
  by_cases low : u < a
  · exact shallow_impossible hp op he rfl low h
  have gg : a=depth p ∨ u=0 := by unfold u a; omega
  have hh := prime_grid hp op ha h0 gg
  have eq : p^e = p^a * p^u := by rw [←pow_add, show a+u=e by unfold u a; omega]
  rw [eq] at h
  exact long_copy (one_lt_pow₀ hp.one_lt (by omega : a ≠ 0)) (op.pow (n:=a))
    (op.pow (n:=u)) hh (Nat.pow_le_pow_right hp.pos (by omega)) x h

end
end YoungPowers

/-!
A consecutive binary window on the principal orbit.
The word multiplicity bound is independent of the factorization of the modulus.
-/
namespace YoungWindow
open Finset YoungPowers OMA.S_oeis_a225759
variable {n x y : ℕ}
noncomputable section

theorem rotate (hn : Odd n) (k : ℕ) :
    (orbit n).image (fun x => (2^k*x)%n) = orbit n := by
  have mem (a : ℕ) (ha : a ∈ orbit n) : 2^k*a%n ∈ orbit n := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [Nat.mul_mod_mod, ← pow_add]
    exact orbit_mem hn _
  have inj : Set.InjOn (fun x => (2^k*x)%n) ↑(orbit n) := by
    intro a ha b hb he
    have eq : 2^k*a ≡ 2^k*b [MOD n] := he
    have e := eq.cancel_left_of_coprime (((Nat.coprime_two_left.mpr hn).pow_left k).symm.gcd_eq_one)
    rw [Nat.ModEq,Nat.mod_eq_of_lt (orbit_lt hn ha),Nat.mod_eq_of_lt (orbit_lt hn hb)] at e
    exact e
  exact eq_of_subset_of_card_le (image_subset_iff.mpr mem) (card_image_of_injOn inj).symm.le

theorem rot_sum (hn : Odd n) (k : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ orbit n, f ((2^k*x)%n) = ∑ x ∈ orbit n, f x := by
  have eq := rotate hn k
  have hi : Set.InjOn (fun x => 2^k*x%n) ↑(orbit n) :=
    card_image_iff.mp (congrArg card eq)
  exact (sum_image hi).symm.trans (congrArg (fun A => ∑ x ∈ A, f x) eq)

theorem carry (hn : 1<n) (ho : Odd n) :
    ∑ x ∈ orbit n, 2*x/n = cyc n := by
  have e : ∑ x ∈ orbit n, 2*x%n = cyc n*n := by
    simpa using (rot_sum ho 1 id).trans (total hn ho)
  have t : ∑ x ∈ orbit n, (2*x%n+n*(2*x/n)) = ∑ x ∈ orbit n, 2*x := by
    exact sum_congr rfl fun _ _ => Nat.mod_add_div _ _
  rw [sum_add_distrib,e,← mul_sum,← mul_sum,total hn ho] at t
  apply Nat.eq_of_mul_eq_mul_left ho.pos
  linarith

def weight (flip : Bool) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => weight flip k (a/2) + (if flip then 1-a%2 else a%2)

def budget : ℕ → ℕ → ℕ → ℕ
  | 0, m, j => j-m
  | k+1, m, j => budget k m j + budget k m (j+1)

theorem pair (m : ℕ) (f : ℕ → ℕ) :
    ∑ a ∈ range (2*m), f a = ∑ i ∈ range m, (f (2*i)+f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

theorem table (flip : Bool) (k m j : ℕ) :
    ∑ a ∈ range (2^k), (weight flip k a + j - m) = budget k m j := by
  induction k generalizing j with
  | zero => simp [weight,budget]
  | succ k ih =>
    rw [pow_succ',pair]
    have ev (i : ℕ) : (2*i)/2=i := by omega
    have od (i : ℕ) : (2*i+1)/2=i := by omega
    have mv (i : ℕ) : (2*i)%2=0 := by omega
    have mo (i : ℕ) : (2*i+1)%2=1 := by omega
    cases flip <;>
      simp only [weight,ev,od,mv,mo,Bool.false_eq_true,↓reduceIte,Nat.sub_zero,Nat.sub_self,
        add_zero,add_assoc,show 1+j=j+1 by omega,sum_add_distrib,ih,budget]
    omega

theorem word_step (ho : Odd n) (k x : ℕ) :
    2^(k+1)*x/n = 2*(2^k*x/n) + 2*(2^k*x%n)/n := by
  rw [pow_succ',mul_assoc]
  conv_lhs =>
    rw [←Nat.mod_add_div (2^k*x) n,mul_add,mul_left_comm 2 n,Nat.add_mul_div_left _ _ ho.pos]
  exact add_comm _ _

theorem intensity (hn : 1<n) (ho : Odd n) (flip : Bool) (k : ℕ) :
    ∑ x ∈ orbit n, weight flip k (2^k*x/n) =
      k*(if flip then ord n - cyc n else cyc n) := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    have z (x : ℕ) : 2*(2^k*x%n)/n < 2 :=
      (Nat.div_lt_iff_lt_mul ho.pos).mpr (Nat.mul_lt_mul_of_pos_left
        (Nat.mod_lt _ ho.pos) (by decide : 0<2))
    have di (u v : ℕ) (hv : v<2) : (2*u+v)/2 = u := by omega
    have mo (u v : ℕ) (hv : v<2) : (2*u+v)%2 = v := by omega
    have e (x : ℕ) : weight flip (k+1) (2^(k+1)*x/n) =
        weight flip k (2^k*x/n) + (if flip then 1-2*(2^k*x%n)/n else 2*(2^k*x%n)/n) := by
      rw [weight,word_step ho,di _ _ (z x),mo _ _ (z x)]
    have f := (rot_sum ho k (fun a => 2*a/n)).trans (carry hn ho)
    simp only [e,sum_add_distrib,ih]
    rw [Nat.succ_mul]
    cases flip
    · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (fun t => k*cyc n+t) f
    · simp only [↓reduceIte]
      have c : ∑ x ∈ orbit n, (1-2*(2^k*x%n)/n+2*(2^k*x%n)/n) = ∑ _ ∈ orbit n, 1 := by
        apply sum_congr rfl
        intro x _
        have := z x
        omega
      rw [sum_add_distrib,f,sum_const,count,smul_eq_mul,mul_one] at c
      omega

theorem bucket (ho : Odd n) (k d : ℕ) :
    ((orbit n).filter (fun a => 2^k*a/n = d)).card ≤ n/2^k+1 := by
  let S := (orbit n).filter (fun a => 2^k*a/n = d)
  rcases S.eq_empty_or_nonempty with em|ne
  · change S.card ≤ _
    rw [em,card_empty]; exact Nat.zero_le _
  let a := S.min' ne
  have h : 2^k*a/n = d := (mem_filter.mp (S.min'_mem ne)).2
  have low := (Nat.le_div_iff_mul_le ho.pos).mp h.ge
  refine (card_le_card_of_injOn (fun x => x-a) (s:=S) (t:=range (n/2^k+1)) ?_ ?_).trans (card_range _).le
  · intro x hx
    have hh : 2^k*x/n = d := (mem_filter.mp hx).2
    have high := (Nat.div_lt_iff_lt_mul ho.pos).mp (show 2^k*x/n < d+1 by omega)
    rw [Nat.add_mul,one_mul] at high
    apply mem_range.mpr
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le (by positivity : 0<2^k),mul_comm,Nat.mul_sub]
    omega
  · intro x hx y hy e
    have xx : a ≤ x := S.min'_le _ hx
    have yy : a ≤ y := S.min'_le _ hy
    dsimp at e
    omega
theorem bound (hn : 1<n) (ho : Odd n) (flip : Bool) (k m : ℕ) :
    k*(if flip then ord n - cyc n else cyc n) ≤
      ord n*m + (n/2^k+1)*budget k m 0 := by
  let g := fun a : ℕ => 2^k*a/n
  have h : ∀ a ∈ orbit n, g a ∈ range (2^k) := by
    intro a ha
    rw [mem_range,Nat.div_lt_iff_lt_mul ho.pos]
    exact Nat.mul_lt_mul_of_pos_left (orbit_lt ho ha) (by positivity)
  rw [← intensity hn ho,← table flip]
  calc
    _ ≤ ∑ a ∈ orbit n, (m+(weight flip k (g a)+0-m)) := by
      apply sum_le_sum
      intro a _
      dsimp [g]
      omega
    _ = ord n*m+∑ a ∈ range (2^k), ((orbit n).filter
          (fun x => g x=a)).card*(weight flip k a+0-m) := by
      rw [sum_add_distrib,sum_const,count,smul_eq_mul,
        ←sum_fiberwise_of_maps_to' h (fun a => weight flip k a+0-m)]
      simp only [sum_const,smul_eq_mul]
    _ ≤ _ := by
      apply Nat.add_le_add_left
      rw [mul_sum]
      exact sum_le_sum fun a _ => Nat.mul_le_mul_right _ (bucket ho k a)

theorem small_index (hn : 131072 < n) (ho : Odd n) (hc : n-1 ≤ 16*cyc n)
    {t : ℕ} (he : t * ord n = n.totient) : t < 12 := by
  have d := bound (by omega : 1<n) ho false 16 11
  have v : budget 16 11 0 = 3369 := by decide +kernel
  simp only [Bool.false_eq_true, ↓reduceIte, v, show 2^16 = 65536 by decide] at d
  by_contra! ht
  have h := (Nat.mul_le_mul_right (ord n) ht).trans (he.le.trans (Nat.totient_le _))
  omega

theorem large_orbit (hn : 131072 < n) (ho : Odd n) (hc : 16*cyc n ≤ n+1) :
    24*ord n < 5*n := by
  have d := bound (by omega : 1<n) ho true 16 10
  have v : budget 16 10 0 = 10254 := by decide +kernel
  simp only [↓reduceIte, v, show 2^16 = 65536 by decide] at d
  have h := (rangeC (by omega : 1<n) ho).2
  omega

end
end YoungWindow

namespace YoungDecode
open YoungPowers
noncomputable section
variable {a d : ℕ}

theorem projected_dvd (g u : ℕ) : ord g ∣ ord (g*u) :=
  (modOrd g _).mpr (((modOrd (g*u) _).mp dvd_rfl).of_dvd (dvd_mul_right _ _))

theorem relative_order (ha : Odd a) (hd : Odd d) :
    ∃ R h : ℕ, 0 < R ∧ 0 < h ∧ ord (a*d)=ord a*R ∧
      (a*d).totient=a.totient*(R*h) := by
  let : NeZero a := ⟨ha.pos.ne'⟩
  let : NeZero (a*d) := ⟨(ha.mul hd).pos.ne'⟩
  let f := ZMod.unitsMap (dvd_mul_right a d)
  have hs : f.range = ⊤ := MonoidHom.range_eq_top.mpr (ZMod.unitsMap_surjective _)
  have hc : Nat.card f.ker*a.totient = (a*d).totient := by
    have H := f.ker.card_mul_index
    rw [Subgroup.index_ker, hs,Subgroup.card_top,
      Nat.card_eq_fintype_card (α:=(ZMod a)ˣ), Nat.card_eq_fintype_card (α:=(ZMod (a*d))ˣ),
      ZMod.card_units_eq_totient,ZMod.card_units_eq_totient] at H
    exact H
  let z := ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr (ha.mul hd))
  have ez : (z : ZMod (a*d))=2 := by simp [z]
  have ef : (f z : ZMod a)=2 := by
    unfold f
    rw [ZMod.unitsMap_val,←ZMod.castHom_apply (h:=dvd_mul_right a d) (R:=ZMod a),ez]
    exact map_ofNat _ _
  have hk : z^ord a ∈ f.ker := by
    rw [MonoidHom.mem_ker,map_pow]
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,ef,Units.val_one]
    exact pow_orderOf_eq_one _
  let w : f.ker := ⟨z^ord a,hk⟩
  have hpow : ord (a*d) ∣ ord a * Nat.card f.ker := by
    apply orderOf_dvd_of_pow_eq_one
    have E := congrArg (fun y : f.ker => ((y : (ZMod (a*d))ˣ) : ZMod (a*d)))
      (pow_card_eq_one' (x:=w))
    change (((z^ord a)^Nat.card f.ker : (ZMod (a*d))ˣ) : ZMod (a*d)) = 1 at E
    rw [Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val,ez,←pow_mul] at E
    exact E
  obtain ⟨R,hR⟩ := projected_dvd a d
  rw [hR] at hpow
  obtain ⟨h,hh⟩ := Nat.dvd_of_mul_dvd_mul_left (pos ha) hpow
  have hp := pos (ha.mul hd)
  rw [hR] at hp
  rw [hh,mul_comm] at hc
  have ht := Nat.totient_pos.mpr (ha.mul hd).pos
  rw [←hc] at ht
  exact ⟨R,h,Nat.pos_of_mul_pos_left hp,Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left ht),hR,hc.symm⟩

end
end YoungDecode

/-!
Private lemmas of the Young reduction by @para1lel, re-exposed under a fresh
namespace for the two-sided estimate. Source YoungReduction.lean,
lines 220-232, 250-345, 376-381, 420-452, 616-656. The orbit argument in the
upstream file credits @Aranduil. The original reduction remains unchanged. The public mean theorem is reused.
-/
namespace YoungHarmonics
open OMA.S_oeis_a225759 Finset
open YoungReturn (ord_iff)
variable {n : ℕ}
noncomputable def r (n : ℕ) := orderOf (2 : ZMod n)

lemma ord_dvd (ho : Odd n) : r n ∣ n.totient := by
  have h := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ho)
  apply orderOf_dvd_of_pow_eq_one
  rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  exact h

lemma ord_pos (hn : 1 < n) (ho : Odd n) : 0 < r n :=
  Nat.pos_of_dvd_of_pos (ord_dvd ho) (Nat.totient_pos.mpr (by omega))

lemma ret (hn : 1 < n) : 2^(r n) % n = 1 := (ord_iff hn _).mp dvd_rfl

theorem mean (hn : 1 < n) (ho : Odd n) :
    (∑ i ∈ range (r n), 2^i % n) = cyc n * n := by
  exact YoungReturn.mean hn ho

noncomputable def H (n : ℕ) := (range (r n)).image fun i => (2:ZMod n)^i

lemma card_H (n : ℕ) : (H n).card = r n := by
  rw [H,card_image_of_injOn,card_range]
  exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
    (mem_range.mp hi) (mem_range.mp hj)

lemma val_sum (hn : 1 < n) (ho : Odd n) :
    ∑ a ∈ H n, a.val = cyc n * n := by
  rw [← mean hn ho,H,sum_image]
  · apply sum_congr rfl
    intro i _
    rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,ZMod.val_natCast]
  · exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
      (mem_range.mp hi) (mem_range.mp hj)

lemma closed {x y : ZMod n} (hx : x ∈ H n) (hy : y ∈ H n) : x*y ∈ H n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have pos := (mem_range.mp hi).trans_le (le_refl (r n))
  refine mem_image.mpr ⟨(i+j)%r n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [← pow_add,r,pow_mod_orderOf]

lemma unit_of_mem (ho : Odd n) {x : ZMod n} (hx : x ∈ H n) : IsUnit x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := ZMod.isUnit_iff_coprime (2:ℕ) n |>.mpr (Nat.coprime_two_left.mpr ho)
  push_cast at h
  exact h.pow _

open scoped ComplexConjugate
open ZMod (stdAddChar)
section
variable [NeZero n]

noncomputable def freq (a : ZMod n) := ∑ h ∈ H n, stdAddChar (a*h)

lemma ortho (b : ZMod n) :
    ∑ a : ZMod n, stdAddChar (a*b) = if b = 0 then (n:ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

lemma parseval (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ‖freq a‖^2 = (r n:ℝ)*n := by
  have eq (a : ZMod n) : ((‖freq a‖^2 : ℝ) : ℂ) =
      ∑ u ∈ H n, ∑ v ∈ H n, stdAddChar (a*(u-v)) := by
    rw [Complex.sq_norm,← Complex.mul_conj]
    simp only [freq,map_sum,Finset.sum_mul,Finset.mul_sum,← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul,sub_eq_add_neg,mul_add,mul_neg]
    rw [sum_comm]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _u ∈ H n, (n:ℂ) := by
      refine sum_congr rfl fun u hu => ?_
      rw [sum_comm]
      simp only [ortho,sub_eq_zero,sum_ite_eq_of_mem _ _ _ hu]
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_H];push_cast; rfl

lemma same_freq (ho : Odd n) (k : ZMod n) {x : ZMod n} (hx : x ∈ H n) :
    freq (k*x) = freq k := by
  have inj : Function.Injective (x * ·) := (unit_of_mem ho hx).mul_right_injective
  have eq : (H n).image (x * ·) = H n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ hu => closed hx hu)
    · rw [card_image_of_injective _ inj]
  unfold freq
  conv_rhs => rw [← eq,sum_image inj.injOn]
  simp only [mul_assoc]

lemma bound_mult (k b : ZMod n) :
    ((H n).filter fun x => k*x = b).card ≤ n.gcd k.val := by
  let T := (H n).filter fun x => k*x = b
  let d := n.gcd k.val
  let m := n/d
  have np : 0 < n := NeZero.pos n
  have dm : m*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have mp : 0 < m := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) np
  apply le_trans (b := (range d).card) _ (card_range _).le
  apply card_le_card_of_injOn (fun x : ZMod n => x.val / m)
  · intro x _;rw [mem_coe,mem_range,Nat.div_lt_iff_lt_mul mp,mul_comm,dm];exact x.val_lt
  · intro x hx y hy h
    have e : k*x = k*y := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    have modEq : k.val*x.val ≡ k.val*y.val [MOD n] := by
      rw [Nat.ModEq,← ZMod.val_mul,← ZMod.val_mul,e]
    have he : x.val % m = y.val % m := Nat.ModEq.cancel_left_div_gcd np modEq
    apply ZMod.val_injective _
    change x.val/m = y.val/m at h
    rw [← Nat.mod_add_div x.val m,he,h,Nat.mod_add_div]

end

section
variable [NeZero n]

noncomputable def saw (a : ZMod n) : ℂ :=
  ∑ b : ZMod n, (b.val:ℂ) * stdAddChar (a*b)


lemma saw_neg (a : ZMod n) : saw (-a) = conj (saw a) := by
  simp only [saw,neg_mul,AddChar.map_neg_eq_conj,map_sum,map_mul,map_natCast]

lemma freq_neg (a : ZMod n) : freq (-a) = conj (freq a) := by
  simp [freq,neg_mul,AddChar.map_neg_eq_conj]

lemma derivative (hn : 1 < n) (a : ZMod n) (ha : a ≠ 0) :
    (stdAddChar a - 1)*saw a = (n:ℂ) := by
  have : Fact (1<n) := ⟨hn⟩
  have shift (b : ZMod n) : ((b-1).val:ℂ) = b.val - 1 + if b = 0 then (n:ℂ) else 0 := by
    by_cases hb : b = 0
    · subst b
      rw [zero_sub,ZMod.neg_val,if_neg one_ne_zero,ZMod.val_one,ZMod.val_zero,if_pos rfl,
        Nat.cast_sub (by omega : 1 ≤ n)];push_cast; ring
    · have hb' : 1 ≤ b.val := Nat.one_le_iff_ne_zero.mpr (mt (ZMod.val_eq_zero b).mp hb)
      rw [if_neg hb,ZMod.val_sub (by rwa [ZMod.val_one]),ZMod.val_one,Nat.cast_sub hb',Nat.cast_one,add_zero]
  have e : stdAddChar a * saw a = ∑ b : ZMod n, ((b-1).val:ℂ)*stdAddChar (a*b) := by
    unfold saw
    rw [mul_sum]
    apply Fintype.sum_equiv (Equiv.addRight (1:ZMod n))
    intro b
    have shift_b : Equiv.addRight (1:ZMod n) b = b + 1 := rfl
    rw [shift_b,add_sub_cancel_right,mul_add,mul_one,AddChar.map_add_eq_mul]
    ring
  have z : ∑ b : ZMod n, stdAddChar (a*b) = 0 := by
    simp_rw [mul_comm a];rw [ortho, if_neg ha]
  rw [sub_mul,one_mul,e]
  simp only [shift,add_mul,sub_mul,one_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,z,
    sum_ite_eq',mem_univ,ite_true,mul_zero,AddChar.map_zero_eq_one,mul_one]
  unfold saw
  ring

end

lemma mod_r (hn : 1 < n) (t : ℕ) : r n ∣ t ↔ 2^t ≡ 1 [MOD n] := by
  rw [r,ord_iff hn,Nat.ModEq,Nat.mod_eq_of_lt hn]

lemma combine_ord {a b t : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b)
    (hta : r a ∣ t) (htb : r b ∣ t) : r (a*b) ∣ t := by
  have ab : 1 < a*b := by nlinarith
  rw [mod_r ab,← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨(mod_r ha t).mp hta,(mod_r hb t).mp htb⟩

lemma crt_index (n : ℕ) (hn : 1 < n) (ho : Odd n) :
    ∃ b : ℕ, n.totient = 2^n.primeFactors.card * b ∧ r n ∣ 2*b := by
  induction n using Nat.recOnPrimePow with
  | zero | one => omega
  | prime_pow_mul a p k hp hpa hk ih =>
    have ap : a ≠ 0 := by rintro rfl;exact hpa (dvd_zero _)
    have ppk := Nat.one_lt_pow hk.ne' hp.one_lt
    obtain ⟨o1,o2⟩ := Nat.odd_mul.mp ho
    have h3 : 2 < p^k := by have e := Nat.odd_iff.mp o1; omega
    obtain ⟨x,hx⟩ := Nat.totient_even h3
    rw [← two_mul] at hx
    have c := (hp.coprime_iff_not_dvd.mpr hpa).pow_left k
    have d : r (p^k) ∣ 2*x := hx ▸ ord_dvd o1
    by_cases a1 : a = 1
    · subst a
      rw [mul_one,Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_one]
      exact ⟨x,hx,d⟩
    have h1 : 1 < a := by omega
    obtain ⟨b,hb,d'⟩ := ih h1 o2
    refine ⟨x*b,?_,combine_ord ppk h1 c ?_ ?_⟩
    · rw [Nat.totient_mul c,Nat.primeFactors_mul (by omega) ap,card_union_of_disjoint c.disjoint_primeFactors,
        Nat.primeFactors_prime_pow hk.ne' hp,card_singleton,pow_add,pow_one,hx,hb]
      ring
    · rw [← mul_assoc]; exact dvd_mul_of_dvd_left d _
    · rw [mul_comm x,← mul_assoc]; exact dvd_mul_of_dvd_left d' _

lemma index_dvd (hn : 1 < n) (ho : Odd n) :
    2^n.primeFactors.card * r n ∣ 2*n.totient := by
  obtain ⟨b,h,d⟩ := crt_index n hn ho
  rw [h,mul_left_comm]
  exact mul_dvd_mul_left _ d


end YoungHarmonics

/-! Parseval on the difference of the two opposite orbits.
Each divisor gets its own allowance from a single sum of squares. -/
namespace YoungHarmonics
open Finset
open scoped ComplexConjugate Real
open ZMod (stdAddChar)
noncomputable section
variable {n : ℕ} [NeZero n]

def anti (a : ZMod n) : ℂ := freq a - freq (-a)
def level (a : ZMod n) := n.gcd a.val
def energy (n d : ℕ) [NeZero n] : ℝ :=
  ∑ a : ZMod n, if level a = d then ‖anti a‖^2 else 0

omit [NeZero n] in
theorem level_div (a : ZMod n) : level a ∣ n := Nat.gcd_dvd_left _ _
theorem level_pos (a : ZMod n) : 0 < level a :=
  Nat.pos_of_dvd_of_pos (level_div a) (NeZero.pos n)

omit [NeZero n] in
lemma level_step (a x : ZMod n) : level a ∣ level (a*x) := by
  apply Nat.dvd_gcd (level_div a)
  rw [ZMod.val_mul]
  exact (Nat.dvd_mod_iff (level_div a)).2 (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)

omit [NeZero n] in
lemma level_mul (a x : ZMod n) (hx : IsUnit x) : level (a*x) = level a := by
  obtain ⟨u,rfl⟩ := hx
  apply Nat.dvd_antisymm _ (level_step _ _)
  simpa only [mul_assoc,Units.mul_inv, mul_one] using level_step (a*(u : ZMod n)) (↑u⁻¹)

omit [NeZero n] in
lemma level_neg (a : ZMod n) : level (-a) = level a := by
  simpa only [mul_neg_one] using level_mul a (-1) isUnit_one.neg

lemma anti_neg (a : ZMod n) : anti (-a) = -anti a := by
  simp [anti]

lemma anti_mul (ho : Odd n) (a : ZMod n) {x : ZMod n} (hx : x ∈ H n) :
    anti (a*x) = anti a := by
  rw [anti,← neg_mul,same_freq ho _ hx,same_freq ho _ hx,anti]

lemma energy_nn (n d : ℕ) [NeZero n] : 0 ≤ energy n d :=
  sum_nonneg fun _ _ => by split <;> positivity

lemma square_nonneg (n : ℕ) [NeZero n] :
    0 ≤ ∑ a : ZMod n, ((freq a)^2).re := by
  have term (a : ZMod n) : (freq a)^2 =
      ∑ u ∈ H n, ∑ v ∈ H n, stdAddChar (a*(u+v)) := by
    rw [sq,freq,sum_mul]
    simp only [mul_sum, mul_add,AddChar.map_add_eq_mul]
  simp_rw [term, Complex.re_sum]
  rw [sum_comm]
  apply sum_nonneg
  intro u hu
  rw [sum_comm]
  apply sum_nonneg
  intro v hv
  rw [← Complex.re_sum,ortho]
  split <;> simp

lemma parse_anti (n : ℕ) [NeZero n] :
    ∑ a : ZMod n, ‖anti a‖^2 ≤ 2*(r n:ℝ)*n := by
  have term (a : ZMod n) :
      ‖anti a‖^2 = 2*‖freq a‖^2 - 2*((freq a)^2).re := by
    rw [anti,freq_neg,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
      Complex.normSq_apply,sq,Complex.mul_re]
    simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    ring
  simp_rw [term]
  rw [sum_sub_distrib,← mul_sum, ← mul_sum,parseval]
  linarith [square_nonneg n]

lemma total_energy (n : ℕ) [NeZero n] :
    ∑ d ∈ n.divisors, energy n d ≤ 2*(r n:ℝ)*n := by
  unfold energy
  rw [sum_comm]
  apply le_trans _ (parse_anti n)
  exact sum_le_sum fun a _ => by
    rw [sum_ite_eq_of_mem _ _ _ (Nat.mem_divisors.mpr ⟨level_div a,NeZero.ne n⟩)]

lemma energy_point (ho : Odd n) (k : ZMod n) :
    2*(r n:ℝ)*‖anti k‖^2 ≤ level k * energy n (level k) := by
  have portion (a : ZMod n) :
      (r n:ℝ)*‖anti a‖^2 = ∑ b : ZMod n,
          (((H n).filter fun x => a*x=b).card:ℝ)*‖anti b‖^2 := by
    calc
      _ = ∑ x ∈ H n, ‖anti (a*x)‖^2 := by
        rw [sum_congr rfl (g := fun _ => ‖anti a‖^2) (fun x hx => by rw [anti_mul ho a hx]),
          sum_const,nsmul_eq_mul,card_H]
      _ = _ := by
        rw [← sum_fiberwise (H n) (a * ·)]
        refine sum_congr rfl fun b _ => ?_
        rw [sum_congr rfl (g := fun _ => ‖anti b‖^2)
          (fun x hx => by rw [show a * x = b from (mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
  have dup : 2*(r n:ℝ)*‖anti k‖^2 = r n*‖anti k‖^2 + r n*‖anti (-k)‖^2 := by
    rw [anti_neg,norm_neg];ring
  rw [dup, portion, portion,← sum_add_distrib,energy,mul_sum]
  apply sum_le_sum
  intro b _
  by_cases hb : anti b = 0
  · simp [hb]
  have one (a : ZMod n) (ha : level a = level k)
      (hp : ((H n).filter fun x => a*x=b).Nonempty) :
      anti b = anti a ∧ level b = level k := by
    obtain ⟨x,hx⟩ := hp
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [← he,anti_mul ho _ hx,level_mul _ _ (unit_of_mem ho hx),ha]
    exact ⟨rfl,rfl⟩
  by_cases hs : ((H n).filter fun x => k*x=b).Nonempty
  · obtain ⟨hk,hl⟩ := one k rfl hs
    have hz : ¬ ((H n).filter fun x => (-k)*x=b).Nonempty := by
      intro h
      have e := (one (-k) (level_neg k) h).1
      rw [anti_neg,← hk] at e
      have hv : 2 * anti b = 0 := by rw [two_mul,← neg_eq_iff_add_eq_zero];exact e.symm
      exact hb ((mul_eq_zero.mp hv).resolve_left (by norm_num))
    rw [not_nonempty_iff_eq_empty.mp hz,card_empty,Nat.cast_zero,zero_mul,add_zero,if_pos hl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound_mult k b) (sq_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero,zero_mul,zero_add]
  by_cases ht : ((H n).filter fun x => (-k)*x=b).Nonempty
  · rw [if_pos (one (-k) (level_neg k) ht).2]
    have z : ((H n).filter fun x => (-k)*x=b).card ≤ level k :=
      (bound_mult (-k) b).trans_eq (level_neg k)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast z) (sq_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty,Nat.cast_zero,zero_mul]
  split <;> positivity

end
end YoungHarmonics

/-! Upper bound the sum of the individual harmonic coefficients by
a single Cauchy inequality. -/
namespace YoungHarmonics
open Finset
open scoped Real
noncomputable section

lemma phi_growth (a b : ℕ) : (a*b).totient ≤ a*b.totient := by
  induction a using Nat.recOnMul generalizing b with
  | zero => simp
  | one => simp
  | prime p hp =>
    by_cases h : p ∣ b
    · exact (Nat.totient_mul_of_prime_of_dvd hp h).le
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp h]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | mul u v hu hv =>
    rw [mul_assoc,mul_assoc]
    exact (hu _).trans (Nat.mul_le_mul_left u (hv b))

lemma divsum (n : ℕ) [NeZero n] :
    ∑ d ∈ n.divisors, (d:ℝ)⁻¹ ≤ (n:ℝ)/n.totient := by
  have ht := Nat.totient_pos.mpr (NeZero.pos n)
  rw [le_div_iff₀ (by positivity : (0:ℝ)<n.totient),sum_mul]
  calc
    _ ≤ ∑ d ∈ n.divisors, ((n/d).totient:ℝ) := by
      refine sum_le_sum fun d hd => ?_
      have dp := Nat.pos_of_mem_divisors hd
      rw [inv_mul_le_iff₀ (by positivity : (0:ℝ)<d)]
      have u := phi_growth d (n/d)
      rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at u
      exact_mod_cast u
    _ = _ := by
      exact_mod_cast (Nat.sum_div_divisors n Nat.totient).trans (Nat.sum_totient n)

variable {n : ℕ} [NeZero n]

def allowance (n d : ℕ) [NeZero n] : ℝ :=
  √(energy n d / (2*(r n:ℝ))) * √((d:ℝ)⁻¹)

lemma allowance_nn (n d : ℕ) [NeZero n] : 0 ≤ allowance n d := by
  unfold allowance
  positivity

lemma allowance_sum (hn : 1 < n) (ho : Odd n) :
    ∑ d ∈ n.divisors, allowance n d ≤ √(n:ℝ) * √((n:ℝ)/n.totient) := by
  have rp := ord_pos hn ho
  have hm : ∀ d, 0 ≤ energy n d / (2*(r n:ℝ)) :=
    fun d => div_nonneg (energy_nn n d) (by positivity)
  have hd : ∀ d : ℕ, 0 ≤ (d:ℝ)⁻¹ := fun d => by positivity
  unfold allowance
  refine (Real.sum_sqrt_mul_sqrt_le _ hm hd).trans ?_
  apply mul_le_mul _ (Real.sqrt_le_sqrt (divsum n)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← sum_div, div_le_iff₀ (by positivity : 0<2*(r n:ℝ)), mul_comm (n:ℝ)]
  exact total_energy n

lemma allowance_point (hn : 1<n) (ho : Odd n) (a : ZMod n) :
    ‖anti a‖ ≤ (level a:ℝ) * allowance n (level a) := by
  have rp := ord_pos hn ho
  have dp := level_pos a
  have hr : (0:ℝ)<2*(r n:ℝ) := by positivity
  have hd : (0:ℝ)<level a := by positivity
  apply le_of_sq_le_sq _ (mul_nonneg hd.le (allowance_nn _ _))
  unfold allowance
  rw [mul_pow,mul_pow,Real.sq_sqrt (div_nonneg (energy_nn _ _) hr.le),
    Real.sq_sqrt (by positivity : (0:ℝ)≤(level a:ℝ)⁻¹)]
  calc
    _ ≤ level a * energy n (level a) / (2*(r n:ℝ)) := by
      rw [le_div_iff₀ hr,mul_comm]
      exact energy_point ho a
    _ = _ := by field_simp

end
end YoungHarmonics

/-! Paired frequencies and the positive kernel obtained from two uniform shifts. -/
namespace YoungHarmonics
open Finset
open scoped ComplexConjugate
open ZMod (stdAddChar)
noncomputable section
variable {n m : ℕ} [NeZero n]

def lower (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  univ.filter fun a => a ≠ 0 ∧ 2*a.val<n

lemma halves {T : Type*} [AddCommMonoid T] (ho : Odd n) (f : ZMod n → T) :
    ∑ a, f a = f 0 + ∑ a ∈ lower n, (f a+f (-a)) := by
  let g (a : ZMod n) := if a ≠ 0 ∧ 2*a.val<n then f (-a) else 0
  have h (a : ZMod n) : f a =
      (if a=0 then f 0 else 0) + ((if a ≠ 0 ∧ 2*a.val<n then f a else 0) + g (-a)) := by
    by_cases e : a=0
    · subst a;simp [g]
    have lt := a.val_lt
    have odd := Nat.odd_iff.mp ho
    simp only [g,neg_ne_zero,neg_neg,ZMod.neg_val,if_neg e]
    by_cases small : 2*a.val<n
    · have b : ¬ 2*(n-a.val)<n := by omega
      simp [small,b,e]
    · have b : 2*(n-a.val)<n := by omega
      simp [small,b,e]
  calc
    _ = ∑ a : ZMod n, ((if a=0 then f 0 else 0) +
        ((if a ≠ 0 ∧ 2*a.val<n then f a else 0) + g (-a))) := sum_congr rfl fun a _ => h a
    _ = _ := by
      have eq : ∑ a : ZMod n, g (-a) = ∑ a, g a := Equiv.sum_comp (Equiv.neg _) g
      rw [sum_add_distrib,sum_add_distrib,eq,sum_ite_eq',if_pos (mem_univ _)]
      unfold lower g
      rw [sum_add_distrib,sum_filter,sum_filter]

def boxwt (m : ℕ) (a : ZMod n) : ℝ :=
  ‖∑ i ∈ range m, stdAddChar (a*(i:ZMod n))‖^2

lemma box_nn (m : ℕ) (a : ZMod n) : 0 ≤ boxwt m a := sq_nonneg _

lemma box_le (m : ℕ) (a : ZMod n) : boxwt m a ≤ (m:ℝ)^2 := by
  unfold boxwt
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  simp [ZMod.stdAddChar_apply,Circle.norm_coe]

lemma box_neg (m : ℕ) (a : ZMod n) : boxwt m (-a) = boxwt m a := by
  simp only [boxwt,neg_mul,AddChar.map_neg_eq_conj,← map_sum,Complex.norm_conj]

lemma box_terms (m : ℕ) (a : ZMod n) :
    (boxwt m a : ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m, stdAddChar (a*((j:ZMod n)-(i:ZMod n))) := by
  rw [boxwt,Complex.sq_norm,← Complex.mul_conj]
  simp only [map_sum,Finset.sum_mul,Finset.mul_sum,← AddChar.map_neg_eq_conj,
    ← AddChar.map_add_eq_mul,sub_eq_add_neg,mul_add,mul_neg]

lemma box_mass (hm : m ≤ n) : ∑ a : ZMod n, boxwt m a = (n:ℝ)*m := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [box_terms]
  rw [sum_comm]
  calc
    _ = ∑ _i ∈ range m, (n:ℂ) := by
      refine sum_congr rfl fun i hi => ?_
      rw [sum_comm]
      have aux (j : ℕ) (hj : j ∈ range m) :
          (∑ a : ZMod n, stdAddChar (a*((j:ZMod n)-(i:ZMod n)))) =
            (if j=i then (n:ℂ) else 0) := by
        have iff' : (j:ZMod n)=(i:ZMod n) ↔ j=i := by
          constructor
          · intro e
            have h := congrArg ZMod.val e
            rwa [ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le hm),
              ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hm)] at h
          · rintro rfl;rfl
        simp only [ortho,sub_eq_zero,iff']
      rw [sum_congr rfl aux,sum_ite_eq',if_pos hi]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul];push_cast; ring

lemma box_low (ho : Odd n) (hm : m ≤ n) (hn : n ≤ 4*m^2) :
    ∑ a ∈ lower n, boxwt m a ≤ ((2*m:ℕ):ℝ)*m^2 := by
  have h := (box_mass hm).symm.trans (halves ho (boxwt m))
  simp_rw [box_neg,← two_mul] at h
  rw [← mul_sum] at h
  have le : (n:ℝ) ≤ 4*m^2 := by exact_mod_cast hn
  push_cast
  nlinarith [box_nn m (0:ZMod n),mul_le_mul_of_nonneg_right le (Nat.cast_nonneg (α:=ℝ) m)]

end
end YoungHarmonics

/-! Fill the first K positions in decreasing order of the harmonic weights. -/
namespace YoungHarmonics
open Finset
variable {ι : Type*}

lemma harmonic_budget {K : ℕ} (hk : 0<K) (s : Finset ι) (j : ι → ℕ)
    (hj : ∀ a ∈ s, 0<j a) (hin : Set.InjOn j ↑s)
    (w : ι → ℝ) (W : ℝ) (hw : 0 ≤ W)
    (hn : ∀ a ∈ s, 0 ≤ w a) (hu : ∀ a ∈ s, w a ≤ W)
    (hm : ∑ a ∈ s, w a ≤ K*W) :
    ∑ a ∈ s, w a / (j a:ℝ) ≤ W*(harmonic K:ℝ) := by
  classical
  let c := (K:ℝ)⁻¹
  let g (i : ℕ) := (i:ℝ)⁻¹-c
  have hc : 0≤c := by unfold c; positivity
  have ge (i : ℕ) (hi : i ∈ Icc 1 K) : 0 ≤ g i := by
    rw [mem_Icc] at hi
    unfold g c
    exact sub_nonneg.mpr (inv_anti₀
      (by exact_mod_cast (show 0 < i from hi.1) : (0:ℝ) < i) (by exact_mod_cast hi.2))
  have term (a : ι) (ha : a ∈ s) :
      w a/(j a:ℝ) ≤ w a*c + W*(if j a≤K then g (j a) else 0) := by
    have h : (0:ℝ) < j a := by exact_mod_cast hj a ha
    rw [div_eq_mul_inv]
    split
    · rename_i hle
      have h1 := mul_le_mul_of_nonneg_right (hu a ha) (ge (j a) (mem_Icc.mpr ⟨hj a ha,hle⟩))
      unfold g at *
      linarith
    · rename_i hle
      rw [mul_zero,add_zero]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity : (0:ℝ)<K) (by exact_mod_cast (lt_of_not_ge hle).le))
        (hn a ha)
  have saved :
      (∑ a ∈ s, if j a≤K then g (j a) else 0) ≤ ∑ i ∈ Icc 1 K, g i := by
    rw [← sum_filter]
    have hsub : (s.filter (fun a => j a ≤ K)).image j ⊆ Icc 1 K := by
      intro i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨hj a (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => ge i hi))
    exact (sum_image (hin.mono (show (↑(s.filter (fun a => j a ≤ K)) : Set ι) ⊆ ↑s from
        fun a ha => (mem_filter.mp ha).1))).symm
  have evalg : (∑ i ∈ Icc 1 K, g i) = (harmonic K:ℝ)-(K:ℝ)*c := by
    unfold g
    rw [sum_sub_distrib,sum_const,Nat.card_Icc,show K+1-1=K by omega,nsmul_eq_mul]
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  refine (sum_le_sum term).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  rw [evalg] at saved
  linarith [mul_le_mul_of_nonneg_right hm hc,mul_le_mul_of_nonneg_left saved hw]

end YoungHarmonics

/-! The charge for one common divisor is proportional to its own energy. -/
namespace YoungHarmonics
open Finset
open scoped Real
noncomputable section
variable {n m : ℕ} [NeZero n]

lemma harmonic_level (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hu : m ≤ n)
    (hv : n ≤ 4*m^2) (d : ℕ) (hd : d ∈ n.divisors) :
    ∑ a ∈ lower n with level a = d, ‖anti a‖ * boxwt m a / a.val ≤
      allowance n d * ((m:ℝ)^2 * (harmonic (2*m):ℝ)) := by
  let S := (lower n).filter (fun a => level a = d)
  let j (a : ZMod n) := a.val / d
  have dp := Nat.pos_of_mem_divisors hd
  have fact (a : ZMod n) (ha : a ∈ S) : d*j a = a.val := by
    apply Nat.mul_div_cancel'
    rw [← (mem_filter.mp ha).2]
    exact Nat.gcd_dvd_right _ _
  have hj (a : ZMod n) (ha : a ∈ S) : 0 < j a := by
    by_contra! hh
    have h0 : a.val=0 := by rw [← fact a ha,show j a=0 by omega,mul_zero]
    exact (mem_filter.mp (mem_filter.mp ha).1).2.1 ((ZMod.val_eq_zero a).mp h0)
  have inj : Set.InjOn j ↑S := by
    intro a ha b hb eq
    apply ZMod.val_injective
    rw [← fact a ha,← fact b hb,eq]
  have mass : ∑ a ∈ S, boxwt m a ≤ ((2*m:ℕ):ℝ)*m^2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => box_nn m a)).trans
      (box_low ho hu hv)
  have cap := harmonic_budget (by omega : 0 < 2*m) S j hj inj (boxwt m) ((m:ℝ)^2)
    (sq_nonneg _) (fun a _ => box_nn _ a) (fun a _ => box_le _ a) mass
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cap (allowance_nn _ _))
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  have h := allowance_point hn ho a
  rw [(mem_filter.mp ha).2] at h
  have dj : (0:ℝ) < d := by positivity
  have jj : (0:ℝ) < j a := by exact_mod_cast hj a ha
  calc
    _ ≤ d * allowance n d * boxwt m a / a.val :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (box_nn _ _)) (by positivity)
    _ = _ := by
      rw [show (a.val:ℝ)=(d:ℝ)*j a by exact_mod_cast (fact a ha).symm]
      field_simp

lemma low_bound (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hu : m ≤ n)
    (hv : n ≤ 4*m^2) :
    ∑ a ∈ lower n, ‖anti a‖ * boxwt m a / a.val ≤
      (m:ℝ)^2 * (harmonic (2*m):ℝ) * √(n:ℝ) * √((n:ℝ)/n.totient) := by
  have maps : ∀ a ∈ lower n, level a ∈ n.divisors :=
    fun a _ => Nat.mem_divisors.mpr ⟨level_div a,NeZero.ne n⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine (sum_le_sum (harmonic_level hn ho hm hu hv)).trans ?_
  rw [← sum_mul]
  have hnc : (0:ℝ) ≤ (harmonic (2*m):ℝ) := by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    exact sum_nonneg fun _ _ => by positivity
  exact (mul_le_mul_of_nonneg_right (allowance_sum hn ho) (by positivity)).trans_eq (by ring)

end
end YoungHarmonics

/-! Translating the two orbits by the same amount loses at most one wrap
per crossed residue. A difference of two uniform shifts costs L/3. -/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
noncomputable section
variable {n : ℕ} [NeZero n]

def walk (z : ZMod n) : ℝ :=
  (∑ h ∈ H n, ((h+z).val:ℝ)) - ∑ h ∈ H n, ((-h+z).val:ℝ)

lemma walk_zero (hn : 1 < n) (ho : Odd n) :
    walk (0 : ZMod n) = (n:ℝ)*(2*cyc n-(r n:ℝ)) := by
  have : Fact (1<n) := ⟨hn⟩
  have e : (∑ h ∈ H n, (h.val:ℝ)) = (cyc n:ℝ)*n := by
    exact_mod_cast val_sum hn ho
  have f : (∑ h ∈ H n, ((-h).val:ℝ)) = ∑ h ∈ H n, ((n:ℝ)-h.val) := by
    refine sum_congr rfl fun h hh => ?_
    have ne := (unit_of_mem ho hh).ne_zero
    rw [ZMod.neg_val,if_neg ne,Nat.cast_sub (ZMod.val_lt h).le]
  unfold walk
  simp only [add_zero]
  rw [f,sum_sub_distrib,e,sum_const,card_H,nsmul_eq_mul]
  ring

lemma drift (f : ZMod n → ZMod n) (inj : Function.Injective f) (a : ZMod n) :
    ∃ c : ℕ, c ≤ a.val ∧
      (∑ h ∈ H n, ((f h+a).val:ℝ)) =
      (∑ h ∈ H n, ((f h).val:ℝ)) + (r n:ℝ)*a.val - (n:ℝ)*c := by
  let U := (H n).filter (fun h => n ≤ (f h).val+a.val)
  refine ⟨U.card,?_,?_⟩
  · apply le_trans _ (card_range a.val).le
    apply card_le_card_of_injOn (fun h => (f h+a).val)
    · intro h hh
      have e := ZMod.val_add_val_of_le (a:=f h) (b:=a) (mem_filter.mp hh).2
      have t := (f h).val_lt
      rw [mem_coe,mem_range]
      change (f h+a).val < a.val
      omega
    · intro h _ k _ eq
      exact inj (add_right_cancel (ZMod.val_injective n eq))
  · have eq (h : ZMod n) : ((f h+a).val:ℝ) =
        (f h).val+(a.val:ℝ)-(if n ≤ (f h).val+a.val then (n:ℝ) else 0) := by
      split
      · rename_i he
        rw [ZMod.val_add_of_le he,Nat.cast_sub he,Nat.cast_add]
      · rename_i he
        rw [ZMod.val_add_of_lt (lt_of_not_ge he),Nat.cast_add,sub_zero]
    simp_rw [eq]
    rw [sum_sub_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,
        nsmul_eq_mul,nsmul_eq_mul,card_H]
    unfold U
    ring

lemma shift_bound (z a : ZMod n) :
    |walk (z+a)-walk z| ≤ (n:ℝ)*a.val := by
  obtain ⟨c,hc,ec⟩ := drift (fun h => h+z) (fun _ _ he => add_right_cancel he) a
  obtain ⟨d,hd,ed⟩ := drift (fun h => -h+z)
    (fun _ _ he => neg_injective (add_right_cancel he)) a
  have c1 : (n:ℝ)*c ≤ n*(a.val:ℝ) := by gcongr
  have d1 : (n:ℝ)*d ≤ n*(a.val:ℝ) := by gcongr
  unfold walk
  simp only [← add_assoc,ec,ed]
  rw [abs_le]
  constructor <;> linarith [show 0 ≤ (n:ℝ)*c by positivity,show 0 ≤ (n:ℝ)*d by positivity]


lemma compare_shift (i j : ℕ) :
    |walk ((i : ZMod n)-(j:ZMod n)) - walk (0:ZMod n)| ≤ (n:ℝ)*|(i:ℝ)-j| := by
  rcases le_total j i with h|h
  · have e := shift_bound (0 : ZMod n) (↑(i-j))
    rw [zero_add,ZMod.val_natCast,Nat.cast_sub h] at e
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (j:ℝ) ≤ i))]
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Nat.cast_sub h]
    exact_mod_cast Nat.mod_le (i-j) n
  · have e := shift_bound ((i : ZMod n)-(j:ZMod n)) (↑(j-i))
    rw [ZMod.val_natCast,Nat.cast_sub h,sub_add_sub_cancel,sub_self,abs_sub_comm] at e
    rw [abs_sub_comm (i:ℝ),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (i:ℝ) ≤ j))]
    refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Nat.cast_sub h]
    exact_mod_cast Nat.mod_le (j-i) n

lemma edge (m : ℕ) :
    2 * (∑ j ∈ range m, |(m:ℝ)-j|) = m*((m:ℝ)+1) := by
  have eq : (∑ j ∈ range m, |(m:ℝ)-j|) = ∑ j ∈ range m, ((m:ℝ)-j) :=
    sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.mpr
      (by exact_mod_cast (mem_range.mp hj).le))
  rw [eq,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  by_cases h : m=0
  · subst m;simp
  have t : (∑ j ∈ range m, (j:ℝ))*2 = (m:ℝ)*(m-1) := by
    have eq' := congrArg (fun x : ℕ => (x:ℝ)) (sum_range_id_mul_two m)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_sum] at eq'
    norm_num at eq'
    exact eq'
  linarith

theorem spread (m : ℕ) :
    3 * (∑ i ∈ range m, ∑ j ∈ range m, |(i:ℝ)-j|) = (m:ℝ)^3 - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    simp_rw [sum_range_succ]
    rw [sum_add_distrib,sub_self (m:ℝ),abs_zero,add_zero]
    have eq : (∑ i ∈ range m, |(i:ℝ)-m|) = ∑ i ∈ range m, |(m:ℝ)-i| :=
      sum_congr rfl fun _ _ => abs_sub_comm _ _
    rw [eq,Nat.cast_succ]
    linarith [edge m]

def combined (n m : ℕ) [NeZero n] : ℝ :=
  ∑ i ∈ range m, ∑ j ∈ range m, walk ((i:ZMod n)-(j:ZMod n))

theorem walk_compare (n m : ℕ) [NeZero n] :
    |combined n m - (m:ℝ)^2 * walk (0:ZMod n)| ≤ (n:ℝ)*m^3/3 := by
  have e : (m:ℝ)^2 * walk (0:ZMod n) =
      ∑ _i ∈ range m, ∑ _j ∈ range m, walk (0:ZMod n) := by
    rw [sum_const,card_range,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul]
    ring
  unfold combined
  rw [e,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range m, ∑ j ∈ range m, (n:ℝ)*|(i:ℝ)-j| := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => compare_shift (n:=n) i j)
    _ ≤ _ := by
      simp_rw [← mul_sum]
      nlinarith [congrArg (fun x : ℝ => n*x) (spread m), show 0 ≤ (n:ℝ)*m by positivity]

end
end YoungHarmonics

/-! Fourier inversion for the two translated orbits, with opposite
frequencies paired before taking absolute values. -/
namespace YoungHarmonics
open Finset
open ZMod (stdAddChar)
noncomputable section
variable {n : ℕ} [NeZero n]

lemma see_one (b : ZMod n) :
    ∑ a : ZMod n, saw a * stdAddChar (-(a*b)) = (b.val:ℂ)*n := by
  have eq (a : ZMod n) : saw a * stdAddChar (-(a*b)) =
      ∑ x : ZMod n, (x.val:ℂ)*stdAddChar (a*(x-b)) := by
    rw [saw,sum_mul]
    simp only [mul_assoc,← AddChar.map_add_eq_mul,sub_eq_add_neg,mul_add,mul_neg]
  simp_rw [eq]
  rw [sum_comm]
  simp only [← mul_sum,ortho,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]

lemma see_set (z : ZMod n) (f : ZMod n → ZMod n) :
    ∑ a : ZMod n, saw a * (∑ h ∈ H n, stdAddChar (-(a*(f h+z)))) =
      (∑ h ∈ H n, ((f h+z).val:ℂ))*n := by
  simp_rw [mul_sum]
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun h _ => see_one _

lemma see_walk (z : ZMod n) :
    ∑ a : ZMod n, saw a * anti (-a)*stdAddChar (a*(-z)) = (walk z:ℂ)*n := by
  have eq (a : ZMod n) : saw a * anti (-a)*stdAddChar (a*(-z)) =
      saw a*(∑ h ∈ H n, stdAddChar (-(a*(h+z)))) -
      saw a*(∑ h ∈ H n, stdAddChar (-(a*(-h+z)))) := by
    rw [anti,neg_neg,mul_assoc,sub_mul,mul_sub]
    simp only [freq,sum_mul,← AddChar.map_add_eq_mul,neg_mul,mul_add,mul_neg,
      neg_add,neg_neg]
  simp_rw [eq]
  rw [sum_sub_distrib,see_set z (fun h => h),see_set z (fun h => -h)]
  simp only [walk,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_natCast,sub_mul]

lemma see_combined (n m : ℕ) [NeZero n] :
    ∑ a : ZMod n, saw a * anti (-a)*(boxwt m a:ℂ) = (combined n m:ℂ)*n := by
  have eq (a : ZMod n) : saw a * anti (-a)*(boxwt m a:ℂ) =
      ∑ i ∈ range m, ∑ j ∈ range m,
        saw a * anti (-a)*stdAddChar (a*(-((i:ZMod n)-(j:ZMod n)))) := by
    simp only [box_terms,mul_sum,neg_sub]
  simp_rw [eq]
  unfold combined
  simp only [Complex.ofReal_sum]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun j _ => see_walk _

lemma see_paired (ho : Odd n) (m : ℕ) :
    ∑ a ∈ lower n, (saw a - saw (-a)) * anti (-a)*(boxwt m a:ℂ)
      = (combined n m:ℂ)*n := by
  rw [← see_combined,halves ho]
  have e : anti (0:ZMod n) = 0 := by simp [anti]
  rw [neg_zero,e,mul_zero,zero_mul,zero_add]
  refine sum_congr rfl fun a _ => ?_
  rw [neg_neg,box_neg,anti_neg]
  ring

end
end YoungHarmonics

/-! Pairing the two frequencies gives a cotangent with the right constant. -/
namespace YoungHarmonics
open Finset
open scoped Real
open ZMod (stdAddChar)
variable {n : ℕ} [NeZero n]

lemma trig_ratio (x : ℝ) (hx : 0 < x) (ht : x < π/2) :
    x*‖Complex.exp (2*(x:ℂ)*Complex.I) + 1‖ ≤
      ‖Complex.exp (2*(x:ℂ)*Complex.I) - 1‖ := by
  have add : (Complex.exp (2*(x:ℂ)*Complex.I)+1)*Complex.exp ((↑(-x):ℂ)*Complex.I)
      = 2 * (Real.cos x:ℂ) := by
    rw [add_mul,← Complex.exp_add,one_mul,Complex.ofReal_neg,
      show 2*(x:ℂ)*Complex.I + -(x:ℂ)*Complex.I = x*Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
    ring
  have sub : (Complex.exp (2*(x:ℂ)*Complex.I)-1)*Complex.exp ((↑(-x):ℂ)*Complex.I)
      = 2 * (Real.sin x:ℂ)*Complex.I := by
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_neg,
      show 2*(x:ℂ)*Complex.I + -(x:ℂ)*Complex.I = x*Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  have hc := Real.cos_pos_of_mem_Ioo (x:=x) ⟨by linarith [Real.pi_pos],ht⟩
  have v := Real.lt_tan hx ht
  rw [Real.tan_eq_sin_div_cos,lt_div_iff₀ hc] at v
  have ea := congrArg norm add
  have es := congrArg norm sub
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hc] at ea
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_real,Real.norm_eq_abs] at es
  rw [ea,es,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (v.le.trans (le_abs_self _)) (norm_nonneg _)

lemma cotangent (hn : 1<n) (a : ZMod n) (ha : a ≠ 0) (hl : 2*a.val<n) :
    ‖saw a-saw (-a)‖*(π*a.val) ≤ (n:ℝ)^2 := by
  have av : 0<a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)
  have pn : (0:ℝ)<n := by positivity
  have aux : (stdAddChar a-1)*(saw a-saw (-a)) = (n:ℂ)*(stdAddChar a+1) := by
    have e : stdAddChar a * stdAddChar (-a) = 1 := by
      rw [← AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
    linear_combination derivative hn a ha +
      stdAddChar a * derivative hn (-a) (neg_ne_zero.mpr ha) - saw (-a)*e
  have hlt : π*a.val/n < π/2 := by
    have v : 2*(a.val:ℝ) < n := by exact_mod_cast hl
    rw [div_lt_iff₀ pn]
    nlinarith [mul_lt_mul_of_pos_left v Real.pi_pos]
  have hr : π*a.val/(n:ℝ)*‖stdAddChar a+1‖ ≤ ‖stdAddChar a-1‖ := by
    have g := trig_ratio _ (by positivity) hlt
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    push_cast at g
    convert g using 4 <;> ring_nf
  have h0 : 0 < ‖stdAddChar a-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rw [← (stdAddChar (N:=n)).map_zero_eq_one]
    exact fun h => ha (ZMod.injective_stdAddChar h)))
  have e := congrArg norm aux
  rw [norm_mul,norm_mul,Complex.norm_natCast] at e
  apply le_of_mul_le_mul_left _ h0
  rw [← mul_assoc,e]
  rw [div_mul_eq_mul_div,div_le_iff₀ pn] at hr
  nlinarith [mul_le_mul_of_nonneg_left hr pn.le]

end YoungHarmonics

/-! A uniform two-sided estimate via translations and paired frequencies. -/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
open scoped Real
noncomputable section
variable {n m : ℕ} [NeZero n]

lemma combined_bound (hn : 1 < n) (ho : Odd n) (hm : 0 < m) (hu : m ≤ n)
    (hv : n ≤ 4*m^2) :
    |combined n m| ≤ (n:ℝ)*m^2*((harmonic (2*m):ℝ)*√(n:ℝ)*√((n:ℝ)/n.totient)/π) := by
  have np : 0 < (n:ℝ) := by positivity
  have term (a : ZMod n) (ha : a ∈ lower n) :
      ‖(saw a - saw (-a)) * anti (-a)*(boxwt m a:ℂ)‖ ≤
        (n:ℝ)^2/π * (‖anti a‖ * boxwt m a / a.val) := by
    obtain ⟨ne,hl⟩ := (mem_filter.mp ha).2
    have pv : 0 < a.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ne)
    have cap := (le_div_iff₀ (by positivity : 0 < π*a.val)).mpr (cotangent hn a ne hl)
    rw [norm_mul,norm_mul,anti_neg,norm_neg,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (box_nn _ _)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cap (norm_nonneg _))
      (box_nn _ _)).trans_eq ?_
    field_simp
  apply le_of_mul_le_mul_right _ np
  calc
    _ = ‖∑ a ∈ lower n, (saw a - saw (-a)) * anti (-a)*(boxwt m a:ℂ)‖ := by
      rw [see_paired ho m,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_natCast]
    _ ≤ _ := by
      refine (norm_sum_le _ _).trans ((sum_le_sum term).trans ?_)
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (low_bound hn ho hm hu hv)
        (by positivity : 0≤(n:ℝ)^2/π)).trans_eq (by ring)

theorem two_sided (hn : 1 < n) (ho : Odd n) (m : ℕ) (hm : 0 < m) (hu : m ≤ n)
    (hv : n ≤ 4*m^2) :
    |2*(cyc n:ℝ)-r n| ≤ m/3 + (harmonic (2*m):ℝ)*√(n:ℝ)*√((n:ℝ)/n.totient)/π := by
  have e := walk_compare n m
  have b := combined_bound hn ho hm hu hv
  have h := abs_sub_le (0:ℝ) (combined n m) ((m:ℝ)^2 * walk (0:ZMod n))
  rw [zero_sub,abs_neg,zero_sub,abs_neg,walk_zero hn ho,abs_mul,abs_mul,abs_of_nonneg
    (sq_nonneg _),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n)] at h
  rw [walk_zero hn ho] at e
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*m^2 by positivity)
  linarith only [e,b,h]

end
end YoungHarmonics

/-! Constants for the smoothed two-orbit estimate, with no finite real approximations. -/
namespace YoungHarmonics
open scoped Real
noncomputable section

lemma log_seven : Real.log 7 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 7)]
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_one_gt_d9]

lemma scale_choice {n : ℕ} (hn : 131072 < n) :
    ∃ y : ℝ, 7.1 < y ∧ 50 < y^2 ∧ y^6 = n := by
  let y := (n:ℝ)^(((6:ℕ):ℝ)⁻¹)
  have eq : y^6 = (n:ℝ) := Real.rpow_inv_natCast_pow (by positivity) (by decide)
  have hy : 7.1 < y := by
    by_contra! h
    have h0 : 0≤y := by unfold y;positivity
    have a := pow_le_pow_left₀ h0 h 6
    rw [eq] at a
    linarith [show (131072:ℝ) < n by exact_mod_cast hn]
  exact ⟨y,hy,by nlinarith,eq⟩

lemma half_width {n : ℕ} {y : ℝ} (hy : 7.1 < y) (he : y^6=n) :
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ n ≤ 4*m^2 ∧ 2*(m:ℝ) ≤ 1.01*y^3 := by
  let m := ⌊y^3/2⌋₊+1
  have py : 0 < y := by linarith
  have p3 : 343 < y^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤7.1) hy.le 3
    linarith
  have hm : 0 < m := Nat.succ_pos _
  have lt : y^3/2<(m:ℝ) := by simpa [m] using Nat.lt_floor_add_one (y^3/2)
  have le : (m:ℝ) ≤ y^3/2+1 := by
    unfold m
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have mm : (m:ℝ) ≤ n := by nlinarith [sq_nonneg (y^3-1)]
  have sq : (n:ℝ) ≤ 4*(m:ℝ)^2 := by nlinarith [mul_lt_mul_of_pos_right lt (show 0 < y^3/2 by positivity),mul_lt_mul_of_pos_left lt (show 0 < (m:ℝ) by positivity)]
  exact ⟨m,hm,by exact_mod_cast mm,by exact_mod_cast sq,by linarith⟩

lemma harmonic_width {m : ℕ} {y : ℝ} (hy : 7.1 < y) (hm : 0 < m)
    (h : 2*(m:ℝ) ≤ 1.01*y^3) : (harmonic (2*m):ℝ) ≤ y := by
  have py : 0 < y := by linarith
  have p3 : 0 < y/7 := by positivity
  have h7 := Real.log_le_sub_one_of_pos p3
  rw [Real.log_div py.ne' (by norm_num)] at h7
  apply (harmonic_le_one_add_log _).trans
  push_cast
  have hv := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num : (1.01:ℝ)≠0) (by positivity),Real.log_pow] at hv
  push_cast at hv
  linarith [log_seven,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1.01)]

lemma scaled_estimate {n : ℕ} {E : ℝ} (hn : 131072 < n)
    (bound : ∀ m : ℕ, 0 < m → m≤n → n≤4*m^2 →
      |E| ≤ m/3 + (harmonic (2*m):ℝ) * √(n:ℝ)*√((n:ℝ)/n.totient)/π)
    {y : ℝ} (hy : 7.1 < y) (he : y^6=n) :
    |E| < y^4*(0.025 + 0.32*√((n:ℝ)/n.totient)) := by
  obtain ⟨m,hm,hu,hv,hw⟩ := half_width hy he
  have py : 0 < y := by linarith
  have r : √(n:ℝ) = y^3 := by
    rw [←he,show y^6=(y^3)^2 by ring,Real.sqrt_sq (by positivity)]
  have hcut : (m:ℝ)/3 < 0.025*y^4 := by
    nlinarith [mul_lt_mul_of_pos_right hy (by positivity : 0 < y^3)]
  refine (bound m hm hu hv).trans_lt ?_
  rw [r]
  have htail : (harmonic (2*m):ℝ) * y^3*√((n:ℝ)/n.totient)/π ≤
      0.32*y^4*√((n:ℝ)/n.totient) := by
    have h := harmonic_width hy hm hw
    rw [div_le_iff₀ Real.pi_pos]
    have e : (harmonic (2*m):ℝ) ≤ 0.32*y*π := by
      nlinarith [mul_lt_mul_of_pos_left Real.pi_gt_d2 py]
    have t := mul_le_mul_of_nonneg_right e (by positivity : 0≤y^3*√((n:ℝ)/n.totient))
    linarith only [t]
  linarith only [hcut,htail]

lemma weak_estimate {n : ℕ} {E y : ℝ} (hn : 131072 < n)
    (hy : 7.1 < y) (h2 : 50 < y^2) (he : y^6=n)
    (h : |E| < y^4*(0.025 + 0.32*√((n:ℝ)/n.totient)))
    (ratio : 400*n ≤ 847*n.totient) : 100*|E| < (n:ℝ) := by
  have p : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have b : √((n:ℝ)/n.totient) ≤ 1.47 := by
    rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity : (0:ℝ) < n.totient)]
    constructor <;> linarith [show 400*(n:ℝ) ≤ 847*n.totient by exact_mod_cast ratio]
  have t := mul_le_mul_of_nonneg_left b (by positivity : 0≤y^4)
  have py : 0 < y := by linarith
  linarith only [h,t,he,mul_lt_mul_of_pos_right h2 (by positivity : 0 < y^4),
    show 0 < y^4 by positivity]

lemma strong_estimate {n : ℕ} {E y : ℝ} (hn : 131072 < n)
    (hy : 7.1 < y) (h2 : 50 < y^2) (_he : y^6=n)
    (h : |E| < y^4*(0.025 + 0.32*√((n:ℝ)/n.totient)))
    (ratio : 9*n ≤ 10*n.totient) : 8*|E| < 3*y^4-3*y^2 := by
  have p : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have b : √((n:ℝ)/n.totient) ≤ 1.055 := by
    rw [Real.sqrt_le_iff,div_le_iff₀ (by positivity : (0:ℝ) < n.totient)]
    constructor <;> linarith [show 9*(n:ℝ) ≤ 10*n.totient by exact_mod_cast ratio]
  have t := mul_le_mul_of_nonneg_left b (by positivity : 0≤y^4)
  linarith only [h,t,mul_lt_mul_of_pos_right h2 (by linarith : 0 < y^2),h2]

end
end YoungHarmonics

/-! A lower bound for the deficit of the totient, using three independent primes. -/
namespace YoungHarmonics
open Finset

lemma three_real (u v w : ℝ) (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) :
    27*u*v*w ≤ (u+v+w)^3 := by
  have e (a b c : ℝ) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) :
      0 ≤ (a-b)^2*(a+b+7*c) := by positivity
  linarith only [e u v w hu hv hw,e v w u hv hw hu,e w u v hw hu hv]

lemma thirds_real {p q z y : ℝ} (hp : 1 < p) (hq : 1 < q) (hz : 1 < z)
    (hy : 7.1 < y) (h : p*q*z ≤ y^6) :
    (1-p⁻¹)*(1-q⁻¹)*(1-z⁻¹) ≤ (1-(y^2)⁻¹)^3 := by
  have pp : 0 < p := by linarith
  have qp : 0 < q := by linarith
  have zp : 0 < z := by linarith
  have yp : 0 < y := by linarith
  have a := three_real p⁻¹ q⁻¹ z⁻¹ (by positivity) (by positivity) (by positivity)
  have l : 3*(y^2)⁻¹ ≤ p⁻¹+q⁻¹+z⁻¹ := by
    have u : (3*(y^2)⁻¹)^3 ≤ 27*p⁻¹*q⁻¹*z⁻¹ := by
      field_simp
      nlinarith only [h]
    by_contra! b
    exact (pow_lt_pow_left₀ b (by positivity) (by decide : 3 ≠ 0)).not_ge (u.trans a)
  have nn {x : ℝ} (hx : 1 < x) : 0≤1-x⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ hx.le)
  have b := three_real _ _ _ (nn hp) (nn hq) (nn hz)
  have v : ((1-p⁻¹)+(1-q⁻¹)+(1-z⁻¹))^3 ≤ (3*(1-(y^2)⁻¹))^3 :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (nn hp) (nn hq)) (nn hz)) (by linarith only [l]) _
  linarith only [b,v]

lemma three_deficit {n : ℕ} {y : ℝ} (hc : 2<n.primeFactors.card)
    (hy : 7.1 < y) (he : y^6=n) :
    3*y^4-3*y^2 ≤ (n:ℝ)-1-n.totient := by
  obtain ⟨p,q,z,ap,aq,az,pq,pz,qz⟩ := two_lt_card_iff.mp hc
  have pp := Nat.prime_of_mem_primeFactors ap
  have qp := Nat.prime_of_mem_primeFactors aq
  have zp := Nat.prime_of_mem_primeFactors az
  have cpq := (Nat.coprime_primes pp qp).mpr pq
  have cpz := (Nat.coprime_primes pp zp).mpr pz
  have cqz := (Nat.coprime_primes qp zp).mpr qz
  have c := cpz.mul_left cqz
  have d : p*q*z ∣ n := c.mul_dvd_of_dvd_of_dvd
    (cpq.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors ap)
      (Nat.dvd_of_mem_primeFactors aq)) (Nat.dvd_of_mem_primeFactors az)
  have hp : 1 < (p:ℝ) := by exact_mod_cast pp.one_lt
  have hq : 1 < (q:ℝ) := by exact_mod_cast qp.one_lt
  have hz : 1 < (z:ℝ) := by exact_mod_cast zp.one_lt
  have yp : 0 < y := by linarith
  have np : 0 < n := by exact_mod_cast (show (0:ℝ)<n by rw [←he];positivity)
  have h : (p:ℝ)*q*z ≤ y^6 := by
    rw [he];exact_mod_cast Nat.le_of_dvd np d
  have rhs := mul_le_mul_of_nonneg_left (thirds_real hp hq hz hy h) (by positivity : 0≤y^6)
  have upper : y^6*(1-(y^2)⁻¹)^3 = y^6-3*y^4+3*y^2-1 := by field_simp;ring
  rw [upper,he] at rhs
  obtain ⟨u,hu⟩ := d
  have v := phi_growth u (p*q*z)
  rw [mul_comm u,← hu,Nat.totient_mul c,Nat.totient_mul cpq,Nat.totient_prime pp,
    Nat.totient_prime qp,Nat.totient_prime zp] at v
  have lo : (n.totient:ℝ) ≤ (u:ℝ)*(((p:ℝ)-1)*(q-1)*(z-1)) := by
    have b := (Nat.cast_le (α:=ℝ)).mpr v
    simp only [Nat.cast_mul,Nat.cast_sub pp.one_lt.le,Nat.cast_sub qp.one_lt.le,
      Nat.cast_sub zp.one_lt.le,Nat.cast_one] at b
    exact b
  have lhs : (n:ℝ)*((1-(p:ℝ)⁻¹)*(1-(q:ℝ)⁻¹)*(1-(z:ℝ)⁻¹)) =
      (u:ℝ)*(((p:ℝ)-1)*(q-1)*(z-1)) := by
    have pp' : (0:ℝ)<p := by linarith
    have qp' : (0:ℝ)<q := by linarith
    have zp' : (0:ℝ)<z := by linarith
    rw [hu];push_cast;field_simp
  rw [lhs] at rhs
  linarith only [lo,rhs]

end YoungHarmonics

/-!
Projecting to the distinct primes. The lemma missed is taken from
@para1lel's YoungReduction, lines 687-702.
-/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
noncomputable section
variable {n t : ℕ}

def core (n : ℕ) := ∏ p ∈ n.primeFactors, p
def extra (n : ℕ) := n/core n

lemma core_dvd (n : ℕ) : core n ∣ n := Nat.prod_primeFactors_dvd n
lemma core_mul (n : ℕ) : core n * extra n = n := Nat.mul_div_cancel' (core_dvd n)
lemma core_pos (n : ℕ) : 0 < core n :=
  prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos
lemma core_gt (hn : 1 < n) : 1 < core n := by
  have a := Nat.minFac_prime (by omega : n≠1)
  exact a.one_lt.trans_le (Nat.le_of_dvd (core_pos n)
    (dvd_prod_of_mem id (s:=n.primeFactors)
      (Nat.mem_primeFactors.mpr ⟨a,Nat.minFac_dvd n,by omega⟩)))
lemma extra_dvd (n : ℕ) : extra n ∣ n := Nat.div_dvd_of_dvd (core_dvd n)
lemma core_phi (n : ℕ) : n.totient = (core n).totient * extra n := by
  have h : (core n).primeFactors = n.primeFactors := Nat.primeFactors_prod_primeFactors n
  have a := Nat.totient_eq_div_primeFactors_mul (core n)
  rw [h] at a
  change (core n).totient = (core n/core n) * _ at a
  rw [Nat.div_self (core_pos _),one_mul] at a
  rw [a,Nat.totient_eq_div_primeFactors_mul n,mul_comm]
  rfl

lemma full_rad (hn : 1 < n) (ho : Odd n) (ht : t*r n=n.totient)
    (hc : t.Coprime (extra n)) :
    r n=extra n*r (core n) ∧ t*r (core n)=(core n).totient ∧
    2*cyc n=(extra n-1)*r (core n)+2*cyc (core n) := by
  have ob := ho.of_dvd_nat (core_dvd n)
  have ov := ho.of_dvd_nat (extra_dvd n)
  obtain ⟨R,h,hR,hh,e,f⟩ := YoungDecode.relative_order ob ov
  rw [core_mul] at e f
  have w : R*h = extra n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr ob.pos)
    exact f.symm.trans (core_phi n)
  change r n = r (core n) * R at e
  have tt : t*r (core n) = (core n).totient*h := by
    apply Nat.eq_of_mul_eq_mul_right hR
    rw [mul_assoc,← e,ht,f,mul_assoc,mul_comm h]
  have a : h ∣ t := by
    -- t*r(core) = phi(core)*h, and the local order divides the totient.
    obtain ⟨k,hk⟩ := ord_dvd ob
    rw [hk,mul_assoc,mul_comm t] at tt
    have u := Nat.eq_of_mul_eq_mul_left (ord_pos (core_gt hn) ob) tt
    exact u.symm ▸ dvd_mul_left _ _
  have b : h ∣ extra n := w ▸ dvd_mul_left _ _
  have eq1 := Nat.eq_one_of_dvd_coprimes hc a b
  rw [eq1,mul_one] at w tt
  rw [w,mul_comm] at e
  have ee : YoungPowers.ord (core n * extra n) = extra n * YoungPowers.ord (core n) := by
    rw [core_mul];exact e
  have c := YoungPowers.copies (core_gt hn) ob ov ee
  rw [core_mul] at c
  exact ⟨e,tt,c⟩

lemma missed {p : ℕ} (hp : p ∈ n.primeFactors) :
    n.totient * p + n ≤ n*p := by
  have pos : 0 < ∏ q ∈ n.primeFactors.erase p, q := by
    apply prod_pos;intro q hq;exact (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2).pos
  apply Nat.le_of_mul_le_mul_right _ pos
  have eq := Nat.totient_mul_prod_primeFactors n
  rw [← mul_prod_erase _ _ hp,← mul_prod_erase _ (fun q => q-1) hp] at eq
  have sub : (∏ q ∈ n.primeFactors.erase p, (q-1)) ≤ (∏ q ∈ n.primeFactors.erase p, q) :=
    prod_le_prod' (fun _ _ => Nat.sub_le _ _)
  rw [add_mul,mul_assoc n.totient,eq]
  have h := (Nat.prime_of_mem_primeFactors hp).pos
  have e : p - 1 + 1 = p := by omega
  calc
    _ ≤ n * ((p-1) * (∏ q ∈ n.primeFactors.erase p,q)) + n * (∏ q ∈ n.primeFactors.erase p,q) :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ sub)) _
    _ = _ := by rw [← mul_add,← add_one_mul (p-1) _,e,mul_assoc]

lemma equal_core (hn : 1 < n) (ho : Odd n) (ht : t*r n=n.totient)
    (hc : t.Coprime (extra n)) (hl : n-1 ≤ t*(2*cyc n)) : core n=n := by
  by_cases h : extra n=1
  · simpa [h] using core_mul n
  have ov := ho.of_dvd_nat (extra_dvd n)
  have ob := ho.of_dvd_nat (core_dvd n)
  have hp := Nat.minFac_prime h
  have pd := Nat.minFac_dvd (extra n)
  have g := missed (Nat.mem_primeFactors.mpr ⟨hp,pd.trans (extra_dvd n),ho.pos.ne'⟩)
  have low : n.totient+core n ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hp.pos
    rw [add_mul]
    exact (Nat.add_le_add_left
      ((Nat.mul_le_mul_left (core n) (Nat.le_of_dvd ov.pos pd)).trans_eq (core_mul n)) _).trans g
  obtain ⟨e,f,c⟩ := full_rad hn ho ht hc
  have lt : 2*cyc n < r n + r (core n) := by
    have large := Nat.le_mul_of_pos_left (r (core n)) ov.pos
    have l : cyc (core n) < r (core n) := (YoungPowers.rangeC (core_gt hn) ob).2
    rw [Nat.sub_mul,one_mul] at c
    omega
  have tp : 0<t := Nat.pos_of_mul_pos_right (by rw [ht];exact Nat.totient_pos.mpr ho.pos)
  have v := Nat.mul_lt_mul_of_pos_left lt tp
  rw [mul_add,ht,f] at v
  have w := Nat.totient_lt _ (core_gt hn)
  omega

lemma many_copies (hn : 131072<n) (ho : Odd n) (ht : t*r n=n.totient)
    (hc : t.Coprime (extra n)) (hR : core n ≤ 588)
    (hr : 10*n ≤ 77*r n) (he : 16*cyc n ≤ n+1) : False := by
  have u : 28 ≤ extra n := by
    by_contra! h
    have b := Nat.mul_le_mul hR h.le
    rw [core_mul] at b
    omega
  obtain ⟨e,_,c⟩ := full_rad (by omega) ho ht hc
  rw [Nat.sub_mul,one_mul] at c
  have b : 28*r (core n) ≤ r n := (Nat.mul_le_mul_right _ u).trans_eq e.symm
  omega

end
end YoungHarmonics

/-!
The predecessor ratios for four small prime supports.
The first two lemmas are @para1lel's YoungReduction lines 657-686.
The extra label records the saving at any one prime of size at least 29.
-/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
variable {n t : ℕ}

lemma prime_menu (co : n.Coprime 10) {p : ℕ} (hp : p ∈ n.primeFactors) :
    p = 3 ∨ p = 7 ∨ 11 ≤ p := by
  have h := Nat.prime_of_mem_primeFactors hp
  have c := Nat.Coprime.of_dvd_left (Nat.dvd_of_mem_primeFactors hp) co
  by_cases b : 11 ≤ p
  · exact .inr (.inr b)
  have t : p ≤ 10 := by omega
  interval_cases p <;> revert c h <;> decide

lemma lower_ratio (co : n.Coprime 10) :
    10^n.primeFactors.card * (if 3 ∈ n.primeFactors then 11 else 1) *
        (if 7 ∈ n.primeFactors then 33 else 1) * n ≤
    11^n.primeFactors.card * (if 3 ∈ n.primeFactors then 15 else 1) *
        (if 7 ∈ n.primeFactors then 35 else 1) * n.totient := by
  have point (p : ℕ) (hp : p ∈ n.primeFactors) :
      10 * (if p = 3 then 11 else 1) * (if p = 7 then 33 else 1) * p ≤
      11 * (if p = 3 then 15 else 1) * (if p = 7 then 35 else 1) * (p-1) := by
    rcases prime_menu co hp with rfl|rfl|h
    · decide
    · decide
    · rw [if_neg (show p ≠ 3 by omega),if_neg (show p ≠ 7 by omega),if_neg (show p ≠ 3 by omega),
        if_neg (show p ≠ 7 by omega)];omega
  have b := prod_le_prod' point
  simp only [prod_mul_distrib,prod_const,prod_ite_eq'] at b
  have pos : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc _ n,mul_assoc _ n.totient,Nat.totient_mul_prod_primeFactors]
  convert Nat.mul_le_mul_left n b using 1 <;> ring


lemma labelled_ratio (co : n.Coprime 10) {z : ℕ} (hz : z ∈ n.primeFactors) (lz : 29 ≤ z) :
    10^n.primeFactors.card * (if 3 ∈ n.primeFactors then 11 else 1) *
        (if 7 ∈ n.primeFactors then 33 else 1) * 154 * n ≤
    11^n.primeFactors.card * (if 3 ∈ n.primeFactors then 15 else 1) *
        (if 7 ∈ n.primeFactors then 35 else 1) * 145 * n.totient := by
  have point (p : ℕ) (hp : p ∈ n.primeFactors) :
      10 * (if p = 3 then 11 else 1) * (if p = 7 then 33 else 1) * (if p=z then 154 else 1) * p ≤
      11 * (if p = 3 then 15 else 1) * (if p = 7 then 35 else 1) * (if p=z then 145 else 1) * (p-1) := by
    rcases prime_menu co hp with rfl|rfl|h
    · norm_num [show 3≠z by omega]
    · norm_num [show 7≠z by omega]
    · rw [if_neg (show p ≠ 3 by omega),if_neg (show p ≠ 7 by omega),if_neg (show p ≠ 3 by omega),
        if_neg (show p ≠ 7 by omega)];by_cases t : p=z <;> simp [t] <;> omega
  have b := prod_le_prod' point
  simp only [prod_mul_distrib,prod_const,prod_ite_eq',if_pos hz] at b
  have pos : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_assoc _ n,mul_assoc _ n.totient,Nat.totient_mul_prod_primeFactors]
  convert Nat.mul_le_mul_left n b using 1 <;> ring


lemma floor_four (co : n.Coprime 10) (hs : 2≤n.primeFactors.card)
    (hh : n.primeFactors.card≤4) :
    400*n ≤ 847*n.totient := by
  have h := lower_ratio co
  generalize n.primeFactors.card=w at h hs hh
  interval_cases w <;> split_ifs at h <;> norm_num at h <;> omega

lemma floor_two (co : n.Coprime 10) (hs : n.primeFactors.card=2) :
    4*n ≤ 7*n.totient := by
  have h := lower_ratio co
  rw [hs] at h
  split_ifs at h <;> norm_num at h <;> omega

lemma small_support (hs : n.primeFactors.card ≤ 3)
    (h3 : 3 ∈ n.primeFactors ∨ n.primeFactors.card ≤ 2)
    (h7 : 7 ∈ n.primeFactors) (low : ∀ p ∈ n.primeFactors, p ≤ 28) :
    core n ≤ 588 := by
  have bound (s : Finset ℕ) (h : s ⊆ n.primeFactors) (hc : s.card ≤ 1) :
      (∏ p ∈ s, p) ≤ 28 := by
    have t : (∏ p ∈ s, p) ≤ ∏ _p ∈ s, 28 :=
      prod_le_prod' fun p hp => low p (h hp)
    rw [prod_const] at t
    exact t.trans (show 28^s.card ≤ 28^1 from Nat.pow_le_pow_right (by decide) hc)
  rw [core,← mul_prod_erase _ _ h7]
  have v := card_erase_of_mem h7
  rcases h3 with h3|h3
  · have e : 3 ∈ n.primeFactors.erase 7 := mem_erase.mpr ⟨by decide,h3⟩
    rw [← mul_prod_erase _ _ e]
    have a := bound ((n.primeFactors.erase 7).erase 3) ((erase_subset _ _).trans
      (erase_subset _ _)) (by rw [card_erase_of_mem e];omega)
    omega
  · have a := bound (n.primeFactors.erase 7) (erase_subset _ _) (by omega)
    omega

lemma mismatch_four (hn : 131072 < n) (co : n.Coprime 10) (ho : Odd n)
    (hs : 2 ≤ n.primeFactors.card) (hh : n.primeFactors.card ≤ 3)
    (ht : 4*r n=n.totient) (hu : 16*cyc n ≤ n+1) (hlo : 100*r n < 200*cyc n+n) :
    False := by
  have h := lower_ratio co
  have e : n.primeFactors.card=3 := by
    by_contra he
    have l := floor_two co (by omega)
    omega
  rw [e] at h
  have both : 3 ∈ n.primeFactors ∧ 7 ∈ n.primeFactors := by
    split_ifs at h <;> norm_num at h <;> first | omega | exact ⟨by assumption,by assumption⟩
  rw [if_pos both.1,if_pos both.2,if_pos both.1,if_pos both.2] at h
  norm_num at h
  have low : ∀ p ∈ n.primeFactors, p ≤ 28 := by
    intro p hp
    by_contra! f
    have l := labelled_ratio co hp f
    simp only [e,if_pos both.1,if_pos both.2] at l
    norm_num at l
    omega
  have cp := (Nat.coprime_two_left.mpr ho).pow_left 2
  exact many_copies hn ho ht (cp.of_dvd_right (extra_dvd n))
    (small_support hh (.inl both.1) both.2 low) (by omega) hu

lemma mismatch_six (hn : 131072 < n) (co : n.Coprime 10) (ho : Odd n)
    (hs : n.primeFactors.card=2) (ht : 6*r n=n.totient)
    (hu : 16*cyc n ≤ n+1) (hl : n ≤ 16*cyc n+1)
    (hlo : 100*r n < 200*cyc n+n) (hhi : 200*cyc n < 100*r n+n) : False := by
  have h3 : 3 ∉ n.primeFactors := by
    intro e
    have h := missed e
    omega
  have h := lower_ratio co
  simp only [hs,if_neg h3] at h
  have h7 : 7 ∈ n.primeFactors := by
    by_contra e
    simp only [if_neg e] at h
    norm_num at h
    omega
  simp only [if_pos h7] at h
  norm_num at h
  have low : ∀ p ∈ n.primeFactors, p ≤ 28 := by
    intro p hp
    by_contra! f
    have l := labelled_ratio co hp f
    simp only [hs,if_neg h3,if_pos h7] at l
    norm_num at l
    omega
  have cp : Nat.Coprime 6 n := (Nat.coprime_two_left.mpr ho).mul_left
    (Nat.prime_three.coprime_iff_not_dvd.mpr
      (fun h => h3 (Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h,ho.pos.ne'⟩)))
  exact many_copies hn ho ht (cp.of_dvd_right (extra_dvd n))
    (small_support (by omega) (.inr hs.le) h7 low) (by omega) hu

theorem two_factors (hn : 1 < n) (ho : Odd n) (np : ¬n.Prime)
    (x : ℕ) (h : n-1=2^x*cyc n ∨ n+1=2^x*cyc n) : 2≤n.primeFactors.card := by
  have nt : ¬ IsPrimePow n := by
    intro he
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp he
    have h2 : 2 ≤ k := by
      by_contra! f
      rw [show k=1 by omega,pow_one] at np
      exact np hp
    have t := YoungPowers.exclusion hp (ho.of_dvd_nat (dvd_pow_self _ hk.ne')) h2 x
    exact h.elim t.1 t.2
  exact one_lt_card_iff_nontrivial.mpr ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp nt)

end YoungHarmonics

/-!
Pair exclusions for the centered index. This file reuses the Young R1
lemmas of @para1lel, lines 737-738, 997-1036, 1061-1456 in the local
YoungReduction. The negative side is the final argument at lines 1463-1492,
now with just a pair hypothesis. The decimal side uses the residue mod 4.
-/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
variable {n : ℕ}
lemma odd10 (co : n.Coprime 10) : Odd n :=
  Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 10) co.symm)

lemma pair_period (ho : Odd n) {p q s : ℕ} (pp : p.Prime) (qp : q.Prime) (lt : p < q)
    (e : n = p*q) (idx : s*r n = 2*n.totient) : 2*(p-1).gcd (q-1) ∣ s := by
  subst n
  have c := (Nat.coprime_primes pp qp).mpr lt.ne
  obtain ⟨op,oq⟩ := Nat.odd_mul.mp ho
  have dp := ord_dvd op
  have dq := ord_dvd oq
  rw [Nat.totient_prime pp] at dp
  rw [Nat.totient_prime qp] at dq
  have d := combine_ord pp.one_lt qp.one_lt c (dp.trans (Nat.dvd_lcm_left (p-1) (q-1)))
    (dq.trans (Nat.dvd_lcm_right (p-1) (q-1)))
  rw [Nat.totient_mul c,Nat.totient_prime pp,Nat.totient_prime qp,
    ← Nat.gcd_mul_lcm (p-1) (q-1),← mul_assoc] at idx
  apply Nat.dvd_of_mul_dvd_mul_right (ord_pos (show 1 < p*q by nlinarith [pp.one_lt,qp.one_lt]) (Nat.odd_mul.mpr ⟨op,oq⟩))
  rw [idx]
  exact mul_dvd_mul_left _ d

lemma ten_returns {t : ℕ} : orderOf (10:ZMod n) ∣ t ↔ 10^t ≡ 1 [MOD n] := by
  rw [orderOf_dvd_iff_pow_eq_one,← Nat.cast_ofNat (n:=10) (R:=ZMod n),← Nat.cast_pow,
    ← Nat.cast_one (R:=ZMod n),ZMod.natCast_eq_natCast_iff]

lemma small_ten (co : n.Coprime 10) (dec : orderOf (10:ZMod n) ∣ n-1)
    {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (e : n = p*q) :
    p ≤ 10^((p-1).gcd (q-1)) := by
  have dp : p ∣ n := by rw [e]; exact dvd_mul_right _ _
  have a : orderOf (10:ZMod p) ∣ n-1 := ten_returns.mpr ((ten_returns.mp dec).of_dvd dp)
  have b : orderOf (10:ZMod p) ∣ p-1 := by
    rw [← Nat.totient_prime pp]
    exact ten_returns.mpr (Nat.ModEq.pow_totient (co.of_dvd_left dp).symm)
  have t : n-1 = (p-1)*q+(q-1) := by
    rw [e,Nat.sub_mul,one_mul];have := qp.one_lt;have := Nat.le_mul_of_pos_left q pp.pos;omega
  rw [t] at a
  have c := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left b q)).mpr a
  have u := ten_returns.mp (Nat.dvd_gcd b c)
  have g : 0 < (p-1).gcd (q-1) := Nat.gcd_pos_of_pos_left _ (by have := pp.one_lt;omega)
  by_contra! l
  have w := Nat.one_lt_pow g.ne' (by decide : 1 < 10)
  rw [Nat.ModEq,Nat.mod_eq_of_lt l,Nat.mod_eq_of_lt pp.one_lt] at u
  exact w.ne' u


def chi (p : ℕ) [Fact p.Prime] (x : ℕ) : ℤ := legendreSym p x

section
variable {p q : ℕ} [hp : Fact p.Prime]

lemma chi_mod (p : ℕ) [Fact p.Prime] (x : ℕ) : chi p (x%p) = chi p x := by
  simp only [chi,Int.natCast_emod]
  exact (legendreSym.mod p x).symm

lemma chi_eq {x y : ℕ} (h : x ≡ y [MOD p]) : chi p x = chi p y := by
  rw [← chi_mod p x,← chi_mod p y,show x%p = y%p from h]

lemma chi_zero {x : ℕ} : chi p x = 0 ↔ p ∣ x := by
  simp only [chi,legendreSym.eq_zero_iff,Int.cast_natCast,ZMod.natCast_eq_zero_iff]

lemma chi_cases (x : ℕ) (h : ¬p ∣ x) : chi p x = 1 ∨ chi p x = -1 := by
  have hn : ((x:ℤ) : ZMod p) ≠ 0 := mt (legendreSym.eq_zero_iff p x).mpr (mt chi_zero.mp h)
  rw [chi,(legendreSym.eq_one_iff p hn),legendreSym.eq_neg_one_iff]
  exact em _

lemma chi_mul (p : ℕ) [Fact p.Prime] (x y : ℕ) : chi p (x*y) = chi p x * chi p y := by
  simp only [chi,Nat.cast_mul,legendreSym.mul]

lemma chi_two (hp7 : p%8 = 7) : chi p 2 = 1 := by
  have h : p ≠ 2 := by omega
  rw [chi, Nat.cast_ofNat, legendreSym.at_two h,ZMod.χ₈_nat_mod_eight,hp7]
  decide

lemma chi_flip (hp7 : p%8 = 7) (d : p ∣ n) {x : ℕ} (hx : x ≤ n) :
    chi p (n-x) = -chi p x := by
  have hn : p ≠ 2 := by omega
  have e : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hn,ZMod.χ₄_nat_mod_four,show p%4 = 3 by omega]
    decide
  have f : ((↑(n-x):ℤ) % p) = ((-1*x:ℤ) % p) := by
    rw [Nat.cast_sub hx,neg_one_mul,Int.sub_emod,Int.emod_eq_zero_of_dvd (by exact_mod_cast d : (p:ℤ) ∣ n),
      zero_sub,← zero_sub ((x:ℕ):ℤ), Int.sub_emod 0, Int.zero_emod,zero_sub]
  unfold chi
  rw [legendreSym.mod p _,f,← legendreSym.mod,legendreSym.mul,e,neg_one_mul]

def wgt (m i : ℕ) : ℤ := 2*i - m

lemma abs_center (h : Odd p) :
    2 * (∑ i ∈ range p, |if i=0 then (0:ℤ) else wgt p i|) = ((p:ℤ)-1)^2 := by
  obtain ⟨k,rfl⟩ := h
  rw [show 2*k+1=k+k+1 by omega,sum_range_succ',sum_range_add]
  have a : ∀ i ∈ range k, |if i+1=0 then (0:ℤ) else wgt (k+k+1) (i+1)| =
      2*(k:ℤ)-1-2*i := by
    intro i hi; have := mem_range.mp hi
    rw [if_neg (by omega),wgt,abs_of_nonpos] <;> omega
  have b : ∀ i ∈ range k, |if k+i+1=0 then (0:ℤ) else wgt (k+k+1) (k+i+1)| =
      1+2*(i:ℤ) := by
    intro i hi; rw [if_neg (by omega),wgt,abs_of_nonneg] <;> omega
  rw [sum_congr rfl a,sum_congr rfl b,← sum_add_distrib]
  simp only [show ∀ i : ℕ, 2*(k:ℤ)-1-2*i+(1+2*i)=2*k by intro i;ring,
    sum_const,card_range,nsmul_eq_mul,if_true,abs_zero,Nat.cast_add,Nat.cast_one]
  ring

lemma chi_abs (ho : Odd p) :
    2 * |∑ i ∈ range p, chi p i * wgt p i| ≤ ((p:ℤ)-1)^2 := by
  rw [← abs_center ho]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)) (by decide)
  intro i hi
  by_cases h : p ∣ i
  · rw [chi_zero.mpr h,zero_mul,abs_zero];exact abs_nonneg _
  · have hz : i ≠ 0 := fun he => h (he ▸ dvd_zero p)
    rcases chi_cases i h with t | t <;> simp [t,hz]
end

def U (n : ℕ) := (range n).filter (fun x => n.Coprime x)

lemma units_zero {f : ℕ → ℤ} (hn : 1 < n)
    (hf : ∀ x ∈ U n, f (n-x) = -f x) : ∑ x ∈ U n, f x = 0 := by
  have mem : ∀ x ∈ U n, n-x ∈ U n := by
    intro x hx
    obtain ⟨h,c⟩ := mem_filter.mp hx
    have t := mem_range.mp h
    have g : x ≠ 0 := by rintro rfl; simp at c;omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right t.le).mpr c⟩
  have inv : ∀ x ∈ U n, n-(n-x) = x := fun x hx => Nat.sub_sub_self (mem_range.mp (mem_filter.mp hx).1).le
  have eq : ∑ x ∈ U n, -f x = ∑ x ∈ U n, f x := by
    refine sum_bij (fun x _ => n-x) mem ?_ ?_ (fun x hx => (hf x hx).symm)
    · intro a ha b hb he
      rw [← inv a ha,← inv b hb,he]
    · exact fun b hb => ⟨n-b,mem b hb,inv b hb⟩
  rw [sum_neg_distrib] at eq;omega

lemma units_even (hn : 1 < n) (f : ℕ → ℤ) (hf : ∀ x ∈ U n, f (n-x) = f x) :
    ∑ x ∈ U n, f x * wgt n x = 0 := by
  apply units_zero hn
  intro x hx
  have h := mem_range.mp (mem_filter.mp hx).1
  rw [hf x hx,wgt,wgt,Nat.cast_sub h.le];ring

lemma rectangle (p q : ℕ) (f : ℕ → ℤ) :
    ∑ x ∈ range (p*q), f x = ∑ i ∈ range p, ∑ j ∈ range q, f (i+p*j) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [sum_range_succ (n:=q),sum_add_distrib,add_comm (p*q)]

lemma factor_out (p q : ℕ) (f : ℕ → ℤ) (hq : 0 < q) :
    ∑ x ∈ range (p*q) with q ∣ x, f x = ∑ i ∈ range p, f (q*i) := by
  symm
  refine sum_bij (fun i _ => q*i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (by rw [mul_comm p];exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) hq),dvd_mul_right _ _⟩
  · exact fun i _ j _ h => Nat.eq_of_mul_eq_mul_left hq h
  · intro x hx
    obtain ⟨t,⟨i,rfl⟩⟩ := mem_filter.mp hx
    rw [mem_range,mul_comm p] at t
    exact ⟨i,mem_range.mpr (Nat.lt_of_mul_lt_mul_left t),rfl⟩

section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma over_all (p q : ℕ) [Fact p.Prime] (hq : 0 < q) :
    ∑ x ∈ range (p*q), chi p x * wgt (p*q) x = q * ∑ i ∈ range p, chi p i * wgt p i := by
  rw [rectangle,mul_sum]
  apply sum_congr rfl
  intro i _
  have tr : ∀ j : ℕ, chi p (i+p*j) = chi p i := fun j => chi_eq (by simp [Nat.ModEq])
  simp only [tr,← mul_sum,wgt,Nat.cast_add,Nat.cast_mul,mul_add,sum_sub_distrib,sum_add_distrib,
    sum_const,card_range,nsmul_eq_mul]
  have t : (∑ j ∈ range q, (j:ℤ))*2=(q:ℤ)*(q-1) := by
    have e := congrArg (Nat.cast (R:=ℤ)) (sum_range_id_mul_two q)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hq,Nat.cast_one,Nat.cast_sum,Nat.cast_ofNat] at e
    exact e
  linear_combination (chi p i * p) * t

lemma cylinder_bound (hp7 : p%8=7) (c : p.Coprime q) :
    ∑ x ∈ U (p*q), chi p x * wgt (p*q) x < (p:ℤ)*q*(p-1) := by
  let f := fun x => chi p x * wgt (p*q) x
  have e : (∑ x ∈ U (p*q), f x) + (∑ x ∈ range (p*q) with q ∣ x, f x) = ∑ x ∈ range (p*q), f x := by
    rw [U,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl;intro x _
    simp only [Nat.coprime_mul_iff_left,hp.out.coprime_iff_not_dvd,hq.out.coprime_iff_not_dvd]
    by_cases d : q ∣ x
    · simp [d]
    by_cases b : p ∣ x
    · simp [f,chi_zero.mpr b]
    simp [d,b]
  have t : ∑ i ∈ range p, f (q*i) = (q:ℤ)*chi p q * ∑ i ∈ range p, chi p i * wgt p i := by
    rw [mul_sum];apply sum_congr rfl;intro i _
    dsimp [f,wgt];rw [chi_mul];ring
  rw [factor_out _ _ _ hq.out.pos,t,show (∑ x ∈ range (p*q), f x) = _ from over_all p q hq.out.pos] at e
  have small := chi_abs (p:=p) (Nat.odd_iff.mpr (by omega))
  have b := mul_le_mul_of_nonneg_left small (Int.natCast_nonneg q)
  have g : (q:ℤ)*(p-1)^2 < p*q*((p:ℤ)-1) := by
    have pp : 1 < (p:ℤ) := by exact_mod_cast hp.out.one_lt
    have qp : 0 < (q:ℤ) := by exact_mod_cast hq.out.pos
    nlinarith only [mul_pos qp (sub_pos.mpr pp)]
  change ∑ x ∈ U (p*q), f x < _
  rcases chi_cases q (hp.out.coprime_iff_not_dvd.mp c) with v|v <;> rw [v] at e
  · linarith [sq_nonneg ((p:ℤ)-1),mul_nonneg (Int.natCast_nonneg q) (sq_nonneg ((p:ℤ)-1))]
  · linarith [mul_le_mul_of_nonneg_left (le_abs_self (∑ i ∈ range p, chi p i * wgt p i)) (Int.natCast_nonneg q)]
end

section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma chi_sum (hn : 1 < n) (hp7 : p%8 = 7) (d : p ∣ n) : ∑ x ∈ U n, chi p x = 0 :=
  units_zero hn fun _ hx => chi_flip hp7 d (mem_range.mp (mem_filter.mp hx).1).le

lemma chi_all (hp7 : p%8 = 7) : ∑ x ∈ range p, chi p x = 0 := by
  rw [← chi_sum hp.out.one_lt hp7 dvd_rfl]
  apply (sum_subset (show U p ⊆ range p from filter_subset _ _) ?_).symm
  intro x hx h
  exact chi_zero.mpr (of_not_not fun t => h (mem_filter.mpr ⟨hx,hp.out.coprime_iff_not_dvd.mpr t⟩))

lemma chi_cross (hp7 : p%8=7) (co : p.Coprime q) :
    ∑ x ∈ U (p*q), chi p x * chi q x = 0 := by
  let map := fun x : ℕ => (x%p,x%q)
  have inj : Set.InjOn map (range (p*q)) := by
    intro x hx y hy h
    have e := (Nat.modEq_and_modEq_iff_modEq_mul co (a:=x) (b:=y)).mp
      ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hx),Nat.mod_eq_of_lt (mem_range.mp hy)] at e
    exact e
  have sub : (range (p*q)).image map ⊆ range p ×ˢ range q := by
    intro x hx;obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.out.pos),mem_range.mpr (Nat.mod_lt _ hq.out.pos)⟩
  have e := eq_of_subset_of_card_le sub (by rw [card_image_of_injOn inj,card_product];simp)
  have t : ∑ x ∈ range p ×ˢ range q, chi p x.1 * chi q x.2 = 0 := by
    rw [sum_product];simp only [← mul_sum,← sum_mul,chi_all hp7,zero_mul]
  rw [← e,sum_image inj] at t
  simp only [map,chi_mod] at t
  refine Eq.trans (sum_subset (show U (p*q) ⊆ range (p*q) from filter_subset _ _) ?_) t
  intro x hx h
  by_cases a : p ∣ x
  · rw [chi_zero.mpr a,zero_mul]
  by_cases b : q ∣ x
  · rw [chi_zero.mpr b,mul_zero]
  exact (h (mem_filter.mpr ⟨hx,Nat.coprime_mul_iff_left.mpr ⟨hp.out.coprime_iff_not_dvd.mpr a,
    hq.out.coprime_iff_not_dvd.mpr b⟩⟩)).elim

lemma chi_on (hp7 : p%8=7) (d : p ∣ n) {x : ZMod n} (hx : x ∈ H n) : chi p x.val = 1 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [← Nat.cast_ofNat (R:=ZMod n) (n:=2),← Nat.cast_pow,ZMod.val_natCast,
    chi_eq (x:=2^i%n) (y:=2^i) (Nat.mod_mod_of_dvd _ d)]
  clear * - hp7 hp i
  induction i with
  | zero => simp [chi,legendreSym.at_one]
  | succ i ih => rw [pow_succ,chi_mul,ih,chi_two hp7,one_mul]
end

lemma weight_exact (hn : 1 < n) (ho : Odd n) (f : ℕ → ℤ) (k : ℕ)
    (pos : ∀ x ∈ U n, 0 ≤ f x) (onH : ∀ x ∈ H n, f x.val = k)
    (tot : ∑ x ∈ U n, f x = n.totient) (idx : k*r n = n.totient) :
    ∑ x ∈ U n, f x * wgt n x = (k:ℤ) * (2*cyc n - r n) * n := by
  have : NeZero n := ⟨by omega⟩
  let A := (H n).image ZMod.val
  have hA : A ⊆ U n := by
    intro x hx;obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr a.val_lt,((ZMod.isUnit_iff_coprime a.val n).mp ?_).symm⟩
    rw [ZMod.natCast_zmod_val];exact unit_of_mem ho ha
  have sA : A.card = r n := (card_image_of_injective _ (ZMod.val_injective n)).trans (card_H _)
  have ta : (U n).filter (fun x => x ∈ A) = A := filter_mem_eq_inter.trans (inter_eq_right.mpr hA)
  have fg : ∀ x ∈ U n, (if x ∈ A then (k:ℤ) else 0) ≤ f x := by
    intro x hx;split
    next ha => obtain ⟨y,hy,rfl⟩ := mem_image.mp ha; exact (onH _ hy).ge
    next => exact pos x hx
  have e := (sum_eq_sum_iff_of_le fg).mp (by
    rw [← sum_filter,ta,sum_const,sA,nsmul_eq_mul,mul_comm,tot,← Nat.cast_mul,idx])
  calc
    _ = ∑ x ∈ U n, if x ∈ A then (k:ℤ) * wgt n x else 0 := by
      apply sum_congr rfl;intro x hx;rw [← e x hx];split <;> simp
    _ = _ := by
      rw [← sum_filter,ta,← mul_sum]
      have a : ∑ x ∈ A, (x:ℤ) = (cyc n:ℤ)*n := by
        rw [show A = (H n).image ZMod.val from rfl,sum_image (ZMod.val_injective n).injOn]
        exact_mod_cast val_sum hn ho
      simp only [wgt,sum_sub_distrib,← mul_sum,sum_const,sA,nsmul_eq_mul,a];ring

section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma positive_sign (d : p ∣ n) {x : ℕ} (hx : x ∈ U n) : 0 ≤ 1+chi p x := by
  have c := (mem_filter.mp hx).2.of_dvd_left d
  rcases chi_cases x (hp.out.coprime_iff_not_dvd.mp c) with t|t <;> omega

lemma demanded (co : p.Coprime q) {k : ℕ} (idx : k*r (p*q) = (p*q).totient)
    (h : p*q-1 = 2*k*cyc (p*q)) :
    (k:ℤ)*(2*cyc (p*q) - r (p*q))*↑(p*q) = p*q*((p:ℤ)-1+(q-1)) := by
  have pp := hp.out.one_lt
  have qp := hq.out.one_lt
  have e : (p:ℤ)*q-1 = 2*k*cyc (p*q) := by
    have a := congrArg (Nat.cast (R:=ℤ)) h
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p*q)] at a
    push_cast at a; exact a
  rw [Nat.totient_mul co,Nat.totient_prime hp.out,Nat.totient_prime hq.out] at idx
  have t := congrArg (Nat.cast (R:=ℤ)) idx
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub pp.le,Nat.cast_sub qp.le,Nat.cast_one] at t
  rw [Nat.cast_mul]
  linear_combination -(p*q:ℤ)*e - (p*q:ℤ)*t

lemma single_bad (co : p.Coprime q) (ho : Odd (p*q)) (hp7 : p%8=7)
    (idx : 2*r (p*q) = (p*q).totient) (h : p*q-1 = 2*2*cyc (p*q)) : False := by
  have hn : 1 < p*q := by nlinarith [hp.out.one_lt,hq.out.one_lt]
  have d : p ∣ p*q := dvd_mul_right _ _
  have e := weight_exact hn ho (fun x => 1+chi p x) 2 (fun _ hx => positive_sign d hx)
    (fun x hx => by rw [chi_on hp7 d hx];norm_num)
    (by rw [sum_add_distrib,chi_sum hn hp7 d,sum_const,nsmul_eq_mul, U,← Nat.totient_eq_card_coprime];ring) idx
  simp only [add_mul, sum_add_distrib] at e
  rw [units_even hn (fun _ => 1) (fun _ _ => rfl),zero_add,demanded co idx h] at e
  have t := cylinder_bound hp7 co
  rw [e] at t
  have gp : 0 < (p:ℤ)*q := by exact_mod_cast (show 0 < p*q from by omega)
  have := lt_of_mul_lt_mul_left t gp.le
  have : 1 < (q:ℤ) := by exact_mod_cast hq.out.one_lt
  omega

lemma double_bad (co : p.Coprime q) (ho : Odd (p*q)) (hp7 : p%8=7) (hq7 : q%8=7)
    (idx : 4*r (p*q) = (p*q).totient) (h : p*q-1 = 2*4*cyc (p*q)) : False := by
  have hn : 1 < p*q := by nlinarith [hp.out.one_lt,hq.out.one_lt]
  have dp : p ∣ p*q := dvd_mul_right _ _
  have dq : q ∣ p*q := dvd_mul_left _ _
  have e := weight_exact hn ho (fun x => (1+chi p x)*(1+chi q x)) 4
    (fun _ hx => mul_nonneg (positive_sign dp hx) (positive_sign dq hx))
    (fun x hx => by rw [chi_on hp7 dp hx,chi_on hq7 dq hx];norm_num)
    (by simp only [add_mul,mul_add,one_mul,mul_one,sum_add_distrib,chi_sum hn hp7 dp,
          chi_sum hn hq7 dq,chi_cross hp7 co,sum_const,nsmul_eq_mul]
        rw [U,← Nat.totient_eq_card_coprime];ring) idx
  have z := units_even hn (fun x => 1 + chi p x*chi q x) (by
    intro x hx
    have le := (mem_range.mp (mem_filter.mp hx).1).le
    rw [chi_flip hp7 dp le,chi_flip hq7 dq le,neg_mul_neg])
  rw [demanded co idx h] at e
  have w := cylinder_bound hp7 co
  have v := cylinder_bound hq7 co.symm
  rw [mul_comm q p, mul_comm (q:ℤ) p] at v
  simp only [add_mul,mul_add,one_mul,mul_one,sum_add_distrib] at e z
  linarith only [w,v,e,z]
end

lemma balanced (hn : 1 < n) (ho : Odd n) (t : ℕ) (h : n ∣ 2^t+1) :
    2*cyc n = r n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := by have : Fact (1 < n) := ⟨hn⟩; infer_instance
  have a : (-1:ZMod n) ∈ H n := by
    refine mem_image.mpr ⟨t%r n,mem_range.mpr (Nat.mod_lt _ (ord_pos hn ho)),?_⟩
    rw [r,pow_mod_orderOf,eq_neg_iff_add_eq_zero]
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e;exact e
  have m : ∀ x ∈ H n, -x ∈ H n := fun x hx => by simpa using closed a hx
  have s : ∑ x ∈ H n, (-x).val = ∑ x ∈ H n, x.val := by
    refine sum_bij (fun x _ => -x) m (fun _ _ _ _ h => neg_injective h) ?_ (fun _ _ => rfl)
    exact fun y hy => ⟨-y,m y hy,neg_neg y⟩
  have e : (∑ x ∈ H n, x.val) + (∑ x ∈ H n, (-x).val) = ∑ _x ∈ H n, n := by
    rw [← sum_add_distrib]; apply sum_congr rfl
    intro x hx
    have : NeZero x := ⟨(unit_of_mem ho hx).ne_zero⟩
    rw [ZMod.val_neg_of_ne_zero,Nat.add_sub_of_le x.val_lt.le]
  rw [s,val_sum hn ho,sum_const,card_H,smul_eq_mul,← two_mul,← mul_assoc] at e
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0<n) e

section
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

lemma minus_half (a : p%8=3 ∨ p%8=5) (t : ℕ) (ot : Odd t) :
    p ∣ 2^(p/2*t)+1 := by
  have k : legendreSym p 2 = -1 := by
    rw [legendreSym.at_two (by omega : p ≠ 2),ZMod.χ₈_nat_mod_eight]
    rcases a with h|h <;> rw [h] <;> decide
  have v := legendreSym.eq_pow p 2
  rw [k] at v;push_cast at v
  rw [← ZMod.natCast_eq_zero_iff];push_cast
  rw [pow_mul,← v,ot.neg_one_pow,neg_add_cancel]

lemma both_minus (c : p.Coprime q) (ho : Odd (p*q))
    (a : p%8=3 ∧ q%8=3 ∨ p%8=5 ∧ q%8=5) : 2*cyc (p*q) = r (p*q) := by
  have hn : 1 < p*q := by nlinarith [hp.out.one_lt,hq.out.one_lt]
  rcases a with ⟨a,b⟩|⟨a,b⟩
  · apply balanced hn ho (p/2*(q/2))
    exact c.mul_dvd_of_dvd_of_dvd (minus_half (.inl a) _ (Nat.odd_iff.mpr (by omega)))
      (by rw [mul_comm (p/2)];exact minus_half (.inl b) _ (Nat.odd_iff.mpr (by omega)))
  · apply balanced hn ho (p/2*(q/4))
    apply c.mul_dvd_of_dvd_of_dvd (minus_half (.inr a) _ (Nat.odd_iff.mpr (by omega)))
    have e : p/2*(q/4) = q/2*(p/4) := by
      rw [show p/2=2*(p/4) by omega,show q/2=2*(q/4) by omega];ring
    rw [e];exact minus_half (.inr b) _ (Nat.odd_iff.mpr (by omega))

lemma one_half (a : p%8=1) : r p ∣ p/2 := by
  have k : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (by omega : p ≠ 2),ZMod.χ₈_nat_mod_eight,a];decide
  have v := legendreSym.eq_pow p 2
  rw [k] at v;push_cast at v
  exact orderOf_dvd_of_pow_eq_one v.symm

lemma both_one (c : p.Coprime q) (ho : Odd (p*q)) (a : p%8=1) (b : q%8=1)
    {s : ℕ} (sb : s ≤ 16) (idx : s * r (p*q) = 2*(p*q).totient) : False := by
  have hn : 1 < p*q := by nlinarith [hp.out.one_lt,hq.out.one_lt]
  have d : r (p*q) ∣ p/2*(q/8) := by
    apply combine_ord hp.out.one_lt hq.out.one_lt c (dvd_mul_of_dvd_left (one_half a) _)
    rw [show p/2=4*(p/8) by omega,mul_right_comm,show 4*(q/8)=q/2 by omega]
    exact dvd_mul_of_dvd_left (one_half b) _
  have pos := ord_pos hn ho
  have e : 2*(p*q).totient = 32*(p/2*(q/8)) := by
    rw [Nat.totient_mul c,Nat.totient_prime hp.out,Nat.totient_prime hq.out,
      show p-1=2*(p/2) by omega,show q-1=8*(q/8) by omega];ring
  have t : 0 < p/2*(q/8) := Nat.mul_pos (by have := hp.out.one_lt;omega) (by have := hq.out.one_lt;omega)
  nlinarith only [Nat.le_of_dvd t d,e,idx,Nat.mul_le_mul_right (r (p*q)) sb,pos]
end

lemma twice_gcd {p q : ℕ} (ho : Odd (p*q)) :
    4 ∣ 2*(p-1).gcd (q-1) := by
  obtain ⟨a,b⟩ := Nat.odd_mul.mp ho
  rw [Nat.odd_iff] at a b
  exact mul_dvd_mul_left 2 (Nat.dvd_gcd (by omega : 2 ∣ p-1) (by omega : 2 ∣ q-1))

lemma congruent {p q : ℕ} (ho : Odd (p*q)) (h : 8 ∣ p*q-1) : p%8=q%8 := by
  obtain ⟨a,b⟩ := Nat.odd_mul.mp ho
  rw [Nat.odd_iff] at a b
  have e : (p%8 * (q%8))%8=1 := by rw [← Nat.mul_mod];have := Nat.odd_iff.mp ho;omega
  have pa : p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 := by omega
  rcases pa with a|a|a|a <;> rw [a] at e <;> omega

lemma both_three {p q : ℕ} (ho : Odd (p*q)) (h : 4 ∣ p*q-1)
    (d : 2*(p-1).gcd (q-1) ∣ 4) (a : p%8 ≠ 7) (b : q%8 ≠ 7) : p%8=3 ∧ q%8=3 := by
  obtain ⟨op,oq⟩ := Nat.odd_mul.mp ho
  rw [Nat.odd_iff] at op oq
  have e : (p%4 * (q%4))%4=1 := by rw [← Nat.mul_mod];have := Nat.odd_iff.mp ho;omega
  have pa : p%4=1 ∨ p%4=3 := by omega
  rcases pa with u|u <;> rw [u] at e
  · have t : 8 ∣ 4 := dvd_trans (mul_dvd_mul_left 2 (Nat.dvd_gcd (by omega : 4 ∣ p-1) (by omega : 4 ∣ q-1))) d
    omega
  · omega

lemma no_sixteen {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (c : p.Coprime q)
    (a : p%8=7) (b : q%8=7) (idx : 16*r (p*q) = 2*(p*q).totient) : False := by
  rw [Nat.totient_mul c,Nat.totient_prime pp,Nat.totient_prime qp] at idx
  have e : ((p-1)*(q-1))%8 = 4 := by
    rw [Nat.mul_mod,show (p-1)%8=6 by omega,show (q-1)%8=6 by omega]
  omega


theorem pair_minus {p q x : ℕ} (hn : 1 < p*q) (pp : p.Prime) (qp : q.Prime)
    (lt : p < q) (co : (p*q).Coprime 10) (np : ¬(p*q).Prime)
    (hx : x<5) (idx : 2^x * r (p*q)=2*(p*q).totient)
    (h : p*q-1=2^x*cyc (p*q)) : False := by
  have ds : 2^x ∣ 16 := pow_dvd_pow 2 (show x ≤ 4 by omega)
  have d := pair_period (odd10 co) pp qp lt rfl idx
  have : Fact p.Prime := ⟨pp⟩
  have : Fact q.Prime := ⟨qp⟩
  have c := (Nat.coprime_primes pp qp).mpr lt.ne
  have ho := odd10 co
  have nb : ¬(p%8=3 ∧ q%8=3 ∨ p%8=5 ∧ q%8=5) := by
    intro a
    have b := both_minus c ho a
    rw [← b,mul_left_comm] at idx
    exact np ((Nat.totient_eq_iff_prime (by omega)).mp (by omega))
  have hd : 4 ∣ 2^x := (twice_gcd ho).trans d
  have dis : 2^x=4 ∨ 2^x=8 ∨ 2^x=16 := by
    interval_cases x <;> first | decide | exact absurd hd (by decide)
  rcases dis with t|t
  · rw [t] at idx h d
    have ii : 2*r (p*q) = (p*q).totient := by omega
    by_cases a : p%8=7
    · exact single_bad c ho a ii h
    by_cases b : q%8=7
    · rw [mul_comm p q] at ho h ii;exact single_bad c.symm ho b ii h
    exact nb (.inl (both_three ho (by omega) d a b))
  have div : 8 ∣ p*q-1 := by rw [h];exact dvd_mul_of_dvd_left (by omega) _
  have m := congruent ho div
  have op := Nat.odd_iff.mp (Nat.odd_mul.mp ho).1
  have r7 : p%8=7 := by
    by_cases a : p%8=1
    · exact (both_one c ho a (by omega) (Nat.le_of_dvd (by decide) ds) idx).elim
    omega
  rcases t with t|t <;> rw [t] at idx h
  · exact double_bad c ho r7 (by omega) (by omega) h
  · exact no_sixteen pp qp c r7 (by omega) idx

theorem pair_plus {p q s : ℕ} (hn : 131072 < n) (co : n.Coprime 10)
    (pp : p.Prime) (qp : q.Prime) (lt : p < q) (e : n=p*q)
    (h4 : 4 ∣ s) (h16 : s ∣ 16) (idx : s*r n=2*n.totient)
    (dec : orderOf (10:ZMod n) ∣ n-1) (h : n+1=s*cyc n) : False := by
  let g := (p-1).gcd (q-1)
  have hdiv : 2*g ∣ 16 := (pair_period (odd10 co) pp qp lt e idx).trans h16
  have de : g ∣ 8 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hdiv
  have small : g ≤ 2 := by
    have ne : ¬4 ∣ g := by
      intro hg
      have p1 : 4 ∣ p-1 := hg.trans (Nat.gcd_dvd_left _ _)
      have q1 : 4 ∣ q-1 := hg.trans (Nat.gcd_dvd_right _ _)
      have t : 4 ∣ n+1 := by rw [h];exact dvd_mul_of_dvd_left h4 _
      have u : n%4=1 := by
        rw [e,Nat.mul_mod,show p%4=1 by have := pp.one_lt;omega,
          show q%4=1 by have := qp.one_lt;omega]
      omega
    have u := Nat.le_of_dvd (by decide : 0<8) de
    generalize g=G at de ne u ⊢
    interval_cases G <;> omega
  have hp : p ≤ 100 := (small_ten co dec pp qp e).trans (show 10^g ≤ 10^2 from Nat.pow_le_pow_right (by decide) small)
  have hq : q ≤ 100 := by
    have a := small_ten co dec qp pp (e.trans (mul_comm _ _))
    rw [Nat.gcd_comm] at a
    exact a.trans (show 10^g ≤ 10^2 from Nat.pow_le_pow_right (by decide) small)
  have := Nat.mul_le_mul hp hq
  omega

end YoungHarmonics

/-! Closing the small-index alternatives once |2c-r| < n/100. -/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
noncomputable section
variable {n x t s : ℕ}

lemma index_small (hn : 131072 < n) (_co : n.Coprime 10) (ho : Odd n)
    (hs : 2≤n.primeFactors.card) (ht : t*r n=n.totient)
    (hu : n-1 ≤ 16*cyc n) :
    (t=2 ∨ t=4 ∨ t=6 ∨ t=8 ∨ t=10) ∧ n.primeFactors.card≤4 ∧
      (t=2 ∨ t=6 → n.primeFactors.card=2) ∧ (t=4 → n.primeFactors.card≤3) := by
  have h1 : 1<n := by omega
  have small : t<12 := YoungWindow.small_index hn ho hu ht
  have tp : 0<t := Nat.pos_of_mul_pos_right (by rw [ht];exact Nat.totient_pos.mpr ho.pos)
  have v : 2^n.primeFactors.card ∣ 2*t := by
    apply Nat.dvd_of_mul_dvd_mul_right (ord_pos h1 ho)
    rw [mul_assoc,ht]
    exact index_dvd h1 ho
  have a : 4 ∣ 2*t := (pow_dvd_pow 2 hs).trans v
  have b : n.primeFactors.card≤4 := by
    by_contra! h
    have g : 32 ∣ 2*t := (pow_dvd_pow 2 (show 5≤n.primeFactors.card by omega)).trans v
    omega
  refine ⟨by omega,b,?_,?_⟩
  · intro h
    by_contra! e
    have g : 8 ∣ 2*t := (pow_dvd_pow 2 (show 3≤n.primeFactors.card by omega)).trans v
    omega
  · intro h
    by_contra! e
    have g : 16 ∣ 2*t := (pow_dvd_pow 2 (show 4≤n.primeFactors.card by omega)).trans v
    omega

lemma force_equal (hn : 131072 < n) (co : n.Coprime 10) (ho : Odd n)
    (hs : 2≤n.primeFactors.card) (ht : t*r n=n.totient)
    (S : s=4 ∨ s=8 ∨ s=16) (hl : n-1 ≤ s*cyc n) (hu : s*cyc n ≤ n+1)
    (he : 100*|2*(cyc n:ℝ)-r n| < n) :
    s=2*t ∧ 9*n ≤ 10*n.totient := by
  have hh : n-1 ≤ 16*cyc n :=
    hl.trans (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨choices,_,f2,f4⟩ := index_small hn co ho hs ht hh
  have lo : 100*r n < 200*cyc n + n := by
    have a := neg_le_abs (2*(cyc n:ℝ)-r n)
    exact_mod_cast (show 100*(r n:ℝ) < 200*cyc n+n by linarith only [a,he])
  have hi : 200*cyc n < 100*r n + n := by
    have a := le_abs_self (2*(cyc n:ℝ)-r n)
    exact_mod_cast (show 200*(cyc n:ℝ) < 100*r n+n by linarith only [a,he])
  have low : t=2 → 4*n ≤ 7*n.totient := fun h => floor_two co (f2 (.inl h))
  have v : ¬(s=16 ∧ t=4) := by
    rintro ⟨rfl,rfl⟩
    exact mismatch_four hn co ho hs (f4 rfl) ht hu lo
  have w : ¬(s=16 ∧ t=6) := by
    rintro ⟨rfl,rfl⟩
    exact mismatch_six hn co ho (f2 (.inr rfl)) ht hu (by omega) lo hi
  have phi := Nat.totient_le n
  rcases S with rfl|rfl|rfl <;> rcases choices with rfl|rfl|rfl|rfl|rfl <;> omega

lemma pair_from_core (h2 : n.primeFactors.card=2) (h : core n=n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n=p*q := by
  obtain ⟨p,q,ne,eq⟩ := card_eq_two.mp h2
  have pp := Nat.prime_of_mem_primeFactors (show p ∈ n.primeFactors by rw [eq];simp)
  have qp := Nat.prime_of_mem_primeFactors (show q ∈ n.primeFactors by rw [eq];simp)
  rw [core,eq,prod_insert (by simpa using ne : p ∉ ({q}:Finset ℕ)),prod_singleton] at h
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ⟨p,q,pp,qp,lt,h.symm⟩
  · exact ⟨q,p,qp,pp,gt,h.symm.trans (mul_comm _ _)⟩

lemma pair_end (hn : 131072 < n) (co : n.Coprime 10) (np : ¬n.Prime)
    (hx : 2≤x) (hl : x<5) (hs : n.primeFactors.card=2)
    (ht : t*r n=n.totient) (e : 2^x=2*t)
    (h : n-1=2^x*cyc n ∨ n+1=2^x*cyc n ∧ orderOf (10:ZMod n) ∣ n-1) : False := by
  have ho := odd10 co
  have cp : t.Coprime (extra n) := by
    have d : t ∣ 2^x := e.symm ▸ dvd_mul_left _ _
    exact (((Nat.coprime_two_left.mpr ho).pow_left x).of_dvd_left d).of_dvd_right (extra_dvd n)
  have b : n-1 ≤ t*(2*cyc n) := by
    rw [mul_left_comm,← mul_assoc,←e]
    omega
  obtain ⟨p,q,pp,qp,lt,eq⟩ := pair_from_core hs (equal_core (by omega) ho ht cp b)
  have idx : 2^x*r n=2*n.totient := by rw [e,mul_assoc,ht]
  rcases h with h|⟨h,dec⟩
  · subst n
    exact pair_minus (by omega) pp qp lt co np hl idx h
  · exact pair_plus hn co pp qp lt eq (pow_dvd_pow 2 hx)
      (pow_dvd_pow 2 (show x≤4 by omega)) idx dec h

end
end YoungHarmonics

/-!
A proof of H1 of the proposed R1 reduction of Young A225759. It does not
need the upper cutoff or the two support and order premises of H1.
-/
namespace YoungHarmonics
open Finset OMA.S_oeis_a225759
open scoped Real
noncomputable section

variable {n x : ℕ}

lemma from_estimate (hn : 131072 < n) (co : n.Coprime 10) (np : ¬n.Prime)
    (hx : 2≤x) (hu : x<5)
    (h : n-1=2^x*cyc n ∨ n+1=2^x*cyc n ∧ orderOf (10:ZMod n) ∣ n-1) : False := by
  let : NeZero n := ⟨by omega⟩
  have ho := odd10 co
  have h1 : 1 < n := by omega
  have hs := two_factors h1 ho np x (h.imp_right And.left)
  have lo : n-1 ≤ 2^x*cyc n := by omega
  have hi : 2^x*cyc n ≤ n+1 := by omega
  have S : 2^x=4 ∨ 2^x=8 ∨ 2^x=16 := by interval_cases x <;> decide
  obtain ⟨t,e⟩ := ord_dvd ho
  have ht : t*r n=n.totient := by rw [e,mul_comm]
  have g := index_small hn co ho hs ht (lo.trans (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨y,hy,h2,hy6⟩ := scale_choice hn
  have band := scaled_estimate hn (two_sided h1 ho) hy hy6
  have weak := weak_estimate hn hy h2 hy6 band (floor_four co hs g.2.1)
  obtain ⟨ct,largeF⟩ := force_equal hn co ho hs ht S lo hi weak
  by_cases pair : n.primeFactors.card=2
  · exact pair_end hn co np hx hu pair ht ct h
  have top := (strong_estimate hn hy h2 hy6 band largeF).trans_le
    (three_deficit (by omega : 2 < n.primeFactors.card) hy hy6)
  have v : t ≤ 8 := by omega
  have l : n ≤ t*(2*cyc n)+1 := by
    rw [mul_left_comm,← mul_assoc,←ct]
    omega
  have l' : (n:ℝ) ≤ t*(2*(cyc n:ℝ))+1 := by exact_mod_cast l
  have he' : (t:ℝ)*r n=n.totient := by exact_mod_cast ht
  have te := mul_le_mul_of_nonneg_left (le_abs_self (2*(cyc n:ℝ)-r n))
    (Nat.cast_nonneg (α:=ℝ) t)
  have ab := mul_le_mul_of_nonneg_right (show (t:ℝ) ≤ 8 by exact_mod_cast v)
    (abs_nonneg (2*(cyc n:ℝ)-r n))
  linarith only [top,l',he',te,ab]

theorem first_two (hn : 1 < n) (ho : Odd n) {x : ℕ} (hx : x < 2) (h : n-1=2^x*cyc n ∨ n+1=2^x*cyc n) :
    n.Prime := by
  have l : cyc n < r n := (YoungPowers.rangeC hn ho).2
  have t := Nat.totient_lt n hn
  have b : 2^x ≤ 2 := Nat.pow_le_pow_right (by decide : 0<2) (show x≤1 by omega)
  have f := Nat.mul_le_mul_right (cyc n) b
  obtain ⟨k,e⟩ := ord_dvd ho
  have p : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have u : k=1 := by
    by_cases z : k=0
    · rw [z,mul_zero] at e;omega
    by_contra! a
    have := Nat.mul_le_mul_left (r n) (show 2 ≤ k by omega)
    omega
  rw [u,mul_one] at e
  have w := weight_exact hn ho (fun _ => 1) 1 (fun _ _ => by decide) (fun _ _ => rfl)
    (by rw [sum_const,nsmul_eq_mul,U,← Nat.totient_eq_card_coprime];ring) (by omega)
  rw [units_even hn (fun _ => 1) (fun _ _ => rfl),Nat.cast_one,one_mul] at w
  have z := (mul_eq_zero.mp w.symm).resolve_right (by omega)
  exact (Nat.totient_eq_iff_prime (by omega)).mp (by omega)


lemma cycle_one : 0 < cyc 1 := by
  have h : ∃ k, 0 < k ∧ (step 1)^[k] 1 = 1 := by
    refine ⟨1,by decide,?_⟩
    rw [Function.iterate_one,step,oddPart,show 1+1 = 2 by rfl,Nat.prime_two.factorization_self]
    decide
  rw [cyc,dif_pos h];exact (Nat.find_spec h).1

lemma one_lt_of_minus (co : n.Coprime 10) {x : ℕ} (h : n-1=2^x*cyc n) : 1 < n := by
  have a := Nat.odd_iff.mp (odd10 co)
  by_contra! b
  have e : n=1 := by omega
  subst n
  exact (Nat.mul_pos (Nat.two_pow_pos x) cycle_one).ne' h.symm

theorem first_clause (n x : ℕ) (co : n.Coprime 10)
    (hx : x < 5) (h : n-1=2^x*cyc n) : n.Prime := by
  have h1 := one_lt_of_minus co h
  by_cases sm : x<2
  · exact first_two h1 (odd10 co) sm (Or.inl h)
  by_contra np
  by_cases low : n≤131072
  · exact (YoungReturn.early_both h1 low co np).1 hx h
  exact from_estimate (by omega) co np (by omega) hx (.inl h)

theorem decimal_small (n x : ℕ) (hn : 1 < n) (co : n.Coprime 10)
    (dec : orderOf (10:ZMod n) ∣ n-1) (hx : x<5)
    (h : n-1=2^x*cyc n ∨ n+1=2^x*cyc n) : n.Prime := by
  rcases h with h|h
  · exact first_clause _ _ co hx h
  by_cases sm : x<2
  · exact first_two hn (odd10 co) sm (Or.inr h)
  by_contra np
  by_cases low : n≤131072
  · exact ((YoungReturn.early_both hn low co np).2 dec).2 h
  exact from_estimate (by omega) co np (by omega) hx (.inr ⟨h,dec⟩)

end
end YoungHarmonics


open OMA.S_oeis_a225759 YoungHarmonics

theorem OMA.solution : OMA.R_oeis_a225759_R2.H1 := by
  intro n x co np hit
  have hn : 1 < n := hit.elim (one_lt_of_minus co) And.left
  have eq : n-1 = 2^x*cyc n ∨ n+1 = 2^x*cyc n := hit.imp_right (fun h => h.2.2)
  have ho := odd10 co
  refine ⟨?_,two_factors hn ho np x eq,?_,YoungReturn.cyc_digits hn ho⟩
  · by_contra! small
    rcases hit with h|⟨_,dec,h⟩
    · exact np (first_clause n x co small h)
    · exact np (decimal_small n x hn co dec small (.inr h))
  · intro dec
    by_contra! low
    obtain ⟨a,b⟩ := (YoungReturn.early_both (x:=x) hn low co np).2 dec
    exact eq.elim a b
