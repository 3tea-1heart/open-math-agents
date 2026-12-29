import OMAReductions.R_oeis_a225759_R2
import Mathlib

-- Credit: @jdehorty
-- Source: https://oeis.org/A225759
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/295738
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/264644

/-!
The dyadic composite bound is due to @para1lel, PR 295738, commit
b76eba75310b4ee10509de6d0640211e3439143b. The selected lemmas below
also credit @Aranduil and M. Alekseyev for the doubling orbit. The
presentation here extracts the counting argument into a separate step
and converts it to a uniform bound on the actual filtered set for every
sufficiently large cutoff, as required by the growth reduction.
-/

namespace YoungUpper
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

private noncomputable def H (n : ℕ) := (range (r n)).image fun i => (2:ZMod n)^i

private lemma card_H (n : ℕ) : (H n).card = r n := by
  rw [H,card_image_of_injOn,card_range]
  exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
    (mem_range.mp hi) (mem_range.mp hj)

private lemma val_sum (hn : 1 < n) (ho : Odd n) :
    ∑ a ∈ H n, a.val = cyc n * n := by
  rw [← mean hn ho,H,sum_image]
  · apply sum_congr rfl
    intro i _
    rw [← Nat.cast_ofNat (R := ZMod n) (n := 2),← Nat.cast_pow,ZMod.val_natCast]
  · exact fun i hi j hj => (IsPrimitiveRoot.orderOf (2:ZMod n)).pow_inj
      (mem_range.mp hi) (mem_range.mp hj)

private lemma closed {x y : ZMod n} (hx : x ∈ H n) (hy : y ∈ H n) : x*y ∈ H n := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  have pos := (mem_range.mp hi).trans_le (le_refl (r n))
  refine mem_image.mpr ⟨(i+j)%r n,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
  rw [← pow_add,r,pow_mod_orderOf]

private lemma unit_of_mem (ho : Odd n) {x : ZMod n} (hx : x ∈ H n) : IsUnit x := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have h := ZMod.isUnit_iff_coprime (2:ℕ) n |>.mpr (Nat.coprime_two_left.mpr ho)
  push_cast at h
  exact h.pow _

open scoped ComplexConjugate
open ZMod (stdAddChar)
section
variable [NeZero n]

private noncomputable def freq (a : ZMod n) := ∑ h ∈ H n, stdAddChar (a*h)

private lemma ortho (b : ZMod n) :
    ∑ a : ZMod n, stdAddChar (a*b) = if b = 0 then (n:ℂ) else 0 := by
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar _),ZMod.card]
  split <;> simp

private lemma parseval (n : ℕ) [NeZero n] :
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

private lemma same_freq (ho : Odd n) (k : ZMod n) {x : ZMod n} (hx : x ∈ H n) :
    freq (k*x) = freq k := by
  have inj : Function.Injective (x * ·) := (unit_of_mem ho hx).mul_right_injective
  have eq : (H n).image (x * ·) = H n := by
    apply eq_of_subset_of_card_le
    · exact image_subset_iff.mpr (fun _ hu => closed hx hu)
    · rw [card_image_of_injective _ inj]
  unfold freq
  conv_rhs => rw [← eq,sum_image inj.injOn]
  simp only [mul_assoc]

private lemma bound_mult (k b : ZMod n) :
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

private lemma freq_sq (hn : 1 < n) (ho : Odd n) (k : ZMod n) :
    ‖freq k‖^2 ≤ (n.gcd k.val:ℝ) * n := by
  have rp : 0 < (r n : ℝ) := by exact_mod_cast ord_pos hn ho
  apply le_of_mul_le_mul_left _ rp
  calc
    _ = ∑ x ∈ H n, ‖freq (k*x)‖^2 := by
      rw [sum_congr rfl (g := fun _ => ‖freq k‖^2) (fun x hx => by rw [same_freq ho k hx]),
        sum_const,nsmul_eq_mul,card_H]
    _ ≤ ∑ b : ZMod n, (n.gcd k.val:ℝ) * ‖freq b‖^2 := by
      rw [← sum_fiberwise (H n) (k * ·)]
      apply sum_le_sum
      intro b _
      rw [sum_congr rfl (g := fun _ => ‖freq b‖^2)
        (fun x hx => by rw [show k * x = b from (mem_filter.mp hx).2]),sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound_mult k b) (sq_nonneg _)
    _ = _ := by rw [← mul_sum,parseval];ring

private lemma freq_le (hn : 1 < n) (ho : Odd n) (k : ZMod n) :
    ‖freq k‖ ≤ (n.gcd k.val:ℝ) * Real.sqrt n := by
  have gd : (1 : ℝ) ≤ n.gcd k.val := by exact_mod_cast Nat.gcd_pos_of_pos_left k.val (by omega : 0 < n)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (freq_sq hn ho k).trans (mul_le_mul_of_nonneg_right (le_self_pow₀ gd (by decide)) (by positivity))

end

section
variable [NeZero n]

private noncomputable def saw (a : ZMod n) : ℂ :=
  ∑ b : ZMod n, (b.val:ℂ) * stdAddChar (a*b)

private lemma cross (hn : 1 < n) (ho : Odd n) :
    ∑ a : ZMod n, saw a * freq (-a) = (cyc n:ℂ)*n^2 := by
  have term (a : ZMod n) : saw a * freq (-a) =
      ∑ h ∈ H n, ∑ b : ZMod n, (b.val:ℂ) * stdAddChar (a*(b-h)) := by
    unfold saw freq
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_mul]
    simp only [mul_assoc,← AddChar.map_add_eq_mul,neg_mul,sub_eq_add_neg,mul_add,mul_neg]
  simp_rw [term]
  rw [sum_comm]
  calc
    _ = ∑ h ∈ H n, (h.val:ℂ) * n := by
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      simp only [← mul_sum,ortho,sub_eq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    _ = _ := by rw [← sum_mul,← Nat.cast_sum,val_sum hn ho,Nat.cast_mul];ring

private lemma zero_saw (n : ℕ) [NeZero n] :
    2*saw (0:ZMod n) = (n:ℂ)*(n-1) := by
  have neg (x : ZMod n) : (x.val:ℂ) + (-x).val = if x = 0 then 0 else (n:ℂ) := by
    rw [ZMod.neg_val]
    split
    · subst x;simp
    · rw [Nat.cast_sub x.val_lt.le]; ring
  have s : saw (0:ZMod n) = ∑ x : ZMod n, (x.val:ℂ) := by simp [saw]
  have t : saw (0:ZMod n) = ∑ x : ZMod n, ((-x).val:ℂ) := by
    rw [s]
    exact (Equiv.sum_comp (Equiv.neg (ZMod n)) (fun x => (x.val:ℂ))).symm
  rw [two_mul]
  conv_lhs => lhs; rw [s]
  rw [t,← sum_add_distrib]
  simp only [neg]
  simp_rw [show ∀ x : ZMod n, (if x = 0 then (0:ℂ) else n) = n - (if x = 0 then (n:ℂ) else 0)
    from fun x => by split <;> simp]
  simp only [sum_sub_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring

private lemma saw_neg (a : ZMod n) : saw (-a) = conj (saw a) := by
  simp only [saw,neg_mul,AddChar.map_neg_eq_conj,map_sum,map_mul,map_natCast]

private lemma freq_neg (a : ZMod n) : freq (-a) = conj (freq a) := by
  simp [freq,neg_mul,AddChar.map_neg_eq_conj]

private lemma derivative (hn : 1 < n) (a : ZMod n) (ha : a ≠ 0) :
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

private lemma chord (x : ℝ) (h : 0 ≤ x) (hx : x ≤ Real.pi / 2) :
    4 / Real.pi * x ≤ ‖Complex.exp (2 * (x:ℂ) * Complex.I) - 1‖ := by
  have decomp : (Complex.exp (2 * (x:ℂ) * Complex.I)-1) * Complex.exp ((↑(-x):ℂ) * Complex.I) =
      2 * (Real.sin x:ℂ) * Complex.I := by
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_neg,
      show 2 * (x:ℂ) * Complex.I + -(x:ℂ) * Complex.I = x * Complex.I by ring,
      Complex.exp_mul_I,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_sin]
    ring
  have hx' := Real.mul_le_sin h hx
  have e := congrArg norm decomp
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,norm_mul,Complex.norm_I,mul_one,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,show ‖(2:ℂ)‖ = 2 by norm_num] at e
  rw [e,show (4:ℝ)/Real.pi*x = 2*(2/Real.pi*x) by ring]
  exact mul_le_mul_of_nonneg_left (hx'.trans (le_abs_self _)) (by norm_num)

section
variable [NeZero n]

private lemma coef (hn : 1 < n) (a : ZMod n) (ha : a ≠ 0) (low : 2*a.val ≤ n) :
    ‖saw a‖ * (4*a.val) ≤ (n:ℝ)^2 := by
  have cn : (0:ℝ) < n := by positivity
  have b : 4 * (a.val:ℝ) / n ≤ ‖stdAddChar a - 1‖ := by
    have l : 2*(a.val:ℝ) ≤ n := by exact_mod_cast low
    have hd : Real.pi * a.val / n ≤ Real.pi / 2 := by
      rw [div_le_iff₀ cn]
      nlinarith [mul_le_mul_of_nonneg_left l Real.pi_pos.le]
    have h := chord _ (by positivity) hd
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_apply]
    rw [show (4:ℝ)/Real.pi*(Real.pi*a.val/n) = 4*a.val/n by field_simp] at h
    push_cast at h
    convert h using 4
    ring
  have eq := congrArg norm (derivative hn a ha)
  rw [norm_mul,Complex.norm_natCast] at eq
  have h := (mul_le_mul_of_nonneg_right b (norm_nonneg (saw a))).trans_eq eq
  rw [div_mul_eq_mul_div,div_le_iff₀ cn] at h
  rw [mul_comm,sq];exact h

end

section
variable [NeZero n]

private noncomputable def weight (a : ZMod n) : ℝ := n.gcd a.val / (a.val:ℝ)

omit [NeZero n] in
private lemma pos_val {a : ZMod n} (ha : a ≠ 0) : 0 < a.val :=
  Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero a).mp ha)

private lemma weight_sum (hn : 1 < n) :
    ∑ a ∈ (univ : Finset (ZMod n)).erase 0, weight a ≤
      (n.divisors.card:ℝ) * (1 + Real.log n) := by
  let T := (univ : Finset (ZMod n)).erase 0
  let D (a : ZMod n) := n.gcd a.val
  have hm : ∀ a ∈ T, D a ∈ n.divisors := fun a _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,by omega⟩
  rw [← sum_fiberwise_of_maps_to hm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun d hd => ?_
  let A := T.filter fun x => D x = d
  have dp : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) (by omega)
  have dv {a : ZMod n} (ha : a ∈ A) : d ∣ a.val := by
    rw [← (mem_filter.mp ha).2]; exact Nat.gcd_dvd_right _ _
  let f (a : ZMod n) := a.val / d
  have inj : Set.InjOn f A := by
    intro a ha b hb h
    apply ZMod.val_injective _
    exact (Nat.div_mul_cancel (dv ha)).symm.trans ((congrArg (· * d) h).trans (Nat.div_mul_cancel (dv hb)))
  have sub : A.image f ⊆ Icc 1 n := by
    intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have ap := pos_val (mem_erase.mp (mem_filter.mp ha).1).1
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ap (dv ha)) dp, (Nat.div_le_self _ _).trans a.val_lt.le⟩
  calc
    _ = ∑ k ∈ A.image f, (k:ℝ)⁻¹ := by
      rw [sum_image inj]
      refine sum_congr rfl fun a ha => ?_
      have de : n.gcd a.val = d := (mem_filter.mp ha).2
      have prod : (a.val:ℝ) = (f a:ℝ)*d := by exact_mod_cast (Nat.div_mul_cancel (dv ha)).symm
      rw [weight,de,prod,div_mul_eq_div_div,div_right_comm,div_self (by positivity),one_div]
    _ ≤ ∑ k ∈ Icc 1 n, (k:ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have h := harmonic_le_one_add_log n
      rw [harmonic_eq_sum_Icc] at h;push_cast at h;exact h

end

section
variable [NeZero n]

private lemma low_term (hn : 1 < n) (ho : Odd n) {a : ZMod n} (ha : a ≠ 0) (low : 2*a.val ≤ n) :
    4 * ‖saw a * freq (-a)‖ ≤ (n:ℝ)^2 * Real.sqrt n * weight a := by
  have ap : (0:ℝ) < a.val := by exact_mod_cast pos_val ha
  rw [norm_mul,freq_neg,Complex.norm_conj,weight,← mul_div_assoc,le_div_iff₀ ap]
  calc
    _ = ‖saw a‖ * (4*a.val) * ‖freq a‖ := by ring
    _ ≤ (n:ℝ)^2 * ((n.gcd a.val:ℝ) * Real.sqrt n) :=
      mul_le_mul (coef hn a ha low) (freq_le hn ho a) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

private lemma both_terms (hn : 1 < n) (ho : Odd n) {a : ZMod n} (ha : a ≠ 0) :
    4 * ‖saw a * freq (-a)‖ ≤ (n:ℝ)^2 * Real.sqrt n * (weight a + weight (-a)) := by
  have wp (x : ZMod n) : 0 ≤ weight x := by unfold weight; positivity
  have mp : 0 ≤ (n:ℝ)^2 * Real.sqrt n := by positivity
  by_cases h : 2*a.val ≤ n
  · exact (low_term hn ho ha h).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (wp _)) mp)
  · have l : 2*(-a).val ≤ n := by rw [ZMod.neg_val,if_neg ha];omega
    have b := low_term hn ho (neg_ne_zero.mpr ha) l
    rw [neg_neg,saw_neg,norm_mul,Complex.norm_conj] at b
    rw [norm_mul,freq_neg,Complex.norm_conj]
    exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (wp _)) mp)

private lemma off_zero (hn : 1 < n) (ho : Odd n) :
    4 * ‖∑ a ∈ (univ : Finset (ZMod n)).erase 0, saw a * freq (-a)‖ ≤
      (n:ℝ)^2 * Real.sqrt n * (2 * (n.divisors.card:ℝ) * (1 + Real.log n)) := by
  let T := (univ : Finset (ZMod n)).erase 0
  have t : ∑ a ∈ T, weight (-a) = ∑ a ∈ T, weight a := by
    refine sum_bij' (fun x _ => -x) (fun x _ => -x) ?_ ?_ (fun _ _ => neg_neg _)
      (fun _ _ => neg_neg _) (fun _ _ => rfl)
    all_goals intro x hx; simpa [T] using hx
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun a ha => both_terms hn ho (mem_erase.mp ha).1).trans ?_
  rw [← mul_sum,sum_add_distrib,t,← two_mul,mul_assoc 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (weight_sum hn) (by norm_num)) (by positivity)

end

private noncomputable def cost (n : ℕ) : ℝ :=
  Real.sqrt n * (n.divisors.card:ℝ) * (1 + Real.log n)

private lemma weighted_bound (hn : 1 < n) (ho : Odd n) :
    |(2*(cyc n:ℝ) - r n) * n + r n| ≤ n * cost n := by
  have : NeZero n := ⟨by omega⟩
  let U := (univ : Finset (ZMod n)).erase 0
  let err : ℝ := (2*(cyc n:ℝ) - r n) * n + r n
  have e : 2 * (∑ a ∈ U, saw a * freq (-a)) = (n:ℂ) * (err:ℂ) := by
    have z : freq (0:ZMod n) = (r n:ℂ) := by simp [freq,card_H]
    rw [show U = univ.erase 0 from rfl,sum_erase_eq_sub (mem_univ _),cross hn ho,
      neg_zero,z,mul_sub,← mul_assoc 2 (saw _),zero_saw]
    unfold err;push_cast;ring
  have ne := congrArg norm e
  rw [norm_mul,Complex.norm_two,norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at ne
  have c : 0 < (n:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < 2*(n:ℝ) by positivity)
  change 2*(n:ℝ) * |err| ≤ _
  rw [mul_assoc,← ne]
  calc
    _ = 4 * ‖∑ a ∈ U, saw a * freq (-a)‖ := by ring
    _ ≤ _ := (off_zero hn ho).trans_eq (by unfold cost;ring)

theorem cycle_discrepancy (hn : 1 < n) (ho : Odd n) :
    |2*(cyc n:ℝ) - r n| ≤ 1 + Real.sqrt n * (n.divisors.card:ℝ) * (1 + Real.log n) := by
  have rn : (r n:ℝ) ≤ n := by
    exact_mod_cast (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n)) (ord_dvd ho)).trans (Nat.totient_le _)
  have np : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply le_of_mul_le_mul_right _ np
  rw [← abs_of_pos np] -- replace the magnitude of the positive scaling factor below
  nth_rw 1 [← abs_mul]
  rw [abs_of_pos np,abs_le]
  have h := abs_le.mp (weighted_bound hn ho)
  change -((1+cost n)*n) ≤ _ ∧ _ ≤ (1+cost n)*n
  constructor <;> linarith [h.1,h.2,show (0:ℝ) ≤ r n by positivity]

private lemma mod_r (hn : 1 < n) (t : ℕ) : r n ∣ t ↔ 2^t ≡ 1 [MOD n] := by
  rw [r,ord_iff hn,Nat.ModEq,Nat.mod_eq_of_lt hn]

private lemma combine_ord {a b t : ℕ} (ha : 1 < a) (hb : 1 < b) (h : a.Coprime b)
    (hta : r a ∣ t) (htb : r b ∣ t) : r (a*b) ∣ t := by
  have ab : 1 < a*b := by nlinarith
  rw [mod_r ab,← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨(mod_r ha t).mp hta,(mod_r hb t).mp htb⟩

private lemma crt_index (n : ℕ) (hn : 1 < n) (ho : Odd n) :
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

private lemma index_dvd (hn : 1 < n) (ho : Odd n) :
    2^n.primeFactors.card * r n ∣ 2*n.totient := by
  obtain ⟨b,h,d⟩ := crt_index n hn ho
  rw [h,mul_left_comm]
  exact mul_dvd_mul_left _ d

private lemma missed {p : ℕ} (hp : p ∈ n.primeFactors) :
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

private lemma odd10 (co : n.Coprime 10) : Odd n :=
  Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_left (by decide : 2 ∣ 10) co.symm)

private lemma shorter (hn : 1 < n) (ho : Odd n) : cyc n < r n := by
  have : cyc n*n < r n*n := by
    rw [← mean hn ho]
    calc
      _ < ∑ _i ∈ range (r n), n := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (ord_pos hn ho).ne')
        fun i _ => Nat.mod_lt _ (by omega)
      _ = _ := by simp
  exact Nat.lt_of_mul_lt_mul_right this

private lemma log_ceil (hn : 1 < n) : 1 + Real.log n ≤ (Nat.log 2 n:ℝ) + 2 := by
  have a := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have b := Real.log_le_log np (show (n:ℝ) ≤ 2^(Nat.log 2 n + 1) by exact_mod_cast a.le)
  rw [Real.log_pow] at b
  push_cast at b
  nlinarith [Real.log_two_lt_d9, show (0:ℝ) ≤ Nat.log 2 n by positivity]

private def hit (n s : ℕ) := n-1 = s*cyc n ∨ n+1 = s*cyc n

private lemma two_primes (hn : 1 < n) (np : ¬n.Prime) (b : (n - n.totient)^3 < n^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q := by
  let p := n.minFac
  let q := n/p
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd _
  have pq : p ≤ q := Nat.minFac_le_div (by omega) np
  have eq : p*q = n := Nat.mul_div_cancel' pd
  refine ⟨p,q,pp,?_,pq,eq.symm⟩
  by_contra nq
  have qp : 1 < q := pp.one_lt.trans_le pq
  have fm : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd pd))
  have f : p^2 ≤ q := (Nat.pow_le_pow_left fm 2).trans (Nat.minFac_sq_le_self (by omega) nq)
  have j := missed (Nat.mem_primeFactors.mpr ⟨pp,pd,(by omega : n ≠ 0)⟩)
  have a : q ≤ n - n.totient := by
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [Nat.sub_mul,mul_comm q,eq];omega
  apply b.not_ge
  calc
    _ = p^2*q^2 := by rw [← mul_pow,eq]
    _ ≤ q*q^2 := Nat.mul_le_mul_right _ f
    _ = q^3 := by ring
    _ ≤ _ := Nat.pow_le_pow_left a _

open Filter

private lemma log_square (j : ℕ) (hj : 20 ≤ j) : 64*(j+1)^2 ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih => rw [pow_succ 2 j]; nlinarith

private lemma poly_small {k : ℕ} (hk : 2^20 ≤ k) :
    64*(Nat.log 2 k + 1)^2 ≤ k ∧ (k^10)^(3*Nat.log 2 k) ≤ 2^k := by
  have q := (log_square _ (Nat.le_log_of_pow_le (by decide : 1<2) hk)).trans
    (Nat.pow_log_le_self _ (by omega))
  refine ⟨q,?_⟩
  calc
    _ ≤ ((2^(Nat.log 2 k+1))^10)^(3*Nat.log 2 k) :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) k).le _) _
    _ ≤ _ := by rw [← pow_mul,← pow_mul];apply Nat.pow_le_pow_right (by decide); nlinarith

private lemma kpow {k : ℕ} (hk : 2^20 ≤ k) {e : ℕ} (he : e ≤ 10) : k^e ≤ 2^k := by
  have b := Nat.log_pos (by decide : 1<2) (show 2 ≤ k by omega)
  exact (Nat.pow_le_pow_right (show 0 < k by omega) he).trans
    ((Nat.le_self_pow (by omega : 3*Nat.log 2 k ≠ 0) _).trans (poly_small hk).2)

private lemma divs_general (hn : 1 < n) :
    n.divisors.card ≤ (Nat.log 2 n + 2)^n.primeFactors.card := by
  have nz : n ≠ 0 := by omega
  rw [Nat.card_divisors nz,← prod_const (s:=n.primeFactors)]
  apply prod_le_prod'
  intro p hp
  have pp := Nat.prime_of_mem_primeFactors hp
  have t : p^n.factorization p ∣ n := (pp.pow_dvd_iff_le_factorization nz).mpr le_rfl
  have := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((Nat.pow_le_pow_left pp.two_le _).trans (Nat.le_of_dvd (by omega) t))
  omega

private lemma index_control {k s : ℕ} (hn : 1 < n) (ho : Odd n)
    (hk : 2^20 ≤ k) (hs : s ≤ k^2) (h : hit n s) :
    2^n.primeFactors.card ≤ 2*s ∧ n.primeFactors.card ≤ 3 * Nat.log 2 k ∧
    ∃ j : ℕ, 0 < j ∧ j ≤ k^2 ∧ n.totient = r n*j := by
  have rp := ord_pos hn ho
  have tp := Nat.totient_pos.mpr (by omega : 0<n)
  unfold hit at h
  have sp : 0 < s := by by_contra! b;rw [show s=0 by omega,zero_mul] at h;omega
  have low : n ≤ s*r n := by have := Nat.mul_lt_mul_of_pos_left (shorter hn ho) sp;omega
  obtain ⟨j,e⟩ := ord_dvd ho
  have jp : 0 < j := Nat.pos_of_ne_zero fun t => by rw [t,mul_zero] at e;omega
  have js : j ≤ s := by
    apply Nat.le_of_mul_le_mul_left _ rp
    rw [← e,mul_comm];exact (Nat.totient_le _).trans low
  have a := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < 2) tp) (index_dvd hn ho)
  have b : 2^n.primeFactors.card ≤ 2*s := by
    apply Nat.le_of_mul_le_mul_right _ rp
    rw [mul_assoc]; have := Nat.totient_le n;omega
  refine ⟨b,?_,j,jp,js.trans hs,e⟩
  have c : 2^n.primeFactors.card ≤ 2^(3*Nat.log 2 k) := by
    rw [mul_comm 3,pow_mul]
    let u := 2^Nat.log 2 k
    have q : 8 ≤ u := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_log_of_pow_le (by decide : 1<2)
      (show 2^3 ≤ k by omega))
    have d : k ≤ u*2 := by unfold u;rw [← pow_succ];exact (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le
    change _ ≤ u^3
    nlinarith only [b,hs,Nat.pow_le_pow_left d 2,Nat.mul_le_mul_right (u^2) q]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp c

private lemma log_level {k : ℕ} (hi : n ≤ (2^k)^64) : Nat.log 2 n ≤ k*64 := by
  rw [← pow_mul] at hi
  exact (Nat.log_mono_right (b:=2) hi).trans_eq (Nat.log_pow (by decide : 1<2) _)

private lemma few_divs {k : ℕ} (hk : 2^20 ≤ k) (hi : n ≤ (2^k)^64) (hn : 1 < n)
    (few : n.primeFactors.card ≤ 3 * Nat.log 2 k) : n.divisors.card ≤ 2^k := by
  have a : Nat.log 2 n + 2 ≤ k^2 := by nlinarith [log_level hi]
  have b := a.trans (Nat.pow_le_pow_right (show 0<k by omega) (by decide : 2 ≤ 10))
  exact (divs_general hn).trans ((Nat.pow_le_pow_left b _).trans
    ((Nat.pow_le_pow_right (by positivity) few).trans (poly_small hk).2))

private lemma digit_error {k : ℕ} (hk : 2^20 ≤ k) (hn : 1 < n) (ho : Odd n) (hi : n ≤ (2^k)^64) :
    2*cyc n ≤ r n + (1+(2^k)^32*n.divisors.card*k^2) ∧
    r n ≤ 2*cyc n + (1+(2^k)^32*n.divisors.card*k^2) := by
  have sn : Real.sqrt n ≤ ((2:ℝ)^k)^32 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [← pow_mul];exact_mod_cast hi
  have a : Nat.log 2 n + 2 ≤ k^2 := by nlinarith [log_level hi]
  have l := (log_ceil hn).trans (show (Nat.log 2 n:ℝ)+2 ≤ (k:ℝ)^2 by exact_mod_cast a)
  have pos : 0 ≤ 1+Real.log n := by linarith [Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn.le)]
  have t := abs_le.mp ((cycle_discrepancy hn ho).trans (add_le_add (le_refl (1:ℝ))
    (mul_le_mul (mul_le_mul_of_nonneg_right sn (Nat.cast_nonneg n.divisors.card)) l pos (by positivity))))
  constructor
  · exact_mod_cast (show 2*(cyc n:ℝ) ≤ r n + (1+((2:ℝ)^k)^32*n.divisors.card*k^2) by linarith only [t.2])
  · exact_mod_cast (show (r n:ℝ) ≤ 2*cyc n + (1+((2:ℝ)^k)^32*n.divisors.card*k^2) by linarith only [t.1])

private lemma dyadic_error {k s j : ℕ} (hk : 2^20 ≤ k) (hn : 1 < n) (ho : Odd n)
    (hi : n ≤ (2^k)^64) (hs : s ≤ k^2) (hj : j ≤ k^2) (h : hit n s)
    (idx : n.totient = r n*j) :
    s*n.totient ≤ 2*j*n + k^7*(2^k)^32*n.divisors.card ∧
    2*j*n ≤ s*n.totient + k^7*(2^k)^32*n.divisors.card := by
  let u := (2^k)^32*n.divisors.card
  have un : 1 ≤ u := Nat.mul_pos (by positivity)
    (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd n,by omega⟩⟩)
  have bound : s*j*(1+u*k^2) + 2*j ≤ k^7*u := by
    have b := Nat.mul_le_mul_right (1+u*k^2) (Nat.mul_le_mul hs hj)
    have c : 2*j ≤ 2*k^4*u := by
      have j4 := hj.trans (Nat.pow_le_pow_right (show 0<k by omega) (by decide : 2≤4))
      exact (Nat.mul_le_mul_left _ j4).trans (Nat.le_mul_of_pos_right _ un)
    have d := Nat.mul_le_mul_left (k^4) un
    have w := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (show 0<k by omega) (by decide : 4 ≤ 6))
    have z := Nat.mul_le_mul_right (k^6*u) (show 4 ≤ k by omega)
    linarith only [b,c,d,w,z]
  have t1 : 2*cyc n ≤ r n + (1+u*k^2) := (digit_error hk hn ho hi).1
  have t2 : r n ≤ 2*cyc n + (1+u*k^2) := (digit_error hk hn ho hi).2
  unfold hit at h
  have z := Nat.mul_le_mul_left (2*j) (show n ≤ s*cyc n+1 by omega)
  have y := Nat.mul_le_mul_left (2*j) (show s*cyc n ≤ n+1 by omega)
  rw [idx,mul_assoc (k^7)]
  change s*(r n*j) ≤ 2*j*n + k^7*u ∧ 2*j*n ≤ s*(r n*j)+k^7*u
  constructor
  · linarith only [bound,y,Nat.mul_le_mul_left (s*j) t2]
  · linarith only [bound,z,Nat.mul_le_mul_left (s*j) t1]

private lemma tight {k : ℕ} (hk : 2^20 ≤ k) (hn : 1 < n) (hi : n ≤ (2^k)^64)
    (few : n.primeFactors.card ≤ 3 * Nat.log 2 k) : k^7*(2^k)^32*n.divisors.card ≤ (2^k)^36 := by
  calc
    _ ≤ (2^k)*(2^k)^32*(2^k) := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (kpow hk (by decide))) (few_divs hk hi hn few)
    _ = (2^k)^34 := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by positivity) (by decide)

private lemma min_size {k : ℕ} (hk : 2^20 ≤ k) (lo : (2^k)^64 ≤ n*k^2) : (2^k)^63 ≤ n := by
  apply Nat.le_of_mul_le_mul_right _ (show 0<2^k by positivity)
  rw [← pow_succ];exact lo.trans (Nat.mul_le_mul_left n (kpow hk (by decide)))

private lemma semishape {k : ℕ} (hk : 2^20 ≤ k) (lo : (2^k)^63 ≤ n) (hi : n ≤ (2^k)^64)
    (np : ¬n.Prime) (small : n-n.totient ≤ (2^k)^36)
    (precise : n-n.totient ≤ k^7*(2^k)^32*n.divisors.card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n=p*q ∧ q ≤ k^10*(2^k)^32 := by
  have tp : 1 < 2^k := Nat.one_lt_pow (by omega) (by decide)
  have hn : 1 < n := (Nat.one_lt_pow (by decide : 63 ≠ 0) tp).trans_le lo
  have cb : (n - n.totient)^3 < n^2 := by
    refine (Nat.pow_le_pow_left small 3).trans_lt (lt_of_lt_of_le ?_ (Nat.pow_le_pow_left lo 2))
    rw [← pow_mul (2^k) 36 3,← pow_mul (2^k) 63 2]
    exact Nat.pow_lt_pow_right tp (by decide : 36*3 < 63*2)
  obtain ⟨p,q,pp,qp,pq,e⟩ := two_primes hn np cb
  refine ⟨p,q,pp,qp,pq,e,?_⟩
  have a : n.primeFactors.card ≤ 2 := by
    rw [e,Nat.primeFactors_mul pp.ne_zero qp.ne_zero,pp.primeFactors,qp.primeFactors]
    exact (card_union_le _ _).trans (by simp)
  have b : n.divisors.card ≤ k^3 := by
    calc
      _ ≤ _ := divs_general hn
      _ ≤ (65*k)^2 := (Nat.pow_le_pow_left (by have := log_level hi;omega) _).trans
        (Nat.pow_le_pow_right (by omega) a)
      _ ≤ k^3 := by rw [mul_pow,pow_succ k 2,mul_comm (k^2)];exact Nat.mul_le_mul_right _ (by omega)
  have t := missed (Nat.mem_primeFactors.mpr ⟨pp,show p ∣ n by rw [e];exact dvd_mul_right _ _,(by omega : n ≠ 0)⟩)
  have u : q ≤ n-n.totient := by
    apply Nat.le_of_mul_le_mul_right _ pp.pos
    rw [Nat.sub_mul,mul_comm q,← e];omega
  exact u.trans (precise.trans ((Nat.mul_le_mul_left _ b).trans_eq (by ring)))

private lemma rough_product_error (P : Finset ℕ) (L : ℕ) (hP : ∀ p ∈ P, L < p) :
    L * (∏ p ∈ P, p) ≤ L * (∏ p ∈ P, (p - 1)) + P.card * (∏ p ∈ P, p) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a P ha ih =>
    have h : L < a := hP a (mem_insert_self _ _)
    have h' := ih (fun p hp => hP p (mem_insert_of_mem hp))
    let A := ∏ p ∈ P, p
    let B := ∏ p ∈ P, (p - 1)
    rw [prod_insert ha, prod_insert ha, card_insert_of_notMem ha]
    calc
      L * (a * A) = (a - 1) * (L * A) + L * A := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel (Nat.one_le_of_lt h)]
        ac_rfl
      _ ≤ (a - 1) * (L * B + P.card * A) + a * A :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h') (Nat.mul_le_mul_right _ h.le)
      _ = (a - 1) * (L * B) + (a - 1) * (P.card * A) + a * A := by rw [Nat.mul_add]
      _ ≤ (a - 1) * (L * B) + a * (P.card * A) + a * A :=
        Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le a 1)) _) _
      _ = L * ((a - 1) * B) + (P.card + 1) * (a * A) := by ring

private lemma rough_cancel_product {x z L k A B : ℕ} (ha : 0 < A) (hb : B ≤ A)
    (err : L * A ≤ L * B + k * A) (h : z * A = x * B) :
    z ≤ x ∧ x * L ≤ z * L + x * k := by
  refine ⟨Nat.le_of_mul_le_mul_right (h.le.trans (Nat.mul_le_mul_left _ hb)) ha,
    Nat.le_of_mul_le_mul_right ?_ ha⟩
  calc
    x * L * A = x * (L * A) := Nat.mul_assoc _ _ _
    _ ≤ x * (L * B + k * A) := Nat.mul_le_mul_left _ err
    _ = x * B * L + x * k * A := by ring
    _ = (z * L + x * k) * A := by rw [← h]; ring

private lemma rough_round {x y z n e k L : ℕ} (e1 : z ≤ y * n + e) (e2 : y * n ≤ z + e)
    (he : e * L < n) (hx : x * k < L) (lo : z ≤ x * n)
    (hi : x * n * L ≤ z * L + x * n * k) : x = y := by
  have err : e * L + x * n * k < n * L := calc
    _ < n + x * n * k := Nat.add_lt_add_right he _
    _ = (x * k + 1) * n := by ring
    _ ≤ L * n := Nat.mul_le_mul_right _ hx
    _ = n * L := Nat.mul_comm _ _
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_add_one
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    apply Nat.lt_of_mul_lt_mul_right (a := L)
    calc
      x * n * L ≤ z * L + x * n * k := hi
      _ ≤ (y * n + e) * L + x * n * k := Nat.add_le_add_right (Nat.mul_le_mul_right _ e1) _
      _ = y * n * L + (e * L + x * n * k) := by rw [Nat.add_mul, Nat.add_assoc]
      _ < y * n * L + n * L := Nat.add_lt_add_left err _
      _ = (y + 1) * n * L := by rw [Nat.add_one_mul, Nat.add_mul]
  · apply Nat.le_of_lt_add_one
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    calc
      y * n ≤ z + e := e2
      _ ≤ x * n + e := Nat.add_le_add_right lo _
      _ < x * n + n := Nat.add_lt_add_left ((Nat.le_mul_of_pos_right e (Nat.zero_lt_of_lt hx)).trans_lt he) _
      _ = (x + 1) * n := (Nat.add_one_mul _ _).symm

private lemma rational_eq {k n s j : ℕ} (hk : 10 ≤ k) (nk : (2^k)^63 ≤ n)
    (ho : Odd n) (s2 : ∃ x : ℕ, s = 2^x)
    (e1 : s*n.totient ≤ 2*j*n + (2^k)^36) (e2 : 2*j*n ≤ s*n.totient + (2^k)^36)
    (wc : n.primeFactors.card ≤ k) (S : Finset ℕ) (hs : S ⊆ n.primeFactors)
    (hd : (∏ p ∈ S, p) ≤ 2^k) (L : ℕ) (lu : L ≤ (2^k)^4)
    (ll : s*(∏ p ∈ S, p)*k < L) (gap : ∀ p ∈ n.primeFactors \ S, L < p) : s = 2*j := by
  let T := 2 ^ k
  let P := n.primeFactors \ S
  let d := ∏ p ∈ S, p
  let b := ∏ p ∈ S, (p - 1)
  let A := ∏ p ∈ P, p
  let B := ∏ p ∈ P, (p - 1)
  have kt : k < T := Nat.lt_two_pow_self
  have ht : 1 < T := lt_of_le_of_lt (by omega : 1 ≤ k) kt
  change d ≤ T at hd
  have hb : b ≤ d := prod_le_prod' fun p _ => Nat.sub_le p 1
  have bp : 0 < b := prod_pos fun _ hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors (hs hp)).one_lt
  have ha : 0 < A := prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos
  have hba : B ≤ A := prod_le_prod' fun p _ => Nat.sub_le p 1
  have err : L * A ≤ L * B + k * A := by
    exact (rough_product_error P L gap).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans wc)) _)
  have hφ : n.totient * (d * A) = n * (b * B) := by
    have h := Nat.totient_mul_prod_primeFactors n
    rw [← prod_sdiff (f:=fun p => p) hs,← prod_sdiff (f:=fun p => p-1) hs,
      mul_comm (∏ p ∈ P, p),mul_comm (∏ p ∈ P, (p-1))] at h
    exact h
  have hscaled : s * n.totient * d * A = s * b * n * B := calc
    _ = s * (n.totient * (d * A)) := by ac_rfl
    _ = s * (n * (b * B)) := congrArg (s * ·) hφ
    _ = s * b * n * B := by ac_rfl
  obtain ⟨lo, hi⟩ := rough_cancel_product ha hba err hscaled
  have he : T^36 * d * L < n := calc
    _ ≤ T^36 * T * T^4 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hd) lu
    _ = T^41 := by rw [← Nat.pow_succ, ← Nat.pow_add]
    _ < T^63 := Nat.pow_lt_pow_right ht (by decide)
    _ ≤ n := nk
  have hx : s * b * k < L := (Nat.mul_le_mul_right k (Nat.mul_le_mul_left s hb)).trans_lt ll
  have hclose : s * b = 2 * j * d := by
    refine rough_round ?_ ?_ he hx lo hi
    · rw [mul_right_comm (2 * j) d n, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ e1
    · rw [mul_right_comm (2 * j) d n, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ e2
  have hdvd : d ∣ n := dvd_trans
    (prod_dvd_prod_of_subset S n.primeFactors (fun p => p) hs)
    (Nat.prod_primeFactors_dvd n)
  have cop : d.Coprime s := by
    obtain ⟨x, hx⟩ := s2
    rw [hx]
    exact (ho.coprime_two_right.of_dvd_left hdvd).pow_right x
  have db : d ∣ b := cop.dvd_of_dvd_mul_left ⟨2 * j, hclose.trans (Nat.mul_comm _ _)⟩
  have bd : b = d := Nat.le_antisymm hb (Nat.le_of_dvd bp db)
  rw [← bd] at hclose
  exact Nat.mul_right_cancel bp hclose
private lemma rough_eq {k n s j : ℕ} (hk : 10 ≤ k) (nk : (2^k)^63 ≤ n)
    (ho : Odd n) (sp : 0 < s) (sb : s ≤ k^2) (s2 : ∃ x : ℕ, s = 2^x)
    (e1 : s*n.totient ≤ 2*j*n + (2^k)^36) (e2 : 2*j*n ≤ s*n.totient + (2^k)^36)
    (small : (k^10)^n.primeFactors.card ≤ 2^k) (wc : n.primeFactors.card ≤ k)
    (gap : ∀ p ∈ n.primeFactors, p ≤ k^10 ∨ (2^k)^4 < p) : s = 2*j := by
  let S := n.primeFactors.filter (fun p => p ≤ k^10)
  let d := ∏ p ∈ S, p
  have hd : d ≤ 2^k := calc
    _ ≤ ∏ _p ∈ S, k^10 := prod_le_prod' fun p hp => (mem_filter.mp hp).2
    _ = (k^10)^S.card := prod_const _
    _ ≤ (k^10)^n.primeFactors.card :=
      Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < k)) (card_filter_le _ _)
    _ ≤ _ := small
  refine rational_eq hk nk ho s2 e1 e2 wc S (filter_subset _ _) hd ((2^k)^4) le_rfl ?_ ?_
  · have kt : k < 2^k := Nat.lt_two_pow_self
    have pos : 0 < d := prod_pos fun p hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    calc
      _ < s*d*2^k := Nat.mul_lt_mul_of_pos_left kt (Nat.mul_pos sp pos)
      _ ≤ (2^k)^2*2^k*2^k := Nat.mul_le_mul_right _
        (Nat.mul_le_mul (sb.trans (Nat.pow_le_pow_left kt.le _)) hd)
      _ = (2^k)^4 := by ring
  · intro p hp
    obtain ⟨h,m⟩ := mem_sdiff.mp hp
    exact (gap p h).resolve_left (fun b => m (mem_filter.mpr ⟨h,b⟩))

private lemma separated {k s : ℕ} (a : 2^n.primeFactors.card ≤ 2*s)
    (hs : 8*s*(Nat.log 2 k+1) ≤ k) :
    ∃ S : Finset ℕ, S ⊆ n.primeFactors ∧ (∏ p ∈ S, p) ≤ 2^k ∧
      ∀ p ∈ n.primeFactors \ S, k^4*(∏ q ∈ S, q) < p := by
  let Q := n.primeFactors.powerset.filter fun H => (∏ p ∈ H, p) ≤ (k^4)^(2^H.card-1)
  obtain ⟨S,hsq,mx⟩ := exists_max_image Q card ⟨∅,by simp [Q]⟩
  obtain ⟨h,b⟩ := mem_filter.mp hsq
  have sub := mem_powerset.mp h
  refine ⟨S,sub,?_,?_⟩
  · have w := (Nat.pow_le_pow_right (by decide : 0 < 2) (card_le_card sub)).trans a
    have z := Nat.mul_le_mul_left ((Nat.log 2 k+1)*4) ((Nat.sub_le (2^S.card) 1).trans w)
    calc
      _ ≤ _ := b
      _ ≤ ((2^(Nat.log 2 k+1))^4)^(2^S.card-1) :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1<2) _).le _) _
      _ ≤ _ := by rw [← pow_mul,← pow_mul];apply Nat.pow_le_pow_right (by decide);linarith only [hs,z]
  · intro p hp
    obtain ⟨hp,hpS⟩ := mem_sdiff.mp hp
    by_contra! v
    suffices insert p S ∈ Q by
      have t := mx _ this
      rw [card_insert_of_notMem hpS] at t;omega
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp sub),?_⟩
    rw [prod_insert hpS,card_insert_of_notMem hpS]
    calc
      _ ≤ (k^4 * (k^4)^(2^S.card-1)) * (k^4)^(2^S.card-1) :=
        Nat.mul_le_mul (v.trans (Nat.mul_le_mul_left _ b)) b
      _ = _ := by
        rw [← pow_succ',← pow_add,pow_succ 2 S.card]
        congr 1;have := Nat.two_pow_pos S.card;omega

private lemma narrow_eq {k n s j : ℕ} (hk : 2^20 ≤ k) (nk : (2^k)^63 ≤ n)
    (ho : Odd n) (sb : s ≤ k^2) (s2 : ∃ x : ℕ, s = 2^x)
    (e1 : s*n.totient ≤ 2*j*n + (2^k)^36) (e2 : 2*j*n ≤ s*n.totient + (2^k)^36)
    (wc : n.primeFactors.card ≤ k) (a : 2^n.primeFactors.card ≤ 2*s)
    (hs : 8*s*(Nat.log 2 k+1) ≤ k) : s = 2*j := by
  obtain ⟨S,sub,hd,gap⟩ := separated a hs
  refine rational_eq (by omega) nk ho s2 e1 e2 wc S sub hd _ ?_ ?_ gap
  · exact (Nat.mul_le_mul (kpow hk (by decide : 4≤10)) hd).trans
      (by rw [← sq];exact Nat.pow_le_pow_right (by positivity) (by decide))
  · have pos : 0 < ∏ q ∈ S, q := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (sub hp)).pos
    rw [mul_right_comm s]
    exact Nat.mul_lt_mul_of_pos_right ((Nat.mul_le_mul_right _ sb).trans_lt
      (by rw [← pow_succ];exact Nat.pow_lt_pow_right (by omega) (by decide : 3<4))) pos


private lemma semis_prime_bound : ∀ᶠ k : ℕ in atTop, ∀ x : ℕ,
    2^(k*16) ≤ x → x.primeCounting * k ≤ x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (tendsto_natCast_atTop_atTop.eventually
      (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with k hk hk0
  intro x hx
  have hkx : k ≤ x := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ k*16))).trans hx
  have hc := hN x (hk.trans hkx)
  rw [Nat.floor_natCast] at hc
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hl : 4 * (k : ℝ) ≤ Real.log x := by
    have hpow : (2 : ℝ)^(k*16) ≤ x := by exact_mod_cast hx
    refine le_trans ?_ (Real.log_le_log (by positivity) hpow)
    rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linarith [mul_lt_mul_of_pos_left Real.log_two_gt_d9 hkpos]
  have hlog : 0 < Real.log x := lt_of_lt_of_le (by positivity) hl
  have hfour : Real.log 4 + 1 ≤ 4 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h : (x.primeCounting : ℝ) * k ≤ x := by
    apply le_of_mul_le_mul_right _ hlog
    calc
      _ = (↑x.primeCounting * Real.log x) * k := by ring
      _ ≤ ((Real.log 4 + 1) * x) * k :=
        mul_le_mul_of_nonneg_right ((le_div_iff₀ hlog).1 hc) hkpos.le
      _ = (x : ℝ) * ((Real.log 4 + 1) * k) := by ring
      _ ≤ (x : ℝ) * Real.log x := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hfour hkpos.le).trans hl) (Nat.cast_nonneg x)
  exact_mod_cast h

private lemma semis_count : ∀ᶠ k : ℕ in Filter.atTop, ∀ E : Finset ℕ,
    (∀ n ∈ E, (2^k)^64 ≤ n*k^2 ∧ n ≤ (2^k)^64 ∧
       ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p*q ∧ q ≤ k^10*(2^k)^32) →
    E.card * k^2 ≤ (1000*(Nat.log 2 k + 1))*(2^k)^64 := by
  filter_upwards [semis_prime_bound, eventually_ge_atTop 2] with k hk hk2
  intro E hE
  let L := Nat.log 2 k + 1
  let I := Icc (k*32 - (L+1)) (k*32 + L*10)
  let B := fun i : ℕ => ((Nat.primesLE (2^(k*64-i))) ×ˢ
    (Nat.primesLE (2^(i+1)))).image (fun z => z.1 * z.2)
  have hL : L ≤ k+1 := Nat.succ_le_succ (Nat.log_le_self 2 k)
  have hmargin : k*32 + L*10 ≤ k*48 := by omega
  have hcover : E ⊆ I.biUnion B := by
    intro n hn
    obtain ⟨hlo, hhi, p, q, hp, hq, hpq, rfl, hqmax⟩ := hE n hn
    let i := Nat.log 2 q
    have hqlo : 2^i ≤ q := Nat.pow_log_le_self 2 hq.ne_zero
    have hqhi : q ≤ 2^(i+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
    have hkhi : k ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
    have hu : i ≤ k*32 + L*10 := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      rw [pow_add, pow_mul, pow_mul, mul_comm]
      exact hqlo.trans (hqmax.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hkhi 10)))
    have hd : k*32 ≤ i+1+L := by
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1
      rw [pow_add]
      refine le_trans ?_ (Nat.mul_le_mul hqhi hkhi)
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).1
      rw [pow_mul, ← pow_mul, mul_pow, sq q]
      exact hlo.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right q hpq))
    have hpmax : p ≤ 2^(k*64-i) := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^i)
      rw [← pow_add, Nat.sub_add_cancel (by omega : i ≤ k*64), pow_mul]
      exact (Nat.mul_le_mul_left p hqlo).trans hhi
    refine mem_biUnion.2 ⟨i, mem_Icc.2 ⟨by omega, hu⟩, ?_⟩
    exact mem_image.2 ⟨(p, q), mem_product.2 ⟨Nat.mem_primesLE.2 ⟨hpmax, hp⟩,
      Nat.mem_primesLE.2 ⟨hqhi, hq⟩⟩, rfl⟩
  have hbin : ∀ i ∈ I, (B i).card * k^2 ≤ 2 * (2^k)^64 := by
    intro i hi
    obtain ⟨hil, hiu⟩ := mem_Icc.1 hi
    have hleft := hk (2^(k*64-i)) (Nat.pow_le_pow_right (by decide) (by omega))
    have hright := hk (2^(i+1)) (Nat.pow_le_pow_right (by decide) (by omega))
    unfold B
    refine (Nat.mul_le_mul_right _ card_image_le).trans ?_
    rw [card_product, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      sq k, mul_mul_mul_comm]
    refine (Nat.mul_le_mul hleft hright).trans ?_
    rw [← pow_add, show k*64-i+(i+1) = k*64+1 by omega, pow_succ, pow_mul, mul_comm]
  have hI : I.card * 2 ≤ 1000*L := by
    unfold I
    rw [Nat.card_Icc]
    omega
  refine (Nat.mul_le_mul_right _ ((card_le_card hcover).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_card_nsmul I _ _ hbin).trans ?_
  rw [smul_eq_mul, ← mul_assoc]
  exact Nat.mul_le_mul_right _ hI

private def medium_fit (T m s j p : ℕ) : Prop :=
  let X := T^27 * (s * m.totient)
  let Y := T^27 * (2 * j * m)
  0 < p ∧ p ≤ T^4 ∧ X * p ≤ Y * p + X + m * p ∧ Y * p + X ≤ X * p + m * p

private lemma medium_scale {T n p a m s j : ℕ}
    (hT : 2 < T) (hl : T^63 ≤ n) (hp : p.Prime) (hpT : p ≤ T^4)
    (ha : 0 < a) (hc : p.Coprime m) (he : n = p^a * m)
    (hu : s * n.totient ≤ 2 * j * n + T^36)
    (hd : 2 * j * n ≤ s * n.totient + T^36) : medium_fit T m s j p := by
  have hn : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by omega : 0 < T)) hl
  have herr : T^36 * T^27 ≤ n := by rw [← pow_add]; exact hl
  have hu' : s * n.totient * T^27 ≤ 2 * j * n * T^27 + n := by
    refine (Nat.mul_le_mul_right _ hu).trans ?_
    rw [add_mul]
    exact Nat.add_le_add_left herr _
  have hd' : 2 * j * n * T^27 ≤ s * n.totient * T^27 + n := by
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [add_mul]
    exact Nat.add_le_add_left herr _
  have hpp : (p^a).totient * p + p^a = p^a * p := by
    rw [Nat.totient_prime_pow hp ha, mul_right_comm _ _ p, ← pow_succ,
      Nat.sub_add_cancel ha, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
  let X := T^27 * (s * m.totient)
  let Y := T^27 * (2 * j * m)
  have hid : s * n.totient * T^27 * (m * p) + X * n = X * p * n := by
    rw [he, Nat.totient_mul (hc.pow_left a)]
    calc
      _ = ((p^a).totient * p + p^a) * (X * m) := by dsimp [X]; ring
      _ = _ := by rw [hpp]; ring
  refine ⟨hp.pos, hpT, ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_right _ hn
    rw [← hid]
    refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ hu') _).trans ?_
    exact le_of_eq (by dsimp [X, Y]; ring)
  · apply Nat.le_of_mul_le_mul_right _ hn
    rw [add_mul (X * p), ← hid]
    convert Nat.add_le_add_right (Nat.mul_le_mul_right (m * p) hd') (X * n) using 1 <;>
      (dsimp [X, Y]; ring)

private lemma medium_no_lt {T m s j p q : ℕ} (hT : 2 < T) (hm : 0 < m) (hj : 0 < j)
    (hp : medium_fit T m s j p) (hq : medium_fit T m s j q) : ¬p < q := by
  intro hpq
  let X := T^27 * (s * m.totient)
  let Y := T^27 * (2 * j * m)
  have hy : T^27 * m + T^27 * m ≤ Y := calc
    _ = T^27 * (2 * 1 * m) := by ring
    _ ≤ Y := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hj))
  have hxy : Y ≤ X + m := by
    apply Nat.le_of_mul_le_mul_right _ hp.1
    rw [add_mul]
    exact (Nat.le_add_right _ _).trans hp.2.2.2
  have hm' : m ≤ T^27 * m := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega : 0 < T))
  have hx : T^27 * m ≤ X := by omega
  have hcross : X * q ≤ X * p + 2 * m * p * q := by
    apply Nat.le_of_add_le_add_left (a := (X + Y) * p * q)
    convert Nat.add_le_add (Nat.mul_le_mul_right q hp.2.2.2)
      (Nat.mul_le_mul_right p hq.2.2.1) using 1 <;> (dsimp [X, Y]; ring)
  have hincr : X * p + X ≤ X * q := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hpq
  have hsmall : X ≤ 2 * m * p * q := Nat.le_of_add_le_add_left (hincr.trans hcross)
  have hgap : 2 * p * q < T^27 := calc
    _ ≤ 2 * (T^4 * T^4) := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hp.2.1 hq.2.1)
    _ < T * (T^4 * T^4) := Nat.mul_lt_mul_of_pos_right hT (by positivity)
    _ = T^9 := by ring
    _ ≤ T^27 := Nat.pow_le_pow_right (by omega) (by decide)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hgap hm))
    (hx.trans (hsmall.trans (le_of_eq (by ring))))

private lemma medium_count : ∀ᶠ k : ℕ in Filter.atTop, ∀ E : Finset ℕ,
    (∀ n ∈ E, (2^k)^63 ≤ n ∧ n ≤ (2^k)^64 ∧
      (∃ p ∈ n.primeFactors, k^10 < p ∧ p ≤ (2^k)^4) ∧
      ∃ s j : ℕ, 0 < s ∧ s ≤ k^2 ∧ 0 < j ∧ j ≤ k^2 ∧
        s*n.totient ≤ 2*j*n + (2^k)^36 ∧ 2*j*n ≤ s*n.totient + (2^k)^36) →
    E.card * k^2 ≤ (2^k)^64 := by
  filter_upwards [eventually_ge_atTop (4 : ℕ)] with k hk
  intro E hE
  let T := 2^k
  have hT : 2 < T := lt_of_lt_of_le (show 2 < 2^4 by decide) (Nat.pow_le_pow_right (by decide) hk)
  let R := Ioc 0 (T^64 / k^10) ×ˢ Ioc 0 (k^2) ×ˢ Ioc 0 (k^2) ×ˢ Ioc 0 (k*64)
  have hall : ∀ n : E, ∃ t ∈ R, ∃ p : ℕ,
      n.val = p ^ t.2.2.2 * t.1 ∧ medium_fit T t.1 t.2.1 t.2.2.1 p := by
    intro n
    obtain ⟨hl, hu, ⟨p, hpf, hkp, hpT⟩, s, j, hs, hsk, hj, hjk, up, dn⟩ := hE n.val n.property
    obtain ⟨hp, hd, hn⟩ := Nat.mem_primeFactors.mp hpf
    obtain ⟨a, m, hc, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
    have ha : 0 < a := Nat.pos_of_ne_zero (fun hz => hc (by simpa [he, hz] using hd))
    have hm : 0 < m := Nat.pos_of_ne_zero (fun hz => hn (by rw [he, hz, mul_zero]))
    have hN : p^a * m ≤ T^64 := he.ge.trans hu
    have hmk : m ≤ T^64 / k^10 := by
      apply (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < k))).2
      rw [mul_comm]
      exact (Nat.mul_le_mul_right _ (hkp.le.trans (Nat.le_self_pow ha.ne' p))).trans hN
    have hak : a ≤ k * 64 := by
      apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hp.two_le a).trans ((Nat.le_mul_of_pos_right _ hm).trans hN)
    refine ⟨(m, s, j, a), ?_, p, he, medium_scale hT hl hp hpT ha (hp.coprime_iff_not_dvd.mpr hc) he up dn⟩
    simp only [R, mem_product, mem_Ioc]
    exact ⟨⟨hm, hmk⟩, ⟨hs, hsk⟩, ⟨hj, hjk⟩, ha, hak⟩
  choose f hf using hall
  have hcard : E.attach.card ≤ R.card := by
    apply card_le_card_of_injOn f
    · exact fun n _ => (hf n).1
    intro n _ n' _ heq
    have h := (hf n).2
    rw [heq] at h
    obtain ⟨p, hn, hp⟩ := h
    obtain ⟨ht, q, hn', hq⟩ := hf n'
    simp only [R, mem_product, mem_Ioc] at ht
    have hm := ht.1.1
    have hj := ht.2.2.1.1
    have he : p = q := le_antisymm (le_of_not_gt (medium_no_lt hT hm hj hq hp))
      (le_of_not_gt (medium_no_lt hT hm hj hp hq))
    exact Subtype.ext (hn.trans (by rw [he]; exact hn'.symm))
  simp only [card_attach, R, card_product, Nat.card_Ioc, Nat.sub_zero] at hcard
  calc
    E.card * k^2 ≤ T^64 / k^10 * (k^2 * (k^2 * (k*64))) * k^2 := Nat.mul_le_mul_right _ hcard
    _ = T^64 / k^10 * (64 * k^7) := by ring
    _ ≤ T^64 / k^10 * (k^3 * k^7) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 3))
    _ ≤ T^64 := by rw [← pow_add]; exact Nat.div_mul_le_self _ _
private lemma pool_small {k : ℕ} (hk : 2^20 ≤ k) (E : Finset ℕ)
    (h : ∀ n ∈ E, n*k^2 < (2^k)^64) : E.card*k^2 ≤ 2*(2^k)^64 := by
  have k2 : 0 < k^2 := by positivity
  have sub : E ⊆ range ((2^k)^64/k^2 + 1) := fun x hx => mem_range.mpr
    (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le k2).mpr (h x hx).le))
  have b := Nat.mul_le_mul_right (k^2) (card_le_card sub)
  rw [card_range,add_mul,one_mul] at b
  have t := (kpow hk (by decide : 2≤10)).trans (Nat.le_self_pow (by decide : (64:ℕ) ≠ 0) _)
  have := Nat.div_mul_le_self ((2^k)^64) (k^2)
  omega

private lemma pool_tail {k : ℕ} (hk : 2^20 ≤ k) (E : Finset ℕ)
    (h : ∀ n ∈ E, 1 < n ∧ n ≤ (2^k)^64 ∧ ∃ x : ℕ, k^2 < 2^x ∧ n-1 = 2^x*cyc n) :
    E.card*k^2 ≤ (2^k)^64 := by
  let d := 2^(Nat.log 2 (k^2)+1)
  have sub : E.card ≤ ((range ((2^k)^64)).filter (fun i => d ∣ i+1)).card := by
    apply card_le_card_of_injOn (fun n => n-2)
    · intro n hn
      obtain ⟨l,u,x,lb,e⟩ := h n hn
      have dv := Nat.log_lt_of_lt_pow (by positivity : k^2 ≠ 0) lb
      refine mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),?_⟩
      change d ∣ n-2+1
      rw [show n-2+1 = n-1 by omega,e]
      exact dvd_mul_of_dvd_left (pow_dvd_pow 2 dv) _
    · intro a ha b hb eq
      have := (h a ha).1;have := (h b hb).1;dsimp at eq;omega
  rw [Nat.card_multiples] at sub
  exact (Nat.mul_le_mul sub (Nat.lt_pow_succ_log_self (by decide : 1<2) (k^2)).le).trans (Nat.div_mul_le_self _ _)

private lemma pool_normal {k : ℕ} (hk : 2^20 ≤ k) (lo : (2^k)^64 ≤ n*k^2)
    (hi : n ≤ (2^k)^64) (co : n.Coprime 10) (np : ¬n.Prime)
    (sm : ∃ x : ℕ, 2^x ≤ k^2 ∧ n-1 = 2^x*cyc n) :
    ((∃ p ∈ n.primeFactors, k^10 < p ∧ p ≤ (2^k)^4) ∧
      ∃ s j : ℕ, 0 < s ∧ s ≤ k^2 ∧ 0 < j ∧ j ≤ k^2 ∧
        s*n.totient ≤ 2*j*n + (2^k)^36 ∧ 2*j*n ≤ s*n.totient + (2^k)^36) ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n=p*q ∧ q ≤ k^10*(2^k)^32 := by
  obtain ⟨x,sb,h⟩ := sm
  have nk := min_size hk lo
  have hn : 1 < n := (Nat.one_lt_pow (by decide : 63 ≠ 0)
    (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1<2))).trans_le nk
  have ho := odd10 co
  obtain ⟨_,a,j,jp,jb,idx⟩ := index_control hn ho hk sb (.inl h)
  obtain ⟨e,f⟩ := dyadic_error hk hn ho hi sb jb (.inl h) idx
  have w := tight hk hn hi a
  have e1 := e.trans (Nat.add_le_add_left w _)
  have e2 := f.trans (Nat.add_le_add_left w _)
  have sp : 0 < 2^x := by positivity
  by_cases mid : ∃ p ∈ n.primeFactors, k^10 < p ∧ p ≤ (2^k)^4
  · exact .inl ⟨mid,2^x,j,sp,sb,jp,jb,e1,e2⟩
  have small := (Nat.pow_le_pow_right (show 0<k^10 by positivity) a).trans (poly_small hk).2
  have wc : n.primeFactors.card ≤ k := by nlinarith [(poly_small hk).1]
  have sj := rough_eq (by omega) nk ho sp sb ⟨x,rfl⟩ e1 e2 small wc (by
    intro p hp; by_contra! d; exact mid ⟨p,hp,d⟩)
  rw [← sj] at f
  have g : n-n.totient ≤ k^7*(2^k)^32*n.divisors.card := by
    apply (Nat.le_mul_of_pos_left _ sp).trans
    rw [Nat.mul_sub];omega
  exact .inr (semishape hk nk hi np (g.trans w) g)

open Classical in
theorem composite_count : ∀ᶠ k : ℕ in atTop, ∀ E : Finset ℕ,
    (∀ n ∈ E, n ≤ (2^k)^64 ∧ S n ∧ ¬n.Prime) →
    E.card*k^2 ≤ 1004*(Nat.log 2 k+1)*(2^k)^64 := by
  filter_upwards [eventually_ge_atTop (2^20),medium_count,semis_count] with k hk med sem
  intro E h
  let B := E.filter (fun n => (2^k)^64 ≤ n*k^2)
  let A := E.filter (fun n => ¬(2^k)^64 ≤ n*k^2)
  let C (n : ℕ) := ∃ x : ℕ, 2^x ≤ k^2 ∧ n-1 = 2^x*cyc n
  let D := B.filter C
  let F := B.filter (fun n => ¬ C n)
  let Q (n : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n=p*q ∧ q ≤ k^10*(2^k)^32
  let V := D.filter Q
  let W := D.filter (fun n => ¬Q n)
  have a := pool_small hk A (fun _ hx => lt_of_not_ge (mem_filter.mp hx).2)
  have b := pool_tail hk F (by
    intro n hn
    obtain ⟨hn,ns⟩ := mem_filter.mp hn
    obtain ⟨he,lo⟩ := mem_filter.mp hn
    obtain ⟨hi,⟨_,x,_,e⟩,_⟩ := h n he
    have on := (Nat.one_lt_pow (by decide : 63 ≠ 0)
      (Nat.one_lt_pow (by omega : k ≠ 0) (by decide : 1<2))).trans_le (min_size hk lo)
    exact ⟨on,hi,x,lt_of_not_ge fun t => ns ⟨x,t,e⟩,e⟩)
  have c := med W (by
    intro n hn
    obtain ⟨hd,nq⟩ := mem_filter.mp hn
    obtain ⟨hb,sm⟩ := mem_filter.mp hd
    obtain ⟨he,lo⟩ := mem_filter.mp hb
    obtain ⟨hi,hs,np⟩ := h n he
    exact ⟨min_size hk lo,hi,(pool_normal hk lo hi hs.1 np sm).resolve_right nq⟩)
  have d := sem V (by
    intro n hn
    obtain ⟨hd,q⟩ := mem_filter.mp hn
    obtain ⟨he,lo⟩ := mem_filter.mp (mem_filter.mp hd).1
    exact ⟨lo,(h n he).1,q⟩)
  have e : E.card = B.card + A.card := (card_filter_add_card_filter_not _).symm
  have f : B.card = D.card + F.card := (card_filter_add_card_filter_not _).symm
  have g : D.card = V.card + W.card := (card_filter_add_card_filter_not _).symm
  rw [e,f,g];linarith only [a,b,c,d,Nat.zero_le (Nat.log 2 k*(2^k)^64)]

private lemma scale_bounds {N : ℕ} (h : 0 < N) :
    let k := Nat.log 2 N / 64 + 1
    Nat.log 2 N + 1 ≤ k*64 ∧ N ≤ (2^k)^64 ∧ (2^k)^64 ≤ 2^64*N := by
  let k := Nat.log 2 N / 64 + 1
  have m : Nat.log 2 N + 1 ≤ k*64 := by unfold k;omega
  refine ⟨m,?_,?_⟩
  · rw [← pow_mul];exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
      (Nat.pow_le_pow_right (by decide) m)
  · rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0<2)
      (show k*64 ≤ 64+Nat.log 2 N by unfold k;omega)).trans ?_
    rw [pow_add];exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ h.ne')

private lemma grow_scale : Tendsto (fun N : ℕ => Nat.log 2 N / 64 + 1) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (2^(b*64))] with N h
  have := Nat.le_log_of_pow_le (by decide : 1<2) h
  omega


open Classical in
theorem cutoff : OMA.R_oeis_a225759_R2.H2 := by
  unfold OMA.R_oeis_a225759_R2.H2
  filter_upwards [eventually_gt_atTop 0,grow_scale.eventually composite_count] with N hn h
  let k := Nat.log 2 N / 64 + 1
  let E := ((range (N+1)).filter S).filter (fun n => ¬n.Prime)
  obtain ⟨_,hi,scale⟩ := scale_bounds hn
  have up := h E (by
    intro n hm
    obtain ⟨hE,np⟩ := mem_filter.mp hm
    obtain ⟨u,s⟩ := mem_filter.mp hE
    exact ⟨(Nat.le_of_lt_succ (mem_range.mp u)).trans hi,s,np⟩)
  calc
    E.card*k^2 ≤ 1004*(Nat.log 2 k+1)*(2^k)^64 := up
    _ ≤ 1004*(Nat.log 2 k+1)*(2^64*N) := Nat.mul_le_mul_left _ scale
    _ = (1004*2^64)*(Nat.log 2 k+1)*N := by ring

end YoungUpper

theorem OMA.solution : OMA.R_oeis_a225759_R2.H2 := YoungUpper.cutoff
