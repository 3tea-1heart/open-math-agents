import OMAReductions.R_oeis_a002145_R2

-- Reduction oeis-a002145.R2.H2.R3 of step oeis-a002145.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a002145_R2_H2_R3

open Finset
open scoped BigOperators

/-
Write an eligible integer as 4m+2 and a possible prime as 4i+1.
The kernel calculation covers 16 ≤ m < 2^24. For B = 2^k and B ≤ m < 2B,
we work in the cyclic group of order 2B and keep only i < 3B/2.

Before truncation the comparison weights have mean 2 over a sieve period.
F and G are the unnormalized transforms of the prime weights and of g.
The two inputs below concern large coefficients of these linear sums.
The cardinality restrictions follow from the square sums in spectrum_mass.
-/

/-- Fourth moment of the large Fourier discrepancies on a sparse set. -/
def H1 : Prop :=
  ∀ k : ℕ, 24 ≤ k →
    let B : ℕ := 2^k
    let D := (Icc 3 k).filter (fun q => q.Prime ∧ 2*primorial q ≤ B)
    let W := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let a := 2*(W : ℝ)/V
    let f := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ (4*i.val+1).Prime then Real.log (4*(i.val : ℝ)+1) else 0
    let g := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ ∀ q ∈ D, 4*(i.val : ZMod q)+1 ≠ 0 then a else 0
    let F := ZMod.dft (fun i => (f i : ℂ))
    let G := ZMod.dft (fun i => (g i : ℂ))
    ∀ S : Finset (ZMod (2*B)), S.card ≤ 8192*k^3 →
      (∀ y ∈ S, (B:ℝ) < 16*(k:ℝ)*‖F y-G y‖) →
      3*(k:ℝ)*(∑ y ∈ S, ‖F y-G y‖^4) ≤ 4*(B:ℝ)^4

/-- Weighted second moment of the discrepancy where the sieve transform is large. -/
def H2 : Prop :=
  ∀ k : ℕ, 24 ≤ k →
    let B : ℕ := 2^k
    let D := (Icc 3 k).filter (fun q => q.Prime ∧ 2*primorial q ≤ B)
    let W := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let a := 2*(W : ℝ)/V
    let f := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ (4*i.val+1).Prime then Real.log (4*(i.val : ℝ)+1) else 0
    let g := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ ∀ q ∈ D, 4*(i.val : ZMod q)+1 ≠ 0 then a else 0
    let F := ZMod.dft (fun i => (f i : ℂ))
    let G := ZMod.dft (fun i => (g i : ℂ))
    ∀ S : Finset (ZMod (2*B)), S.card ≤ 65536*k^3 →
      (∀ y ∈ S, (B:ℝ) < 64*(k:ℝ)*‖G y‖) →
      128*(k:ℝ)*(∑ y ∈ S, ‖F y-G y‖^2 * ‖G y‖^2) ≤ (B:ℝ)^4

/- Finite verification by bit masks. Bit i in a segment starting at o
represents 4(o+i)+1. A geometric sum marks every q-th index. -/
lemma mask_union (r : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    (((List.range r).map f).foldr (fun a b => a ||| b) 0).testBit i = true ↔
      ∃ j < r, (f j).testBit i = true := by
  suffices ∀ l : List ℕ, ((l.map f).foldr (fun a b => a ||| b) 0).testBit i = true ↔
      ∃ j ∈ l, (f j).testBit i = true by simpa using this (List.range r)
  intro l
  induction l with
  | nil => simp
  | cons x l ih => simp [Nat.testBit_or,ih]

lemma stride_bit (q c j : ℕ) (hq : 0 < q) (hj : j < c) :
    ((((1 <<< (q*c))-1)/((1 <<< q)-1)) : ℕ).testBit (q*j) = true := by
  have h : 1 < (2:ℕ)^q := one_lt_pow₀ (by decide) hq.ne'
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,one_mul,one_mul,pow_mul,
    ← geom_sum_mul_of_one_le h.le,Nat.mul_div_cancel _ (by omega)]
  induction c generalizing j with
  | zero => omega
  | succ c ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ',← Finset.mul_sum]
    cases j with
    | zero => simp [Nat.testBit_two_pow_mul_add _ h,hq]
    | succ j =>
      rw [Nat.mul_succ,Nat.testBit_two_pow_mul_add _ h,if_neg (by omega),Nat.add_sub_cancel]
      exact ih j (by omega)

/-- Translate the first index r of a progression to a segment starting at o. -/
lemma aligned (o i q r : ℕ) (hq : 0 < q) (hr : r ≤ o+i) (hd : q ∣ o+i-r) :
    let t := r+q*((o-r+q-1)/q)-o
    t ≤ i ∧ q ∣ i-t := by
  let z := (o-r+q-1)/q
  have hl : o ≤ r+q*z := by
    have le := Nat.mod_lt (o-r+q-1) hq
    have eq : (o-r+q-1)%q + q*z = o-r+q-1 := Nat.mod_add_div _ _
    omega
  obtain ⟨v,hv⟩ := hd
  have zv : z ≤ v := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hq).mpr
    rw [Nat.mul_comm, Nat.mul_succ]
    omega
  have le := Nat.mul_le_mul_left q zv
  intro t
  change r+q*z-o ≤ i ∧ q ∣ i-(r+q*z-o)
  refine ⟨by omega, v-z, ?_⟩
  rw [Nat.mul_sub]
  omega

/-- A composite 4(o+i)+1 with least prime divisor q is marked starting at
r = (q²−1)/4. Since q is prime, it is either at most 96 or coprime to 96!.
The sieve also discards local index zero, which suffices to remove the integer 1. -/
lemma segment_prime (o M J i : ℕ) (hM : 4*(o+M) ≤ (2*J+3)^2) (hi : i < M) :
    let sieve := fun o M J : ℕ =>
      let mark := fun q : ℕ =>
        let r := (q*q-1)/4
        let u := r+q*((o-r+q-1)/q)-o
        if u < M then (((1 <<< (q*((M-u)/q+1)))-1)/((1 <<< q)-1)) <<< u else 0
      let F := ((List.range J).map fun j =>
        let q := 2*j+3
        if q ≤ 96 ∨ Nat.gcd q (Nat.factorial 96) = 1 then mark q else 0).foldr (fun a b => a ||| b) 0
      let T := (1 <<< M)-1
      T ^^^ ((F ||| 1) &&& T)
    (sieve o M J).testBit i = true → (4*(o+i)+1).Prime := by
  intro sieve bit
  by_contra hc
  let mark := fun q : ℕ =>
    let r := (q*q-1)/4
    let u := r+q*((o-r+q-1)/q)-o
    if u < M then (((1 <<< (q*((M-u)/q+1)))-1)/((1 <<< q)-1)) <<< u else 0
  let F := ((List.range J).map fun j =>
    let q := 2*j+3
    if q ≤ 96 ∨ Nat.gcd q (Nat.factorial 96) = 1 then mark q else 0).foldr (fun a b => a ||| b) 0
  let T := (1 <<< M)-1
  have off : (F ||| 1).testBit i = true := by
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases hz : o+i = 0
    · right; rw [show i = 0 by omega]; decide
    left
    apply (mask_union _ _ _).mpr
    let q := (4*(o+i)+1).minFac
    have hp : q.Prime := Nat.minFac_prime (by omega)
    have hd : q ∣ 4*(o+i)+1 := Nat.minFac_dvd _
    have sq : q^2 ≤ 4*(o+i)+1 := Nat.minFac_sq_le_self (by omega) hc
    have hq : q ≠ 2 := by intro h; rw [h] at hd; omega
    have odd := hp.odd_of_ne_two hq
    have odd' := Nat.odd_iff.mp odd
    have ge := hp.two_le
    have lt : q < 2*J+3 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    have start : 4*((q*q-1)/4)+1 = q*q := by
      obtain ⟨t,ht⟩ := odd
      have e : q*q = 4*(t*t+t)+1 := by rw [ht]; ring
      omega
    rw [pow_two] at sq
    have cop : q.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
    have d : q ∣ o+i - (q*q-1)/4 := by
      apply cop.dvd_of_dvd_mul_left
      rw [show 4*(o+i - (q*q-1)/4) = (4*(o+i)+1)-q*q by omega]
      exact Nat.dvd_sub hd (dvd_mul_right _ _)
    have keep : q ≤ 96 ∨ Nat.gcd q (Nat.factorial 96) = 1 := by
      by_cases small : q ≤ 96
      · exact Or.inl small
      right
      exact Nat.coprime_iff_gcd_eq_one.mp
        (hp.coprime_iff_not_dvd.mpr (fun h => small (hp.dvd_factorial.mp h)))
    have al := aligned o i q ((q*q-1)/4) hp.pos (by omega) d
    let u := (q*q-1)/4 + q*((o-(q*q-1)/4+q-1)/q)-o
    change u ≤ i ∧ q ∣ i-u at al
    refine ⟨(q-3)/2, by omega, ?_⟩
    dsimp only
    rw [show 2*((q-3)/2)+3 = q by omega, if_pos keep]
    change (if u < M then (((1 <<< (q*((M-u)/q+1)))-1)/((1 <<< q)-1)) <<< u
      else (0:ℕ)).testBit i = true
    rw [if_pos (show u < M by omega), Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨al.1,?_⟩
    obtain ⟨v,hv⟩ := al.2
    rw [hv]
    apply stride_bit _ _ _ hp.pos
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp.pos).mpr (by rw [Nat.mul_comm]; omega))
  change (T ^^^ ((F ||| 1) &&& T)).testBit i = true at bit
  simp [Nat.testBit_xor,Nat.testBit_and,off] at bit

/-- A covered bit supplies a prime from the short seed mask and a prime
from the current segment. The shift computes their index sum. -/
lemma segment_sum (o M J m low : ℕ) (hM : 4*(o+M) ≤ (2*J+3)^2)
    (hl : low ≤ m) (hu : m < M) :
    let sieve := fun o M J : ℕ =>
      let mark := fun q : ℕ =>
        let r := (q*q-1)/4
        let u := r+q*((o-r+q-1)/q)-o
        if u < M then (((1 <<< (q*((M-u)/q+1)))-1)/((1 <<< q)-1)) <<< u else 0
      let F := ((List.range J).map fun j =>
        let q := 2*j+3
        if q ≤ 96 ∨ Nat.gcd q (Nat.factorial 96) = 1 then mark q else 0).foldr (fun a b => a ||| b) 0
      let T := (1 <<< M)-1
      T ^^^ ((F ||| 1) &&& T)
    let seeds := sieve 0 768 27
    let s := sieve o M J
    let T := (1 <<< M)-1
    let cover := ((List.range 768).map fun i =>
      if seeds.testBit i then s <<< i else 0).foldr (fun a b => a ||| b) 0
    ((cover ||| ((1 <<< low)-1)) &&& T) = T →
    ∃ i ≤ m, (4*i+1).Prime ∧ (4*(o+(m-i))+1).Prime := by
  intro sieve seeds s T cover cert
  have ht : T.testBit m = true := by
    simp [T,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hu]
  have hs : (((1 <<< low)-1):ℕ).testBit m = false := by
    simp [Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hl]
  have hit := congrArg (fun n : ℕ => n.testBit m) cert
  simp only [Nat.testBit_and,Nat.testBit_or,hs,ht,Bool.or_false,Bool.and_true] at hit
  obtain ⟨i,hi',hi⟩ := (mask_union 768 _ m).mp hit
  by_cases b : seeds.testBit i = true
  · rw [if_pos b,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hi
    have prime : (4*(0+i)+1).Prime := segment_prime 0 768 27 i (by decide) hi' b
    rw [zero_add] at prime
    exact ⟨i,hi.1,prime,segment_prime o M J (m-i) hM (by omega) hi.2⟩
  · simp [b] at hi

/- Each window has 2^20 new positions. A 768-position overlap lets every
possible seed work across a window boundary. The first window starts at zero. -/
set_option maxRecDepth 18000 in
set_option maxHeartbeats 1200000 in
lemma segments_verified (j : Fin 16) :
    let sieve := fun o M J : ℕ =>
      let mark := fun q : ℕ =>
        let r := (q*q-1)/4
        let u := r+q*((o-r+q-1)/q)-o
        if u < M then (((1 <<< (q*((M-u)/q+1)))-1)/((1 <<< q)-1)) <<< u else 0
      let F := ((List.range J).map fun j =>
        let q := 2*j+3
        if q ≤ 96 ∨ Nat.gcd q (Nat.factorial 96) = 1 then mark q else 0).foldr (fun a b => a ||| b) 0
      let T := (1 <<< M)-1
      T ^^^ ((F ||| 1) &&& T)
    let o := j.val*1048576-768
    let M : ℕ := 1049344
    let J : ℕ := 4095
    let low := if j.val = 0 then 16 else 768
    let seeds := sieve 0 768 27
    let s := sieve o M J
    let T := (1 <<< M)-1
    let cover := ((List.range 768).map fun i =>
      if seeds.testBit i then s <<< i else 0).foldr (fun a b => a ||| b) 0
    ((cover ||| ((1 <<< low)-1)) &&& T) = T := by
  fin_cases j <;> decide +kernel

/-- Every eligible sum from 66 up to, but excluding, 2^26 has a prime pair. -/
lemma prefix_clear (e : ℕ) (he : 66 ≤ e) (hu : e < 67108864) (hr : e % 4 = 2) :
    ∃ r ∈ Finset.range (e+1), r.Prime ∧ r % 4 = 1 ∧ (e-r).Prime := by
  let j : Fin 16 := ⟨e/4/1048576,by omega⟩
  let o := j.val*1048576-768
  let low := if j.val = 0 then 16 else 768
  let m := e/4-o
  have hj : j.val = e/4/1048576 := rfl
  have ho : o = j.val*1048576-768 := rfl
  have hm : m = e/4-o := rfl
  have size : 4*(o+1049344) ≤ (2*4095+3)^2 := by norm_num; omega
  have hlow : low ≤ m := by unfold low; split <;> omega
  have high : m < 1049344 := by omega
  obtain ⟨i,hi,hp,hq⟩ := segment_sum o 1049344 4095 m low size hlow high (segments_verified j)
  refine ⟨4*i+1,Finset.mem_range.mpr (by omega),hp,by omega,?_⟩
  rw [show e-(4*i+1) = 4*(o+(m-i))+1 by omega]
  exact hq

/- Parseval and convolution for the unnormalized finite Fourier transform. -/
lemma dft_energy {N : ℕ} [NeZero N] (f : ZMod N → ℂ) :
    ∑ a, ‖ZMod.dft f a‖^2 = (N : ℝ) * ∑ t, ‖f t‖^2 := by
  have inv (t : ZMod N) :
      ∑ a, ZMod.dft f a * ZMod.stdAddChar (t*a) = (N : ℂ)*f t := by
    have h := congrFun (ZMod.dft_dft f) (-t)
    rw [ZMod.dft_apply] at h
    simpa only [mul_neg,neg_neg,smul_eq_mul,mul_comm] using h
  have adj (a : ZMod N) : (starRingEnd ℂ) (ZMod.dft f a) =
      ∑ t, ZMod.stdAddChar (t*a) * (starRingEnd ℂ) (f t) := by
    rw [ZMod.dft_apply,map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_eq_mul,map_mul, ← AddChar.map_neg_eq_conj,neg_neg]
  have eq : (∑ a, ZMod.dft f a * (starRingEnd ℂ) (ZMod.dft f a)) =
      (N : ℂ) * ∑ t, f t * (starRingEnd ℂ) (f t) := by
    simp_rw [adj,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [← mul_assoc, ← Finset.sum_mul, inv]
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at eq
  exact_mod_cast eq

lemma dft_square {N : ℕ} [NeZero N] (f : ZMod N → ℂ) (a : ZMod N) :
    ZMod.dft (fun t => ∑ i, f i * f (t-i)) a = ZMod.dft f a ^ 2 := by
  rw [ZMod.dft_apply, ZMod.dft_apply, pow_two]
  simp only [smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ (fun t => ?_)
  change ZMod.stdAddChar (-(t*a)) * (f i * f (t-i)) =
    ZMod.stdAddChar (-(i*a)) * f i * (ZMod.stdAddChar (-((t-i)*a)) * f (t-i))
  rw [show -(t*a) = -(i*a) + -((t-i)*a) by ring, AddChar.map_add_eq_mul]
  ring

/-- Bound the change in the square using the fourth and mixed moments. -/
lemma complex_diff (x y : ℂ) :
    4 * ‖x^2-y^2‖^2 ≤ 5 * ‖x-y‖^4 + 80 * (‖x-y‖^2 * ‖y‖^2) := by
  have tri : ‖x^2-y^2‖ ≤ ‖x-y‖^2 + 2*(‖x-y‖*‖y‖) := by
    rw [show x^2-y^2 = (x-y)^2 + 2*((x-y)*y) by ring]
    exact (norm_add_le _ _).trans (by rw [norm_pow,norm_mul,norm_mul]; norm_num)
  have le := pow_le_pow_left₀ (norm_nonneg _) tri 2
  linarith only [le,sq_nonneg (‖x-y‖^2 - 8*(‖x-y‖*‖y‖))]

lemma error_energy {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) :
    4 * (N : ℝ) * (∑ t, ‖(∑ i, f i * f (t-i)) - ∑ i, g i * g (t-i)‖^2) ≤
      5 * (∑ a, ‖ZMod.dft f a - ZMod.dft g a‖^4) +
      80 * (∑ a, ‖ZMod.dft f a - ZMod.dft g a‖^2 * ‖ZMod.dft g a‖^2) := by
  let C := fun (h : ZMod N → ℂ) t => ∑ i, h i * h (t-i)
  change 4 * (N : ℝ) * (∑ t, ‖(C f - C g) t‖^2) ≤ _
  rw [mul_assoc,← dft_energy, Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  rw [map_sub,Pi.sub_apply]
  dsimp only [C]
  rw [dft_square,dft_square]
  exact complex_diff _ _

lemma moment_arithmetic (B k C : ℕ) (hb : 0 < B) (A U V : ℝ)
    (lower : (C : ℝ)*(19/8*(B:ℝ))^2 ≤ A) (upper : 4*(↑(2*B : ℕ):ℝ)*A ≤ 5*U + 80*V)
    (hu : 3*((k : ℝ)+3)*U ≤ 5*(B:ℝ)^4)
    (hv : 56*((k : ℝ)+3)*V ≤ (B:ℝ)^4) :
    9*(k+3)*C ≤ 2*B := by
  push_cast at upper
  have h₀ := (mul_le_mul_of_nonneg_left lower (show (0:ℝ) ≤ 4*(2*B) by positivity)).trans upper
  have h := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (k:ℝ)+3 by positivity)
  have ans : (9:ℝ)*(k+3)*(C:ℝ) ≤ 2*B := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (B:ℝ)^3 by positivity)
    linarith only [h,hu,hv,show 0 ≤ (B:ℝ)^4 by positivity]
  exact_mod_cast ans

/-- Every missing sum contributes at least (19B/8)² to the squared error. -/
lemma from_spectrum (B k : ℕ) [NeZero (2*B)] (hb : 0 < B) (f g : ZMod (2*B) → ℝ)
    (S : Finset ℕ) (z : ℕ → ZMod (2*B)) (inj : Set.InjOn z S)
    (miss : ∀ s ∈ S, (∑ i, f i * f (z s - i)) = 0)
    (covered : ∀ s ∈ S, 19/8*(B:ℝ) ≤ ∑ i, g i * g (z s - i))
    (h₁ : 3*((k : ℝ)+3)*(∑ y, ‖ZMod.dft (fun i => (f i : ℂ)) y - ZMod.dft (fun i => (g i : ℂ)) y‖^4) ≤
      5*(B:ℝ)^4)
    (h₂ : 56*((k : ℝ)+3)*(∑ y, ‖ZMod.dft (fun i => (f i : ℂ)) y - ZMod.dft (fun i => (g i : ℂ)) y‖^2 *
      ‖ZMod.dft (fun i => (g i : ℂ)) y‖^2) ≤ (B:ℝ)^4) :
    9*(k+3)*S.card ≤ 2*B := by
  let T := 19/8*(B:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have h := error_energy (fun i => (f i : ℂ)) (fun i => (g i : ℂ))
  simp only [← Complex.ofReal_mul,← Complex.ofReal_sum,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  refine moment_arithmetic B k S.card hb _ _ _ ?_ h h₁ h₂
  let cost := fun t => ((∑ i, f i * f (t-i)) - ∑ i, g i * g (t-i))^2
  calc
    (S.card : ℝ)*T^2 = ∑ s ∈ S, T^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ s ∈ S, cost (z s) := by
      apply Finset.sum_le_sum
      intro s hs
      dsimp only [cost]
      rw [miss s hs, zero_sub,neg_sq]
      exact pow_le_pow_left₀ ht.le (covered s hs) 2
    _ ≤ ∑ t, cost t := by
      rw [← Finset.sum_image inj]
      exact Finset.sum_le_univ_sum_of_nonneg (fun t => sq_nonneg _)

/-- The support cutoff makes a cyclic sum at m in the central block an ordinary sum. -/
lemma no_wrap (B : ℕ) [NeZero (2*B)] (m : ℕ) (hm : B ≤ m) (hm' : m < 2*B)
    (x y : ZMod (2*B)) (h : x+y = m) (hx : x.val < B+B/2) (hy : y.val < B+B/2) :
    x.val+y.val = m := by
  have eq : x.val+y.val ≡ m [MOD 2*B] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
  by_cases lt : x.val+y.val < 2*B
  · exact eq.eq_of_lt_of_lt lt hm'
  rw [Nat.ModEq,Nat.mod_eq_of_lt hm',Nat.mod_eq_sub_mod (by omega : 2*B ≤ x.val+y.val),
    Nat.mod_eq_of_lt (by omega : x.val+y.val-2*B < 2*B)] at eq
  omega

lemma prime_zero (B : ℕ) [NeZero (2*B)] (e m : ℕ) (he : e = 4*m+2)
    (hm : B ≤ m) (hm' : m < 2*B)
    (bad : ∀ r ∈ Finset.range (e+1), r.Prime → r % 4 = 1 → ¬ (e-r).Prime) :
    let f := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ (4*i.val+1).Prime then Real.log (4*(i.val : ℝ)+1) else 0
    (∑ i, f i * f (m-i)) = 0 := by
  intro f
  refine Finset.sum_eq_zero fun i _ => ?_
  let j : ZMod (2*B) := m-i
  change f i * f j = 0
  unfold f
  split_ifs with hi hj
  · have eq := no_wrap B m hm hm' i j (by dsimp only [j]; abel) hi.1 hj.1
    exfalso
    apply bad (4*i.val+1) (Finset.mem_range.mpr (by omega)) hi.2 (by omega)
    rw [show e-(4*i.val+1) = 4*j.val+1 by omega]
    exact hj.2
  all_goals simp

/- Count the allowed residue classes of both summands simultaneously.
A prime q excludes at most two indices per period. The Chinese remainder
theorem gives the product count, including the empty product. -/
lemma combine_mod {a b : ℕ} (D : Finset ℕ) (hp : ∀ q ∈ D, Nat.Prime q)
    (cong : ∀ q ∈ D, a ≡ b [MOD q]) : a ≡ b [MOD ∏ q ∈ D, q] := by
  induction D using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert q D h ih =>
    have hq := hp q (Finset.mem_insert_self _ _)
    have sub (p) (k : p ∈ D) := hp p (Finset.mem_insert_of_mem k)
    rw [Finset.prod_insert h]
    have cop : q.Coprime (∏ p ∈ D, p) :=
      Nat.Coprime.prod_right fun p k => (Nat.coprime_primes hq (sub p k)).mpr
        (fun e => h (e.symm ▸ k))
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨cong q (Finset.mem_insert_self _ _),ih sub fun p k => cong p (Finset.mem_insert_of_mem k)⟩

lemma sift_count (D : Finset ℕ) (hp : ∀ q ∈ D, Nat.Prime q)
    (P : (q : ℕ) → ZMod q → Prop) [∀ q, DecidablePred (P q)] :
    ((Finset.range (∏ q ∈ D, q)).filter fun x : ℕ => ∀ q ∈ D, P q x).card =
      ∏ q ∈ D, ((Finset.range q).filter (fun x : ℕ => P q x)).card := by
  classical
  let M := ∏ q ∈ D, q
  let V := fun q : ℕ => (Finset.range q).filter fun x : ℕ => P q x
  let S := (Finset.range M).filter fun x : ℕ => ∀ q ∈ D, P q x
  let residues := fun x : ℕ => fun q : ℕ => fun _ : q ∈ D => x % q
  have inj : Set.InjOn residues (S : Set ℕ) := by
    intro x hx y hy eq
    apply Nat.ModEq.eq_of_lt_of_lt (combine_mod D hp ?_)
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
    exact fun q hq => congrFun (congrFun eq q) hq
  have sur : S.image residues = D.pi V := by
    ext f
    rw [Finset.mem_image,Finset.mem_pi]
    constructor
    · rintro ⟨x,hx,rfl⟩ q hq
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (hp q hq).pos),?_⟩
      have e : (x%q : ℕ) ≡ x [MOD q] := Nat.mod_mod _ _
      dsimp only [residues]
      rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr e]
      exact (Finset.mem_filter.mp hx).2 q hq
    intro hf
    let g := fun q => if h : q ∈ D then f q h else 0
    have nz (q) (h : q ∈ D) : id q ≠ 0 := (hp q h).ne_zero
    have pp : (D : Set ℕ).Pairwise (Function.onFun Nat.Coprime id) :=
      fun p h q k ne => (Nat.coprime_primes (hp p h) (hp q k)).mpr ne
    let x := Nat.chineseRemainderOfFinset g id D nz pp
    have rem (q) (h : q ∈ D) : x.val ≡ f q h [MOD q] := by
      simpa only [id,g,dif_pos h] using x.property q h
    refine ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.chineseRemainderOfFinset_lt_prod g id nz pp),?_⟩,?_⟩
    · intro q hq
      rw [(ZMod.natCast_eq_natCast_iff _ _ q).mpr (rem q hq)]
      exact (Finset.mem_filter.mp (hf q hq)).2
    funext q h
    exact (show x.val % q = f q h % q from rem q h).trans
      (Nat.mod_eq_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp (hf q h)).1))
  exact (Finset.card_image_of_injOn inj).symm.trans
    ((congrArg Finset.card sur).trans (Finset.card_pi D V))

lemma allowed_mod_prime (q b m : ℕ) (hp : q.Prime) (hg : 3 ≤ q) :
    q-2 ≤ ((Finset.range q).filter fun j : ℕ =>
      4*((b : ZMod q)+j)+1 ≠ 0 ∧ 4*((m : ZMod q)-(b+j))+1 ≠ 0).card := by
  let _ : Fact q.Prime := ⟨hp⟩
  have h₂ : (2 : ZMod q) ≠ 0 := by
    have nd : ¬ q ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp nd
  have h₄ : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2*2 by norm_num]; exact mul_ne_zero h₂ h₂
  let A := fun j : ZMod q => 4*(b+j)+1
  let B := fun j : ZMod q => 4*(m-(b+j))+1
  have one (g : ZMod q → ZMod q) (hg : Function.Injective g) :
      ((Finset.range q).filter (fun j : ℕ => g j = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    obtain ⟨l,r⟩ := Finset.mem_filter.mp hu
    obtain ⟨l',r'⟩ := Finset.mem_filter.mp hv
    exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ q).mp
      (hg (r.trans r'.symm))) (Finset.mem_range.mp l) (Finset.mem_range.mp l')
  have ha := one A (fun _ _ h => add_left_cancel (mul_left_cancel₀ h₄ (add_right_cancel h)))
  have hb := one B (fun _ _ h =>
    add_left_cancel (sub_right_injective (mul_left_cancel₀ h₄ (add_right_cancel h))))
  let P := fun j : ℕ => A j ≠ 0 ∧ B j ≠ 0
  have decomp := Finset.card_filter_add_card_filter_not (s := Finset.range q) P
  rw [Finset.card_range] at decomp
  have bound : ((Finset.range q).filter fun j => ¬ P j).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
    intro j hj
    obtain ⟨r,h⟩ := Finset.mem_filter.mp hj
    by_cases z : A j = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨r,z⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨r,Classical.byContradiction fun ne => h ⟨z,ne⟩⟩)
  change q-2 ≤ ((Finset.range q).filter P).card
  omega

lemma hits_per_period (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) (hg : ∀ q ∈ D, 3 ≤ q)
    (b m : ℕ) :
    let ok := fun (q : ℕ) (j : ZMod q) => 4*(b+j)+1 ≠ 0 ∧ 4*(m-(b+j))+1 ≠ 0
    (∏ q ∈ D, (q-2)) ≤ ((range (∏ q ∈ D, q)).filter fun j : ℕ => ∀ q ∈ D, ok q j).card := by
  intro ok
  rw [sift_count D hp ok]
  exact Finset.prod_le_prod' fun q h => allowed_mod_prime q b m (hp q h) (hg q h)

lemma period_mass (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) (hg : ∀ q ∈ D, 3 ≤ q)
    (b m : ℕ) (v : ℝ) (hv : 0 ≤ v) (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i)
    (full : ∀ i, b ≤ i → i < b + ∏ q ∈ D, q →
      (∀ q ∈ D, 4*(i : ZMod q)+1 ≠ 0 ∧ 4*((m : ZMod q)-i)+1 ≠ 0) → v ≤ F i) :
    (↑(∏ q ∈ D, (q-2)) : ℝ)*v ≤ ∑ j ∈ range (∏ q ∈ D, q), F (b+j) := by
  let ok := fun (q : ℕ) (j : ZMod q) => 4*(b+j)+1 ≠ 0 ∧ 4*(m-(b+j))+1 ≠ 0
  let S := (range (∏ q ∈ D, q)).filter fun j : ℕ => ∀ q ∈ D, ok q j
  have s : (∏ q ∈ D, (q-2)) ≤ S.card := hits_per_period D hp hg b m
  calc
    _ ≤ (S.card : ℝ) * v := mul_le_mul_of_nonneg_right (by exact_mod_cast s) hv
    _ ≤ ∑ j ∈ S, F (b+j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
      apply full _ (by omega) (Nat.add_lt_add_left (Finset.mem_range.mp hj) b)
      intro q hq
      rw [Nat.cast_add]
      exact h q hq
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hF _

/-- Removing 17 from the period leaves a stride R invertible modulo 17.
Either divisibility obstruction then costs at most one index per group of 17.
The extra group in the estimate accounts for an incomplete final group. -/
lemma sparse_row (n u m R : ℕ) (free : ¬ 17 ∣ R) :
    let ok := fun j : ℕ => 4*((u : ZMod 17)+j*R)+1 ≠ 0 ∧
      4*((m : ZMod 17)-(u+j*R))+1 ≠ 0
    n-2*(n/17+1) ≤ ((range n).filter ok).card := by
  intro ok
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hr : (R : ZMod 17) ≠ 0 := mt (ZMod.natCast_eq_zero_iff R 17).mp free
  have h₄ : (4 : ZMod 17) ≠ 0 := by decide
  let A := fun j : ZMod 17 => 4*(u+j*R)+1
  let B := fun j : ZMod 17 => 4*(m-(u+j*R))+1
  have scarce (g : ZMod 17 → ZMod 17) (hi : Function.Injective g) :
      ((range n).filter fun j : ℕ => g j = 0).card ≤ n/17+1 := by
    rw [← Finset.card_range (n/17+1)]
    apply Finset.card_le_card_of_injOn (fun j : ℕ => j/17)
    · intro x hx
      have := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (show x/17 < n/17+1 by omega)
    intro x hx y hy h
    have e := (ZMod.natCast_eq_natCast_iff x y 17).mp
      (hi ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))
    change x % 17 = y % 17 at e
    change x/17 = y/17 at h
    omega
  have ha := scarce A (fun _ _ h => mul_right_cancel₀ hr
    (add_left_cancel (mul_left_cancel₀ h₄ (add_right_cancel h))))
  have hb := scarce B (fun _ _ h => mul_right_cancel₀ hr
    (add_left_cancel (sub_right_injective (mul_left_cancel₀ h₄ (add_right_cancel h)))))
  have split := Finset.card_filter_add_card_filter_not (s := range n) ok
  rw [Finset.card_range] at split
  have bound : ((range n).filter fun j => ¬ ok j).card ≤ n/17+1+(n/17+1) := by
    refine (Finset.card_le_card ?_).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))
    intro j hj
    obtain ⟨r,h⟩ := Finset.mem_filter.mp hj
    by_cases z : A j = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨r,z⟩)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨r,Classical.byContradiction fun ne => h ⟨z,ne⟩⟩)
  omega

lemma period_grid (b n R : ℕ) (F : ℕ → ℝ) :
    (∑ i ∈ range (n*R), F (b+i)) =
      ∑ x ∈ range R, ∑ j ∈ range n, F (b+x+j*R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun x _ => congrArg F (by omega)

lemma row_mass (R n u m : ℕ) (free : ¬17 ∣ R) (a : ℝ) (F : ℕ → ℝ) (hF : ∀ i, 0 ≤ F i)
    (full : ∀ j < n, 4*((u : ZMod 17)+j*R)+1 ≠ 0 ∧
      4*((m : ZMod 17)-(u+j*R))+1 ≠ 0 → F (u+j*R) = a^2) :
    (↑(n-2*(n/17+1) : ℕ) : ℝ)*a^2 ≤ ∑ j ∈ range n, F (u+j*R) := by
  let ok := fun j : ℕ => 4*((u : ZMod 17)+j*R)+1 ≠ 0 ∧
      4*((m : ZMod 17)-(u+j*R))+1 ≠ 0
  let S := (range n).filter ok
  have h : n-2*(n/17+1) ≤ S.card := sparse_row n u m R free
  calc
    _ ≤ (S.card : ℝ)*a^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (sq_nonneg _)
    _ = ∑ j ∈ S, F (u+j*R) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun j hj => ?_
      obtain ⟨hj,h⟩ := Finset.mem_filter.mp hj
      exact (full j (Finset.mem_range.mp hj) h).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hF _

lemma range_le_cycle {N : ℕ} [NeZero N] (b r : ℕ) (h : b+r ≤ N)
    (F : ZMod N → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (∑ j ∈ range r, F ↑(b+j)) ≤ ∑ i, F i := by
  let i := fun j : ℕ => ((b+j : ℕ) : ZMod N)
  have inj : Set.InjOn i ↑(range r) := by
    intro x hx y hy eq
    have hx := Finset.mem_range.mp hx
    have hy := Finset.mem_range.mp hy
    exact Nat.add_left_cancel (Nat.ModEq.eq_of_lt_of_lt
      ((ZMod.natCast_eq_natCast_iff _ _ N).mp eq) (by omega) (by omega))
  rw [← Finset.sum_image (f := F) inj]
  exact Finset.sum_le_univ_sum_of_nonneg hF

/-- Start at b = max(0,m+1−3B/2). The next B positions are valid for both
summands. Take n full periods R and sum each allowed residue along its row. -/
lemma model_overlap (B : ℕ) [NeZero (2*B)] (hb : B % 2 = 0)
    (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) (hg : ∀ q ∈ D, 3 ≤ q)
    (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : B ≤ m) (hm' : m < 2*B) :
    let E := D.erase 17
    let R := ∏ q ∈ E, q
    let Y := ∏ q ∈ E, (q-2)
    let n := B/R
    let t := n-2*(n/17+1)
    let T : ℝ := (Y : ℝ)*((t:ℝ)*a^2)
    let g := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ ∀ q ∈ D, 4*(i.val : ZMod q)+1 ≠ 0 then a else 0
    T ≤ ∑ i, g i * g (m-i) := by
  intro E R Y n t T g
  let b := m+1-(B+B/2)
  let F := fun i : ZMod (2*B) => g i * g (m-i)
  have h₀ (i) : 0 ≤ g i := by unfold g; split <;> positivity
  have hn (i) : 0 ≤ F i := mul_nonneg (h₀ _) (h₀ _)
  have hw : n*R ≤ B := Nat.div_mul_le_self _ _
  have hN : b+n*R ≤ 2*B := by dsimp only [b]; omega
  have he (q) (h : q ∈ E) := (Finset.mem_erase.mp h).2
  have h₁₇ : Nat.Prime 17 := by decide
  have free : ¬ 17 ∣ R := by
    apply h₁₇.coprime_iff_not_dvd.mp
    exact Nat.Coprime.prod_right fun p h =>
      (Nat.coprime_primes h₁₇ (hp p (he p h))).mpr (Finset.mem_erase.mp h).1.symm
  refine le_trans ?_ (range_le_cycle b (n*R) hN F hn)
  change T ≤ ∑ i ∈ range (n*R), (fun i : ℕ => F i) (b+i)
  rw [period_grid b n R (fun i : ℕ => F i)]
  refine period_mass E (fun q h => hp q (he q h)) (fun q h => hg q (he q h))
    b m ((t:ℝ)*a^2) (by positivity) (fun u => ∑ j ∈ range n, F ↑(u+j*R))
    (fun u => Finset.sum_nonneg (fun _ _ => hn _)) ?_
  intro u hu hu' hrow
  change u < b+R at hu'
  refine row_mass R n u m free a (fun i : ℕ => F i) (fun _ => hn _) ?_
  intro j hj h17
  let i := u+j*R
  have hbound : (j+1)*R ≤ n*R := Nat.mul_le_mul_right R hj
  rw [Nat.succ_mul] at hbound
  have hi : b ≤ i := hu.trans (Nat.le_add_right _ _)
  have hi' : i < b+n*R := by dsimp only [i]; omega
  have ok (q) (hq : q ∈ D) :
      4*(i : ZMod q)+1 ≠ 0 ∧ 4*((m : ZMod q)-i)+1 ≠ 0 := by
    dsimp only [i]
    rw [Nat.cast_add,Nat.cast_mul]
    by_cases eq : q = 17
    · subst q; exact h17
    have mem := Finset.mem_erase.mpr ⟨eq,hq⟩
    have dz : (R : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem (fun p ↦ p) mem)
    rw [dz,mul_zero,add_zero]
    exact hrow q mem
  have in₁ : i < B+B/2 := by unfold b at hi hi'; omega
  have le : i ≤ m := by unfold b at hi hi'; omega
  have in₂ : m-i < B+B/2 := by unfold b at hi hi'; omega
  have h₁ : g i = a := by
    unfold g
    rw [ZMod.val_natCast_of_lt (le.trans_lt hm')]
    exact if_pos ⟨in₁,fun q hq => (ok q hq).1⟩
  have h₂ : g (m-i) = a := by
    unfold g
    rw [← Nat.cast_sub le,ZMod.val_natCast_of_lt (show m-i < 2*B by omega)]
    refine if_pos ⟨in₂,?_⟩
    intro q hq
    rw [Nat.cast_sub le]
    exact (ok q hq).2
  change g i * g (m-i) = a^2
  rw [h₁,h₂,sq]

/-- A rational lower bound for the finite product of q(q−2)/(q−1)².
Inserting every odd integer can only lower it. The induction keeps a
factor tending to 1 above the limiting lower bound 5/8. -/
lemma odd_product (n : ℕ) (hn : 1 ≤ n) (D : Finset ℕ)
    (h : ∀ q ∈ D, 3 ≤ q ∧ Odd q ∧ q ≤ 2*n+1) :
    let ρ := fun q : ℕ => (((q : ℝ)-2)*q)/((q:ℝ)-1)^2
    let η := fun n : ℕ => 5*(4*(n:ℝ)+2)/(8*(4*(n:ℝ)+1))
    η n ≤ ∏ q ∈ D, ρ q := by
  intro ρ η
  induction n, hn using Nat.le_induction generalizing D with
  | base =>
    have sub : D ⊆ {3} := by
      intro q hq
      have := h q hq
      simp only [Finset.mem_singleton]
      omega
    by_cases m : 3 ∈ D
    · rw [Finset.Subset.antisymm sub (Finset.singleton_subset_iff.mpr m)]
      norm_num [ρ,η]
    have e : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq =>
      m ((Finset.mem_singleton.mp (sub hq)) ▸ hq)
    rw [e]
    norm_num [η]
  | succ n _ ih =>
    let t := 2*(n+1)+1
    let E := D.erase t
    have prev : η n ≤ ∏ q ∈ E, ρ q := by
      apply ih
      intro q hq
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
      obtain ⟨a,o,c⟩ := h q mem
      refine ⟨a,o,?_⟩
      have := Nat.odd_iff.mp o
      dsimp only [t] at ne
      omega
    have ht : (3:ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by unfold t; omega)
    have ep : 0 ≤ η n := by unfold η; positivity
    have rp : 0 ≤ ρ t := by
      unfold ρ
      exact div_nonneg (mul_nonneg (by linarith) (by positivity)) (sq_nonneg _)
    have le : ρ t ≤ 1 := by
      unfold ρ
      apply (div_le_iff₀ (pow_pos (show 0 < (t:ℝ)-1 by linarith) 2)).mpr
      nlinarith
    have step : η (n+1) ≤ η n * ρ t := by
      unfold t η ρ
      push_cast
      simp only [add_sub_cancel_right]
      field_simp
      nlinarith [show 0 ≤ (n:ℝ) by positivity]
    apply step.trans
    by_cases m : t ∈ D
    · rw [mul_comm, ← Finset.mul_prod_erase _ _ m]
      exact mul_le_mul_of_nonneg_left prev rp
    rw [show E = D from Finset.erase_eq_of_notMem m] at prev
    exact (mul_le_of_le_one_right ep le).trans prev

lemma sieve_length (k B : ℕ) (hb : 4 ≤ B) :
    let D := (Icc 3 k).filter (fun q => q.Prime ∧ 2*primorial q ≤ B)
    4*(∏ q ∈ D, q) ≤ B := by
  intro D
  by_cases h : D.Nonempty
  · let p := D.max' h
    have val := Finset.mem_filter.mp (D.max'_mem h)
    have big : 3 ≤ p := (Finset.mem_Icc.mp val.1).1
    have cut : 2*primorial p ≤ B := val.2.2
    have h₂ : 2 ∉ D := fun mem => by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp mem).1).1
      omega
    have sub : insert 2 D ⊆ Nat.primesLE p := by
      intro q hq
      apply Nat.mem_primesLE.mpr
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨by omega, Nat.prime_two⟩
      exact ⟨Finset.le_max' _ _ hq, (Finset.mem_filter.mp hq).2.1⟩
    have dvd : 2*(∏ q ∈ D, q) ∣ primorial p := by
      rw [primorial_eq_prod_primesLE,← Finset.prod_insert h₂ (f := fun q ↦ q)]
      exact Finset.prod_dvd_prod_of_subset _ _ _ sub
    have := Nat.le_of_dvd (primorial_pos p) dvd
    omega
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.prod_empty]
  omega

lemma sieve_17 (k : ℕ) (hk : 23 ≤ k) :
    let B : ℕ := 2^k
    let D := (Icc 3 k).filter (fun q => q.Prime ∧ 2*primorial q ≤ B)
    17 ∈ D := by
  intro B D
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩,by decide,?_⟩
  have h : 2*primorial 17 ≤ 2^23 := by decide +kernel
  exact h.trans (Nat.pow_le_pow_right (by decide) hk)

/-- The cut 4W ≤ B gives at least 68 periods of length R. The integer lower
bound for the survivors retains at least 19/20 of the expected 15/17 fraction. -/
lemma shortened (R B : ℕ) (hr : 0 < R) (big : 4*(17*R) ≤ B) :
    let n := B/R
    let t := n-2*(n/17+1)
    19*15*B ≤ 20*t*(17*R) := by
  intro n t
  have hn : 68 ≤ n := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have eq : B%R + R*n = B := Nat.mod_add_div _ _
  have hmod := Nat.mod_lt B hr
  have lo : 19*15*(n+1) ≤ 20*t*17 := by unfold t; omega
  have up : B ≤ (n+1)*R := by rw [Nat.succ_mul,Nat.mul_comm n R]; omega
  linarith only [up,Nat.mul_le_mul_right R lo]

/-- Combining the two product estimates gives 4 · (5/8) · (19/20) = 19/8. -/
lemma model_threshold (k B : ℕ) (hk : 1 ≤ k)
    (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) (hg : ∀ q ∈ D, 3 ≤ q)
    (hs : ∀ q ∈ D, q ≤ k) (member : 17 ∈ D) (cut : 4*(∏ q ∈ D, q) ≤ B) :
    let W := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let a := 2*(W : ℝ)/V
    let E := D.erase 17
    let R := ∏ q ∈ E, q
    let Y := ∏ q ∈ E, (q-2)
    let n := B/R
    let t := n-2*(n/17+1)
    let T : ℝ := (Y : ℝ)*((t:ℝ)*a^2)
    0 < a ∧ 19/8*(B : ℝ) ≤ T := by
  intro W V a E R Y n t T
  let H := ∏ q ∈ D, (q-2)
  have hw : 0 < W := Finset.prod_pos fun q h => (hp q h).pos
  have hv : 0 < V := by
    apply Finset.prod_pos
    intro q hq
    exact sub_pos.mpr (by exact_mod_cast (show 1 < q from lt_of_lt_of_le (by decide) (hg q hq)))
  refine ⟨by unfold a; positivity,?_⟩
  have lower := odd_product k hk D (by
    intro q hq
    have l := hg q hq
    have u := hs q hq
    exact ⟨l,(hp q hq).odd_of_ne_two (by omega),by omega⟩)
  dsimp only at lower
  rw [Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow] at lower
  have eh : (H : ℝ) = ∏ q ∈ D, ((q:ℝ)-2) := by
    unfold H
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Nat.cast_sub (show 2 ≤ q from le_trans (by decide) (hg q hq))]
    norm_num
  have ratio : (5:ℝ)/8 ≤ (H:ℝ)*W/V^2 := by
    rw [eh,show (W : ℝ) = ∏ q ∈ D, (q:ℝ) by unfold W; rw [Nat.cast_prod]]
    apply le_trans _ lower
    field_simp
    linarith
  have er : W = 17*R := (Finset.mul_prod_erase D (fun q => q) member).symm
  have ey : H = 15*Y := (Finset.mul_prod_erase D (fun q => q-2) member).symm
  have hr : 0 < R := Finset.prod_pos fun q h => (hp q (Finset.mem_erase.mp h).2).pos
  have frac : 19*15*B ≤ 20*t*W := by
    change 4*W ≤ B at cut
    rw [er] at cut ⊢
    exact shortened R B hr cut
  have frac' : (19:ℝ)*15*B ≤ 20*t*W := by exact_mod_cast frac
  calc
    _ ≤ (4*(t:ℝ)*W/15)*(5/8) := by linarith only [frac']
    _ ≤ (4*(t:ℝ)*W/15)*((H:ℝ)*W/V^2) :=
      mul_le_mul_of_nonneg_left ratio (by positivity)
    _ = T := by unfold T a; rw [ey]; push_cast; ring

/-- The Chebyshev bound controls the sum of prime weights.
One further logarithm bounds their square sum. -/
lemma prime_square_sum (k : ℕ) (hk : 22 ≤ k) :
    let B : ℕ := 2^k
    let f := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ (4*i.val+1).Prime then Real.log (4*(i.val : ℝ)+1) else 0
    (∀ i, 0 ≤ f i) ∧ (∑ i, f i ^ 2) ≤ 8*(k:ℝ)*B := by
  intro B f
  let p := fun i : ZMod (2*B) => 4*i.val+1
  let S := Finset.univ.filter fun i : ZMod (2*B) => i.val < B+B/2 ∧ (p i).Prime
  have sub : S.image p ⊆ Nat.primesLE (6*B) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,r⟩ := (Finset.mem_filter.mp hi).2
    exact Nat.mem_primesLE.mpr ⟨by dsimp only [p]; omega,r⟩
  have inj : Set.InjOn p S := by
    intro i _ j _ eq
    dsimp only [p] at eq
    exact ZMod.val_injective _ (by omega)
  have val (i : ZMod (2*B)) : Real.log (p i : ℝ) = Real.log (4*(i.val:ℝ)+1) := by
    unfold p
    push_cast
    rfl
  have zero (i) : 0 ≤ f i := by
    unfold f
    split
    · rw [← val]
      exact Real.log_natCast_nonneg _
    exact le_rfl
  have two : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  have sum : (∑ i, f i) ≤ 9*(B : ℝ) := by
    calc
      _ = ∑ n ∈ S.image p, Real.log (n:ℝ) := by
        rw [Finset.sum_image inj]
        unfold S
        rw [Finset.sum_filter]
        simp only [f,val,p]
      _ ≤ ∑ n ∈ Nat.primesLE (6*B), Real.log (n:ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg sub fun n _ _ => Real.log_natCast_nonneg n
      _ = Chebyshev.theta (↑(6*B : ℕ)) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * ↑(6*B : ℕ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ ≤ _ := by
        have h : Real.log 4 ≤ 3/2 := by
          rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
          norm_num
          linarith
        push_cast
        nlinarith [show 0 ≤ (B:ℝ) by positivity]
  have each (i) : f i ≤ 4*(k:ℝ)/5 := by
    unfold f
    split
    · rw [← val]
      have cap : p i ≤ 2^(k+3) := by
        rw [pow_add]
        have h := ZMod.val_lt i
        change p i ≤ B*8
        dsimp only [p]
        omega
      have h : (p i : ℝ) ≤ 2^(k+3) := by exact_mod_cast cap
      apply (Real.log_le_log (by unfold p; positivity) h).trans
      rw [Real.log_pow]
      push_cast
      have h' : (22:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [Real.log_two_lt_d9]
    positivity
  refine ⟨zero,?_⟩
  calc
    _ ≤ ∑ i, (4*(k:ℝ)/5)*f i := Finset.sum_le_sum fun i _ => by
      rw [sq]; exact mul_le_mul_of_nonneg_right (each i) (zero i)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left sum (by positivity : 0 ≤ 4*(k:ℝ)/5)).trans
      nlinarith [show 0 ≤ (k:ℝ)*B by positivity]

/-- Use q²/(q−1)² ≤ q/(q−2) and telescope along the odd integers. -/
lemma odd_product_upper (D : Finset ℕ) (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ q ∈ D, 3 ≤ q ∧ Odd q ∧ q ≤ k) :
    (∏ q ∈ D, ((q:ℝ)/((q:ℝ)-1))^2) ≤ (k:ℝ) := by
  induction D using Finset.induction_on_max generalizing k with
  | empty => rw [Finset.prod_empty]; exact_mod_cast hk
  | insert p D big ih =>
    obtain ⟨l,o,u⟩ := h p (Finset.mem_insert_self _ _)
    have p₀ := Nat.odd_iff.mp o
    have r := ih (p-2) (by omega) (by
      intro q hq
      obtain ⟨lq,oq,_⟩ := h q (Finset.mem_insert_of_mem hq)
      have := Nat.odd_iff.mp oq
      have := big q hq
      exact ⟨lq,oq,by omega⟩)
    rw [Finset.prod_insert (show p ∉ D from fun mem => lt_irrefl p (big p mem))]
    apply (mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans
    rw [Nat.cast_sub (by omega : 2 ≤ p)]
    push_cast
    apply le_trans _ (show (p:ℝ) ≤ k by exact_mod_cast u)
    have h₀ : (3:ℝ) ≤ p := by exact_mod_cast l
    have pos : 0 < (p:ℝ)-1 := by linarith
    field_simp
    nlinarith

lemma model_square_sum (k B : ℕ) [NeZero (2*B)] (hk : 1 ≤ k)
    (D : Finset ℕ) (hp : ∀ q ∈ D, q.Prime) (hg : ∀ q ∈ D, 3 ≤ q)
    (hs : ∀ q ∈ D, q ≤ k) :
    let W := ∏ q ∈ D, q
    let V := ∏ q ∈ D, ((q : ℝ)-1)
    let a := 2*(W : ℝ)/V
    let g := fun i : ZMod (2*B) =>
      if i.val < B+B/2 ∧ ∀ q ∈ D, 4*(i.val : ZMod q)+1 ≠ 0 then a else 0
    (∀ i, 0 ≤ g i) ∧ (∑ i, g i ^ 2) ≤ 8*(k:ℝ)*B := by
  intro W V a g
  have hw : 0 < W := Finset.prod_pos fun q h => (hp q h).pos
  have hv : 0 < V := by
    apply Finset.prod_pos
    intro q hq
    exact sub_pos.mpr (by exact_mod_cast (show 1 < q from lt_of_lt_of_le (by decide) (hg q hq)))
  have top := odd_product_upper D k hk (fun q h => ⟨hg q h,
    (hp q h).odd_of_ne_two (by have := hg q h; omega),hs q h⟩)
  rw [Finset.prod_pow,Finset.prod_div_distrib] at top
  have h : a^2 ≤ 4*(k:ℝ) := by
    unfold a W V
    rw [Nat.cast_prod, mul_div_assoc, mul_pow, show (2:ℝ)^2=4 by norm_num]
    exact mul_le_mul_of_nonneg_left top (by norm_num)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨fun i => by unfold g; split <;> positivity,?_⟩
  calc
    _ ≤ ∑ _i : ZMod (2*B), 4*(k:ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold g
      split
      · exact h
      simp
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
      push_cast
      ring

/- Parseval bounds the two square sums. Nonnegativity gives (f−g)² ≤ f²+g². -/
lemma spectrum_mass (B k : ℕ) [NeZero (2*B)] (f g : ZMod (2*B) → ℝ)
    (hf : (∀ i, 0 ≤ f i) ∧ (∑ i, f i ^ 2) ≤ 8*(k:ℝ)*B)
    (hg : (∀ i, 0 ≤ g i) ∧ (∑ i, g i ^ 2) ≤ 8*(k:ℝ)*B) :
    let F := ZMod.dft (fun i => (f i : ℂ))
    let G := ZMod.dft (fun i => (g i : ℂ))
    (∑ y, ‖F y-G y‖^2) ≤ 32*(k:ℝ)*B^2 ∧
    (∑ y, ‖G y‖^2) ≤ 16*(k:ℝ)*B^2 := by
  intro F G
  have aux := dft_energy (N := 2*B) ((fun i => (f i : ℂ)) - (fun i => (g i : ℂ)))
  have ag := dft_energy (N := 2*B) (fun i => (g i : ℂ))
  simp only [map_sub,Pi.sub_apply,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Nat.cast_mul,Nat.cast_ofNat] at aux ag
  have s : (∑ i, (f i - g i)^2) ≤ 16*(k:ℝ)*B := by
    calc
      _ ≤ ∑ i, (f i^2 + g i^2) := Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (hf.1 i) (hg.1 i)]
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith only [hf.2,hg.2]
  constructor
  · unfold F G
    rw [aux]
    exact (mul_le_mul_of_nonneg_left s (by positivity)).trans (by apply le_of_eq; ring)
  unfold G
  rw [ag]
  exact (mul_le_mul_of_nonneg_left hg.2 (by positivity)).trans (by apply le_of_eq; ring)

lemma few_large {ι : Type*} [Fintype ι] (w : ι → ℝ) (B k c A : ℝ)
    (hb : 0 < B) (bound : (∑ y, w y ^ 2) ≤ A*k*B^2) :
    (((Finset.univ.filter (fun y => B < c*k*w y)).card : ℕ) : ℝ) ≤ A*c^2*k^3 := by
  let S := Finset.univ.filter fun y => B < c*k*w y
  apply le_of_mul_le_mul_right _ (show 0 < B^2 by positivity)
  calc
    _ = ∑ _y ∈ S, B^2 := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ y ∈ S, (c*k)^2 * w y ^ 2 := by
      apply Finset.sum_le_sum
      intro y hy
      rw [← mul_pow]
      exact pow_le_pow_left₀ hb.le (Finset.mem_filter.mp hy).2.le 2
    _ ≤ (c*k)^2*(A*k*B^2) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (Finset.sum_le_univ_sum_of_nonneg (fun y => sq_nonneg (w y))).trans bound
    _ = _ := by ring

/-- Off the selected set use the cutoff on w twice and pay with the square sum of d. -/
lemma small_frequencies {ι : Type*} [Fintype ι] (d w : ι → ℝ)
    (B k c : ℝ) (hk : 0 < k) (hc : 0 < c) (hw : ∀ y, 0 ≤ w y)
    (mass : (∑ y, d y ^ 2) ≤ 32*k*B^2) :
    let S := Finset.univ.filter (fun y => B < c*k*w y)
    c^2*k*(∑ y, d y^2 * w y^2) ≤ c^2*k*(∑ y ∈ S, d y^2 * w y^2) + 32*B^4 := by
  intro S
  let p := fun y => B < c*k*w y
  let E := Finset.univ.filter (fun y => ¬ p y)
  have key : (c*k)^2 * (∑ y ∈ E, d y^2 * w y^2) ≤ (32*k*B^2)*B^2 := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ y ∈ E, d y^2 * B^2 := by
        apply Finset.sum_le_sum
        intro y hy
        have small : c*k*w y ≤ B := le_of_not_gt (Finset.mem_filter.mp hy).2
        have pos := mul_nonneg (mul_nonneg hc.le hk.le) (hw y)
        rw [← mul_assoc,mul_comm ((c*k)^2),mul_assoc,← mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos small 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        exact (Finset.sum_le_univ_sum_of_nonneg fun y => sq_nonneg (d y)).trans mass
  have rest : c^2*k*(∑ y ∈ E, d y^2 * w y^2) ≤ 32*B^4 := by
    apply le_of_mul_le_mul_left _ hk
    linarith only [key]
  have partition : (∑ y ∈ S, d y^2 * w y^2) + (∑ y ∈ E, d y^2 * w y^2) =
      ∑ y, d y^2 * w y^2 := Finset.sum_filter_add_sum_filter_not _ p _
  rw [← partition,mul_add]
  exact add_le_add (le_refl _) rest

/-- Apply the two hypotheses only after bounding the sizes of the selected sets.
The discarded parts cost at most 32/16² and 32/64² in units of B⁴/k. -/
lemma sparse_moments {ι : Type*} [Fintype ι] (B k : ℕ) (hb : 0 < B) (hk : 22 ≤ k)
    (d w : ι → ℝ) (hd : ∀ y, 0 ≤ d y) (hw : ∀ y, 0 ≤ w y)
    (mass : (∑ y, d y ^ 2) ≤ 32*(k:ℝ)*B^2 ∧ (∑ y, w y ^ 2) ≤ 16*(k:ℝ)*B^2)
    (h₁ : ∀ S : Finset ι, S.card ≤ 8192*k^3 →
      (∀ y ∈ S, (B:ℝ) < 16*(k:ℝ)*d y) →
      3*(k:ℝ)*(∑ y ∈ S, d y^4) ≤ 4*(B:ℝ)^4)
    (h₂ : ∀ S : Finset ι, S.card ≤ 65536*k^3 →
      (∀ y ∈ S, (B:ℝ) < 64*(k:ℝ)*w y) →
      128*(k:ℝ)*(∑ y ∈ S, d y^2 * w y^2) ≤ (B:ℝ)^4) :
    3*((k:ℝ)+3)*(∑ y, d y^4) ≤ 5*(B:ℝ)^4 ∧
    56*((k:ℝ)+3)*(∑ y, d y^2 * w y^2) ≤ (B:ℝ)^4 := by
  let S := Finset.univ.filter fun y => (B:ℝ) < 16*(k:ℝ)*d y
  let T := Finset.univ.filter fun y => (B:ℝ) < 64*(k:ℝ)*w y
  have h : (22:ℝ) ≤ k := by exact_mod_cast hk
  have pk : 0 < (k:ℝ) := by linarith
  have pb : 0 < (B:ℝ) := by positivity
  have ratio : 22*((k:ℝ)+3) ≤ 25*(k:ℝ) := by linarith
  have bp : 0 ≤ (B:ℝ)^4 := by positivity
  constructor
  · have card : S.card ≤ 8192*k^3 := by
      have c := few_large d B k 16 32 pb mass.1
      norm_num at c
      change (S.card : ℝ) ≤ 8192*(k:ℝ)^3 at c
      exact_mod_cast c
    have high := h₁ S card (fun _ hy => (Finset.mem_filter.mp hy).2)
    have low := small_frequencies d d B k 16 pk (by norm_num) hd mass.1
    dsimp only at low
    change 16^2*(k:ℝ)*(∑ y, d y^2 * d y^2) ≤
      16^2*(k:ℝ)*(∑ y ∈ S, d y^2 * d y^2) + 32*(B:ℝ)^4 at low
    simp only [← pow_add, Nat.reduceAdd] at low
    have mul := mul_le_mul_of_nonneg_right ratio (show 0 ≤ ∑ y, d y^4 by positivity)
    linarith only [high,low,mul,bp]
  have card : T.card ≤ 65536*k^3 := by
    have c := few_large w B k 64 16 pb mass.2
    norm_num at c
    change (T.card : ℝ) ≤ 65536*(k:ℝ)^3 at c
    exact_mod_cast c
  have high := h₂ T card (fun _ hy => (Finset.mem_filter.mp hy).2)
  have low := small_frequencies d w B k 64 pk (by norm_num) hw mass.1
  change 64^2*(k:ℝ)*(∑ y, d y^2 * w y^2) ≤
    64^2*(k:ℝ)*(∑ y ∈ T, d y^2 * w y^2) + 32*(B:ℝ)^4 at low
  have mul := mul_le_mul_of_nonneg_right ratio (show 0 ≤ ∑ y, d y^2 * w y^2 by positivity)
  linarith only [high,low,mul,bp]

/-- Transfer the spectral estimates to the number of missing sums on [4B,8B). -/
lemma shell_count (hu : H1) (hv : H2) (k : ℕ) (hk : 24 ≤ k) :
    let B := 2^k
    let bad := fun e : ℕ => e % 4 = 2 ∧
      ∀ r ∈ Finset.range (e+1), r.Prime → r % 4 = 1 → ¬ (e-r).Prime
    9*(k+3)*((Ico (4*B) (8*B)).filter bad).card ≤ 2*B := by
  intro B bad
  let S := (Ico (4*B) (8*B)).filter bad
  let z := fun e : ℕ => ((e/4 : ℕ) : ZMod (2*B))
  have bounds {e : ℕ} (he : e ∈ S) : B ≤ e/4 ∧ e/4 < 2*B ∧ e = 4*(e/4)+2 := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp he).1
    have h : e % 4 = 2 := (Finset.mem_filter.mp he).2.1
    omega
  have inj : Set.InjOn z S := by
    intro e he d hd eq
    have h := bounds he
    have h' := bounds hd
    have q := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq)
      h.2.1 h'.2.1
    omega
  have hb : 4 ≤ B := by
    exact (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have even : B % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega : k ≠ 0))
  let D := (Icc 3 k).filter (fun q => q.Prime ∧ 2*primorial q ≤ B)
  let W := ∏ q ∈ D, q
  let V := ∏ q ∈ D, ((q : ℝ)-1)
  let a := 2*(W : ℝ)/V
  let f := fun i : ZMod (2*B) =>
    if i.val < B+B/2 ∧ (4*i.val+1).Prime then Real.log (4*(i.val : ℝ)+1) else 0
  let g := fun i : ZMod (2*B) =>
    if i.val < B+B/2 ∧ ∀ q ∈ D, 4*(i.val : ZMod q)+1 ≠ 0 then a else 0
  have hp (q) (h : q ∈ D) := (Finset.mem_filter.mp h).2.1
  have hg (q) (h : q ∈ D) := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1
  have hs (q) (h : q ∈ D) := (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).2
  have t := model_threshold k B (by omega) D hp hg hs (sieve_17 k (by omega)) (sieve_length k B hb)
  let F := ZMod.dft (fun i => (f i : ℂ))
  let G := ZMod.dft (fun i => (g i : ℂ))
  have mass := spectrum_mass B k f g (prime_square_sum k (by omega))
    (model_square_sum k B (by omega) D hp hg hs)
  have moment := sparse_moments B k (by omega) (by omega) (fun y => ‖F y-G y‖) (fun y => ‖G y‖)
    (fun y => norm_nonneg _) (fun y => norm_nonneg _) mass (hu k hk) (hv k hk)
  refine from_spectrum B k (by omega) f g S z inj ?_ ?_ moment.1 moment.2
  · intro e he
    obtain ⟨l,r,ee⟩ := bounds he
    exact prime_zero B e (e/4) ee l r (Finset.mem_filter.mp he).2.2
  intro e he
  obtain ⟨l,r,_⟩ := bounds he
  exact t.2.trans (model_overlap B even D hp hg a t.1 (e/4) l r)

/-- Carry the block count over to the entire prefix below 4 · 2^k. -/
lemma prefix_bound (bad : ℕ → Prop) [DecidablePred bad]
    (base : ∀ e, 66 ≤ e → e < 67108864 → ¬ bad e)
    (block : ∀ k : ℕ, 24 ≤ k →
      9*(k+3)*((Ico (4*2^k) (8*2^k)).filter bad).card ≤ 2*2^k) :
    ∀ k : ℕ, 24 ≤ k → 4*(k+3)*((Ico 66 (4*2^k)).filter bad).card ≤ 2^k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    have clear : (Ico 66 (4*2^24)).filter bad = ∅ := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_Ico,Finset.notMem_empty,iff_false]
      exact fun h => base e h.1.1 h.1.2 h.2
    rw [clear,Finset.card_empty,mul_zero]
    exact Nat.zero_le _
  | succ k hk ih =>
    let A := (Ico 66 (4*2^k)).filter bad
    let B := (Ico (4*2^k) (8*2^k)).filter bad
    let C := (Ico 66 (4*2^(k+1))).filter bad
    have sub : C ⊆ A ∪ B := by
      intro x hx
      obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
      obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hx
      rw [pow_succ] at hu
      by_cases h : x < 4*2^k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hl,h⟩,hb⟩)
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨by omega,by omega⟩,hb⟩)
    have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have p : 36*(k+3)*C.card ≤ 17*2^k := by
      change 4*(k+3)*A.card ≤ 2^k at ih
      have b : 9*(k+3)*B.card ≤ 2*2^k := block k hk
      linarith only [Nat.mul_le_mul_left (36*(k+3)) h,ih,b]
    change 4*(k+1+3)*C.card ≤ 2^(k+1)
    rw [pow_succ]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 9*(k+3) by omega)
    linarith only [Nat.mul_le_mul_left (k+4) p,
      Nat.mul_le_mul_right (2^k) (show 17*(k+4) ≤ 18*(k+3) by omega)]

/-- Choosing k = log₂(x)−2 places x in the required block. Using the prefix
bound at k+1 absorbs the variation of the binary digit count. -/
lemma from_blocks (bad : ℕ → Prop) [DecidablePred bad]
    (base : ∀ e, 66 ≤ e → e < 67108864 → ¬ bad e)
    (block : ∀ k : ℕ, 24 ≤ k →
      9*(k+3)*((Ico (4*2^k) (8*2^k)).filter bad).card ≤ 2*2^k)
    (x : ℕ) (_hx : 132 ≤ x) :
    ((Icc 66 x).filter bad).card ≤ x/(8*(x.log2+1)) := by
  by_cases small : x < 67108864
  · have clear : (Icc 66 x).filter bad = ∅ := by
      ext e
      simp only [Finset.mem_filter,Finset.mem_Icc,Finset.notMem_empty,iff_false]
      exact fun h => base e h.1.1 (h.1.2.trans_lt small) h.2
    rw [clear,Finset.card_empty]
    exact Nat.zero_le _
  let k := x.log2-2
  have nn : x ≠ 0 := by omega
  have hlog : 26 ≤ x.log2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2) nn).mpr (by norm_num; omega)
  have he : x.log2 = k+2 := by unfold k; omega
  have low := Nat.pow_log_le_self 2 nn
  have high := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
  rw [← Nat.log2_eq_log_two,he,pow_add] at low
  rw [← Nat.log2_eq_log_two,he,show (k+2).succ = k+1+2 by omega,pow_add] at high
  have sub : (Icc 66 x).filter bad ⊆ (Ico 66 (4*2^(k+1))).filter bad := by
    apply Finset.filter_subset_filter
    intro e he
    obtain ⟨l,r⟩ := Finset.mem_Icc.mp he
    exact Finset.mem_Ico.mpr ⟨l,by omega⟩
  have up := prefix_bound bad base block (k+1) (by omega)
  have h := (Nat.mul_le_mul_left (4*(k+1+3)) (Finset.card_le_card sub)).trans up
  rw [pow_succ] at h
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [he]
  linarith only [h,low,Nat.zero_le ((Icc 66 x).filter bad).card]

theorem main : H1 → H2 → OMA.R_oeis_a002145_R2.H2 := by
  intro hu hv x hx
  let bad := fun e : ℕ => e % 4 = 2 ∧
    ∀ r ∈ Finset.range (e+1), r.Prime → r % 4 = 1 → ¬ (e-r).Prime
  change ((Icc 66 x).filter bad).card ≤ _
  refine from_blocks bad ?_ (shell_count hu hv) x hx
  intro e he hi miss
  obtain ⟨r,hr,p,c,q⟩ := prefix_clear e he hi miss.1
  exact miss.2 r hr p c q

end OMA.R_oeis_a002145_R2_H2_R3
