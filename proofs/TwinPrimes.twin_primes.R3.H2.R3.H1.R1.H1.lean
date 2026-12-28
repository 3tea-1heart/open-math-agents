import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R3_H1_R1
import Mathlib

/-!
# A cubic logarithmic Möbius mean over odd moduli

The argument is elementary. For log N ≤ t < log(N+1), the sum with the
simpler coefficients μ(d)/d differs from 3t² by at most 6t+96. We prove
this for all N by convolving the first three harmonic moments against
μ(d)/d. The identity on the diagonal is Möbius inversion. Away from the
diagonal the error is controlled by lower moments and the summable gaps
1/n − 1/(n+1).

A second convolution inserts the odd totient denominator. Its correction
has absolutely summable first logarithmic moment, and an Euler product
and finite arithmetic certificate give the required numerical constant.
-/

namespace CubicMobius
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical Topology
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0927eadee18245a971a14cd75e56391d770b1744/proofs/TwinPrimes.twin_primes.R2.H1.R4.H3.R1.H4.R1.H1.R1.H2.R2.H4.R1.H1.lean#L5511-L5658
-- Numerical proof adapted from the TwinH2.Iwaniec argument (Apache 2.0),
-- including the product definitions and inverse-square estimate there.
-- We extend the integer certificate through 6001 and prove the stronger
-- lower bound 0.6601 for each sufficiently long product.
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
private theorem inv_sq_step {b : ℝ} (hb : 1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1) := by
  have hb' : 0 < b := by linarith
  have hs : 0 < b+1 := by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N : ℕ} (hk : 0 < k) :
    (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ) := by
  by_cases h : k ≤ N
  · have hstrong : (∑ q ∈ Ioc k N, 1/(q : ℝ)^2) ≤ 1/(k : ℝ)-1/(N : ℝ) := by
      induction N, h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb' : (1 : ℝ) ≤ b := by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he : Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he, sum_empty]
    positivity
def twinFactor (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ)-1)^2 else 1
def twinPartial (n : ℕ) : ℝ := ∏ p ∈ range (n+1), twinFactor p
theorem twinFactor_bounds (p : ℕ) : 0 ≤ twinFactor p ∧ twinFactor p ≤ 1 := by
  unfold twinFactor
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    have hpos : 0 < (p : ℝ)-1 := by linarith
    have hden : 1 ≤ ((p : ℝ)-1)^2 := by nlinarith [sq_nonneg ((p : ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem twinPartial_eq_prime_product (n : ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2, (1 - 1 / ((p : ℝ)-1)^2) := by
  have hfilter : (range (n+1)).filter (fun p : ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2 := by
    ext p
    simp only [mem_filter, mem_range, mem_erase, mem_primesUpTo]
    constructor
    · rintro ⟨h₁, hp, h₂⟩
      exact ⟨by omega, hp, by omega⟩
    · rintro ⟨h₂, hp, h₁⟩
      have htwo := hp.two_le
      exact ⟨by omega, hp, by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter, prod_filter]
private theorem one_sub_sum_le_prod_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - (∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      have hia := ha i (mem_insert_self _ _)
      have hsa : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 :=
        fun j hj => ha j (mem_insert_of_mem hj)
      rw [sum_insert hi, prod_insert hi]
      have hmul := mul_le_mul_of_nonneg_left (ih hsa) (sub_nonneg.mpr hia.2)
      have hsum : 0 ≤ ∑ j ∈ s, a j := sum_nonneg fun j hj => (hsa j hj).1
      nlinarith [mul_nonneg hia.1 hsum]
private theorem twinPartial_at_229 : (66060/100000 : ℝ) ≤ twinPartial 229 := by
  have hp : (primesUpTo 229).erase 2 =
      ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
        67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137,
        139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211,
        223, 227, 229} : Finset ℕ) := by decide +kernel
  rw [twinPartial_eq_prime_product, hp]
  norm_num
private theorem twin_tail_deficit {k : ℕ} (hk : 0 < k) (n : ℕ) :
    (∑ p ∈ Ioc (2*k+1) n, (1 - twinFactor p)) ≤ 1/(4*(k : ℝ)) := by
  let S := (Ioc (2*k+1) n).filter Nat.Prime
  let half (p : ℕ) := (p-1)/2
  have hodd : ∀ p ∈ S, ∃ j : ℕ, p = 2*j+1 ∧ k < j ∧ j ≤ n := by
    intro p hp
    obtain ⟨hpN, hpp⟩ := mem_filter.mp hp
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hpN
    obtain ⟨j, hj⟩ := hpp.odd_of_ne_two (by omega)
    exact ⟨j, hj, by omega, by omega⟩
  have hinj : Set.InjOn half (↑S : Set ℕ) := by
    intro p hp q hq h
    obtain ⟨j, hj, _, _⟩ := hodd p hp
    obtain ⟨k, hk, _, _⟩ := hodd q hq
    dsimp [half] at h
    omega
  have hsub : S.image half ⊆ Ioc k n := by
    intro j hj
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hj
    obtain ⟨k, hk, hkl, hku⟩ := hodd p hp
    exact mem_Ioc.mpr ⟨by dsimp [half]; omega, by dsimp [half]; omega⟩
  calc
    _ = ∑ p ∈ S, 1/((p : ℝ)-1)^2 := by
      rw [show S = (Ioc (2*k+1) n).filter Nat.Prime from rfl, sum_filter]
      apply sum_congr rfl
      intro p hp
      have htwo : 2 < p := by have hlo := (mem_Ioc.mp hp).1; omega
      by_cases h : p.Prime
      · simp [twinFactor, h, htwo]
      · simp [twinFactor, h]
    _ = (1/4 : ℝ) * (∑ j ∈ S.image half, 1/(j : ℝ)^2) := by
      rw [mul_sum, sum_image hinj]
      apply sum_congr rfl
      intro p hp
      obtain ⟨j, hj, hlo, _⟩ := hodd p hp
      have hh : half p = j := by dsimp [half]; omega
      have hj' : (p : ℝ)-1 = 2*(j : ℝ) := by
        rw [hj]
        push_cast
        ring
      rw [hh, hj']
      have hj₀ : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      field_simp
      ring
    _ ≤ (1/4 : ℝ) * (∑ j ∈ Ioc k n, 1/(j : ℝ)^2) := by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by norm_num)
    _ ≤ (1/4 : ℝ) * (1/(k : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_inv_sq_le (N := n) hk) (by norm_num)
    _ = _ := by ring
private def tailTrialDivisors : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
private def scaledTailDeficit (p : ℕ) : ℕ :=
  let d := (p-1)^2
  if tailTrialDivisors.all (fun q => decide (¬ q ∣ p)) then (100000000+d-1)/d else 0
private theorem twinFactor_deficit_le_scaled {p : ℕ} (hp : 229 < p) :
    1-twinFactor p ≤ (scaledTailDeficit p : ℝ)/100000000 := by
  by_cases hprime : p.Prime
  · have htest : tailTrialDivisors.all (fun q => decide (¬q ∣ p)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      intro q hq hqp
      have hq' : 1 < q ∧ q ≤ 43 := by
        simp only [tailTrialDivisors, List.mem_cons, List.not_mem_nil, or_false] at hq
        omega
      rcases (Nat.dvd_prime hprime).mp hqp with h₁ | h₂ <;> omega
    let d := (p-1)^2
    have hd : 0 < d := pow_pos (by omega) 2
    let m := (100000000+d-1)/d
    have hscaled : 100000000 ≤ m*d := by
      have h₁ := Nat.mod_add_div (100000000+d-1) d
      have h₂ := Nat.mod_lt (100000000+d-1) hd
      dsimp [m]
      rw [mul_comm]
      omega
    have hdR : (d : ℝ) = ((p : ℝ)-1)^2 := by
      dsimp [d]
      rw [Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one]
    have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
    have hnum : (100000000 : ℝ) ≤ (m : ℝ)*(d : ℝ) := by exact_mod_cast hscaled
    have hbound := (div_le_div_iff₀ hd₀ (by norm_num : (0 : ℝ) < 100000000)).2
      (by simpa using hnum : (1 : ℝ)*100000000 ≤ (m : ℝ)*(d : ℝ))
    rw [twinFactor, if_pos ⟨hprime, by omega⟩, sub_sub_cancel, ← hdR,
      scaledTailDeficit, if_pos htest]
    exact hbound
  · simp [twinFactor, hprime]
    positivity
private theorem block_1201 : (∑ p ∈ Ioc 229 1201, scaledTailDeficit p) = 56775 := by decide +kernel
private theorem block_2201 : (∑ p ∈ Ioc 1201 2201, scaledTailDeficit p) = 5062 := by decide +kernel
private theorem block_3201 : (∑ p ∈ Ioc 2201 3201, scaledTailDeficit p) = 1966 := by decide +kernel
private theorem block_4201 : (∑ p ∈ Ioc 3201 4201, scaledTailDeficit p) = 1104 := by decide +kernel
private theorem block_5201 : (∑ p ∈ Ioc 4201 5201, scaledTailDeficit p) = 692 := by decide +kernel
private theorem block_6001 : (∑ p ∈ Ioc 5201 6001, scaledTailDeficit p) = 407 := by decide +kernel
private theorem scaledTailDeficit_certificate :
    (∑ p ∈ Ioc 229 6001, scaledTailDeficit p) ≤ 66006 := by
  rw [← sum_Ioc_consecutive scaledTailDeficit (by decide : 229 ≤ 5201) (by decide : 5201 ≤ 6001)]
  rw [← sum_Ioc_consecutive scaledTailDeficit (by decide : 229 ≤ 4201) (by decide : 4201 ≤ 5201)]
  rw [← sum_Ioc_consecutive scaledTailDeficit (by decide : 229 ≤ 3201) (by decide : 3201 ≤ 4201)]
  rw [← sum_Ioc_consecutive scaledTailDeficit (by decide : 229 ≤ 2201) (by decide : 2201 ≤ 3201)]
  rw [← sum_Ioc_consecutive scaledTailDeficit (by decide : 229 ≤ 1201) (by decide : 1201 ≤ 2201)]
  rw [block_1201, block_2201, block_3201, block_4201, block_5201, block_6001]
private theorem twin_tail_sum_through_6001 :
    (∑ p ∈ Ioc 229 6001, (1-twinFactor p)) ≤ 66006/100000000 := by
  calc
    _ ≤ ∑ p ∈ Ioc 229 6001, (scaledTailDeficit p : ℝ)/100000000 :=
      sum_le_sum (fun p hp => twinFactor_deficit_le_scaled (mem_Ioc.mp hp).1)
    _ ≤ _ := by
      rw [← sum_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast scaledTailDeficit_certificate) (by norm_num)
private theorem lower_partial (n : ℕ) (hn : 6001 ≤ n) : (6601/10000 : ℝ) ≤ twinPartial n := by
  have hpart : Ioc 229 6001 ∪ Ioc 6001 n = Ioc 229 n := by
    ext p
    simp only [mem_union, mem_Ioc]
    omega
  have hd : Disjoint (Ioc 229 6001) (Ioc 6001 n) := disjoint_left.mpr (fun p hp hq =>
    (mem_Ioc.mp hq).1.not_ge (mem_Ioc.mp hp).2)
  have htail₀ : (∑ p ∈ Ioc 6001 n, (1-twinFactor p)) ≤ (1 : ℝ)/12000 := calc
    _ ≤ (1 : ℝ)/(4*((3000 : ℕ) : ℝ)) := twin_tail_deficit (k := 3000) (by decide) n
    _ = _ := by norm_num
  have hdef : (∑ p ∈ Ioc 229 n, (1-twinFactor p)) ≤ 66006/100000000 + 1/12000 := by
    rw [← hpart, sum_union hd]
    exact add_le_add twin_tail_sum_through_6001 htail₀
  have htail := one_sub_sum_le_prod_sub (Ioc 229 n) (fun p => 1-twinFactor p)
    (fun p _ => ⟨sub_nonneg.mpr (twinFactor_bounds p).2,
      sub_le_self _ (twinFactor_bounds p).1⟩)
  simp only [sub_sub_cancel] at htail
  have hI : Ico 230 (n+1) = Ioc 229 n := by
    ext p
    simp only [mem_Ico, mem_Ioc]
    omega
  have hprod := prod_range_mul_prod_Ico twinFactor (show 230 ≤ n+1 by omega)
  rw [hI] at hprod
  change twinPartial 229 * (∏ p ∈ Ioc 229 n, twinFactor p) = twinPartial n at hprod
  rw [← hprod]
  calc
    _ ≤ (66060/100000)*(1-(66006/100000000+1/12000)) := by norm_num
    _ ≤ _ := mul_le_mul twinPartial_at_229 ((sub_le_sub_left hdef 1).trans htail)
      (by norm_num) (by linarith [twinPartial_at_229])

private def u (p : ℕ) : ℝ := if p ≤ 2 then 1 else -1 / ((p:ℝ)-1)
private def coeff (v r : ℕ → ℝ) (n : ℕ) := (∏ p ∈ n.primeFactors, v p) / r n
private def b := coeff u (fun n => n)
private def z := coeff (fun p => |u p|) (fun n => Real.sqrt n)

private lemma coeff_mul (v r : ℕ → ℝ) (r₀ : r 0 = 0)
    (hr : ∀ a b, r (a*b) = r a * r b) {m n : ℕ} (h : m.Coprime n) :
    coeff v r (m*n) = coeff v r m * coeff v r n := by
  by_cases hm : m = 0
  · simp [hm,coeff,r₀]
  by_cases hn : n = 0
  · simp [hn,coeff,r₀]
  rw [coeff,coeff,coeff,Nat.primeFactors_mul hm hn,prod_union h.disjoint_primeFactors,
    hr,div_mul_div_comm]

-- Adapted from @kumagi's prime_factor_sum, allowing a general denominator r.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a214496.R1.H2.R1.H1.R1.lean#L85-L108
private lemma coeff_prime (v r : ℕ → ℝ) (r₁ : r 1 = 1)
    (hr : ∀ a b, r (a*b) = r a * r b) {p : ℕ} (hp : p.Prime) (h1 : 1 < r p) :
    Summable (fun e : ℕ => coeff v r (p^e)) ∧
    ∑' e : ℕ, coeff v r (p^e) = 1 + v p / (r p - 1) := by
  have h0 := zero_lt_one.trans h1
  have h2 := inv_lt_one_of_one_lt₀ h1
  have hg := summable_geometric_of_lt_one (inv_nonneg.mpr h0.le) h2
  have hpow (k : ℕ) : r (p^k) = r p ^ k := by
    induction k with
    | zero => simp [r₁]
    | succ k ih => rw [pow_succ,hr,ih,pow_succ]
  have he (k : ℕ) : coeff v r (p^(k+1)) = (v p / r p) * ((r p)⁻¹)^k := by
    rw [coeff,Nat.primeFactors_prime_pow (by omega) hp,prod_singleton,hpow,pow_succ]
    simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  have hs : Summable (fun k : ℕ => coeff v r (p^k)) := by
    rw [← summable_nat_add_iff 1]
    simp only [he]
    exact hg.mul_left _
  refine ⟨hs,?_⟩
  rw [hs.tsum_eq_zero_add]
  simp only [he,tsum_mul_left,tsum_geometric_of_lt_one (inv_nonneg.mpr h0.le) h2,pow_zero,
    show coeff v r 1 = 1 by simp [coeff,r₁]]
  have h3 := sub_pos.mpr h1
  have h4 := sub_pos.mpr h2
  field_simp

private lemma z_nonneg (n : ℕ) : 0 ≤ z n := by
  unfold z coeff
  exact div_nonneg (prod_nonneg fun _ _ => abs_nonneg _) (Real.sqrt_nonneg _)

private lemma z_prime {p : ℕ} (hp : p.Prime) :
    Summable (fun e : ℕ => z (p^e)) ∧
    ∑' e : ℕ, z (p^e) = 1 + |u p| / (Real.sqrt p - 1) :=
  coeff_prime _ _ (by simp) (fun _ _ => by simp [Real.sqrt_mul (Nat.cast_nonneg _)]) hp
    (by simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) (show (1:ℝ) < p by exact_mod_cast hp.one_lt))

private lemma z_le {p : ℕ} (hp : p.Prime) :
    (∑' e : ℕ, z (p^e)) ≤ Real.exp (8 * (1 / (p:ℝ) ^ ((3:ℝ)/2))) := by
  rw [(z_prime hp).2]
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hu : |u p| = 1 / ((p:ℝ)-1) := by
    unfold u
    split_ifs with h
    · norm_num [show p = 2 from le_antisymm h hp.two_le]
    · rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith)]
  have hs : 4/3 ≤ Real.sqrt p := Real.le_sqrt_of_sq_le (by linarith)
  apply le_trans _ (Real.add_one_le_exp _)
  rw [hu,div_div,show (3:ℝ)/2=1+1/2 by norm_num,Real.rpow_add hp0,
    Real.rpow_one,← Real.sqrt_eq_rpow,add_comm]
  apply add_le_add_left
  rw [← mul_div_assoc,div_le_div_iff₀ (by exact mul_pos (by linarith) (by linarith)) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (sub_nonneg.mpr hs)]

private lemma z_sum : Summable z := by
  let w (n : ℕ) := 1 / (n:ℝ) ^ ((3:ℝ)/2)
  have hw : Summable w := Real.summable_one_div_nat_rpow.mpr (by norm_num)
  apply summable_of_sum_range_le z_nonneg (c := Real.exp (8*∑' n, w n))
  intro N
  have hlocal {p : ℕ} (hp : p.Prime) : Summable (fun e : ℕ => ‖z (p^e)‖) :=
    (z_prime hp).1.norm
  have hmul {m n : ℕ} (h : m.Coprime n) : z (m*n) = z m * z n :=
    coeff_mul _ _ (by simp) (fun _ _ => by simp [Real.sqrt_mul (Nat.cast_nonneg _)]) h
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := z) (by simp [z,coeff]) hmul hlocal N).2
  have he := (hasSum_subtype_iff_indicator (f := z) (s := N.smoothNumbers)).mp hs
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator z n := by
      apply sum_congr rfl
      intro n hn
      rcases eq_or_ne n 0 with rfl|h
      · simp [Set.indicator,z,coeff]
      have hN : n ∈ N.smoothNumbers := Nat.mem_smoothNumbers_of_primeFactors_subset h
        (fun p hp => mem_range.mpr (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h)
          (Nat.mem_primeFactors.mp hp).2.1) (mem_range.mp hn)))
      exact (Set.indicator_of_mem hN z).symm
    _ ≤ ∏ p ∈ N.primesBelow, ∑' e : ℕ, z (p^e) := by
      rw [← he.tsum_eq]
      apply he.summable.sum_le_tsum
      intro n _
      exact Set.indicator_nonneg (fun _ _ => z_nonneg _) _
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (8 * w p) :=
      prod_le_prod (fun p _ => tsum_nonneg fun _ => z_nonneg _)
        (fun _ hp => z_le (Nat.mem_primesBelow.mp hp).2)
    _ ≤ _ := by
      rw [← Real.exp_sum,← mul_sum,Real.exp_le_exp]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact hw.sum_le_tsum _ (fun n _ => by unfold w; positivity)

private def major (n : ℕ) := (1 + Real.log n) * |b n|

private lemma major_nonneg (n : ℕ) : 0 ≤ major n :=
  mul_nonneg (add_nonneg zero_le_one (Real.log_natCast_nonneg n)) (abs_nonneg _)

private lemma major_sum : Summable major := by
  apply Summable.of_nonneg_of_le major_nonneg _ (z_sum.mul_left 2)
  intro n
  rcases Nat.eq_zero_or_pos n with rfl|h
  · simp [major,b,z,coeff]
  have hn : (0:ℝ) < n := by exact_mod_cast h
  have hs := Real.sqrt_pos.mpr hn
  have he := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hn.le] at he
  unfold major b z coeff
  rw [abs_div,Nat.abs_cast,Finset.abs_prod]
  apply le_trans (mul_le_mul_of_nonneg_right
    (show 1 + Real.log n ≤ 2 * Real.sqrt n by linarith) (by positivity))
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hn.le,mul_comm]

private lemma abs_le_major (n : ℕ) : |b n| ≤ major n :=
  le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (Real.log_natCast_nonneg _))

private lemma b_abs : Summable (fun n => |b n|) :=
  Summable.of_nonneg_of_le (fun _ => abs_nonneg _) abs_le_major major_sum

private lemma b_sum : Summable b := summable_abs_iff.mp b_abs

private lemma b_lower : (1.3202:ℝ) ≤ ∑' n, b n := by
  have hm {m n : ℕ} (h : m.Coprime n) : b (m*n) = b m * b n :=
    coeff_mul _ _ (by simp) (fun _ _ => by simp) h
  have t := EulerProduct.eulerProduct (f := b) (by simp [b,coeff]) hm b_sum.norm (by simp [b,coeff])
  apply ge_of_tendsto t
  filter_upwards [eventually_ge_atTop (6002:ℕ)] with N hN
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  change 1.3202 ≤ ∏ p ∈ (n+1).primesBelow, ∑' e : ℕ, b (p^e)
  have he (p : ℕ) (hp : p.Prime) :
      ∑' e : ℕ, b (p^e) = 1 + u p / ((p:ℝ)-1) :=
    (coeff_prime u (fun n => n) (by simp) (fun _ _ => by simp) hp
      (by exact_mod_cast hp.one_lt)).2
  have h2 : 2 ∈ (n+1).primesBelow := Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩
  have h : (∏ p ∈ (n+1).primesBelow, ∑' e : ℕ, b (p^e)) = twinPartial n * 2 := by
    rw [← prod_erase_mul _ _ h2,he _ Nat.prime_two,twinPartial_eq_prime_product]
    refine congrArg₂ (· * ·) ?_ (by norm_num [u])
    have eq : primesUpTo n = (n+1).primesBelow := rfl
    rw [eq]
    apply prod_congr rfl
    intro p hp
    obtain ⟨hne,hp'⟩ := mem_erase.mp hp
    have pr := (Nat.mem_primesBelow.mp hp').2
    have hp2 := pr.two_le
    rw [he p pr,u,if_neg (by omega : ¬ p ≤ 2)]
    simp only [div_div,sq,neg_div,sub_eq_add_neg]
  rw [h]
  linarith [lower_partial n (by omega)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/reductions/oeis-a214496.R1.H2.R1.H1.R1.lean#L33-L84
-- Credit: @kumagi, Apache 2.0. The convolution is adapted to coprimality
-- with two, followed by the same finite hyperbola summation.
lemma factor (u : ℕ → ℝ) (hu : ∀ p, u p = if p ≤ 2 then 1 else -1 / ((p:ℝ)-1))
    (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, ((μ (n/d) : ℝ) * ∏ p ∈ d.primeFactors, u p) =
      (μ n : ℝ) * n * (if n.Coprime 2 then (1:ℝ)/n.totient else 0) := by
  let F : ArithmeticFunction ℝ := ⟨fun k => (μ k : ℝ) * k *
    (if k.Coprime 2 then (1:ℝ)/k.totient else 0),by simp⟩
  have hF (k : ℕ) : F k = (μ k : ℝ) * k *
      (if k.Coprime 2 then (1:ℝ)/k.totient else 0) := rfl
  have hm : F.IsMultiplicative := by
    refine ⟨by simp [hF],?_⟩
    intro a b hc
    simp only [hF,isMultiplicative_moebius.map_mul_of_coprime hc,Nat.totient_mul hc,
      Nat.coprime_mul_iff_left,Nat.cast_mul,Int.cast_mul]
    split_ifs <;> first | ring1 | tauto
  have hp (p : ℕ) (h : p.Prime) : 1 + F p = u p := by
    rw [hu,hF,moebius_apply_prime h,Nat.totient_prime h]
    by_cases h2p : p ≤ 2
    · have h2 := h.two_le
      interval_cases p
      norm_num [Nat.Coprime]
    have hc : p.Coprime 2 := by
      rw [h.coprime_iff_not_dvd]
      exact fun hd => h2p (Nat.le_of_dvd (by decide) hd)
    have h1 : (1:ℝ) < p := by exact_mod_cast h.one_lt
    rw [if_pos hc,if_neg h2p,Nat.cast_sub h.one_lt.le]
    push_cast
    have hpos := sub_pos.mpr h1
    field_simp
    ring
  have he (k : ℕ) (hk : 0 < k) :
      ∑ d ∈ k.divisors, F d = ∏ p ∈ k.primeFactors, u p := by
    induction k using Nat.recOnPosPrimePosCoprime with
    | zero => omega
    | one => simp [hm.map_one]
    | prime_pow p e hp' he =>
      rw [Nat.sum_divisors_prime_pow hp',Nat.primeFactors_prime_pow he.ne' hp',prod_singleton,
        ← hp p hp']
      have hs : ∑ d ∈ range 2, F (p^d) = ∑ d ∈ range (e+1), F (p^d) := by
        apply sum_subset (range_mono (by omega))
        intro i hi h2
        have hi2 : 2 ≤ i := le_of_not_gt (mt mem_range.mpr h2)
        rw [hF,moebius_apply_prime_pow hp' (by omega),if_neg (by omega)]
        simp
      rw [← hs]
      simp [sum_range_succ,hm.map_one]
    | coprime a b ha hb hc ia ib =>
      have h := (isMultiplicative_zeta.natCast.mul hm).map_mul_of_coprime hc
      simp only [coe_zeta_mul_apply] at h
      rw [h,ia (by omega),ib (by omega),Nat.primeFactors_mul (by omega) (by omega),
        prod_union hc.disjoint_primeFactors]
  have h := (sum_eq_iff_sum_mul_moebius_eq (f := ⇑F)
    (g := fun k => ∏ p ∈ k.primeFactors, u p)).mp he n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun a b => (μ a : ℝ) * ∏ p ∈ b.primeFactors, u p)] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379142
-- Credit: @kumagi (finite hyperbola summation and harmonic estimates)
lemma triangle (t : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ Icc 1 t, ∑ e ∈ Icc 1 (t/d), g d e) =
      ∑ n ∈ Icc 1 t, ∑ d ∈ n.divisors, g d (n/d) := by
  rw [sum_sigma' (f := g), sum_sigma' (f := fun n d => g d (n/d))]
  apply sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩)
  · rintro ⟨d,e⟩ hz
    obtain ⟨hd,he⟩ := mem_sigma.mp hz
    obtain ⟨hd,_⟩ := mem_Icc.mp hd
    obtain ⟨he,h⟩ := mem_Icc.mp he
    have hp := Nat.mul_pos hd he
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨hp,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp h⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hp.ne'⟩⟩
  · rintro ⟨d,e⟩ hx ⟨a,b⟩ _ he
    change (⟨d*e,d⟩ : Σ _ : ℕ, ℕ) = ⟨a*b,a⟩ at he
    have hd := (mem_Icc.mp (mem_sigma.mp hx).1).1
    have hda : d = a := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    subst a
    have heb := Nat.eq_of_mul_eq_mul_left hd (congrArg Sigma.fst he)
    rw [heb]
  · rintro ⟨n,d⟩ hx
    obtain ⟨hn,hd⟩ := mem_sigma.mp hx
    obtain ⟨_,hnt⟩ := mem_Icc.mp hn
    have hdp := Nat.pos_of_mem_divisors hd
    have hdn := Nat.divisor_le hd
    have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    refine ⟨⟨d,n/d⟩, mem_sigma.mpr ⟨mem_Icc.mpr ⟨hdp,hdn.trans hnt⟩,
      mem_Icc.mpr ⟨Nat.div_pos hdn hdp,Nat.div_le_div_right hnt⟩⟩,?_⟩
    change (⟨d*(n/d),d⟩ : Σ _ : ℕ, ℕ) = ⟨n,d⟩
    rw [he]
  · rintro ⟨d,e⟩ hx
    have hd : 0 < d := (mem_Icc.mp (mem_sigma.mp hx).1).1
    change g d e = g d (d*e/d)
    rw [Nat.mul_div_cancel_left _ hd]

lemma mu_sum (n : ℕ) : ∑ r ∈ n.divisors, (μ r : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun g : ArithmeticFunction ℤ => g n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply,one_apply] at h
  exact_mod_cast h


/-!
## Elementary logarithmic moments

Let W(a,j,N,t) be the sum of a(d) times (t − log d)^j up to N.
The finite convolution with μ(d)/d acts on both N and t.
We will use it with log N ≤ t < log(N+1).
-/

private def w (d : ℕ) := (μ d : ℝ) / d
private def h (d : ℕ) := (1:ℝ) / d
private def W (a : ℕ → ℝ) (j N : ℕ) (t : ℝ) :=
  ∑ d ∈ Icc 1 N, a d * (t - Real.log d)^j

private def cv (N : ℕ) (t : ℝ) (F : ℕ → ℝ → ℝ) :=
  ∑ d ∈ Icc 1 N, w d * F (N/d) (t - Real.log d)

private lemma swap (N : ℕ) (t : ℝ) (a c : ℕ → ℝ) (j : ℕ) :
    (∑ d ∈ Icc 1 N, a d * W c j (N/d) (t - Real.log d)) =
      ∑ n ∈ Icc 1 N, (∑ d ∈ n.divisors, a d * c (n/d)) * (t - Real.log n)^j := by
  unfold W
  simp_rw [mul_sum]
  rw [triangle N (fun d e => a d * (c e * (t - Real.log d - Real.log e)^j))]
  apply sum_congr rfl
  intro n hn
  rw [sum_mul]
  apply sum_congr rfl
  intro d hd
  have hd0 := Nat.pos_of_mem_divisors hd
  have hnd := Nat.div_pos (Nat.divisor_le hd) hd0
  rw [sub_sub,← Real.log_mul (by positivity) (by positivity),
    ← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,mul_assoc]

private lemma commute (N : ℕ) (t : ℝ) (a : ℕ → ℝ) (j : ℕ) :
    cv N t (W a j) = ∑ n ∈ Icc 1 N, a n * W w j (N/n) (t - Real.log n) := by
  rw [cv,swap,swap]
  apply sum_congr rfl
  intro n _
  congr 1
  rw [← Nat.sum_div_divisors]
  apply sum_congr rfl
  intro d hd
  rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (Nat.mem_divisors.mp hd).2,mul_comm]

private lemma invert (N : ℕ) (t : ℝ) (j : ℕ) (hN : 0 < N) : cv N t (W h j) = t^j := by
  rw [cv,swap]
  have he (n : ℕ) : ∑ d ∈ n.divisors, w d * h (n/d) =
      (if n = 1 then 1 else 0) / (n:ℝ) := by
    rw [← mu_sum,sum_div]
    apply sum_congr rfl
    intro d hd
    rw [w,h,div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,mul_one]
  simp_rw [he]
  rw [sum_eq_single_of_mem 1 (mem_Icc.mpr ⟨le_rfl,hN⟩)]
  · simp
  · intro d _ hd
    simp [hd]

private lemma w_le (d : ℕ) : |w d| ≤ 1 / (d:ℝ) := by
  rw [w,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (abs_moebius_le_one (n := d))) (by positivity)

private lemma zero_bound (N : ℕ) (t : ℝ) (hN : 0 < N) : |W w 0 N t| ≤ 2 := by
  have he : ∑ d ∈ Icc 1 N, (μ d : ℝ) * ((N/d:ℕ):ℝ) = 1 := by
    have e (d : ℕ) : (μ d : ℝ) * ((N/d:ℕ):ℝ) = ∑ _ ∈ Icc 1 (N/d), (μ d:ℝ) := by
      simp [mul_comm]
    simp_rw [e]
    rw [triangle N (fun d _ => (μ d:ℝ))]
    simp_rw [mu_sum]
    simp [hN.ne']
  have h : |W w 0 N t * N - 1| ≤ N := by
    rw [W,sum_mul,← he,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ ∈ Icc 1 N, (1:ℝ) := by
        apply sum_le_sum
        intro d hd
        have hd0 := (mem_Icc.mp hd).1
        rw [pow_zero,mul_one,w,div_mul_eq_mul_div, mul_div_assoc,← mul_sub,abs_mul]
        apply mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n := d))) (abs_nonneg _)
        have hd' : (0:ℝ) < d := by exact_mod_cast hd0
        rw [abs_of_nonneg (sub_nonneg.mpr ((le_div_iff₀ hd').mpr
          (by exact_mod_cast Nat.div_mul_le_self N d))),sub_le_iff_le_add,div_le_iff₀ hd']
        rw [add_comm]
        exact_mod_cast (Nat.lt_mul_div_succ N hd0).le.trans_eq (mul_comm _ _)
      _ = _ := by simp
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
  have h₂ : |W w 0 N t * (N:ℝ)| ≤ 2*N := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp h]
  rwa [abs_mul,Nat.abs_cast] at h₂

private def Shell (N : ℕ) (t : ℝ) : Prop :=
  0 < N ∧ Real.log N ≤ t ∧ t < Real.log (N+1:ℕ)

private lemma Shell.nonneg {N : ℕ} {t : ℝ} (h : Shell N t) : 0 ≤ t :=
  (Real.log_natCast_nonneg _).trans h.2.1

private lemma Shell.div {N d : ℕ} {t : ℝ} (h : Shell N t) (hd : d ∈ Icc 1 N) :
    Shell (N/d) (t - Real.log d) := by
  obtain ⟨hd0,hdN⟩ := mem_Icc.mp hd
  have hp := Nat.div_pos hdN hd0
  refine ⟨hp,?_,?_⟩
  · rw [le_sub_iff_add_le,← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
    exact (Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.div_mul_le_self N d : (↑(N/d*d) : ℝ) ≤ N)).trans h.2.1
  · rw [sub_lt_iff_lt_add,← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
    apply h.2.2.trans_le (Real.log_le_log (by positivity) _)
    exact_mod_cast (show N+1 ≤ (N/d+1)*d by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hd0)

private def step (n : ℕ) := Real.log (n+1:ℕ) - Real.log n
private def delta (n : ℕ) := h n - step n
private def gap (n : ℕ) := (1:ℝ) / n - 1 / (n+1:ℕ)

private lemma step_bounds {n : ℕ} (hn : 0 < n) :
    1 / ((n:ℝ)+1) ≤ step n ∧ step n ≤ 1 / (n:ℝ) := by
  have hn' : (0:ℝ) < n := by positivity
  rw [step,Nat.cast_add,Nat.cast_one,← Real.log_div (by positivity) hn'.ne']
  constructor
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    exact le_of_eq (by field_simp; ring)
  · apply (Real.log_le_sub_one_of_pos (by positivity)).trans_eq
    field_simp
    ring

private lemma step_le_one {n : ℕ} (hn : 0 < n) : step n ≤ 1 :=
  (step_bounds hn).2.trans (one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast hn : (1:ℝ) ≤ n) |>.trans_eq (one_div_one))

private lemma norm_delta {n : ℕ} (hn : 0 < n) : |delta n| ≤ 1 * gap n := by
  obtain ⟨h₁,h₂⟩ := step_bounds hn
  rw [delta,h,gap,one_mul,abs_of_nonneg (sub_nonneg.mpr h₂),Nat.cast_add,Nat.cast_one]
  exact sub_le_sub_left h₁ _

private lemma norm_step_sq {n : ℕ} (hn : 0 < n) : |step n ^ 2| ≤ 2 * gap n := by
  obtain ⟨h₁,h₂⟩ := step_bounds hn
  have h₀ : 0 ≤ step n := le_trans (by positivity) h₁
  rw [abs_of_nonneg (sq_nonneg _),gap,Nat.cast_add,Nat.cast_one]
  apply (pow_le_pow_left₀ h₀ h₂ 2).trans
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  field_simp
  linarith

private lemma norm_step_cube {n : ℕ} (hn : 0 < n) : |step n ^ 3| ≤ 2 * gap n := by
  have h₀ : 0 ≤ step n := le_trans (by positivity) (step_bounds hn).1
  rw [pow_succ,abs_mul,abs_of_nonneg h₀]
  exact (mul_le_of_le_one_right (abs_nonneg _) (step_le_one hn)).trans (norm_step_sq hn)

private lemma telescope (F : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, (F d - F (d+1)) = F 1 - F (N+1) := by
  rw [← Ico_add_one_right_eq_Icc,← neg_sub (F (N+1)),← sum_Ico_sub F (show 1 ≤ N+1 by omega),← sum_neg_distrib]
  simp

private lemma gap_sum (N : ℕ) : ∑ d ∈ Icc 1 N, gap d ≤ 1 := by
  unfold gap
  rw [telescope (fun d => 1 / (d:ℝ)),Nat.cast_one,one_div_one]
  exact sub_le_self _ (by positivity)

private def edge (j N : ℕ) (t : ℝ) := (t-Real.log (N+1:ℕ))^j

private lemma edge_bound {N : ℕ} {t : ℝ} (hs : Shell N t) (j : ℕ) (hj : 1 ≤ j) :
    |cv N t (edge j)| ≤ 2 := by
  unfold cv
  have hN := hs.1
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ Icc 1 N, (2:ℝ) / N := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hk,hl,hr⟩ := hs.div hd
      let k := N/d
      have hh : |t - Real.log d - Real.log (k+1:ℕ)| ≤ step k := by
        rw [abs_of_neg (sub_neg.mpr hr),step]
        linarith
      have hd0 := (mem_Icc.mp hd).1
      have hN' : N ≤ 2*k*d := by
        have hN'' : N < (k+1)*d := by rw [mul_comm]; exact Nat.lt_mul_div_succ _ hd0
        exact hN''.le.trans (Nat.mul_le_mul_right d (by dsimp [k]; omega))
      rw [abs_mul,edge,abs_pow]
      have hstep := step_bounds hk
      have hk1 := step_le_one hk
      apply (mul_le_mul (w_le d) ((pow_le_of_le_one (abs_nonneg _) (hh.trans hk1) (show j ≠ 0 by omega)).trans
        (hh.trans hstep.2)) (by positivity) (by positivity)).trans
      rw [div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [one_mul,one_mul,mul_comm (d:ℝ),← mul_assoc]
      exact_mod_cast hN'
    _ = _ := by
      rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
      field_simp

private def r₂ (n : ℕ) := step n ^ 2
private def r₃ (n : ℕ) := step n ^ 3

private lemma moment0 (N : ℕ) (t : ℝ) :
    W h 0 N t = (t^1 - edge 1 N t) + W delta 0 N t := by
  have he := telescope (fun d => (t - Real.log d)^1) N
  simp only [Nat.cast_one,Real.log_one,sub_zero] at he
  rw [edge,← he,W,W,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [delta,step]
  ring

private lemma moment1 (N : ℕ) (t : ℝ) :
    W h 1 N t = (t^2 - edge 2 N t) / 2 + W delta 1 N t + W r₂ 0 N t / 2 := by
  have he := telescope (fun d => (t - Real.log d)^2) N
  simp only [Nat.cast_one,Real.log_one,sub_zero] at he
  rw [edge,← he,W,W,W,sum_div,sum_div,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  simp only [delta,r₂,step]
  ring

private lemma moment2 (N : ℕ) (t : ℝ) :
    W h 2 N t = (t^3 - edge 3 N t) / 3 + W delta 2 N t + W r₂ 1 N t - W r₃ 0 N t / 3 := by
  have he := telescope (fun d => (t - Real.log d)^3) N
  simp only [Nat.cast_one,Real.log_one,sub_zero] at he
  rw [edge,← he,W,W,W,W,sum_div,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  simp only [delta,r₂,r₃,step]
  ring

private lemma recurrence1 (N : ℕ) (t : ℝ) (hN : 0 < N) :
    1 = W w 1 N t - cv N t (edge 1) + cv N t (W delta 0) := by
  have he := invert N t 0 hN
  rw [pow_zero] at he
  rw [← he]
  unfold cv
  simp_rw [moment0,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rfl

private lemma recurrence2 (N : ℕ) (t : ℝ) (hN : 0 < N) :
    t = (W w 2 N t - cv N t (edge 2))/2 + cv N t (W delta 1) + cv N t (W r₂ 0)/2 := by
  have he := invert N t 1 hN
  rw [pow_one] at he
  calc
    _ = cv N t (W h 1) := he.symm
    _ = _ := by
      unfold cv
      simp_rw [moment1,mul_add,← mul_div_assoc,mul_sub,sum_add_distrib,← sum_div,sum_sub_distrib]
      rfl

private lemma recurrence3 (N : ℕ) (t : ℝ) (hN : 0 < N) :
    t^2 = (W w 3 N t - cv N t (edge 3))/3 + cv N t (W delta 2) +
      cv N t (W r₂ 1) - cv N t (W r₃ 0)/3 := by
  rw [← invert N t 2 hN]
  unfold cv
  simp only [moment2,mul_add,mul_sub,← mul_div_assoc,sum_add_distrib,
    ← sum_div,sum_sub_distrib]
  rfl

private lemma propagate {N : ℕ} {t : ℝ} (hs : Shell N t) {a : ℕ → ℝ} {M K : ℝ}
    (j : ℕ) (hM : 0 ≤ M) (hK : 0 ≤ K) (ha : ∀ {d : ℕ}, 0 < d → |a d| ≤ M * gap d)
    (hj : ∀ (D : ℕ) (s : ℝ), Shell D s → s ≤ t → |W w j D s| ≤ K) :
    |cv N t (W a j)| ≤ M * K := by
  rw [commute]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ Icc 1 N, M * gap d * K := by
      apply sum_le_sum
      intro d hd
      rw [abs_mul]
      exact mul_le_mul (ha (mem_Icc.mp hd).1)
        (hj _ _ (hs.div hd) (sub_le_self _ (Real.log_natCast_nonneg _)))
        (abs_nonneg _) ((abs_nonneg _).trans (ha (mem_Icc.mp hd).1))
    _ ≤ _ := by
      rw [← sum_mul,← mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM (gap_sum _)) hK

private lemma first_bound {N : ℕ} {t : ℝ} (hs : Shell N t) : |W w 1 N t| ≤ 5 := by
  have he := edge_bound hs 1 le_rfl
  have hδ := propagate hs 0 (by norm_num) (by norm_num : (0:ℝ) ≤ 2) norm_delta
    (fun _ _ h _ => zero_bound _ _ h.1)
  rw [abs_le]
  constructor <;> linarith [recurrence1 N t hs.1,abs_le.mp he,abs_le.mp hδ]

private lemma second_bound {N : ℕ} {t : ℝ} (hs : Shell N t) : |W w 2 N t| ≤ 2*t+20 := by
  have he := edge_bound hs 2 (by decide)
  have hδ := propagate hs 1 (by norm_num) (by norm_num : (0:ℝ) ≤ 5) norm_delta
    (fun _ _ h _ => first_bound h)
  have hr := propagate hs (a := r₂) 0 (by norm_num) (by norm_num : (0:ℝ) ≤ 2) norm_step_sq
    (fun _ _ h _ => zero_bound _ _ h.1)
  rw [abs_le]
  constructor <;> linarith [hs.nonneg,recurrence2 N t hs.1,abs_le.mp he,abs_le.mp hδ,abs_le.mp hr]

private lemma cubic_bound {N : ℕ} {t : ℝ} (hs : Shell N t) :
    |W w 3 N t - 3*t^2| ≤ 6*t+96 := by
  have he := edge_bound hs 3 (by decide)
  have ht := hs.nonneg
  have hδ := propagate hs 2 (by norm_num) (by positivity : 0 ≤ 2*t+20) norm_delta
    (fun _ _ h hle => (second_bound h).trans (by linarith))
  have hr := propagate hs (a := r₂) 1 (by norm_num) (by norm_num : (0:ℝ) ≤ 5) norm_step_sq
    (fun _ _ h _ => first_bound h)
  have hr' := propagate hs (a := r₃) 0 (by norm_num) (by norm_num : (0:ℝ) ≤ 2) norm_step_cube
    (fun _ _ h _ => zero_bound _ _ h.1)
  rw [abs_le]
  constructor <;> linarith [recurrence3 N t hs.1,abs_le.mp he,abs_le.mp hδ,abs_le.mp hr,
    abs_le.mp hr']

private def A (N : ℕ) (t : ℝ) :=
  ∑ d ∈ (Icc 1 N).filter Odd, (μ d : ℝ) / d.totient * (max (t - Real.log d) 0)^3

private def truncated (N : ℕ) (t : ℝ) (d : ℕ) :=
  if d ∈ Icc 1 N then W w 3 (N/d) (t - Real.log d) else 0

private lemma convolution {N : ℕ} {t : ℝ} (hs : Shell N t) :
    ∑ d ∈ Icc 1 N, b d * truncated N t d = A N t := by
  have he (n : ℕ) (hn : 0 < n) :
      ∑ d ∈ n.divisors, b d * w (n/d) =
        if Odd n then (μ n : ℝ) / n.totient else 0 := by
    have hu := factor u (fun _ => rfl) n hn
    calc
      _ = (∑ d ∈ n.divisors, (μ (n/d) : ℝ) * ∏ p ∈ d.primeFactors, u p) / n := by
        rw [sum_div]
        apply sum_congr rfl
        intro d hd
        rw [b,coeff,w,div_mul_div_comm,← Nat.cast_mul,Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1,
          mul_comm]
      _ = _ := by
        simp only [hu,Nat.coprime_two_right]
        split_ifs
        · field_simp
        · simp
  have hh (d : ℕ) (hd : d ∈ Icc 1 N) :
      b d * truncated N t d = b d * W w 3 (N/d) (t - Real.log d) := by
    rw [truncated,if_pos hd]
  rw [sum_congr rfl hh,swap,A,sum_filter]
  apply sum_congr rfl
  intro d hd
  rw [he d (mem_Icc.mp hd).1,max_eq_left (hs.div hd).nonneg]
  split_ifs <;> simp

private lemma truncation_error {N : ℕ} {t : ℝ} (hs : Shell N t) (ht : 1 ≤ t) (d : ℕ) :
    |b d * (truncated N t d - 3*t^2)| ≤ 102 * t * major d := by
  rcases Nat.eq_zero_or_pos d with rfl|hd
  · simp [major,b,coeff]
  rw [abs_mul,major,← mul_assoc,mul_comm (102 * t * _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hl := Real.log_natCast_nonneg d
  unfold truncated
  split_ifs with h
  · have hs' := hs.div h
    have h₀ := hs'.nonneg
    have he := cubic_bound hs'
    rw [abs_le]
    constructor <;> nlinarith [abs_le.mp he]
  · have hlt : N+1 ≤ d := by simp only [mem_Icc] at h; omega
    have hlog := hs.2.2.trans_le (Real.log_le_log (by positivity) (by exact_mod_cast hlt :
      (↑(N+1:ℕ):ℝ) ≤ d))
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 3*t^2)]
    nlinarith

private lemma estimate {N : ℕ} {t : ℝ} (hs : Shell N t) (ht : 1 ≤ t) :
    |A N t - 3 * (∑' d, b d) * t^2| ≤ (102 * ∑' d, major d) * t := by
  let F (d : ℕ) := b d * truncated N t d
  have hz (d : ℕ) (hd : d ∉ Icc 1 N) : F d = 0 := by simp only [F,truncated,if_neg hd,mul_zero]
  have hF : HasSum F (∑ d ∈ Icc 1 N, F d) := hasSum_sum_of_ne_finset_zero hz
  have hm := major_sum.mul_left (102*t)
  have hb := b_sum.hasSum.mul_right (3*t^2)
  have he := hF.sub hb
  dsimp only [F] at he
  rw [convolution hs] at he
  rw [show 3 * (∑' d, b d) * t^2 = (∑' d, b d) * (3*t^2) by ring,← he.tsum_eq]
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm he.summable.norm).trans
  apply (he.summable.norm.tsum_le_tsum _ hm).trans_eq
  · rw [tsum_mul_left]
    ring
  · intro d
    rw [Real.norm_eq_abs]
    rw [← mul_sub]
    exact truncation_error hs ht d

theorem done : OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H1_R1.H1 := by
  refine ⟨∑' d, b d, 102 * ∑' d, major d, b_lower,
    mul_nonneg (by norm_num) (tsum_nonneg major_nonneg), ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  apply estimate _ ht
  have h1 : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by linarith)
  have hN := Nat.floor_pos.mpr h1
  refine ⟨hN,(Real.log_le_iff_le_exp (by positivity)).mpr (Nat.floor_le (Real.exp_pos _).le),?_⟩
  exact (Real.lt_log_iff_exp_lt (by positivity)).mpr (by simpa using Nat.lt_floor_add_one (Real.exp t))

end
end CubicMobius

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R3_H1_R1.H1 := by
  exact CubicMobius.done
