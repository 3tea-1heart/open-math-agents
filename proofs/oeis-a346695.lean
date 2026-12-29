import OMAStatements.S_oeis_a346695
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

-- Exact density-zero proof for OEIS A346695.
-- Statement: @Alienchisel, PR22455. Original Mertens argument in PR25517.
-- Complete source and earlier-note credits accompany the pull request.


namespace D7Mertens
open Finset Real Filter
open scoped Topology BigOperators

noncomputable def rpowHom (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-s)
  map_one' := by simp
  map_mul' n m := by
    push_cast
    exact mul_rpow (Nat.cast_nonneg n) (Nat.cast_nonneg m)

lemma prime_rpow_small {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    ‖rpowHom s p‖ < 1 := by
  change ‖(p:ℝ)^(-s)‖ < 1
  rw [norm_of_nonneg (rpow_nonneg (Nat.cast_nonneg p) _)]
  exact rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

noncomputable def geom (s : ℝ) (n : ℕ) : ℝ :=
  ∏ p ∈ n.primesLE, (1-(p:ℝ)^(-s))⁻¹

lemma geom_hasSum {s : ℝ} (hs : 0 < s) (n : ℕ) :
    HasSum (fun k : Nat.factoredNumbers n.primesLE => (k.val:ℝ)^(-s)) (geom s n) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=rpowHom s) (fun {_} hp => prime_rpow_small hs hp) n.primesLE).2
  have hf : n.primesLE.filter Nat.Prime=n.primesLE :=
    filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)
  rw [hf] at h
  exact h

lemma rpow_lt_one {s : ℝ} (hs : 0 < s) {p : ℕ} (hp : p.Prime) :
    (p:ℝ)^(-s) < 1 := by
  exact (le_abs_self _).trans_lt (prime_rpow_small hs hp)

lemma geom_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < geom s n := by
  apply prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (rpow_lt_one hs (Nat.mem_primesLE.mp hp).2))

lemma log_geom {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.log (geom s n) = ∑ p ∈ n.primesLE,Real.log (1-(p:ℝ)^(-s))⁻¹ := by
  exact log_prod (fun p hp => inv_ne_zero (ne_of_gt
    (sub_pos.mpr (rpow_lt_one hs (Nat.mem_primesLE.mp hp).2))))

lemma sum_rpow_le_log_geom {s : ℝ} (hs : 0 < s) (n : ℕ) :
    (∑ p ∈ n.primesLE,(p:ℝ)^(-s)) ≤ Real.log (geom s n) := by
  rw [log_geom hs]
  apply sum_le_sum
  intro p hp
  have h := one_sub_inv_le_log_of_pos (inv_pos.mpr
    (sub_pos.mpr (rpow_lt_one hs (Nat.mem_primesLE.mp hp).2)))
  simpa only [inv_inv,sub_sub_cancel] using h

lemma geom_le_zeta {s : ℝ} (hs : 1 < s) (n : ℕ) :
    geom s n ≤ ∑' k : ℕ, 1/(k:ℝ)^s := by
  have hsum : Summable (fun k : ℕ => (k:ℝ)^(-s)) := summable_nat_rpow.mpr (by linarith)
  rw [← (geom_hasSum (by linarith : 0 < s) n).tsum_eq]
  simpa only [rpow_neg (Nat.cast_nonneg _),one_div] using
    Summable.tsum_subtype_le (fun k : ℕ => (k:ℝ)^(-s))
      (Nat.factoredNumbers n.primesLE) (fun k => rpow_nonneg (Nat.cast_nonneg k) _) hsum

lemma prime_error_le_one (n : ℕ) :
    (∑ p ∈ n.primesLE, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹)) ≤ 1 := by
  by_cases hn : n=0
  · simp [hn]
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hsub : n.primesLE ⊆ Icc 2 n := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩
  calc
    _ ≤ ∑ p ∈ Icc 2 n, (((p:ℝ)-1)⁻¹ - (p:ℝ)⁻¹) := by
      apply sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      have hp' : (2:ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
      apply sub_nonneg.mpr
      have ha : (0:ℝ) < (p:ℝ)-1 := by linarith
      have hb : (p:ℝ)-1 ≤ p := by linarith
      simpa only [one_div] using one_div_le_one_div_of_le ha hb
    _ = 1-(n:ℝ)⁻¹ := by
      rw [← Ico_add_one_right_eq_Icc,
        ← sum_Ico_add' (fun p : ℕ => ((p:ℝ)-1)⁻¹-(p:ℝ)⁻¹) 1 n 1]
      simpa [Nat.cast_add,sub_eq_add_neg,add_comm]
        using (sum_Ico_sub (f:=fun p : ℕ => -(p:ℝ)⁻¹) hn')
    _ ≤ 1 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma reciprocal_gap {s p : ℝ} (hp : 0 < p) :
    p⁻¹-p^(-s) ≤ (s-1)*Real.log p/p := by
  have he : p^(-s)=p⁻¹*exp (-(s-1)*Real.log p) := by
    rw [rpow_def_of_pos hp,show Real.log p * -s = -Real.log p + (-(s-1)*Real.log p) by ring,
      exp_add,exp_neg,exp_log hp]
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(s-1)*Real.log p)) (inv_nonneg.mpr hp.le)
  rw [he]
  simp only [div_eq_mul_inv] at h ⊢
  nlinarith


-- Shift the exponent by 1/(10 log n). A loss of 10/9 in the prime
-- sum still gives a moment exponent 10/21 strictly less than 1/2.
lemma upper : ∀ᶠ n : ℕ in atTop, (∑ p ∈ n.primesLE, (p:ℝ)⁻¹) ≤
    (10/9)*(Real.log 20 + Real.log (Real.log n)) := by
  have hlog : Tendsto (fun n : ℕ => 10 * Real.log (n:ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
  have hs : Tendsto (fun n : ℕ => 1+(10*Real.log (n:ℝ))⁻¹) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).add hlog.inv_tendsto_atTop,?_⟩
    filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    exact lt_add_of_pos_right _ (inv_pos.mpr hn)
  have hb := (tendsto_order.mp (tendsto_sub_mul_tsum_nat_rpow.comp hs)).2 2 (by norm_num)
  filter_upwards [hb,hlog.eventually_gt_atTop 0] with n hb hn
  let s : ℝ := 1+(10*Real.log (n:ℝ))⁻¹
  have hln : 0 < Real.log (n:ℝ) := by linarith
  have hs1 : 1 < s := lt_add_of_pos_right _ (inv_pos.mpr hn)
  have hz : (∑' k : ℕ,1/(k:ℝ)^s) ≤ 20*Real.log n := by
    change (s-1)*(∑' k : ℕ,1/(k:ℝ)^s) < 2 at hb
    dsimp [s] at hb
    rw [add_sub_cancel_left,inv_mul_eq_div] at hb
    linarith [(div_lt_iff₀ hn).mp hb]
  have small : (9/10)*(∑ p ∈ n.primesLE,(p:ℝ)⁻¹) ≤ ∑ p ∈ n.primesLE,(p:ℝ)^(-s) := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    have ph : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have t : (s-1)*Real.log p ≤ 1/10 := by
      dsimp [s]
      rw [add_sub_cancel_left,inv_mul_le_iff₀ hn]
      linarith [log_le_log ph (show (p:ℝ) ≤ n by exact_mod_cast hle)]
    have a := reciprocal_gap (s:=s) ph
    have b := div_le_div_of_nonneg_right t ph.le
    rw [div_eq_mul_inv _ (p:ℝ)] at a
    simp only [div_eq_mul_inv] at b
    linarith
  have sr := sum_rpow_le_log_geom (by linarith : 0<s) n
  have l := log_le_log (geom_pos (by linarith : 0<s) n) ((geom_le_zeta hs1 n).trans hz)
  rw [log_mul (by norm_num : (20:ℝ)≠0) hln.ne'] at l
  linarith

end D7Mertens


namespace D7Density
open Finset Real Filter ArithmeticFunction
open scoped Topology BigOperators ArithmeticFunction.zeta

noncomputable def weight : ArithmeticFunction ℝ where
  toFun n := if n = 0 then 0 else (10/7 : ℝ) ^ cardFactors n
  map_zero' := by simp

lemma weight_apply {n : ℕ} (hn : n ≠ 0) :
    weight n = (10/7 : ℝ) ^ cardFactors n := by simp [weight, hn]

lemma weight_mult : weight.IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [weight], ?_⟩
  intro m n hm hn _
  simp [weight_apply, hm, hn, mul_ne_zero hm hn, cardFactors_mul hm hn, pow_add]

lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [weight_apply hn]
    positivity

lemma weight_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    weight (p ^ k) = (10/7 : ℝ) ^ k := by
  rw [weight_apply (pow_ne_zero k hp.ne_zero), cardFactors_apply_prime_pow hp]

noncomputable def coeff : ArithmeticFunction ℝ :=
  (prodPrimeFactors (fun _ => (3/10 : ℝ))).pmul weight

lemma coeff_mult : coeff.IsMultiplicative :=
  (IsMultiplicative.prodPrimeFactors _).pmul weight_mult

lemma coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [coeff, pmul_apply, prodPrimeFactors_apply hn]
    exact mul_nonneg (prod_nonneg fun _ _ => by norm_num) (weight_nonneg n)

lemma coeff_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff (p ^ (k + 1)) = (3/7 : ℝ) * (10/7 : ℝ) ^ k := by
  rw [coeff, pmul_apply, prodPrimeFactors_apply (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp, prod_singleton,
    weight_prime_pow hp, pow_succ]
  ring

lemma coeff_divisor_sum (n : ℕ) : (∑ d ∈ n.divisors, coeff d) = weight n := by
  have heq : (ζ : ArithmeticFunction ℝ) * coeff = weight := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers
      ((ζ : ArithmeticFunction ℝ) * coeff)
      (isMultiplicative_zeta.natCast.mul coeff_mult) weight weight_mult).mpr
    intro p k hp
    rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, weight_prime_pow hp]
    induction k with
    | zero => simp [coeff_mult.map_one]
    | succ k ih =>
      rw [sum_range_succ, coeff_prime_pow hp, ih, pow_succ]
      ring
  simpa only [coe_zeta_mul_apply] using congrArg (fun f : ArithmeticFunction ℝ => f n) heq

lemma divisor_card_le_weight_sq (n : ℕ) : (n.divisors.card : ℝ) ≤ weight n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp [weight_mult.map_one]
  | prime_pow p k hp hk =>
    rw [← sigma_zero_apply, sigma_zero_apply_prime_pow hp, weight_prime_pow hp]
    have he : ∀ k : ℕ, (k + 1 : ℝ) ≤ ((10/7 : ℝ) ^ k) ^ 2 := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        rw [pow_succ (10/7 : ℝ) k, mul_pow]
        push_cast
        nlinarith
    exact_mod_cast he k
  | coprime m n hm hn hmn ih ih' =>
    rw [hmn.card_divisors_mul, Nat.cast_mul, weight_mult.map_mul_of_coprime hmn, mul_pow]
    exact mul_le_mul ih ih' (Nat.cast_nonneg _) (sq_nonneg _)


lemma mean (N : ℕ) : (∑ n ∈ Icc 1 N, weight n) ≤ (N:ℝ) * ∑ d ∈ Icc 1 N, coeff d / d := by
  have h := sum_Ioc_mul_zeta_eq_sum coeff N
  rw [show Ioc 0 N = Icc 1 N by ext; simp <;> omega] at h
  have e (n : ℕ) : (coeff*ζ) n = weight n := by rw [coe_mul_zeta_apply,coeff_divisor_sum]
  simp only [e] at h
  rw [h,mul_sum]
  refine sum_le_sum fun d _ => ?_
  exact (mul_le_mul_of_nonneg_left Nat.cast_div_le (coeff_nonneg d)).trans_eq (by ring)

noncomputable def localFactor (p : ℕ) : ℝ := 1 + (3/7 : ℝ) / ((p : ℝ) - 10/7)

lemma coeff_over_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    coeff (p ^ (k+1)) / ((p ^ (k+1) : ℕ) : ℝ) =
      (3 / (7 * (p : ℝ))) * ((10/7 : ℝ) / p) ^ k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [coeff_prime_pow hp, Nat.cast_pow,
    div_pow (10/7 : ℝ) (p : ℝ) k, pow_succ (p : ℝ) k]
  field_simp [hp0, pow_ne_zero k hp0]
  <;> ring

lemma local_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun k : ℕ => coeff (p ^ k) / ((p ^ k : ℕ) : ℝ)) (localFactor p) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 ≤ (10/7 : ℝ) / p := by positivity
  have hr1 : (10/7 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by linarith)
  have hg : HasSum (fun k : ℕ => ((10/7 : ℝ)/p)^k) (1-(10/7 : ℝ)/p)⁻¹ :=
    hasSum_geometric_of_norm_lt_one (ξ := (10/7 : ℝ) / p)
      (by simpa only [Real.norm_of_nonneg hr0] using hr1)
  have ht : HasSum (fun k : ℕ => coeff (p ^ (k+1)) / ((p ^ (k+1) : ℕ) : ℝ))
      ((3 / (7 * (p : ℝ))) * (1 - (10/7 : ℝ)/p)⁻¹) := by
    simp_rw [coeff_over_prime_pow hp]
    exact hg.mul_left (3 / (7 * (p : ℝ)))
  have hs := HasSum.zero_add (f := fun k : ℕ => coeff (p ^ k) / ((p ^ k : ℕ) : ℝ)) ht
  convert hs using 1
  simp only [pow_zero, Nat.cast_one, coeff_mult.map_one, div_one]
  dsimp [localFactor]
  have hpa : (p : ℝ) - 10/7 ≠ 0 := by linarith
  field_simp
  <;> ring

lemma smooth_coeff_series (N : ℕ) :
    HasSum (fun d : Nat.factoredNumbers N.primesLE => coeff d / (d : ℝ))
      (∏ p ∈ N.primesLE, localFactor p) := by
  have h1 : coeff 1 / ((1 : ℕ) : ℝ) = 1 := by simp [coeff_mult.map_one]
  have hm : ∀ {m n : ℕ}, m.Coprime n →
      coeff (m*n) / ((m*n : ℕ) : ℝ) = (coeff m / m) * (coeff n / n) := by
    intro m n hmn
    rw [coeff_mult.map_mul_of_coprime hmn, Nat.cast_mul, div_mul_div_comm]
  have hsum : ∀ {p : ℕ}, p.Prime →
      Summable (fun k : ℕ => ‖coeff (p^k) / ((p^k : ℕ) : ℝ)‖) := by
    intro p hp
    simpa only [Real.norm_of_nonneg (div_nonneg (coeff_nonneg _) (Nat.cast_nonneg _))]
      using (local_series hp).summable
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    (f := fun d : ℕ => coeff d / (d : ℝ)) h1 hm hsum N.primesLE).2
  have hf : N.primesLE.filter Nat.Prime = N.primesLE :=
    filter_eq_self.mpr (fun p hp => (Nat.mem_primesLE.mp hp).2)
  rw [hf] at hs
  have he : (∏ p ∈ N.primesLE, ∑' k : ℕ, coeff (p^k) / ((p^k : ℕ) : ℝ)) =
      ∏ p ∈ N.primesLE, localFactor p := by
    apply prod_congr rfl
    intro p hp
    exact (local_series (Nat.mem_primesLE.mp hp).2).tsum_eq
  rwa [he] at hs

lemma coeff_prefix_le_product (N : ℕ) :
    (∑ d ∈ Icc 1 N, coeff d / d) ≤ ∏ p ∈ N.primesLE, localFactor p := by
  have hs := (hasSum_subtype_iff_indicator
    (f := fun d : ℕ => coeff d / d) (s := Nat.factoredNumbers N.primesLE)).mp
      (smooth_coeff_series N)
  have hm {d : ℕ} (hd : d ∈ Icc 1 N) : d ∈ Nat.factoredNumbers N.primesLE := by
    refine Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨by have := (mem_Icc.mp hd).1; omega, ?_⟩
    intro p hpd hp _
    exact Nat.mem_primesLE.mpr ⟨hpd.trans (mem_Icc.mp hd).2, hp⟩
  calc
    _ = ∑ d ∈ Icc 1 N, (Nat.factoredNumbers N.primesLE).indicator
        (fun d : ℕ => coeff d / d) d := by
      apply sum_congr rfl
      intro d hd
      rw [Set.indicator_of_mem (hm hd)]
    _ ≤ _ := sum_le_hasSum _ (fun d _ =>
      Set.indicator_nonneg (fun _ _ => div_nonneg (coeff_nonneg _) (Nat.cast_nonneg _)) _) hs

lemma localFactor_pos {p : ℕ} (hp : p.Prime) : 0 < localFactor p := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  dsimp [localFactor]
  have : (0 : ℝ) < (p : ℝ)-10/7 := by linarith
  positivity

lemma local_log_bound {p : ℕ} (hp : p.Prime) :
    Real.log (localFactor p) ≤ (3/7 : ℝ) / p + 2 * (((p : ℝ)-1)⁻¹ - (p : ℝ)⁻¹) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have hpa : (0 : ℝ) < (p : ℝ)-10/7 := by linarith
  have hlog := log_le_sub_one_of_pos (localFactor_pos hp)
  have he : (3/7 : ℝ)/p + 2*(((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹) -
      (3/7 : ℝ)/((p : ℝ)-10/7) =
      ((68*(p : ℝ)-110)/49) / ((p : ℝ)*((p : ℝ)-1)*((p : ℝ)-10/7)) := by
    have hden : -10 + (p : ℝ)*7 ≠ 0 := by linarith
    field_simp [hp0.ne', hp1.ne', hpa.ne', hden]
    <;> ring_nf
    <;> field_simp [hden]
    <;> ring
  have hb : 0 ≤ (3/7 : ℝ)/p + 2*(((p : ℝ)-1)⁻¹-(p : ℝ)⁻¹) -
      (3/7 : ℝ)/((p : ℝ)-10/7) := by
    rw [he]
    apply div_nonneg _ (by positivity)
    linarith
  dsimp [localFactor] at hlog ⊢
  linarith


noncomputable def K := exp (10/21 * Real.log 20 + 2)

lemma average : ∀ᶠ N : ℕ in atTop, (∑ n ∈ Icc 1 N, weight n) ≤
    K * (N:ℝ) * (Real.log (N:ℝ)) ^ (10/21:ℝ) := by
  filter_upwards [D7Mertens.upper,eventually_ge_atTop 2] with N hN h
  have hl : 0 < Real.log (N:ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hp : 0 < ∏ p ∈ N.primesLE, localFactor p :=
    prod_pos fun p hp => localFactor_pos (Nat.mem_primesLE.mp hp).2
  have hb : Real.log (∏ p ∈ N.primesLE, localFactor p) ≤
      (10/21 * Real.log 20 + 2) + Real.log (Real.log (N:ℝ)) * (10/21:ℝ) := by
    rw [log_prod (fun p hp => (localFactor_pos (Nat.mem_primesLE.mp hp).2).ne')]
    have t := sum_le_sum (s:=N.primesLE) (fun p hp => local_log_bound (Nat.mem_primesLE.mp hp).2)
    simp only [sum_add_distrib,div_eq_mul_inv,← mul_sum] at t
    linarith [D7Mertens.prime_error_le_one N]
  have he := exp_le_exp.mpr hb
  rw [exp_log hp,exp_add,← rpow_def_of_pos hl] at he
  rw [mul_comm K, mul_assoc]
  exact (mean N).trans (mul_le_mul_of_nonneg_left ((coeff_prefix_le_product N).trans he)
    (Nat.cast_nonneg N))

def goodUpTo (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => (Nat.digits 2 n).length < n.divisors.card)

lemma log_le_binary_length (n : ℕ) (hn : 0 < n) :
    Real.log (n : ℝ) ≤ ((Nat.digits 2 n).length : ℝ) * Real.log 2 := by
  have hpow : (n : ℝ) < (2 : ℝ) ^ (Nat.digits 2 n).length := by
    exact_mod_cast (Nat.lt_base_pow_length_digits (b := 2) (m := n) (by decide))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hl := log_le_log hnR hpow.le
  rwa [Real.log_pow] at hl

lemma log_le_card_of_good {N n : ℕ} (hn : n ∈ goodUpTo N) :
    Real.log (n : ℝ) ≤ (n.divisors.card : ℝ) := by
  obtain ⟨hnI, hg⟩ := mem_filter.mp hn
  have hlen := log_le_binary_length n (mem_Icc.mp hnI).1
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0 : ℝ)<2)
    linarith
  have hlen0 : (0 : ℝ) ≤ (Nat.digits 2 n).length := Nat.cast_nonneg _
  have hcard : ((Nat.digits 2 n).length : ℝ) ≤ n.divisors.card := by
    exact_mod_cast hg.le
  nlinarith


lemma density_bound {N : ℕ} (hN : 2 ≤ N)
    (hmean : (∑ n ∈ Icc 1 N, weight n) ≤ K * (N:ℝ) * (Real.log (N:ℝ)) ^ (10/21:ℝ)) :
    ((goodUpTo N).card : ℝ) / N ≤ (N : ℝ) ^ (-(1/2 : ℝ)) +
      2*K*(Real.log (N : ℝ)) ^ (-(1/42 : ℝ)) := by
  let M := ⌊sqrt (N : ℝ)⌋₊
  let T := (goodUpTo N).filter (fun n => M < n)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hl : 0 < Real.log (N : ℝ) := log_pos hN1
  have hs : 0 < sqrt (Real.log (N : ℝ)) := sqrt_pos.mpr hl
  have hterm {n : ℕ} (hn : n ∈ T) : sqrt (Real.log (N : ℝ)) ≤ 2 * weight n := by
    obtain ⟨hnG, hnM⟩ := mem_filter.mp hn
    have hnroot : sqrt (N : ℝ) < (n : ℝ) :=
      (Nat.floor_lt (sqrt_nonneg (N : ℝ))).mp hnM
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hroot0 : 0 ≤ sqrt (N : ℝ) := sqrt_nonneg _
    have hsq : (N : ℝ) ≤ (n : ℝ)^2 := by
      nlinarith [sq_sqrt (Nat.cast_nonneg N)]
    have hln := log_le_log hN0 hsq
    rw [Real.log_pow] at hln
    norm_num only [Nat.cast_ofNat] at hln
    have hcard := log_le_card_of_good hnG
    have hw := divisor_card_le_weight_sq n
    have hw0 := weight_nonneg n
    apply (sqrt_le_left (by positivity : (0 : ℝ) ≤ 2*weight n)).mpr
    nlinarith [sq_nonneg (weight n)]
  have hTsub : T ⊆ Icc 1 N := by
    intro n hn
    exact (mem_filter.mp (mem_filter.mp hn).1).1
  have hsum : (T.card : ℝ) * sqrt (Real.log (N : ℝ)) ≤
      2 * K * (N : ℝ) * (Real.log (N : ℝ)) ^ (10/21 : ℝ) := by
    calc
      _ = ∑ n ∈ T, sqrt (Real.log (N : ℝ)) := by simp
      _ ≤ ∑ n ∈ T, 2 * weight n := sum_le_sum fun n hn => hterm hn
      _ = 2 * ∑ n ∈ T, weight n := (mul_sum _ _ _).symm
      _ ≤ 2 * ∑ n ∈ Icc 1 N, weight n :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg hTsub (fun n _ _ => weight_nonneg n)) (by norm_num)
      _ ≤ _ := by linarith [hmean]
  have hT : (T.card : ℝ) ≤
      (2 * K * (N : ℝ) * (Real.log (N : ℝ)) ^ (10/21 : ℝ)) / sqrt (Real.log (N : ℝ)) :=
    (le_div_iff₀ hs).mpr hsum
  have hsub : goodUpTo N ⊆ Icc 1 M ∪ T := by
    intro n hn
    by_cases hnM : n ≤ M
    · exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, hnM⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, by omega⟩)
  have hc : (goodUpTo N).card ≤ M + T.card := by
    have h := (card_le_card hsub).trans (card_union_le _ _)
    simpa using h
  have hcR : ((goodUpTo N).card : ℝ) ≤ sqrt (N : ℝ) + T.card := by
    have hcast : ((goodUpTo N).card : ℝ) ≤ (M : ℝ) + T.card := by exact_mod_cast hc
    have hf : (M : ℝ) ≤ sqrt (N : ℝ) := Nat.floor_le (sqrt_nonneg _)
    linarith
  have hratio : sqrt (N : ℝ) / N = (N : ℝ) ^ (-(1/2 : ℝ)) := by
    rw [sqrt_eq_rpow]
    convert (rpow_sub hN0 (1/2 : ℝ) 1).symm using 1 <;> norm_num
  have hlogratio : (Real.log (N : ℝ)) ^ (10/21 : ℝ) / sqrt (Real.log (N : ℝ)) =
      (Real.log (N : ℝ)) ^ (-(1/42 : ℝ)) := by
    rw [sqrt_eq_rpow]
    convert (rpow_sub hl (10/21 : ℝ) (1/2 : ℝ)).symm using 1 <;> norm_num
  calc
    _ ≤ (sqrt (N : ℝ) + T.card) / N := (div_le_div_iff_of_pos_right hN0).mpr hcR
    _ = sqrt (N : ℝ)/N + (T.card : ℝ)/N := add_div _ _ _
    _ ≤ sqrt (N : ℝ)/N +
        ((2*K*(N : ℝ)*(Real.log (N : ℝ))^(10/21 : ℝ))/sqrt (Real.log (N : ℝ)))/N := by
      gcongr
    _ = sqrt (N : ℝ)/N + 2*K*((Real.log (N : ℝ))^(10/21 : ℝ)/sqrt (Real.log (N : ℝ))) := by
      field_simp
      <;> ring
    _ = _ := by rw [hratio, hlogratio]


theorem complete_density :
    Tendsto (fun N : ℕ => ((goodUpTo N).card : ℝ) / N) atTop (𝓝 (0 : ℝ)) := by
  have hNat : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop := tendsto_log_atTop.comp hNat
  have h1 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/2)).comp hNat
  have h2 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ)<1/42)).comp hlog
  apply squeeze_zero' (Eventually.of_forall fun N =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N))
    (((eventually_ge_atTop 2).and average).mono fun N hN => density_bound hN.1 hN.2)
  simpa only [Function.comp_def, mul_zero, add_zero] using
    h1.add ((tendsto_const_nhds : Tendsto (fun _ : ℕ => 2*K) atTop (𝓝 (2*K))).mul h2)

end D7Density

theorem OMA.solution : type_of% @OMA.S_oeis_a346695.main := by
  simpa only [OMA.S_oeis_a346695.qualifyingUpTo, D7Density.goodUpTo] using
    D7Density.complete_density
