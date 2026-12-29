import OMAReductions.R_Lemoine_lemoine_conjecture_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1

open Finset Real Chebyshev
open ArithmeticFunction hiding log id

def H1 : Prop := ∀ n : ℕ, 10001 < n →
  5 * (n.sqrt : ℝ) * log n ≤
    6 * (if n < 65536 then (7 : ℝ) / 6 else 5 * (log n)^2 / (2 * (n.sqrt : ℝ))) *
      ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3).card

def H2 : Prop := ∀ n : ℕ, 10001 < n →
  3 * (psi n - theta n) ≤ (n.sqrt : ℝ) * log n

-- The moduli are at most n/2. Only a one-sided average of progression sums remains. The inner sum
-- uses all terms of a progression with step 2*d, with no primality
-- or least-factor test. The rate tends to zero. H1 supplies the
-- density and H2 pays for all proper powers independently.
def H3 : Prop := ∀ n : ℕ, 10001 < n → Odd n →
  0 ≤ ∑ d ∈ Icc 1 (n / 2) with d ∣ (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p),
    (moebius d : ℝ) *
      ∑ q ∈ Icc 2 (n / 2) with d ∣ q, (vonMangoldt (n - 2*q) -
        (if n < 65536 then (7 : ℝ) / 6 else 5 * (log n)^2 / (2 * (n.sqrt : ℝ))))

theorem moduli_pos (n : ℕ) : 0 < (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p) := by
  exact prod_pos fun p hp => (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).pos

private theorem gcd_iff (n q : ℕ) (hq : 2 ≤ q) :
    Nat.gcd q (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p) = 1 ↔ n < q.minFac ^ 3 := by
  rw [← Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro hc
    by_contra! h
    have hp := Nat.minFac_prime (by omega : q ≠ 1)
    have hle : q.minFac ≤ n := (Nat.le_self_pow (by decide : 3 ≠ 0) q.minFac).trans h
    have hd : q.minFac ∣ (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p) :=
      Finset.dvd_prod_of_mem (fun p : ℕ => p) (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hle, hp⟩, h⟩)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd q) hd hc
  · intro hr
    refine Nat.coprime_of_dvd fun p hp hq' hd => ?_
    obtain ⟨r, hr', hd'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hm, hc⟩ := mem_filter.mp hr'
    have he : p = r := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primesLE hm)).mp hd'
    subst r
    exact hr.not_ge ((Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hq') 3).trans hc)

private lemma indicator (n q : ℕ) (hq : 2 ≤ q) :
    (∑ d ∈ (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p).divisors with d ∣ q, (moebius d : ℝ)) =
      if n < q.minFac ^ 3 then 1 else 0 := by
  have he : ((∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p).divisors.filter fun d => d ∣ q) =
      (Nat.gcd q (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p)).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2, h.1.1⟩, (Nat.gcd_pos_of_pos_left (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p) (by omega : 0 < q)).ne'⟩,
      fun h => ⟨⟨h.1.2, (moduli_pos n).ne'⟩, h.1.1⟩⟩
  rw [he, ← Int.cast_sum]
  have h := DFunLike.congr_fun moebius_mul_coe_zeta (Nat.gcd q (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p))
  rw [coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [h]
  by_cases hd : n < q.minFac ^ 3 <;> simp [gcd_iff n q hq, hd]

private lemma ap_full (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p).divisors, (moebius d : ℝ) *
      ∑ q ∈ Icc 2 (n / 2) with d ∣ q, f q) = ∑ q ∈ ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3), f q := by
  simp_rw [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter, ← sum_mul, indicator n q (mem_Icc.mp hq).1]
  split <;> simp

private lemma ap (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ Icc 1 (n / 2) with d ∣ (∏ p ∈ (Nat.primesLE n).filter (fun p => p ^ 3 ≤ n), p),
      (moebius d : ℝ) * ∑ q ∈ Icc 2 (n / 2) with d ∣ q, f q) =
      ∑ q ∈ ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3), f q := by
  rw [← ap_full n f]
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, (moduli_pos n).ne'⟩
  · intro d hd hnot
    have he : ((Icc 2 (n / 2)).filter fun q => d ∣ q) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro q hq
      obtain ⟨hi, hdiv⟩ := mem_filter.mp hq
      obtain ⟨h2, hle⟩ := mem_Icc.mp hi
      exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
        (Nat.le_of_dvd (by omega) hdiv).trans hle⟩, (Nat.mem_divisors.mp hd).1⟩)
    rw [he, sum_empty, mul_zero]

private lemma bound (n : ℕ) (hn : 10001 < n) (ho : Odd n) :
    (∑ q ∈ ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3), vonMangoldt (n - 2*q)) ≤
      ((((Finset.range n).filter fun q =>
        2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3).card : ℝ) * log n) +
        (psi n - theta n) := by
  let S := ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3)
  let f := fun q : ℕ => n - 2*q
  let A := (Finset.range n).filter fun q =>
    2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3
  have hlo : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have ha : (S.filter fun q => (f q).Prime) ⊆ A := by
    intro q hq
    obtain ⟨hq, hp⟩ := mem_filter.mp hq
    obtain ⟨hi, hr⟩ := mem_filter.mp hq
    obtain ⟨h2, he⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), h2, by omega, hp, hr⟩
  have hpr : (∑ q ∈ S with (f q).Prime, vonMangoldt (f q)) ≤ (A.card : ℝ) * log n := by
    calc
      _ ≤ ∑ _q ∈ S.filter (fun q => (f q).Prime), log (n : ℝ) := by
        refine sum_le_sum fun q hq => ?_
        have hp := (mem_filter.mp hq).2
        rw [vonMangoldt_apply_prime hp]
        exact log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.sub_le n (2*q))
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ha)) hlo
  let B := S.filter fun q => ¬ (f q).Prime
  have hl (q : ℕ) (hq : q ∈ B) : 2*q ≤ n := by
    have := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hq).1).1).2
    omega
  have hb : (∑ q ∈ B, vonMangoldt (f q)) ≤ psi n - theta n := by
    rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    have hinj : Set.InjOn f (B : Set ℕ) := by
      intro a ha b hb hab
      have := hl a ha
      have := hl b hb
      unfold f at hab
      omega
    rw [← sum_image hinj]
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, Nat.sub_le _ _⟩, (mem_filter.mp hq).2⟩
      have := hl q hq
      obtain ⟨k, hk⟩ := ho
      unfold f
      omega
    · exact fun _ _ _ => vonMangoldt_nonneg
  rw [← sum_filter_add_sum_filter_not (s := ((Icc 2 (n / 2)).filter fun q => n < q.minFac ^ 3)) (fun q => (f q).Prime)]
  exact add_le_add hpr hb

theorem main : H1 → H2 → H3 → OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2.H1 := by
  intro h1 h2 h3 n hn ho
  have hv := h3 n hn ho
  rw [ap n (fun q => vonMangoldt (n - 2*q) - (if n < 65536 then (7 : ℝ) / 6 else 5 * (log n)^2 / (2 * (n.sqrt : ℝ)))),
    sum_sub_distrib, sum_const, nsmul_eq_mul] at hv
  have upper := bound n hn ho
  have hl : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  let A := (Finset.range n).filter fun q =>
    2 ≤ q ∧ 2*q ≤ n ∧ (n - 2*q).Prime ∧ n < q.minFac ^ 3
  change n.sqrt ≤ 2 * A.card
  change _ ≤ (A.card : ℝ) * log n + _ at upper
  have he : (n.sqrt : ℝ) ≤ 2 * (A.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hl
    linarith [h1 n hn, h2 n hn]
  exact_mod_cast he

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2_H1_R1
