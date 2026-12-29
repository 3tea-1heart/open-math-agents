import OMAReductions.R_LegendreConjecture_legendre_conjecture_R2

/-!
# Primes between consecutive squares with odd lower index

Sieve the interval by all primes up to the cube root of its upper endpoint.
Every composite survivor has exactly two prime factors. Its smaller factor
is at most the lower index, and the other lies in a short quotient interval.
We separate a lower bound for a signed floor sum from an upper bound for
a sum of prime-counting increments. Together they give a quantitative
lower bound for the number of primes in the original interval.
-/

namespace OMA.R_LegendreConjecture_legendre_conjecture_R2_H1_R1

open Finset

private theorem multiples {a b : ℕ} (hab : a ≤ b) (d : ℕ) :
    ((Ioc a b).filter fun m => d ∣ m).card = b / d - a / d := by
  have sub : ((Ioc 0 a).filter fun m => d ∣ m) ⊆ ((Ioc 0 b).filter fun m => d ∣ m) := by
    simp only [subset_iff, mem_filter, mem_Ioc]
    grind
  have eq : ((Ioc a b).filter fun m => d ∣ m) =
      ((Ioc 0 b).filter fun m => d ∣ m) \ ((Ioc 0 a).filter fun m => d ∣ m) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [eq, card_sdiff_of_subset sub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

private theorem prime_count (a b : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter Nat.Prime).card = Nat.primeCounting b - Nat.primeCounting a := by
  have sub : ((range (a + 1)).filter Nat.Prime) ⊆ ((range (b + 1)).filter Nat.Prime) :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hab))
  have eq : (Ioc a b).filter Nat.Prime =
      (range (b + 1)).filter Nat.Prime \ (range (a + 1)).filter Nat.Prime := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_sdiff, mem_range]
    grind
  rw [eq, card_sdiff_of_subset sub]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

/-- Inclusion-exclusion with the divisor variable restricted to the interval endpoint. -/
theorem sieve_count {a b : ℕ} (hab : a ≤ b) (P : ℕ) :
    (∑ d ∈ (Ioc 0 b).filter (fun d => d ∣ P),
      ArithmeticFunction.moebius d * ((b / d - a / d : ℕ) : ℤ)) =
    (((Ioc a b).filter fun m => Nat.gcd m P = 1).card : ℤ) := by
  let D := (Ioc 0 b).filter (fun d => d ∣ P)
  have inner (m : ℕ) (hm : m ∈ Ioc a b) :
      D.filter (fun d => d ∣ m) = (Nat.gcd m P).divisors := by
    obtain ⟨ha, hb⟩ := mem_Ioc.mp hm
    have hm0 : 0 < m := by omega
    have hg : Nat.gcd m P ≠ 0 := (Nat.gcd_pos_of_pos_left P hm0).ne'
    ext d
    simp only [D, mem_filter, mem_Ioc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨⟨h.2, h.1.2⟩, hg⟩, fun h =>
      ⟨⟨⟨Nat.pos_of_dvd_of_pos h.1.1 hm0, (Nat.le_of_dvd hm0 h.1.1).trans hb⟩,
        h.1.2⟩, h.1.1⟩⟩
  calc
    _ = ∑ d ∈ D, ∑ m ∈ Ioc a b, if d ∣ m then ArithmeticFunction.moebius d else 0 := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, multiples hab, nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [sum_comm, ← sum_boole]
      apply sum_congr rfl
      intro m hm
      rw [← sum_filter, inner m hm, ← ArithmeticFunction.coe_zeta_mul_apply,
        ArithmeticFunction.coe_zeta_mul_moebius, ArithmeticFunction.one_apply]

/-- Removing factors through the cube root leaves only primes and products
of two primes. The smaller prime factor determines the quotient interval. -/
theorem survivor_bound (n : ℕ) (hn : 1 ≤ n) :
    let b := n ^ 2 + 2 * n
    let P := ∏ p ∈ n.primesLE.filter (fun p => p ^ 3 ≤ b), p
    let S := n.primesLE.filter (fun p => b < p ^ 3)
    ((Ioc (n ^ 2) b).filter fun m => Nat.gcd m P = 1).card ≤
      ((Ioc (n ^ 2) b).filter Nat.Prime).card +
        ∑ p ∈ S, (Nat.primeCounting (b / p) - Nat.primeCounting (n ^ 2 / p)) := by
  intro b P S
  let Q (p : ℕ) := (Ioc (n ^ 2 / p) (b / p)).filter Nat.Prime
  let T (p : ℕ) := (Q p).image (fun q => q * p)
  have cover : ((Ioc (n ^ 2) b).filter fun m => Nat.gcd m P = 1) ⊆
      ((Ioc (n ^ 2) b).filter Nat.Prime) ∪ S.biUnion T := by
    intro m hm
    obtain ⟨hi, hg⟩ := mem_filter.mp hm
    by_cases hp : m.Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨hi, hp⟩)
    apply mem_union_right
    obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
    have hm1 : 1 < m := lt_of_le_of_lt (one_le_pow₀ hn) hl
    let p := m.minFac
    let q := m / p
    have hpp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hpd : p ∣ m := Nat.minFac_dvd m
    have hmul : q * p = m := Nat.div_mul_cancel hpd
    have hpn : p ≤ n := by
      have hsq : p ^ 2 ≤ b := (Nat.minFac_sq_le_self (by omega) hp).trans hu
      dsimp [b] at hsq
      by_contra! h
      nlinarith
    have hbig : b < p ^ 3 := by
      by_contra! h
      have hP : p ∣ P := dvd_prod_of_mem (fun r => r)
        (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hpp⟩, h⟩)
      have hd := Nat.dvd_gcd hpd hP
      rw [hg] at hd
      exact hpp.ne_one (Nat.eq_one_of_dvd_one hd)
    have hq : q.Prime := by
      have hpq : p ≤ q := Nat.minFac_le_div (by omega) hp
      have hq2 := hpp.two_le.trans hpq
      by_contra hcomp
      have hqd : q ∣ m := ⟨p, hmul.symm⟩
      have hmin : p ≤ q.minFac := Nat.minFac_le_of_dvd
        (Nat.minFac_prime (by omega : q ≠ 1)).two_le ((Nat.minFac_dvd q).trans hqd)
      have hsq : p ^ 2 ≤ q := (Nat.pow_le_pow_left hmin 2).trans
        (Nat.minFac_sq_le_self (by omega) hcomp)
      apply (not_le_of_gt hbig)
      rw [pow_succ]
      exact (Nat.mul_le_mul_right p hsq).trans (hmul.le.trans hu)
    refine mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn, hpp⟩, hbig⟩,
      mem_image.mpr ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hq⟩, hmul⟩⟩
    · exact (Nat.div_lt_iff_lt_mul hpp.pos).mpr (hl.trans_eq hmul.symm)
    · exact (Nat.le_div_iff_mul_le hpp.pos).mpr (hmul.le.trans hu)
  apply (card_le_card cover).trans
  apply (card_union_le _ _).trans
  apply Nat.add_le_add_left
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p _
  exact (card_image_le (s := Q p)).trans_eq
    (prime_count _ _ (Nat.div_le_div_right (by dsimp [b]; omega)))

/-- Lower estimate for the signed sum of differences of floors. -/
def H1 : Prop :=
  ∀ n : ℕ, 33 ≤ n → Odd n →
    let b := n ^ 2 + 2 * n
    let P := ∏ p ∈ n.primesLE.filter (fun p => p ^ 3 ≤ b), p
    6 * (n : ℝ) ≤ 5 * Real.log n *
      ((∑ d ∈ (Ioc 0 b).filter (fun d => d ∣ P),
        ArithmeticFunction.moebius d * ((b / d - n ^ 2 / d : ℕ) : ℤ)) : ℤ)

/-- Upper estimate for prime counts in the quotient intervals. -/
def H2 : Prop :=
  ∀ n : ℕ, 33 ≤ n → Odd n →
    let b := n ^ 2 + 2 * n
    Real.log n * ((∑ p ∈ n.primesLE.filter (fun p => b < p ^ 3),
      (Nat.primeCounting (b / p) - Nat.primeCounting (n ^ 2 / p))) : ℕ) ≤ (n : ℝ)

/-- The two estimates give at least n / (5 log n) primes. -/
theorem quantitative (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 33 ≤ n) (ho : Odd n) :
    (n : ℝ) ≤ 5 * Real.log n * ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card := by
  have low := h₁ n hn ho
  have high := h₂ n hn ho
  have bound := survivor_bound n (by omega)
  dsimp only at low high bound
  rw [sieve_count (Nat.le_add_right _ _), Int.cast_natCast] at low
  have upper := Nat.cast_le (α := ℝ) |>.mpr bound
  rw [Nat.cast_add] at upper
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  linarith only [low, high, mul_le_mul_of_nonneg_left upper hlog]

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R2.H1 := by
  intro h₁ h₂ k
  apply (OMA.R_LegendreConjecture_legendre_conjecture_R2.interval_correct (2 * k + 1)).mpr
  by_cases hk : k < 16
  · interval_cases k
    · exact ⟨2, by decide, by decide +kernel⟩
    · exact ⟨11, by decide, by decide +kernel⟩
    · exact ⟨29, by decide, by decide +kernel⟩
    · exact ⟨53, by decide, by decide +kernel⟩
    · exact ⟨83, by decide, by decide +kernel⟩
    · exact ⟨127, by decide, by decide +kernel⟩
    · exact ⟨173, by decide, by decide +kernel⟩
    · exact ⟨227, by decide, by decide +kernel⟩
    · exact ⟨293, by decide, by decide +kernel⟩
    · exact ⟨367, by decide, by decide +kernel⟩
    · exact ⟨443, by decide, by decide +kernel⟩
    · exact ⟨541, by decide, by decide +kernel⟩
    · exact ⟨631, by decide, by decide +kernel⟩
    · exact ⟨733, by decide, by decide +kernel⟩
    · exact ⟨853, by decide, by decide +kernel⟩
    · exact ⟨967, by decide, by decide +kernel⟩
  let n := 2 * k + 1
  have hn : 33 ≤ n := by dsimp [n]; omega
  have h := quantitative h₁ h₂ n hn ⟨k, rfl⟩
  have hpos : 0 < ((Ioc (n ^ 2) (n ^ 2 + 2 * n)).filter Nat.Prime).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, mul_zero] at h
    exact (not_le_of_gt (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < n)) h
  obtain ⟨p, hp⟩ := card_pos.mp hpos
  obtain ⟨hi, hprime⟩ := mem_filter.mp hp
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hi
  refine ⟨p, ⟨hl, ?_⟩, hprime⟩
  change p < (n + 1) ^ 2
  nlinarith

end OMA.R_LegendreConjecture_legendre_conjecture_R2_H1_R1
