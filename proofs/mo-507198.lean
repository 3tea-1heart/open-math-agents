import OMAStatements.S_mo_507198

open Finset

namespace OMA.S_mo_507198

private theorem den_scale (q : ℚ) (z : ℤ) :
    q.den = (q * z).den * z.natAbs.gcd q.den := by
  simpa only [Rat.den_intCast, Rat.num_intCast, mul_one, Int.natAbs_mul,
    Nat.Coprime.gcd_mul_left_cancel z.natAbs q.reduced] using
    Rat.den_mul_den_eq_den_mul_gcd q (z : ℚ)

-- 若 k ∣ M，则模 M 相等的两个数的 k 次幂模 kM 相等。
private theorem pow_congr {k M : ℕ} (hk : k ∣ M) (x : ℕ) :
    (k : ℤ) * M ∣ (x : ℤ) ^ k - ((x % M : ℕ) : ℤ) ^ k := by
  have h := Nat.modEq_iff_dvd.mp (Nat.mod_modEq x M)
  rw [← geom_sum₂_mul]
  exact mul_dvd_mul (dvd_geom_sum₂_self ((Int.ofNat_dvd.mpr hk).trans h)) h

-- 与 M 互素的 a 使剩余系发生置换。
private theorem power_sum_dvd {k M a : ℕ} (hk : k ∣ M) (hM : M ≠ 0)
    (ha : a.Coprime M) :
    (k : ℤ) * M ∣ ((a : ℤ) ^ k - 1) * ∑ r ∈ range M, (r : ℤ) ^ k := by
  have hperm : (∑ r ∈ range M, ((a * r % M : ℕ) : ℤ) ^ k) =
      ∑ r ∈ range M, (r : ℤ) ^ k := by
    refine sum_nbij (fun r ↦ a * r % M)
      (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hM))) ?_ ?_ (fun _ _ ↦ rfl)
    · intro x hx y hy h
      exact (Nat.ModEq.cancel_left_of_coprime ha.symm.gcd_eq_one
        (show a * x ≡ a * y [MOD M] from h)).eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
    · intro y hy
      obtain ⟨x, hx, he⟩ := Nat.exists_mul_mod_eq_of_coprime y ha hM
      exact ⟨x, mem_range.mpr hx, he.trans (Nat.mod_eq_of_lt (mem_range.mp hy))⟩
  rw [sub_mul, one_mul, Finset.mul_sum, ← hperm, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun r _ ↦ ?_
  simpa only [Nat.cast_mul, mul_pow] using pow_congr hk (a * r)

-- 在 Faulhaber 公式中选取共同分母的倍数 M，使除以 kM 后的高次项都为整数。
private theorem faulhaber_integral {k : ℕ} (hk : k ≠ 0) (p : ℕ) (hp : p ≠ 0) :
    ∃ M : ℕ, M ≠ 0 ∧ k ∣ M ∧ p ∣ M ∧ ∃ z : ℤ,
      ((∑ r ∈ range M, (r : ℤ) ^ k : ℤ) : ℚ) =
        (bernoulli k / k + z) * ((k : ℚ) * M) := by
  let c : ℕ → ℚ := fun i ↦ bernoulli i * ((k + 1).choose i) / (k + 1) / k
  let D := ∏ i ∈ range k, (c i).den
  let M := k * p * D
  have hD : D ≠ 0 := prod_ne_zero_iff.mpr fun i _ ↦ Rat.den_nz _
  refine ⟨M, mul_ne_zero (mul_ne_zero hk hp) hD, dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    dvd_mul_of_dvd_left (dvd_mul_left _ _) _, ?_⟩
  let t (i : ℕ) := (c i).num * ((M / (c i).den : ℕ) : ℤ) * (M : ℤ) ^ (k - 1 - i)
  refine ⟨∑ i ∈ range k, t i, ?_⟩
  rw [Int.cast_sum, Int.cast_sum]
  simp only [Int.cast_pow, Int.cast_natCast]
  rw [sum_range_pow, sum_range_succ, add_comm, add_mul, Finset.sum_mul]
  apply congrArg₂ (· + ·)
  · rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, pow_one, Nat.cast_add, Nat.cast_one]
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp
  · refine sum_congr rfl fun i hi ↦ ?_
    have hi' := mem_range.mp hi
    have hd : (c i).den ∣ M :=
      dvd_mul_of_dvd_right (dvd_prod_of_mem (fun j ↦ (c j).den) hi) _
    have ht : (t i : ℚ) = c i * M * (M : ℚ) ^ (k - 1 - i) := by
      dsimp only [t]
      rw [Int.cast_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_natCast,
        ← Rat.mul_den_eq_num, mul_assoc (c i), ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    rw [ht, show k + 1 - i = (k - 1 - i) + 2 by omega, pow_add]
    dsimp only [c]
    have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    field_simp

-- 若 p 出现在 B_k/k 的分母中，则模 p 的每个单位的 k 次幂都是 1。
private theorem prime_support {k p : ℕ} (hk : k ≠ 0) (hp : p.Prime)
    (hdp : p ∣ (bernoulli k / (k : ℚ)).den) : p - 1 ∣ k := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨M, hM, hkm, hpm, z, hz⟩ := faulhaber_integral hk p hp.ne_zero
  let : NeZero M := ⟨hM⟩
  rw [← ZMod.card p, ← FiniteField.forall_pow_eq_one_iff]
  intro u
  obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective hpm u
  let a := (v : ZMod M).val
  let w : ℤ := (a : ℤ) ^ k - 1
  let q := bernoulli k / (k : ℚ)
  obtain ⟨r, hr⟩ := power_sum_dvd hkm hM (ZMod.val_coe_unit_coprime v)
  have hw : (w : ℚ) * ((q + z) * ((k : ℚ) * M)) = (k : ℚ) * M * r := by
    change (w : ℚ) * ((bernoulli k / (k : ℚ) + z) * ((k : ℚ) * M)) = _
    rw [← hz]
    change w * (∑ i ∈ range M, (i : ℤ) ^ k) = (k : ℤ) * M * r at hr
    exact_mod_cast hr
  have he : (w : ℚ) * (q + z) = r := by
    apply mul_right_cancel₀ (show (k : ℚ) * M ≠ 0 by positivity)
    rw [mul_assoc, hw, mul_comm (r : ℚ)]
  have ht : q * (w : ℚ) = ((r - w * z : ℤ) : ℚ) := by
    push_cast
    linear_combination he
  have hd : q.den ∣ w.natAbs := by
    have hs := den_scale q w
    rw [ht, Rat.den_intCast, one_mul] at hs
    rw [hs]
    exact Nat.gcd_dvd_left _ _
  have hpw : (p : ℤ) ∣ w := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr (hdp.trans hd))
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ZMod.unitsMap_val, ZMod.cast_eq_val]
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd w p).mpr hpw
  simpa only [w, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, sub_eq_zero] using hz'

-- 在不同素数倒数之和中，每个参与求和的素数在分母中恰出现一次。
private theorem sum_den_factor {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    {p : ℕ} (h : p ∈ S) :
    (∑ a ∈ S, (1 : ℚ) / a).den.factorization p = 1 := by
  have hp := hS p h
  let r := ∑ a ∈ S.erase p, (1 : ℚ) / a
  have hc : r.den.Coprime p := by
    refine Nat.Coprime.of_dvd_left (Rat.den_sum_dvd_prod_den (S.erase p)
      (fun a ↦ (1 : ℚ) / a)) (Nat.Coprime.prod_left fun a ha ↦ ?_)
    obtain ⟨hne, ham⟩ := mem_erase.mp ha
    have ha' := hS a ham
    rw [show ((1 : ℚ) / a).den = a by simp [ha'.ne_zero]]
    exact (Nat.coprime_primes ha' hp).mpr hne
  have hr := hp.coprime_iff_not_dvd.mp hc.symm
  rw [← add_sum_erase _ _ h]
  let b := (1 : ℚ) / p + r
  have hden : ((1 : ℚ) / p).den = p := by simp [hp.ne_zero]
  have hlow : p ∣ b.den := by
    have ht := Rat.sub_den_dvd b r
    rw [show b - r = (1 : ℚ) / p from add_sub_cancel_right _ _, hden] at ht
    exact (hp.dvd_mul.mp ht).resolve_right hr
  have hu : b.den ∣ p * r.den := hden ▸ Rat.add_den_dvd ((1 : ℚ) / p) r
  have hle : b.den.factorization p ≤ (p * r.den).factorization p :=
    (Nat.factorization_le_iff_dvd b.den_nz (mul_ne_zero hp.ne_zero r.den_nz)).mpr hu p
  rw [Nat.factorization_mul hp.ne_zero r.den_nz, Finsupp.add_apply,
    hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hr, add_zero] at hle
  exact le_antisymm hle (hp.factorization_pos_of_dvd b.den_nz hlow)

private theorem bernoulli_den_factor {k p : ℕ} (he : Even k)
    (hp : p.Prime) (hd : p - 1 ∣ k) (hl : p < k + 2) :
    (bernoulli k).den.factorization p = 1 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  rw [eq_sub_of_add_eq hz.symm, Rat.intCast_sub_den]
  exact sum_den_factor (fun _ ha ↦ (mem_filter.mp ha).2.1)
    (mem_filter.mpr ⟨mem_range.mpr hl, hp, hd⟩)

private theorem exact_den {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    (bernoulli k / (k : ℚ)).den =
      ∏ p ∈ range (k + 2) with p.Prime ∧ p - 1 ∣ k, p ^ (k.factorization p + 1) := by
  have hk0 : k ≠ 0 := by omega
  let q := bernoulli k / (k : ℚ)
  let S := (range (k + 2)).filter fun p ↦ p.Prime ∧ p - 1 ∣ k
  have hscale : q.den = (bernoulli k).den * Nat.gcd k q.den := by
    have h := den_scale q k
    rw [Int.cast_natCast, Int.natAbs_natCast, show q * k = bernoulli k from
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk0)] at h
    exact h
  have hval : ∀ p ∈ S, q.den.factorization p = k.factorization p + 1 := by
    intro p h
    obtain ⟨hl, hp, hd⟩ := mem_filter.mp h
    have hv : q.den.factorization p =
        ((bernoulli k).den * Nat.gcd k q.den).factorization p :=
      congrArg (fun n : ℕ ↦ n.factorization p) hscale
    rw [Nat.factorization_mul (Rat.den_nz _) (Nat.gcd_ne_zero_left hk0),
      Finsupp.add_apply, Nat.factorization_gcd hk0 q.den_nz, Finsupp.inf_apply,
      bernoulli_den_factor he hp hd (mem_range.mp hl)] at hv
    change q.den.factorization p = 1 + min (k.factorization p) (q.den.factorization p) at hv
    omega
  have hs : q.den.primeFactors = S := by
    ext p
    constructor
    · intro h
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
      have hd' := prime_support hk0 hp hd
      have := Nat.le_of_dvd (by omega : 0 < k) hd'
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hd'⟩
    · intro h
      have hp := (mem_filter.mp h).2.1
      refine Nat.mem_primeFactors.mpr ⟨hp, ?_, q.den_nz⟩
      by_contra hn
      have ht := hval p h
      rw [Nat.factorization_eq_zero_of_not_dvd hn] at ht
      omega
  refine (Nat.prod_primeFactors_pow_factorization q.den_nz).trans ?_
  rw [hs]
  exact prod_congr rfl fun p h ↦ by rw [hval p h]

end OMA.S_mo_507198

theorem OMA.solution : type_of% @OMA.S_mo_507198.main := by
  intro k hk he
  refine ⟨-(bernoulli k / (k : ℚ)), ?_, ?_⟩
  · have hs : 1 - (k : ℂ) = -((k - 1 : ℕ) : ℂ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      ring
    rw [hs, riemannZeta_neg_nat_eq_bernoulli', Nat.sub_add_cancel (by omega : 1 ≤ k),
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega : k ≠ 1),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, sub_add_cancel]
    simp only [Rat.cast_neg, Rat.cast_div, Rat.cast_natCast, neg_div]
  · rw [Rat.neg_den]
    exact OMA.S_mo_507198.exact_den hk he
