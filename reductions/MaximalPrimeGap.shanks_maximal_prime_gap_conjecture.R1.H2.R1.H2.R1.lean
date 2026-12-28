import OMAReductions.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1
import Mathlib

-- Reduction MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2.R1.H2.R1 of step MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.R1.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H2_R1

open Nat Filter

-- Work with gaps indexed by their starting primes. The endpoint of the gap
-- may be above x, but the last prime at or below a is strictly below x.
private theorem clear_interval {a h : ℕ} {x : ℝ} (ha : 2 ≤ a) (hax : (a : ℝ) < x)
    (hclear : ∀ z : ℕ, a < z → z ≤ a + h → ¬ z.Prime) :
    h + 1 ≤ sup_primeGap x := by
  let i := Nat.primeCounting' (a+1) - 1
  have h₂ : 1 ≤ Nat.primeCounting' (a+1) := by
    have hbase : 1 ≤ Nat.primeCounting' 3 := by decide
    exact hbase.trans (Nat.monotone_primeCounting' (by omega))
  have hi : i + 1 = Nat.primeCounting' (a + 1) := Nat.sub_add_cancel h₂
  have hil : i < Nat.primeCounting' (a+1) := by omega
  have hix : i < Nat.primeCounting' ⌈x⌉₊ :=
    lt_of_lt_of_le hil (Nat.monotone_primeCounting' (Nat.lt_ceil.mpr hax))
  have hp : Nat.nth Nat.Prime i < a + 1 := Nat.nth_lt_of_lt_count hil
  have hq : a + 1 ≤ Nat.nth Nat.Prime (i + 1) := by
    rw [hi]
    exact Nat.le_nth_count Nat.infinite_setOfPred_prime _
  have hh : a + h < Nat.nth Nat.Prime (i + 1) :=
    lt_of_not_ge fun ht => hclear _ hq ht (Nat.prime_nth_prime _)
  refine le_trans ?_ (Finset.le_sup (f := primeGap) (Finset.mem_range.mpr hix))
  unfold primeGap
  omega

private theorem empty_gap {a L : ℕ} {x : ℝ} (ha : 2 ≤ a) (hax : (a:ℝ) < x)
    (h : ((Finset.range L).filter (fun i => (a+1+i).Prime)).card = 0) :
    L + 1 ≤ sup_primeGap x := by
  have he := Finset.card_eq_zero.mp h
  apply clear_interval ha hax
  intro z hz hu hp
  have hmem : z-(a+1) ∈ (Finset.range L).filter fun i => (a+1+i).Prime := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rwa [Nat.add_sub_of_le (by omega : a + 1 ≤ z)]
  simp [he] at hmem

private theorem single_gap {a L : ℕ} {x : ℝ} (ha : 2 ≤ a) (hax : (a:ℝ) < x)
    (h : ((Finset.range L).filter (fun i => (a+1+i).Prime)).card = 1) :
    (∑ i ∈ (Finset.range L).filter (fun i => (a+1+i).Prime), ((i:ℝ)+1)) ≤
      (sup_primeGap x : ℝ) := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have hjL : j < L := by
    have hj' : j ∈ (Finset.range L).filter (fun i => (a+1+i).Prime) := by simp [hj]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj').1
  rw [hj, Finset.sum_singleton]
  have hs : j + 1 ≤ sup_primeGap x := by
    apply clear_interval ha hax
    intro z hz hu hp
    have hmem : z-(a+1) ∈ (Finset.range L).filter fun i => (a+1+i).Prime := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [Nat.add_sub_of_le (by omega : a + 1 ≤ z)]
    rw [hj, Finset.mem_singleton] at hmem
    omega
  exact_mod_cast hs

private theorem single_right {a L : ℕ} {x : ℝ} (ha : 2 ≤ a) (hax : ((a+L:ℕ):ℝ) < x)
    (h : ((Finset.range L).filter (fun i => (a+1+i).Prime)).card = 1) :
    (L:ℝ) - (∑ i ∈ (Finset.range L).filter (fun i => (a+1+i).Prime), ((i:ℝ)+1)) ≤
      (sup_primeGap x : ℝ) := by
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp h
  have hjL : j < L := by
    have hj' : j ∈ (Finset.range L).filter (fun i => (a+1+i).Prime) := by simp [hj]
    exact Finset.mem_range.mp (Finset.mem_filter.mp hj').1
  rw [hj, Finset.sum_singleton]
  have hv : ((a+1+j : ℕ):ℝ) < x :=
    lt_of_le_of_lt (Nat.cast_le.mpr (by omega : a+1+j ≤ a+L)) hax
  have hs : L-(j+1)+1 ≤ sup_primeGap x := by
    apply clear_interval (a := a+1+j) (by omega) hv
    intro z hz hu hp
    have hmem : z-(a+1) ∈ (Finset.range L).filter fun i => (a+1+i).Prime := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rwa [Nat.add_sub_of_le (by omega : a + 1 ≤ z)]
    rw [hj, Finset.mem_singleton] at hmem
    omega
  have he : L ≤ sup_primeGap x + (j+1) := by omega
  apply sub_le_iff_le_add.mpr
  exact_mod_cast he

-- A polynomial penalty in a fixed moment can be beaten by any geometric decay.
private theorem small_moment {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1) (d : ℕ) :
    ∃ m : ℕ, ((m : ℝ)+2)^d * ρ ^ m ≤ 1/2 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one d hρ hρ'
  have hi := h.const_mul ((2:ℝ)^d)
  rw [mul_zero] at hi
  obtain ⟨m,h2,hm⟩ := ((eventually_ge_atTop (2:ℕ)).and
    (hi.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  have h2' : (2:ℝ) ≤ m := by exact_mod_cast h2
  refine ⟨m, ?_⟩
  calc
    _ ≤ (2 * (m:ℝ))^d * ρ^m := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith) d) (pow_nonneg hρ _)
    _ ≤ _ := by rw [mul_pow, mul_assoc]; exact hm.le

private theorem position_bound {ρ R : ℝ} {m d : ℕ} (S : Finset ℕ) (w : ℕ → ℝ)
    (hm : ((m:ℝ)+2)^d * ρ^m ≤ 1/2)
    (hp : ∀ a ∈ S, 0 ≤ w a ∧ w a ≤ ρ)
    (h : (S.card : ℝ) ≤ R + ((m:ℝ)+2)^d * ∑ a ∈ S, w a ^ m) :
    (S.card : ℝ) ≤ 2 * R := by
  have hs : ∑ a ∈ S, w a ^ m ≤ (S.card : ℝ) * ρ^m := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _
      fun a ha => pow_le_pow_left₀ (hp a ha).1 (hp a ha).2 m
  have hu := mul_le_mul_of_nonneg_left hs (show (0:ℝ) ≤ ((m:ℝ)+2)^d by positivity)
  have hb := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) S.card)
  linarith

-- If every window is occupied and all gaps are short, each lone prime
-- lies far enough from both ends to make the moment too small.
private theorem gap_of_sparse {n B m d : ℕ} (hn : 0 < n) (v : ℕ → ℕ) {ρ x R : ℝ}
    (hu : ρ ≤ 1) (hm : ((m:ℝ)+2)^d * ρ^m ≤ 1/2)
    (hx : ∀ a ∈ Finset.range B, 2 ≤ v a ∧ ((v a+n^2 : ℕ):ℝ) < x)
    (hmajor : 2*R < (((Finset.range B).filter (fun a =>
      ((Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)).card ≤ 1)).card : ℝ))
    (h : let W := fun a : ℕ => (Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)
         let S := (Finset.range B).filter (fun a => (W a).card = 1)
         let u := fun a : ℕ => (∑ j ∈ W a, ((j:ℝ)+1)) / (n:ℝ)^2
         (S.card:ℝ) ≤ R + ((m:ℝ)+2)^d * ∑ a ∈ S, (max (u a) (1-u a)) ^ m) :
    ρ * (n:ℝ)^2 ≤ (sup_primeGap x:ℝ) := by
  let W := fun a : ℕ => (Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)
  let S := (Finset.range B).filter (fun a => (W a).card = 1)
  let u := fun a : ℕ => (∑ j ∈ W a, ((j:ℝ)+1)) / (n:ℝ)^2
  have hstart (a : ℕ) (ha : a ∈ Finset.range B) : (v a:ℝ) < x :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_add_right _ _)) (hx a ha).2
  by_contra! hg
  have hnone (a : ℕ) (ha : a ∈ Finset.range B) : 0 < (W a).card := by
    by_contra! hle
    have he : n^2+1 ≤ sup_primeGap x :=
      empty_gap (hx a ha).1 (hstart a ha) (Nat.eq_zero_of_le_zero hle)
    have he' : (n:ℝ)^2 ≤ (sup_primeGap x:ℝ) := by
      exact_mod_cast (show n^2 ≤ sup_primeGap x by omega)
    exact hg.not_ge ((mul_le_of_le_one_left (sq_nonneg _) hu).trans he')
  have hlarge : 2*R < (S.card:ℝ) := by
    apply lt_of_lt_of_le hmajor
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro a ha
    obtain ⟨haB,hw⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨haB,le_antisymm hw (hnone a haB)⟩
  have hp : ∀ a ∈ S, 0 ≤ max (u a) (1-u a) ∧ max (u a) (1-u a) ≤ ρ := by
    intro a ha
    obtain ⟨haB,hw⟩ := Finset.mem_filter.mp ha
    constructor
    · apply le_trans _ (le_max_left _ _)
      unfold u
      positivity
    · apply max_le
      · apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)).mpr
        exact (single_gap (hx a haB).1 (hstart a haB) hw).trans hg.le
      · have hr := single_right (hx a haB).1 (hx a haB).2 hw
        rw [Nat.cast_pow] at hr
        unfold u
        rw [sub_le_comm, le_div_iff₀ (by positivity)]
        change (n:ℝ)^2 - (∑ j ∈ W a, ((j:ℝ)+1)) ≤ (sup_primeGap x:ℝ) at hr
        linarith
  exact hlarge.not_ge (position_bound S (fun a => max (u a) (1-u a))
    (R := R) hm hp h)

-- Elementary upper bound for a weighted sum of prime counts in adjacent blocks.
-- In (k*m)! allocate k copies of m! and, for every prime in block i, a power
-- with exponent floor(k/(i+2)). Joint divisibility uses coprimality.
private theorem joint_dvd (s : Finset ℕ) (f : ℕ → ℕ) (z : ℕ)
    (hc : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i).Coprime (f j))
    (hd : ∀ i ∈ s, f i ∣ z) : (∏ i ∈ s, f i) ∣ z := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hco : (f i).Coprime (∏ j ∈ s, f j) := by
      refine Nat.Coprime.prod_right (fun j hj => hc i (by simp) j
        (Finset.mem_insert_of_mem hj) ?_)
      exact fun hij => hi (hij.symm ▸ hj)
    apply hco.mul_dvd_of_dvd_of_dvd (hd i (by simp))
    exact ih (fun a ha b hb => hc a (Finset.mem_insert_of_mem ha)
      b (Finset.mem_insert_of_mem hb)) (fun a ha => hd a (Finset.mem_insert_of_mem ha))

private theorem factorial_chunk (m k : ℕ) : m.factorial^k ∣ (k*m).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact dvd_trans (mul_dvd_mul ih (dvd_refl m.factorial))
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem power_chunk {m k p i : ℕ} (hp : p.Prime) (hb : p ≤ (i+2)*m) :
    p^(k/(i+2)) ∣ (k*m).factorial := by
  have hle : k/(i+2) * p ≤ k*m := calc
    _ ≤ k/(i+2) * ((i+2)*m) := Nat.mul_le_mul_left _ hb
    _ = k/(i+2) * (i+2) * m := by rw [mul_assoc]
    _ ≤ k*m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  exact dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos le_rfl) _)
    (dvd_trans (factorial_chunk _ _) (Nat.factorial_dvd_factorial hle))

private theorem blocks_divide (m : ℕ) (k : ℕ)
    (P : ℕ → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime ∧ (i+1)*m < p ∧ p ≤ (i+2)*m) :
    m.factorial^k * (∏ i ∈ Finset.range k, ∏ p ∈ P i, p^(k/(i+2))) ∣ (k*m).factorial := by
  have hco : (m.factorial^k).Coprime
      (∏ i ∈ Finset.range k, ∏ p ∈ P i, p^(k/(i+2))) := by
    apply Nat.Coprime.pow_left
    refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hprime,hl,-⟩ := hP i p hp
    have hle : m ≤ (i+1)*m := Nat.le_mul_of_pos_left _ (by omega)
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hprime.coprime_iff_not_dvd, hprime.dvd_factorial]
    omega
  apply hco.mul_dvd_of_dvd_of_dvd (factorial_chunk _ _)
  apply joint_dvd
  · intro i _ j _ hij
    apply Nat.Coprime.prod_left
    intro p hp
    apply Nat.Coprime.prod_right
    intro q hq
    obtain ⟨hpr,hpl,hpu⟩ := hP i p hp
    obtain ⟨hqr,hql,hqu⟩ := hP j q hq
    apply Nat.coprime_pow_primes _ _ hpr hqr
    rcases lt_or_gt_of_ne hij with h|h
    · exact (hpu.trans_lt ((Nat.mul_le_mul_right m (by omega : i+2 ≤ j+1)).trans_lt hql)).ne
    · exact (hqu.trans_lt ((Nat.mul_le_mul_right m (by omega : j+2 ≤ i+1)).trans_lt hpl)).ne'
  · intro i _
    apply joint_dvd
    · intro p hp q hq
      exact Nat.coprime_pow_primes _ _ (hP i p hp).1 (hP i q hq).1
    · intro p hp
      exact power_chunk (hP i p hp).1 (hP i p hp).2.2

-- The logarithmic cost left after allocating the copies of m! is at most
-- k*m*(log k + 1).
private theorem factorial_saving {m k R : ℕ} (hm : 0 < m) (hk : 0 < k) (hR : 0 < R)
    (hd : m.factorial^k * R ∣ (k*m).factorial) :
    Real.log R ≤ (k:ℝ)*m*(Real.log k + 1) := by
  have hmp : (0:ℝ) < m := by positivity
  have hkp : (0:ℝ) < k := by positivity
  have hfp : (0:ℝ) < m.factorial := by positivity
  have hRp : (0:ℝ) < R := by positivity
  have h1 : (m:ℝ)^m ≤ Real.exp m * m.factorial :=
    (div_le_iff₀ hfp).mp (Real.pow_div_factorial_le_exp _ hmp.le m)
  have h2 := Real.log_le_log (pow_pos hmp m) h1
  rw [Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hfp.ne', Real.log_exp] at h2
  have hlt := (Nat.le_of_dvd (Nat.factorial_pos _) hd).trans (Nat.factorial_le_pow _)
  have hu : (m.factorial:ℝ)^k * R ≤ ((k:ℝ)*m)^(k*m) := by exact_mod_cast hlt
  have h3 := Real.log_le_log (mul_pos (pow_pos hfp k) hRp) hu
  rw [Real.log_mul (pow_pos hfp k).ne' hRp.ne', Real.log_pow, Real.log_pow,
      Real.log_mul hkp.ne' hmp.ne', Nat.cast_mul] at h3
  linarith [mul_le_mul_of_nonneg_left h2 hkp.le]

private theorem blocks_budget {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (P : ℕ → Finset ℕ) (hP : ∀ i, ∀ p ∈ P i, p.Prime ∧ (i+1)*m < p ∧ p ≤ (i+2)*m) :
    (∑ i ∈ Finset.range k, (P i).card * Real.log m * ((k/(i+2) : ℕ):ℝ)) ≤
      (k:ℝ)*m*(Real.log k + 1) := by
  let f := fun i => ∏ p ∈ P i, p^(k/(i+2))
  have hf (i : ℕ) : 0 < f i :=
    Finset.prod_pos fun p hp => pow_pos (hP i p hp).1.pos _
  have hr := Finset.prod_pos (s := Finset.range k) (fun i _ => hf i)
  apply le_trans _ (factorial_saving hm hk hr (blocks_divide m k P hP))
  rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hf i).ne')]
  apply Finset.sum_le_sum
  intro i _
  dsimp [f]
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast
    (pow_pos (hP i p hp).1.pos (k/(i+2))).ne')]
  calc
    _ = ∑ _p ∈ P i, ((k/(i+2) : ℕ):ℝ) * Real.log m := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hlt : m ≤ p := (Nat.le_mul_of_pos_left _ (by omega : 0 < i+1)).trans
        (hP i p hp).2.1.le
      rw [Nat.cast_pow, Real.log_pow]
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
        (by exact_mod_cast hlt)) (by positivity)

-- The weights sum to at least k*(log k - 2), by telescoping logarithms.
private theorem recip_sum (k : ℕ) :
    Real.log ((k:ℝ)+2) - Real.log 2 ≤
      ∑ i ∈ Finset.range k, 1 / ((i:ℝ)+2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have h₁ : (0:ℝ) < k+2 := by positivity
    have h₂ : (0:ℝ) < (k:ℝ)+1+2 := by positivity
    have hh := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
    rw [Real.log_div h₂.ne' h₁.ne',
        show ((k:ℝ)+1+2)/(k+2) = 1 + 1/(k+2) by field_simp; ring] at hh
    linarith

private theorem weight_lower {k : ℕ} (hk : 0 < k) :
    (k:ℝ) * (Real.log k - 2) ≤
      ∑ i ∈ Finset.range k, ((k/(i+2) : ℕ):ℝ) := by
  have hlog : Real.log k ≤ Real.log ((k:ℝ)+2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hb : Real.log k - 1 ≤ ∑ i ∈ Finset.range k, 1 / ((i:ℝ)+2) := by
    linarith [recip_sum k]
  calc
    _ = (k:ℝ) * (Real.log k - 1) - k := by ring
    _ ≤ (k:ℝ) * (∑ i ∈ Finset.range k, 1 / ((i:ℝ)+2)) - k :=
      by gcongr
    _ = ∑ i ∈ Finset.range k, ((k:ℝ) * (1 / ((i:ℝ)+2)) - 1) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h : (k:ℝ) < ((k/(i+2) : ℕ):ℝ) * ((i:ℝ)+2) + ((i:ℝ)+2) := by
        exact_mod_cast Nat.lt_div_mul_add (a := k) (by omega : 0 < i+2)
      rw [← mul_div_assoc, mul_one, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith

-- Discarding a fixed prefix costs at most k times its length.
private theorem weight_cut {k : ℕ} (hk : 0 < k) (I : ℕ) :
    (k:ℝ) * (Real.log k - 2 - I) ≤
      ∑ i ∈ (Finset.range k).filter (fun i => I ≤ i), ((k/(i+2) : ℕ):ℝ) := by
  let f := fun i => ((k/(i+2) : ℕ):ℝ)
  let bad := (Finset.range k).filter (fun i => ¬ I ≤ i)
  have hcard : bad.card ≤ I := by
    rw [← Finset.card_range I]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hbad : (∑ i ∈ bad, f i) ≤ (I:ℝ)*k := by
    calc
      _ ≤ ∑ _i ∈ bad, (k:ℝ) := Finset.sum_le_sum fun i _ => by
        unfold f
        exact_mod_cast Nat.div_le_self k (i+2)
      _ = (bad.card:ℝ)*k := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by gcongr
  have hw := weight_lower hk
  have he := Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun i => I ≤ i) f
  unfold bad f at *
  linarith

-- Choose k large enough, independently of n, that one remaining block
-- must have at most n primes per window on average.
private theorem light_block {n B k I : ℕ} {δ : ℝ} (hn : 0 < n) (hB : 0 < B)
    (hk : 0 < k) (hd : 0 < δ) (hbig : 3 + (1+δ)*I < δ * (Real.log k - 2))
    (hl : (1+δ)*n ≤ Real.log (↑(B*n^2 : ℕ))) :
    ∃ i ∈ Finset.range k, I ≤ i ∧
      ((Finset.Ioc ((i+1)*(B*n^2)) ((i+2)*(B*n^2))).filter Nat.Prime).card ≤ B*n := by
  let m := B*n^2
  have hm : 0 < m := by unfold m; positivity
  let P := fun i => (Finset.Ioc ((i+1)*m) ((i+2)*m)).filter Nat.Prime
  have hP : ∀ i, ∀ p ∈ P i, p.Prime ∧ (i+1)*m < p ∧ p ≤ (i+2)*m := by
    intro i p hp
    obtain ⟨hi,hpr⟩ := Finset.mem_filter.mp hp
    exact ⟨hpr,Finset.mem_Ioc.mp hi⟩
  have hsum := blocks_budget hm hk P hP
  have hml : (1+δ)*n ≤ Real.log m := hl
  change ∃ i ∈ Finset.range k, I ≤ i ∧ (P i).card ≤ B*n
  by_contra! hf
  have hN : (m:ℝ)*(1+δ) * ((k:ℝ)*(Real.log k - 2 - I)) ≤
      (k:ℝ)*m*(Real.log k + 1) := by
    apply le_trans _ hsum
    apply le_trans (mul_le_mul_of_nonneg_left (weight_cut hk I)
      (show 0 ≤ (m:ℝ)*(1+δ) by positivity))
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun i => I ≤ i) (Finset.range k)) ?_)
    · apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hi,hI⟩ := Finset.mem_filter.mp hi
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : (B:ℝ)*n ≤ (P i).card := by exact_mod_cast (hf i hi hI).le
      calc
        _ = ((B:ℝ)*n) * ((1+δ)*n) := by unfold m; push_cast; ring
        _ ≤ _ := mul_le_mul hcard hml (by positivity) (by positivity)
    · intro i _ _
      have hlog : 0 ≤ Real.log m := le_trans (by positivity) hml
      positivity
  have hm' : 0 < (k:ℝ)*m := by positivity
  have hab : (k:ℝ)*m * (Real.log k + 1) <
      (k:ℝ)*m * ((1+δ)*(Real.log k - 2 - I)) := by
    apply mul_lt_mul_of_pos_left _ hm'
    linarith
  linarith

-- The map from a window and an offset to an integer in its block is injective.
private theorem pack {i B L : ℕ} :
    (∑ a ∈ Finset.range B,
      ((Finset.range L).filter (fun j => ((i+1)*(B*L) + a*L + 1 + j).Prime)).card) ≤
      ((Finset.Ioc ((i+1)*(B*L)) ((i+2)*(B*L))).filter Nat.Prime).card := by
  let b := (i+1)*(B*L)
  let W := fun a : ℕ => (Finset.range L).filter (fun j => (b+a*L+1+j).Prime)
  change (∑ a ∈ Finset.range B, (W a).card) ≤ _
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z => b + z.1*L+1+z.2)
  · rintro ⟨a,j⟩ hz
    obtain ⟨ha,hW⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hj,hp⟩ := Finset.mem_filter.mp hW
    have h₁ : (a+1)*L ≤ B*L := Nat.mul_le_mul_right _ (Finset.mem_range.mp ha)
    have h₂ : j < L := Finset.mem_range.mp hj
    have he : (i+2)*(B*L) = b+B*L := by unfold b; ring
    rw [Nat.succ_mul] at h₁
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ?_,hp⟩
    change b < b+a*L+1+j ∧ b+a*L+1+j ≤ (i+2)*(B*L)
    omega
  · rintro ⟨a,j⟩ ha ⟨c,k⟩ hc he
    have hj : j < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp ha).2).1
    have hk : k < L := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hc).2).1
    change b+a*L+1+j = b+c*L+1+k at he
    rcases lt_trichotomy a c with hl|hl|hl
    · have h := Nat.mul_le_mul_right L (show a+1 ≤ c from hl)
      rw [Nat.succ_mul] at h
      omega
    · subst c
      have h : j = k := by omega
      subst k
      rfl
    · have h := Nat.mul_le_mul_right L (show c+1 ≤ a from hl)
      rw [Nat.succ_mul] at h
      omega

-- Bound the generating polynomial from below by summing the tangent at n.
private theorem tangent {t : ℝ} (ht : 0 < t) (hu : t < 1) (n k : ℕ) :
    (1 + ((k:ℝ)-n)*Real.log t) * t^n ≤ t^(k-1) := by
  have h : (k:ℝ)*Real.log t ≤ ((k-1:ℕ):ℝ)*Real.log t :=
    mul_le_mul_of_nonpos_right (Nat.cast_le.mpr (Nat.sub_le k 1))
      (Real.log_nonpos ht.le hu.le)
  calc
    _ ≤ Real.exp (((k:ℝ)-n)*Real.log t) * t^n := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg ht.le _)
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = Real.exp ((k:ℝ)*Real.log t) := by
      conv_lhs =>
        rhs
        rw [← Real.exp_log ht, ← Real.exp_nat_mul]
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (((k-1:ℕ):ℝ)*Real.log t) := Real.exp_le_exp.mpr h
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log ht]

private theorem weighted_lower {n B : ℕ} (hB : 0 < B) {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (w : ℕ → ℕ) (hav : (∑ a ∈ Finset.range B, w a) ≤ B*n) :
    Real.log B + (n:ℝ)*Real.log t ≤
      Real.log (∑ a ∈ Finset.range B, t^(w a-1)) := by
  have hs : (∑ a ∈ Finset.range B, (w a:ℝ)) ≤ (B:ℝ)*n := by
    exact_mod_cast hav
  have hh : (B:ℝ) ≤ ∑ a ∈ Finset.range B, (1 + ((w a:ℝ)-n)*Real.log t) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one]
    exact le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr hs) (Real.log_nonpos ht.le hu.le))
  have he : (B:ℝ)*t^n ≤ ∑ a ∈ Finset.range B, t^(w a-1) := by
    apply le_trans (mul_le_mul_of_nonneg_right hh (pow_nonneg ht.le _))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun a _ => tangent ht hu n (w a))
  have hlog := Real.log_le_log (mul_pos (Nat.cast_pos.mpr hB) (pow_pos ht n)) he
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog

-- Interpolation now forces more than 2*R windows with at most one prime.
private theorem sparse_count {B n : ℕ} {δ R : ℝ} (hB : 0 < B) (hd : 0 < δ)
    (w : ℕ → ℕ) (hav : (∑ a ∈ Finset.range B, w a) ≤ B*n)
    (hlog : (1+δ)*n ≤ Real.log B)
    (hc : Real.log (3*R) < δ*n/4) (hR : 0 < R)
    (h : let P := fun t : ℝ => ∑ a ∈ Finset.range B, t^(w a-1)
         let t := (1 + δ/4)⁻¹
         Real.log (P t) ≤ t * Real.log B +
           (1-t)*(Real.log (P 0 + R) + δ*n/2)) :
    2*R < (((Finset.range B).filter (fun a => w a ≤ 1)).card : ℝ) := by
  let t := (1 + δ/4)⁻¹
  let P := fun s : ℝ => ∑ a ∈ Finset.range B, s^(w a-1)
  have ht : 0 < t := by unfold t; positivity
  have hu : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hb : -(Real.log t) ≤ (1-t)*(1+δ/4) := by
    have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv, show t⁻¹ = 1 + δ/4 by simp [t]] at hi
    have he : t * (1 + δ/4) = 1 := inv_mul_cancel₀ (by positivity)
    linarith
  have hp : P 0 = (((Finset.range B).filter (fun a => w a ≤ 1)).card : ℝ) := by
    unfold P
    calc
      _ = ∑ a ∈ Finset.range B, (if w a ≤ 1 then (1:ℝ) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : w a ≤ 1
        · simp [ha, Nat.sub_eq_zero_of_le ha]
        · simp [ha, zero_pow (show w a-1 ≠ 0 by omega)]
      _ = _ := by rw [← Finset.sum_filter]; simp
  by_contra! hl
  rw [← hp] at hl
  have hp0 : 0 ≤ P 0 := by rw [hp]; positivity
  have upper : Real.log (P 0 + R) < δ*n/4 :=
    lt_of_le_of_lt (Real.log_le_log (by positivity) (by linarith)) hc
  have hi : Real.log (P t) ≤ t * Real.log B +
      (1-t)*(Real.log (P 0 + R) + δ*n/2) := h
  have hlower : Real.log B + (n:ℝ)*Real.log t ≤ Real.log (P t) :=
    weighted_lower hB ht hu w hav
  have hm := mul_lt_mul_of_pos_left upper (sub_pos.mpr hu)
  have hmin := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hu.le)
  have hbd := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) n)
  linarith

private theorem eventual_square {δ C : ℝ} (hd : 0 < δ) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C * (n:ℝ)^2 < Real.exp (δ*n) := by
  have he := Real.one_lt_exp_iff.mpr hd
  have hh := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2 he).def
    (show (0:ℝ) < 1/(2*C) by positivity)
  filter_upwards [hh] with n hn
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n:ℝ)),
    abs_of_pos (pow_pos (Real.exp_pos δ) n)] at hn
  rw [mul_comm δ, Real.exp_nat_mul]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hn
  linarith [pow_pos (Real.exp_pos δ) n]

private theorem choose_blocks (I : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ 3 + (1+δ)*I < δ * (Real.log k - 2) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp ((3 + (1+δ)*I)/δ + 2))
  have hpos := (Real.exp_pos _).trans hk
  have hlog := (Real.lt_log_iff_exp_lt hpos).mpr hk
  refine ⟨k,Nat.cast_pos.mp hpos,?_⟩
  rw [mul_comm δ, ← div_lt_iff₀ hd]
  linarith

private theorem window_bounds {n B i k : ℕ} {δ x : ℝ} (hn : 2 ≤ n) (hd : 0 < δ)
    (hB : B = ⌈Real.exp ((1+δ)*n)⌉₊) (hi : i ∈ Finset.range k)
    (hc : 2*((k:ℝ)+1)*(n:ℝ)^2 < Real.exp (δ*n))
    (hx : Real.exp ((1+2*δ)*n) ≤ x) (a : ℕ) (ha : a ∈ Finset.range B) :
    2 ≤ (i+1)*(B*n^2) + a*n^2 ∧ (((i+1)*(B*n^2) + a*n^2 + n^2 : ℕ):ℝ) < x := by
  have haB := Finset.mem_range.mp ha
  have hi' := Finset.mem_range.mp hi
  have hBpos : 0 < B := by omega
  have hn₂ : 2 ≤ n^2 := by nlinarith
  have hm : n^2 ≤ B*n^2 := Nat.le_mul_of_pos_left _ hBpos
  have hl : B*n^2 ≤ (i+1)*(B*n^2) := Nat.le_mul_of_pos_left _ (by omega)
  constructor
  · omega
  have hN : (i+1)*(B*n^2) + a*n^2 + n^2 ≤ (k+1)*(B*n^2) := by
    rw [Nat.succ_mul k, Nat.add_assoc, ← Nat.succ_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hi') (Nat.mul_le_mul_right _ haB)
  have hceil : (B:ℝ) ≤ 2 * Real.exp ((1+δ)*n) := by
    rw [hB]
    have h := Nat.ceil_lt_add_one (Real.exp_pos ((1+δ)*n)).le
    have h' : 1 ≤ Real.exp ((1+δ)*n) := Real.one_le_exp_iff.mpr (by positivity)
    linarith
  calc
    _ ≤ (((k+1)*(B*n^2) : ℕ):ℝ) := Nat.cast_le.mpr hN
    _ = ((k:ℝ)+1)*((B:ℝ)*(n:ℝ)^2) := by push_cast; rfl
    _ ≤ ((k:ℝ)+1)*(2*Real.exp ((1+δ)*n)*(n:ℝ)^2) := by gcongr
    _ = 2*((k:ℝ)+1)*(n:ℝ)^2*Real.exp ((1+δ)*n) := by ring
    _ < Real.exp (δ*n)*Real.exp ((1+δ)*n) :=
      mul_lt_mul_of_pos_right hc (Real.exp_pos _)
    _ = Real.exp ((1+2*δ)*n) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := hx

-- Select n by rounding down log x / (1+2δ). The unused slack pays for
-- rounding, the block endpoints, and the possible loss inside a singleton.
private theorem shrink {δ y : ℝ} {n : ℕ} (hd : 0 < δ) (hd' : δ < 1/16)
    (hy : 0 ≤ y) (hn : (1+2*δ)/δ ≤ (n:ℝ))
    (hb : y / (1+2*δ) < (n:ℝ)+1) :
    (1-8*δ)*y^2 ≤ (1-δ)*(n:ℝ)^2 := by
  have h₁ := (div_le_iff₀ hd).mp hn
  have h₂ := (div_lt_iff₀ (by positivity : 0 < 1+2*δ)).mp hb
  have h₃ : y ≤ (1+3*δ)*(n:ℝ) := by linarith
  have h₄ : (1+3*δ)^2 ≤ 1+7*δ := by nlinarith
  have h₅ : (1-8*δ)*(1+3*δ)^2 ≤ 1-δ := by
    have hnew := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1-8*δ by linarith)
    nlinarith
  calc
    _ ≤ (1-8*δ)*((1+3*δ)*(n:ℝ))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy h₃ 2) (by linarith)
    _ = (1-8*δ)*(1+3*δ)^2*(n:ℝ)^2 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h₅ (sq_nonneg _)

private theorem transfer {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1/16)
    (h : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, Real.exp ((1+2*δ)*n) ≤ x →
      (1-δ)*(n:ℝ)^2 ≤ (sup_primeGap x:ℝ)) :
    ∀ᶠ x : ℝ in atTop, (1-8*δ)*(Real.log x)^2 ≤ (sup_primeGap x:ℝ) := by
  have hp : 0 < 1+2*δ := by positivity
  have ht : Tendsto (fun x => ⌊Real.log x / (1+2*δ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.atTop_div_const hp)
  have hs : ∀ᶠ n : ℕ in atTop, (1+2*δ)/δ ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually h, ht.eventually hs] with x hx hb hn
  let n := ⌊Real.log x / (1+2*δ)⌋₊
  have hy := (Real.log_pos hx).le
  have he : Real.exp ((1+2*δ)*n) ≤ x := by
    have hle := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hy hp.le))
    rw [mul_comm]
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log (by linarith))
  exact (shrink hd hd' hy hn (Nat.lt_floor_add_one _)).trans (hb x he)

-- Prime-count estimates for disjoint windows of length n². Each block has B windows.
-- The block index i is fixed before n grows. Both estimates may discard a finite
-- prefix of indices. Neither needs a prime number theorem in progressions.

-- The constant coefficient combines windows containing zero or one prime.
-- Interpolate log P at a single point, allowing an additive error at the origin.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/16 → ∀ᶠ i : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    let B := ⌈Real.exp ((1+δ)*n)⌉₊
    let v := fun a : ℕ => (i+1)*(B*n^2) + a*n^2
    let w := fun a : ℕ =>
      ((Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)).card
    let P := fun t : ℝ => ∑ a ∈ Finset.range B, t^(w a-1)
    let t := (1 + δ/4)⁻¹
    Real.log (P t) ≤ t * Real.log B +
      (1-t)*(Real.log (P 0 + (n:ℝ)^2 * Real.exp (δ*n/8)) + δ*n/2)

-- For singleton windows, u is the normalized offset of the lone prime.
-- The empirical moments of the longer distance may lose any fixed power of m.
-- There is no lower bound on the number of singleton windows in this input.
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/16 → ∀ᶠ i : ℕ in atTop, ∃ d : ℕ, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
    let B := ⌈Real.exp ((1+δ)*n)⌉₊
    let v := fun a : ℕ => (i+1)*(B*n^2) + a*n^2
    let W := fun a : ℕ => (Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)
    let S := (Finset.range B).filter (fun a => (W a).card = 1)
    let u := fun a : ℕ => (∑ j ∈ W a, ((j:ℝ)+1)) / (n:ℝ)^2
    (S.card:ℝ) ≤ (n:ℝ)^2 * Real.exp (δ*n/8) + ((m:ℝ)+2)^d * ∑ a ∈ S, (max (u a) (1-u a)) ^ m

-- Make both estimates simultaneous over the fixed finite set of block indices.
-- Only then select the block, which is allowed to depend on n.
theorem main : H1 → H2 → OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 ε hε hε'
  let δ := ε/8
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/16 := by unfold δ; linarith
  have h8 : 8*δ = ε := by unfold δ; ring
  rw [← h8]
  apply transfer hd hd'
  obtain ⟨I,hI⟩ := eventually_atTop.1 ((h1 δ hd hd').and (h2 δ hd hd'))
  choose! d hs₂ using fun i (hi : I ≤ i) => (hI i hi).2
  choose m hm using fun i => small_moment (show 0 ≤ 1-δ by linarith)
    (show 1-δ < 1 by linarith) (d i)
  obtain ⟨k,hk,hbig⟩ := choose_blocks I hd
  let T := (Finset.range k).filter (fun i => I ≤ i)
  have ha := T.eventually_all.mpr (fun i hi => (hI i (Finset.mem_filter.mp hi).2).1)
  have hb := T.eventually_all.mpr (fun i hi => hs₂ i (Finset.mem_filter.mp hi).2 (m i))
  have hc := eventual_square hd (show 0 < 2*((k:ℝ)+1) by positivity)
  have hr := eventual_square (show 0 < δ/8 by positivity) (show (0:ℝ)<3 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ), ha, hb, hc, hr] with n hn h₁ h₂ hc' hr'
  intro x hx
  let B := ⌈Real.exp ((1+δ)*n)⌉₊
  have hBl : Real.exp ((1+δ)*n) ≤ B := Nat.le_ceil _
  have hB : 0 < B := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hBl)
  have hn' : 0 < n := by omega
  have hlog := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr hB)).mpr hBl
  have hml : (1+δ)*n ≤ Real.log (↑(B*n^2 : ℕ)) := by
    refine hlog.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr ?_))
    exact Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨i,hi,hIi,hl⟩ := light_block hn' hB hk hd hbig hml
  have hiT : i ∈ T := Finset.mem_filter.mpr ⟨hi,hIi⟩
  let v := fun a : ℕ => (i+1)*(B*n^2) + a*n^2
  let w := fun a : ℕ => ((Finset.range (n^2)).filter (fun j => (v a+1+j).Prime)).card
  have hav : (∑ a ∈ Finset.range B, w a) ≤ B*n := (pack (i := i)).trans hl
  let R := (n:ℝ)^2 * Real.exp (δ*n/8)
  have hR : 0 < R := by unfold R; positivity
  have hs : Real.log (3*R) < δ*n/4 := by
    have hs' : Real.log (3*(n:ℝ)^2) < δ/8*n :=
      (Real.log_lt_iff_lt_exp (by positivity)).mpr hr'
    unfold R
    rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_exp]
    linarith
  have hw := sparse_count hB hd w hav hlog hs hR (h₁ i hiT)
  exact gap_of_sparse hn' v (by linarith) (hm i)
    (window_bounds hn hd (B := B) rfl hi hc' hx) hw (h₂ i hiT)

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_R1_H2_R1_H2_R1
