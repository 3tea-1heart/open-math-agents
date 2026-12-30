import OMAStatements.S_mo_405261_c2
namespace OMA.P_mo_405261_c2
open Finset Filter

/-! ### counting -/

noncomputable def cnt (S : Finset ℕ) (y : ℝ) : ℕ := #{k ∈ Icc 1 ⌊y⌋₊ | ∀ p ∈ S, ¬ p ∣ k}

lemma cnt_insert (S : Finset ℕ) (p : ℕ) (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime) (hpS : p ∉ S)
    (y : ℝ) : cnt S y = cnt (insert p S) y + cnt S (y / p) := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (s := {k ∈ Icc 1 ⌊y⌋₊ | ∀ q ∈ S, ¬ q ∣ k})
    (fun k => ¬ p ∣ k)]
  congr 1
  · congr 1
    ext k
    simp only [mem_filter, mem_insert, forall_eq_or_imp]
    tauto
  · rw [Nat.floor_div_natCast]
    symm
    apply Finset.card_bij (fun j _ => p * j)
    · intro j hj
      simp only [mem_filter, mem_Icc, not_not] at hj ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hj
      refine ⟨⟨⟨Nat.mul_pos hp.pos h1, ?_⟩, ?_⟩, dvd_mul_right _ _⟩
      · rw [Nat.le_div_iff_mul_le hp.pos] at h2; linarith [mul_comm p j]
      · intro q hq hd
        rcases (hS q hq).dvd_mul.1 hd with h | h
        · rw [(Nat.prime_dvd_prime_iff_eq (hS q hq) hp).1 h] at hq
          exact hpS hq
        · exact h3 q hq h
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    · intro k hk
      simp only [mem_filter, mem_Icc, not_not] at hk
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, j, rfl⟩ := hk
      refine ⟨j, ?_, rfl⟩
      simp only [mem_filter, mem_Icc]
      refine ⟨⟨Nat.pos_of_mul_pos_left h1, ?_⟩, fun q hq hd => h3 q hq (hd.mul_left _)⟩
      rw [Nat.le_div_iff_mul_le hp.pos]; linarith [mul_comm p j]

lemma cnt_bound (S : Finset ℕ) : (∀ q ∈ S, q.Prime) → ∀ y : ℝ, 0 ≤ y →
    |(cnt S y : ℝ) - y * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)| ≤ 2 ^ #S := by
  induction S using Finset.induction_on with
  | empty =>
    intro _ y hy
    have h1 := Nat.floor_le hy
    have h2 := Nat.lt_floor_add_one y
    simp only [cnt, notMem_empty, IsEmpty.forall_iff, implies_true, filter_true, Nat.card_Icc,
      prod_empty, card_empty, pow_zero, add_tsub_cancel_right]
    rw [abs_le]; constructor <;> linarith
  | insert p S hpS ih =>
    intro hS y hy
    have hp : p.Prime := hS p (mem_insert_self _ _)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have h1 := ih hS' y hy
    have h2 := ih hS' (y / p) (by positivity)
    have h3 : (cnt S y : ℝ) = cnt (insert p S) y + cnt S (y / p) := by
      exact_mod_cast cnt_insert S p hp hS' hpS y
    rw [prod_insert hpS, card_insert_of_notMem hpS, pow_succ]
    rw [abs_le] at *
    have h4 : y / p * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) = y * (p : ℝ)⁻¹ * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
      rw [div_eq_mul_inv]
    rw [h4] at h2
    have h5 : y * ((1 - (p : ℝ)⁻¹) * ∏ p ∈ S, (1 - (p : ℝ)⁻¹)) =
      y * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) - y * (p : ℝ)⁻¹ * ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by ring
    rw [h5]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma count_coprime (n : ℕ) (hn : 0 < n) (y : ℝ) (hy : 0 ≤ y) :
    |(#{k ∈ Icc 1 ⌊y * n⌋₊ | Nat.Coprime k n} : ℝ) - y * Nat.totient n| ≤
      2 ^ #n.primeFactors := by
  have h := cnt_bound n.primeFactors (fun q hq => Nat.prime_of_mem_primeFactors hq) (y * n)
    (by positivity)
  have h1 : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := Nat.totient_eq_mul_prod_factors n
    have h2 : (((Nat.totient n : ℚ)) : ℝ) = ((n * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
      rw [this]
    push_cast at h2
    exact h2
  have h2 : cnt n.primeFactors (y * n) = #{k ∈ Icc 1 ⌊y * n⌋₊ | Nat.Coprime k n} := by
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro k _
    constructor
    · intro h
      refine Nat.Coprime.symm (Nat.coprime_of_dvd ?_)
      intro p hp hpn hpk
      exact h p (Nat.mem_primeFactors.2 ⟨hp, hpn, hn.ne'⟩) hpk
    · intro h p hp hpk
      have hp' := Nat.mem_primeFactors.1 hp
      exact hp'.1.one_lt.ne' (Nat.dvd_one.1 (h ▸ Nat.dvd_gcd hpk hp'.2.1))
  rw [h2] at h
  rw [h1, ← mul_assoc]
  exact h

lemma local_bound (p a : ℕ) (hp : p.Prime) (ha : 0 < a) :
    16 * p ^ a ≤ ((if p = 2 then 32 else 1) * (if p = 3 then 3 else 1)) *
      (p ^ (a - 1) * (p - 1)) ^ 4 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  have hp1 : 1 ≤ p ^ b := Nat.one_le_pow _ _ hp.pos
  have hp4 : p ^ b ≤ (p ^ b) ^ 4 := Nat.le_self_pow (by norm_num) _
  rw [mul_pow, pow_succ]
  by_cases h2 : p = 2
  · subst h2; norm_num; omega
  by_cases h3 : p = 3
  · subst h3; norm_num; omega
  have h5 : 5 ≤ p := by
    have := hp.two_le
    by_contra h
    have : p = 4 := by omega
    subst this; revert hp; decide
  rw [if_neg h2, if_neg h3]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [add_tsub_cancel_right]
  have hq : 4 ≤ q := by omega
  have h6 : 16 * (q + 1) ≤ q ^ 4 := by
    have : 4 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
    calc 16 * (q + 1) ≤ 4 ^ 3 * q := by omega
      _ ≤ q ^ 3 * q := Nat.mul_le_mul_right _ this
      _ = q ^ 4 := by ring
  calc 16 * ((q + 1) ^ b * (q + 1)) = (q + 1) ^ b * (16 * (q + 1)) := by ring
    _ ≤ ((q + 1) ^ b) ^ 4 * q ^ 4 := Nat.mul_le_mul hp4 h6
    _ = _ := by ring

lemma global_bound (n : ℕ) (hn : 0 < n) :
    16 ^ #n.primeFactors * n ≤ 96 * (Nat.totient n) ^ 4 := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_factorization_pow_eq_self hn.ne').symm
  have h2 : Nat.totient n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) :=
    Nat.totient_eq_prod_factorization hn.ne'
  have h3 : ∏ p ∈ n.primeFactors, ((if p = 2 then 32 else 1) * (if p = 3 then 3 else 1)) ≤ 96 := by
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']
    split_ifs <;> norm_num
  calc 16 ^ #n.primeFactors * n
      = ∏ p ∈ n.primeFactors, 16 * p ^ n.factorization p := by
        rw [prod_mul_distrib, prod_const, ← h1]
    _ ≤ ∏ p ∈ n.primeFactors, ((if p = 2 then 32 else 1) * (if p = 3 then 3 else 1)) *
      (p ^ (n.factorization p - 1) * (p - 1)) ^ 4 := by
        apply Finset.prod_le_prod' 
        intro p hp
        have hp' := Nat.mem_primeFactors.1 hp
        exact local_bound p _ hp'.1 (hp'.1.factorization_pos_of_dvd hn.ne' hp'.2.1)
    _ = (∏ p ∈ n.primeFactors, ((if p = 2 then 32 else 1) * (if p = 3 then 3 else 1))) *
        (Nat.totient n) ^ 4 := by
        rw [prod_mul_distrib, prod_pow, ← h2]
    _ ≤ _ := Nat.mul_le_mul_right _ h3

lemma err_tendsto : Tendsto (fun n : ℕ => (2 : ℝ) ^ #n.primeFactors / Nat.totient n) atTop
    (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (96 / ε ^ 4)
  refine ⟨N + 1, fun n hn => ?_⟩
  have hn0 : 0 < n := by omega
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  refine lt_of_pow_lt_pow_left₀ 4 hε.le ?_
  have hb : (16 : ℝ) ^ #n.primeFactors * n ≤ 96 * (Nat.totient n : ℝ) ^ 4 := by
    exact_mod_cast global_bound n hn0
  have h16 : ((2 : ℝ) ^ #n.primeFactors) ^ 4 = 16 ^ #n.primeFactors := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [div_pow, h16, div_lt_iff₀ (by positivity)]
  have hNn : 96 / ε ^ 4 < n := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n))
  rw [div_lt_iff₀ (by positivity)] at hNn
  have : (96 : ℝ) * (Nat.totient n : ℝ) ^ 4 < (n * ε ^ 4) * (Nat.totient n : ℝ) ^ 4 := by
    gcongr
  nlinarith

noncomputable def avg (g : ℝ → ℝ) (n : ℕ) : ℝ := (1 / (Nat.totient n : ℝ)) *
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n), g ((k : ℝ) / n)

lemma avg_ind (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (avg (fun x => if a < x ∧ x ≤ b then 1 else 0)) atTop (nhds (b - a)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h0 : Tendsto (fun n : ℕ => 2 * ((2 : ℝ) ^ #n.primeFactors / Nat.totient n)) atTop
    (nhds 0) := by simpa using err_tendsto.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hA := count_coprime n hn a ha
  have hB := count_coprime n hn b (ha.trans hab)
  have key : ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n),
      (if a < (k : ℝ) / n ∧ (k : ℝ) / n ≤ b then (1 : ℝ) else 0) =
      (#{k ∈ Icc 1 ⌊b * n⌋₊ | Nat.Coprime k n} : ℝ) - #{k ∈ Icc 1 ⌊a * n⌋₊ | Nat.Coprime k n} := by
    rw [eq_sub_iff_add_eq, Finset.sum_boole, ← Nat.cast_add]
    congr 1
    rw [← Finset.card_filter_add_card_filter_not (s := {k ∈ Icc 1 ⌊b * n⌋₊ | Nat.Coprime k n})
      (fun k => a < (k : ℝ) / n)]
    have hbn : 0 ≤ b * n := by nlinarith
    congr 1
    · congr 1
      ext k
      simp only [mem_filter, mem_Icc, Nat.le_floor_iff hbn, div_le_iff₀ hn']
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
        exact ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩
      · rintro ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩
        refine ⟨⟨⟨h1, ?_⟩, h3⟩, h4, h5⟩
        have : (k : ℝ) ≤ n := by nlinarith
        exact_mod_cast this
    · congr 1
      ext k
      simp only [mem_filter, mem_Icc, Nat.le_floor_iff hbn, Nat.le_floor_iff (by positivity : 0 ≤ a * n),
        not_lt, div_le_iff₀ hn']
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨h1, by nlinarith⟩, h3⟩, h2⟩
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h3⟩
  unfold avg
  rw [key, Real.dist_eq, one_div, inv_mul_eq_div, div_sub' hφ.ne', abs_div, abs_of_pos hφ,
    ← mul_div_assoc]
  gcongr
  rw [abs_le] at *
  constructor <;> nlinarith [hA.1, hA.2, hB.1, hB.2]

/-! ### Riemann sums over uniform partitions -/
lemma cell (N : ℕ) (hN : 0 < N) (x : ℝ) (h0 : 0 < x) (h1 : x ≤ 1) :
    ∃ i < N, (i : ℝ) / N < x ∧ x ≤ ((i : ℝ) + 1) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx : 0 < x * N := by positivity
  have hc : 0 < ⌈x * N⌉₊ := Nat.ceil_pos.2 hx
  obtain ⟨i, hi⟩ : ∃ i, ⌈x * N⌉₊ = i + 1 := ⟨⌈x * N⌉₊ - 1, by omega⟩
  have h2 : x * N ≤ (i : ℝ) + 1 := by
    have := Nat.le_ceil (x * N); rw [hi] at this; exact_mod_cast this
  have h3 : (i : ℝ) < x * N := Nat.lt_ceil.1 (by omega)
  have h4 : ⌈x * N⌉₊ ≤ N := Nat.ceil_le.2 (by nlinarith)
  exact ⟨i, by omega, (div_lt_iff₀ hNr).2 h3, (le_div_iff₀ hNr).2 h2⟩

open OMA.S_mo_405261_c2 in
lemma uniform (f : ℝ → ℝ) (h : RiemannIntegrable f) : ∃ I : ℝ, ∀ ε > 0, ∃ N : ℕ, 0 < N ∧
    ∀ t : ℕ → ℝ, (∀ i < N, (i : ℝ) / N ≤ t i ∧ t i ≤ ((i : ℝ) + 1) / N) →
      |∑ i ∈ range N, f (t i) / N - I| ≤ ε := by
  classical
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun ε hε => ?_⟩
  obtain ⟨r, hr, H⟩ := BoxIntegral.hasIntegral_iff.1 hI ε hε
  have hrc : ∀ x, r 0 x = r 0 0 := hr 0 rfl
  have hd : (0 : ℝ) < (r 0 0 : ℝ) := (r 0 0).2
  obtain ⟨N0, hN0⟩ := exists_nat_one_div_lt hd
  set N := N0 + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNd : 1 / (N : ℝ) < (r 0 0 : ℝ) := by simpa [hNdef] using hN0
  refine ⟨N, hN, fun t ht => ?_⟩
  let J : ℕ → BoxIntegral.Box (Fin 1) := fun i =>
    ⟨fun _ => (i : ℝ) / N, fun _ => ((i : ℝ) + 1) / N, fun _ => by gcongr; linarith⟩
  have hJinj : Function.Injective J := by
    intro i j hij
    have h1 : (J i).lower 0 = (J j).lower 0 := by rw [hij]
    have h2 : (i : ℝ) / N = (j : ℝ) / N := h1
    have h3 := (div_left_inj' hNr.ne').1 h2
    exact_mod_cast h3
  have hJmem : ∀ i (x : Fin 1 → ℝ), x ∈ J i ↔ (i : ℝ) / N < x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N := by
    intro i x
    rw [BoxIntegral.Box.mem_def]
    constructor
    · intro h; exact h 0
    · intro h k; rw [Subsingleton.elim k 0]; exact h
  have hUmem : ∀ (x : Fin 1 → ℝ), x ∈ unitBox ↔ 0 < x 0 ∧ x 0 ≤ 1 := by
    intro x
    rw [BoxIntegral.Box.mem_def]
    constructor
    · intro h; exact h 0
    · intro h k; rw [Subsingleton.elim k 0]; exact h
  have hbd : ∀ i < N, (0 : ℝ) ≤ (i : ℝ) / N ∧ ((i : ℝ) + 1) / N ≤ 1 := by
    intro i hi
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hNr]
    exact_mod_cast hi
  let tg : BoxIntegral.Box (Fin 1) → Fin 1 → ℝ := fun K =>
    fun _ => if h : ∃ i, i < N ∧ J i = K then t h.choose else 0
  have htg : ∀ i < N, tg (J i) = fun _ => t i := by
    intro i hi
    have hex : ∃ j, j < N ∧ J j = J i := ⟨i, hi, rfl⟩
    funext _
    simp only [tg]
    rw [dif_pos hex, hJinj hex.choose_spec.2]
  let P : BoxIntegral.TaggedPrepartition unitBox :=
    { boxes := (range N).image J
      le_of_mem' := by
        intro K hK
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hK
        have hi' := hbd i (mem_range.1 hi)
        intro x hx
        rw [hJmem] at hx
        rw [hUmem]
        exact ⟨hi'.1.trans_lt hx.1, hx.2.trans hi'.2⟩
      pairwiseDisjoint := by
        intro K hK L hL hKL
        obtain ⟨i, hi, rfl⟩ := mem_image.1 (mem_coe.1 hK)
        obtain ⟨j, hj, rfl⟩ := mem_image.1 (mem_coe.1 hL)
        refine Set.disjoint_left.2 ?_
        intro x hx hx'
        have h1 := (hJmem i x).1 hx
        have h2 := (hJmem j x).1 hx'
        apply hKL
        congr 1
        have h3 : (i : ℝ) < j + 1 := by
          have := h1.1.trans_le h2.2
          rwa [div_lt_div_iff_of_pos_right hNr] at this
        have h4 : (j : ℝ) < i + 1 := by
          have := h2.1.trans_le h1.2
          rwa [div_lt_div_iff_of_pos_right hNr] at this
        have h3' : i < j + 1 := by exact_mod_cast h3
        have h4' : j < i + 1 := by exact_mod_cast h4
        omega
      tag := tg
      tag_mem_Icc := by
        intro K
        have : 0 ≤ tg K 0 ∧ tg K 0 ≤ 1 := by
          simp only [tg]
          split_ifs with h
          · have h1 := h.choose_spec.1
            have h2 := ht _ h1
            have h3 := hbd _ h1
            exact ⟨h3.1.trans h2.1, h2.2.trans h3.2⟩
          · norm_num
        rw [BoxIntegral.Box.Icc_def]
        exact ⟨fun k => by rw [Subsingleton.elim k 0]; exact this.1,
          fun k => by rw [Subsingleton.elim k 0]; exact this.2⟩ }
  have hIcc : ∀ i (x : Fin 1 → ℝ), x ∈ BoxIntegral.Box.Icc (J i) →
      (i : ℝ) / N ≤ x 0 ∧ x 0 ≤ ((i : ℝ) + 1) / N := by
    intro i x hx
    rw [BoxIntegral.Box.Icc_def] at hx
    exact ⟨hx.1 0, hx.2 0⟩
  have hbase : BoxIntegral.IntegrationParams.Riemann.MemBaseSet unitBox 0 (r 0) P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro K hK
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hK
      have hi := mem_range.1 hi
      intro x hx
      have hx' := hIcc i x hx
      have hti := ht i hi
      rw [hrc, Metric.mem_closedBall]
      change dist x (tg (J i)) ≤ _
      rw [htg i hi, dist_pi_le_iff hd.le]
      intro k
      rw [Subsingleton.elim k 0, Real.dist_eq]
      rw [add_div] at hx' hti
      rw [abs_le]; constructor <;> linarith [hx'.1, hx'.2, hti.1, hti.2]
    · intro _ K hK
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hK
      have hi := mem_range.1 hi
      change tg (J i) ∈ _
      rw [htg i hi, BoxIntegral.Box.Icc_def]
      exact ⟨fun _ => (ht i hi).1, fun _ => (ht i hi).2⟩
    · intro h; exact absurd h (by simp [BoxIntegral.IntegrationParams.Riemann])
    · intro h; exact absurd h (by simp [BoxIntegral.IntegrationParams.Riemann])
  have hpart : BoxIntegral.TaggedPrepartition.IsPartition P := by
    intro x hx
    obtain ⟨i, hi, h1, h2⟩ := cell N hN (x 0) ((hUmem x).1 hx).1 ((hUmem x).1 hx).2
    exact ⟨J i, mem_image.2 ⟨i, mem_range.2 hi, rfl⟩, (hJmem i x).2 ⟨h1, h2⟩⟩
  have := H 0 P hbase hpart
  rw [Real.dist_eq] at this
  convert this using 3
  unfold BoxIntegral.integralSum
  change _ = ∑ K ∈ (range N).image J, _
  rw [sum_image (fun _ _ _ _ h => hJinj h)]
  refine sum_congr rfl fun i hi => ?_
  change _ = (BoxIntegral.BoxAdditiveMap.volume (J i)) (f (tg (J i) 0))
  rw [htg i (mem_range.1 hi), BoxIntegral.BoxAdditiveMap.volume_apply]
  simp only [J, univ_unique, prod_const, card_singleton, pow_one, smul_eq_mul]
  ring

lemma upper (f : ℝ → ℝ) (I ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 0 < N)
    (h : ∀ t : ℕ → ℝ, (∀ i < N, (i : ℝ) / N ≤ t i ∧ t i ≤ ((i : ℝ) + 1) / N) →
      |∑ i ∈ range N, f (t i) / N - I| ≤ ε) :
    ∃ M : ℕ → ℝ, (∀ i < N, ∀ x, (i : ℝ) / N ≤ x → x ≤ ((i : ℝ) + 1) / N → f x ≤ M i) ∧
      ∑ i ∈ range N, M i / N ≤ I + 2 * ε := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : ∀ i : ℕ, (i : ℝ) / N ≤ ((i : ℝ) + 1) / N := fun i => by gcongr; linarith
  have hbdd : ∀ i < N, BddAbove (f '' Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) := by
    intro i hi
    refine ⟨f ((i : ℝ) / N) + 2 * ε * N, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 := h (fun i => (i : ℝ) / N) (fun j _ => ⟨le_rfl, hle j⟩)
    have h2 := h (Function.update (fun i => (i : ℝ) / N) i x) (by
      intro j _
      by_cases hj : j = i
      · subst hj; simpa using hx
      · simpa [Function.update_of_ne hj] using hle j)
    rw [← add_sum_erase _ _ (mem_range.2 hi)] at h1 h2
    have h3 : ∑ j ∈ (range N).erase i, f (Function.update (fun i : ℕ => (i : ℝ) / N) i x j) / N =
        ∑ j ∈ (range N).erase i, f ((j : ℝ) / N) / N := by
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    rw [h3, Function.update_self] at h2
    rw [abs_le] at h1 h2
    have h4 : f x / N ≤ f ((i : ℝ) / N) / N + 2 * ε := by linarith [h1.1, h2.2]
    rw [div_le_iff₀ hNr, add_mul, div_mul_cancel₀ _ hNr.ne'] at h4
    exact h4
  have hex : ∀ i : ℕ, ∃ t : ℝ, ((i : ℝ) / N ≤ t ∧ t ≤ ((i : ℝ) + 1) / N) ∧
      sSup (f '' Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)) - ε < f t := by
    intro i
    obtain ⟨_, ⟨t, ht, rfl⟩, h1⟩ := exists_lt_of_lt_csSup
      (s := f '' Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N))
      ⟨_, _, ⟨le_rfl, hle i⟩, rfl⟩ (sub_lt_self _ hε)
    exact ⟨t, ht, h1⟩
  choose t ht1 ht2 using hex
  refine ⟨fun i => sSup (f '' Set.Icc ((i : ℝ) / N) (((i : ℝ) + 1) / N)), ?_, ?_⟩
  · intro i hi x h1 h2
    exact le_csSup (hbdd i hi) ⟨x, ⟨h1, h2⟩, rfl⟩
  · have h1 := (abs_le.1 (h t fun i _ => ht1 i)).2
    calc _ ≤ ∑ i ∈ range N, (f (t i) / N + ε / N) := by
          refine sum_le_sum fun i _ => ?_
          rw [← add_div]
          gcongr
          linarith [ht2 i]
      _ = ∑ i ∈ range N, f (t i) / N + ε := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_cancel₀ _ hNr.ne']
      _ ≤ _ := by linarith

/-- step function on the uniform partition -/
noncomputable def stp (N : ℕ) (M : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ range N, M i * (if (i : ℝ) / N < x ∧ x ≤ ((i : ℝ) + 1) / N then 1 else 0)

lemma stp_eq (N : ℕ) (hN : 0 < N) (M : ℕ → ℝ) (i : ℕ) (hi : i < N) (x : ℝ)
    (h1 : (i : ℝ) / N < x) (h2 : x ≤ ((i : ℝ) + 1) / N) : stp N M x = M i := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold stp
  rw [sum_eq_single i]
  · rw [if_pos ⟨h1, h2⟩, mul_one]
  · intro j _ hj
    rw [if_neg, mul_zero]
    rintro ⟨h3, h4⟩
    apply hj
    have h5 : (i : ℝ) < j + 1 := by
      have := h1.trans_le h4
      rwa [div_lt_div_iff_of_pos_right hNr] at this
    have h6 : (j : ℝ) < i + 1 := by
      have := h3.trans_le h2
      rwa [div_lt_div_iff_of_pos_right hNr] at this
    have h3' : i < j + 1 := by exact_mod_cast h5
    have h4' : j < i + 1 := by exact_mod_cast h6
    omega
  · intro h; exact absurd (mem_range.2 hi) h

lemma stp_out (N : ℕ) (hN : 0 < N) (M : ℕ → ℝ) (x : ℝ) (hx : ¬ (0 < x ∧ x ≤ 1)) :
    stp N M x = 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold stp
  refine sum_eq_zero fun i hi => ?_
  rw [if_neg, mul_zero]
  rintro ⟨h1, h2⟩
  apply hx
  refine ⟨lt_of_le_of_lt (by positivity) h1, h2.trans ?_⟩
  rw [div_le_one hNr]
  exact_mod_cast mem_range.1 hi

lemma stp_meas (N : ℕ) (M : ℕ → ℝ) : Measurable (stp N M) := by
  unfold stp
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (Measurable.ite (measurableSet_Ioc (a := (i : ℝ) / N) (b := ((i : ℝ) + 1) / N))
    measurable_const measurable_const).const_mul _

lemma stp_int (N : ℕ) (M : ℕ → ℝ) (hN : 0 < N) :
    MeasureTheory.Integrable (stp N M) ∧ ∫ x, stp N M x = ∑ i ∈ range N, M i / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∀ i : ℕ, (fun x : ℝ => if (i : ℝ) / N < x ∧ x ≤ ((i : ℝ) + 1) / N then (1 : ℝ) else 0) =
      (Set.Ioc ((i : ℝ) / N) (((i : ℝ) + 1) / N)).indicator (fun _ => 1) := by
    intro i; funext x; simp [Set.indicator, Set.mem_Ioc]
  have hi : ∀ i : ℕ, MeasureTheory.Integrable
      (fun x : ℝ => if (i : ℝ) / N < x ∧ x ≤ ((i : ℝ) + 1) / N then (1 : ℝ) else 0) := by
    intro i
    rw [e, MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact MeasureTheory.integrableOn_const (by simp)
  constructor
  · exact MeasureTheory.integrable_finsetSum _ fun i _ => (hi i).const_mul _
  · unfold stp
    rw [MeasureTheory.integral_finsetSum _ fun i _ => (hi i).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [MeasureTheory.integral_const_mul, e, MeasureTheory.integral_indicator measurableSet_Ioc]
    have : ((i : ℝ) + 1) / N - i / N = 1 / N := by ring
    simp [this]
    field_simp

/-- measurability and integral from step functions above and below -/
lemma sandwich (g : ℝ → ℝ) (I : ℝ)
    (h : ∀ ε > 0, ∃ l u : ℝ → ℝ, Measurable l ∧ Measurable u ∧ MeasureTheory.Integrable l ∧
      MeasureTheory.Integrable u ∧ (∀ x, l x ≤ g x) ∧ (∀ x, g x ≤ u x) ∧
      I - ε ≤ ∫ x, l x ∧ ∫ x, u x ≤ I + ε) : ∫ x, g x = I := by
  have hpos : ∀ j : ℕ, (0 : ℝ) < 1 / ((j : ℝ) + 1) := fun j => by positivity
  choose l u hlm hum hli hui hlg hgu hl hu using fun j : ℕ => h _ (hpos j)
  let L : ℝ → ℝ := fun x => ⨆ j, l j x
  let U : ℝ → ℝ := fun x => ⨅ j, u j x
  have hba : ∀ x, BddAbove (Set.range fun j => l j x) :=
    fun x => ⟨g x, by rintro _ ⟨j, rfl⟩; exact hlg j x⟩
  have hbb : ∀ x, BddBelow (Set.range fun j => u j x) :=
    fun x => ⟨g x, by rintro _ ⟨j, rfl⟩; exact hgu j x⟩
  have hLm : Measurable L := Measurable.iSup hlm
  have hUm : Measurable U := Measurable.iInf hum
  have hLg : ∀ x, L x ≤ g x := fun x => ciSup_le fun j => hlg j x
  have hgU : ∀ x, g x ≤ U x := fun x => le_ciInf fun j => hgu j x
  have hlL : ∀ j x, l j x ≤ L x := fun j x => le_ciSup (hba x) j
  have hUu : ∀ j x, U x ≤ u j x := fun j x => ciInf_le (hbb x) j
  have hint : MeasureTheory.Integrable (fun x => U x - L x) := by
    refine ((hui 0).sub (hli 0)).mono (hUm.sub hLm).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have h1 := hLg x; have h2 := hgU x; have h3 := hlL 0 x; have h4 := hUu 0 x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Pi.sub_apply, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]
    linarith
  have hz : ∫ x, (U x - L x) = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
      calc ∫ x, (U x - L x) ≤ ∫ x, (u j x - l j x) :=
            MeasureTheory.integral_mono hint ((hui j).sub (hli j)) fun x => by
              have h3 := hlL j x; have h4 := hUu j x
              show U x - L x ≤ u j x - l j x
              linarith
        _ = (∫ x, u j x) - ∫ x, l j x := MeasureTheory.integral_sub (hui j) (hli j)
        _ ≤ 0 + ε := by linarith [hl j, hu j]
    · exact MeasureTheory.integral_nonneg fun x => by
        have h1 := hLg x; have h2 := hgU x
        show 0 ≤ U x - L x
        linarith
  rw [MeasureTheory.integral_eq_zero_iff_of_nonneg
    (fun x => by have h1 := hLg x; have h2 := hgU x; show 0 ≤ U x - L x; linarith) hint] at hz
  have hae : g =ᵐ[MeasureTheory.volume] L := by
    filter_upwards [hz] with x hx
    have h1 := hLg x; have h2 := hgU x
    have h3 : U x - L x = 0 := hx
    linarith
  have hgi : MeasureTheory.Integrable g := by
    have hgm : MeasureTheory.AEStronglyMeasurable g MeasureTheory.volume :=
      hLm.aestronglyMeasurable.congr hae.symm
    refine ((hui 0).norm.add (hli 0).norm).mono hgm (Eventually.of_forall fun x => ?_)
    have h1 := hlg 0 x; have h2 := hgu 0 x
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (add_nonneg (abs_nonneg (u 0 x)) (abs_nonneg (l 0 x)))]
    rw [abs_le]
    constructor <;> linarith [neg_abs_le (l 0 x), le_abs_self (u 0 x), abs_nonneg (u 0 x),
      abs_nonneg (l 0 x)]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    have := MeasureTheory.integral_mono hgi (hui j) (hgu j)
    linarith [hu j]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    have := MeasureTheory.integral_mono (hli j) hgi (hlg j)
    linarith [hl j]

/-! ### conclusion -/

open OMA.S_mo_405261_c2 in
lemma steps (f : ℝ → ℝ) (h : RiemannIntegrable f) : ∃ I : ℝ, ∀ ε > 0, ∃ N : ℕ, 0 < N ∧
    ∃ m M : ℕ → ℝ,
      (∀ x, stp N m x ≤ (if 0 < x ∧ x ≤ 1 then f x else 0)) ∧
      (∀ x, (if 0 < x ∧ x ≤ 1 then f x else 0) ≤ stp N M x) ∧
      I - ε ≤ ∑ i ∈ range N, m i / N ∧ ∑ i ∈ range N, M i / N ≤ I + ε := by
  obtain ⟨I, hI⟩ := uniform f h
  refine ⟨I, fun ε hε => ?_⟩
  obtain ⟨N, hN, H⟩ := hI (ε / 2) (half_pos hε)
  obtain ⟨M, hM, hMs⟩ := upper f I (ε / 2) (half_pos hε) N hN H
  obtain ⟨m, hm, hms⟩ := upper (fun x => - f x) (-I) (ε / 2) (half_pos hε) N hN (by
    intro t ht
    have h1 := H t ht
    have h2 : ∑ i ∈ range N, -f (t i) / N - -I = -(∑ i ∈ range N, f (t i) / N - I) := by
      simp only [neg_div, sum_neg_distrib]; ring
    rw [h2, abs_neg]; exact h1)
  refine ⟨N, hN, fun i => - m i, M, ?_, ?_, ?_, by linarith⟩
  · intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · obtain ⟨i, hi, h1, h2⟩ := cell N hN x hx.1 hx.2
      rw [if_pos hx, stp_eq N hN _ i hi x h1 h2]
      linarith [hm i hi x h1.le h2]
    · rw [if_neg hx, stp_out N hN _ x hx]
  · intro x
    by_cases hx : 0 < x ∧ x ≤ 1
    · obtain ⟨i, hi, h1, h2⟩ := cell N hN x hx.1 hx.2
      rw [if_pos hx, stp_eq N hN _ i hi x h1 h2]
      exact hM i hi x h1.le h2
    · rw [if_neg hx, stp_out N hN _ x hx]
  · simp only [neg_div, sum_neg_distrib]
    linarith

lemma avg_stp (N : ℕ) (hN : 0 < N) (M : ℕ → ℝ) :
    Tendsto (avg (stp N M)) atTop (nhds (∑ i ∈ range N, M i / N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : avg (stp N M) = fun n => ∑ i ∈ range N, M i *
      avg (fun x => if (i : ℝ) / N < x ∧ x ≤ ((i : ℝ) + 1) / N then 1 else 0) n := by
    funext n
    unfold avg stp
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]; ring
  rw [e]
  refine tendsto_finsetSum _ fun i hi => ?_
  have h1 := avg_ind ((i : ℝ) / N) (((i : ℝ) + 1) / N) (by positivity)
    (by gcongr; linarith) (by
      rw [div_le_one hNr]
      exact_mod_cast mem_range.1 hi)
  have h2 := h1.const_mul (M i)
  have h3 : M i * (((i : ℝ) + 1) / N - i / N) = M i / N := by ring
  rwa [h3] at h2

lemma avg_mono (g h : ℝ → ℝ) (H : ∀ x, g x ≤ h x) (n : ℕ) : avg g n ≤ avg h n := by
  unfold avg
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => H _) (by positivity)

open OMA.S_mo_405261_c2 in
theorem final (f : ℝ → ℝ) (hf : RiemannIntegrable f) :
    Tendsto (avg f) atTop (nhds (∫ x in (0 : ℝ)..1, f x)) := by
  obtain ⟨I, hI⟩ := steps f hf
  have h1 : ∫ x in (0 : ℝ)..1, f x = I := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← MeasureTheory.integral_indicator
      measurableSet_Ioc]
    have e : (Set.Ioc (0 : ℝ) 1).indicator f = fun x => if 0 < x ∧ x ≤ 1 then f x else 0 := by
      funext x; simp [Set.indicator, Set.mem_Ioc]
    rw [e]
    apply sandwich
    intro ε hε
    obtain ⟨N, hN, m, M, h1, h2, h3, h4⟩ := hI ε hε
    have hm := stp_int N m hN
    have hM := stp_int N M hN
    refine ⟨stp N m, stp N M, stp_meas _ _, stp_meas _ _, hm.1, hM.1, h1, h2, ?_, ?_⟩
    · rw [hm.2]; exact h3
    · rw [hM.2]; exact h4
  rw [h1]
  have h2 : avg f = avg (fun x => if 0 < x ∧ x ≤ 1 then f x else 0) := by
    funext n
    unfold avg
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_Icc.1 (mem_filter.1 hk).1
    have hk1 : (0 : ℝ) < k := by exact_mod_cast hk'.1
    have hk2 : (k : ℝ) ≤ n := by exact_mod_cast hk'.2
    have hn : (0 : ℝ) < n := hk1.trans_le hk2
    exact (if_pos ⟨by positivity, (div_le_one hn).2 hk2⟩).symm
  rw [h2, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨N, hN, m, M, h1, h2, h3, h4⟩ := hI (ε / 2) (half_pos hε)
  have a1 := (avg_stp N hN m).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))
  have a2 := (avg_stp N hN M).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (a1.and a2)
  refine ⟨n0, fun n hn => ?_⟩
  obtain ⟨b1, b2⟩ := hn0 n hn.le
  have c1 := avg_mono _ _ h1 n
  have c2 := avg_mono _ _ h2 n
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.P_mo_405261_c2

theorem OMA.solution : type_of% @OMA.S_mo_405261_c2.main := by
  intro f hf
  exact OMA.P_mo_405261_c2.final f hf
