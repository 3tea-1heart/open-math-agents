import OMAReductions.R_Erdos936_erdos_936_variants_factorial_add_one_R3
import Mathlib

/-!
# Direct Bridge Proof `Erdos936.erdos_936.variants.factorial_add_one.R3.H2`

-/

namespace OAI.Erdos936Bridge

def radical (n : ℕ) : ℕ := n.primeFactors.prod id

private lemma radical_pos (n : ℕ) : 0 < radical n :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma prod_sq_dvd_of_prime {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ p ^ 2 ∣ n) : (∏ p ∈ s, p ^ 2) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp' := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime ∧ q ^ 2 ∣ n := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp := (hs' q hq).1
      have hne : p ≠ q := fun heq => hp (heq ▸ hq)
      exact (hp'.1.coprime_iff_not_dvd.mpr fun hd =>
        hne ((Nat.prime_dvd_prime_iff_eq hp'.1 hqp).mp hd)).pow 2 2
    exact hcop.mul_dvd_of_dvd_of_dvd hp'.2 (ih hs')

private lemma radical_sq_le_of_powerful {n : ℕ} (hn : 0 < n) (hp : n.Powerful) :
    radical n ^ 2 ≤ n := by
  have hdvd : radical n ^ 2 ∣ n := by
    unfold radical
    rw [← Finset.prod_pow]
    exact prod_sq_dvd_of_prime fun p h => ⟨Nat.prime_of_mem_primeFactors h, hp p h⟩
  exact Nat.le_of_dvd hn hdvd

private lemma radical_mul_le (a b : ℕ) : radical (a * b) ≤ radical a * radical b := by
  by_cases ha : a = 0
  · subst ha; simpa [radical] using Nat.one_le_iff_ne_zero.mpr (radical_pos b).ne'
  by_cases hb : b = 0
  · subst hb; simpa [radical] using Nat.one_le_iff_ne_zero.mpr (radical_pos a).ne'
  unfold radical
  rw [Nat.primeFactors_mul ha hb]
  have h1 := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors) (f := id)
  have hpos : 0 < (a.primeFactors ∩ b.primeFactors).prod id :=
    Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1).pos
  have hle : (a.primeFactors ∪ b.primeFactors).prod id ≤
      (a.primeFactors ∪ b.primeFactors).prod id * (a.primeFactors ∩ b.primeFactors).prod id :=
    Nat.le_mul_of_pos_right _ hpos
  linarith

private lemma radical_two_pow {n : ℕ} (hn : 0 < n) : radical (2 ^ n) = 2 := by
  unfold radical
  rw [Nat.primeFactors_pow 2 hn.ne', Nat.Prime.primeFactors Nat.prime_two]
  simp

private lemma radical_factorial_le_four_pow (n : ℕ) : radical n.factorial ≤ 4 ^ n := by
  have hsub : n.factorial.primeFactors ⊆ Finset.filter Nat.Prime (Finset.range (n + 1)) := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n.factorial := Nat.dvd_of_mem_primeFactors hp
    have hle : p ≤ n := hpr.dvd_factorial.mp hdvd
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have h1 : radical n.factorial ≤ primorial n := by
    unfold radical primorial
    apply Nat.le_of_dvd (Finset.prod_pos fun _ hp => (Finset.mem_filter.mp hp).2.pos)
    exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
  exact h1.trans (primorial_le_four_pow n)

private lemma pairwise_coprime_one_add {b : ℕ} :
    ({1, b, b + 1} : Set ℕ).Pairwise Nat.Coprime := by
  have hbc : Nat.Coprime b (b + 1) := by
    simp [Nat.coprime_self_add_right]
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact (hxy rfl).elim
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_left _
  · exact Nat.coprime_one_right _
  · exact (hxy rfl).elim
  · exact hbc
  · exact Nat.coprime_one_right _
  · exact hbc.symm
  · exact (hxy rfl).elim

theorem two_pow_add_one_of_abc
    (habc : ∀ (ε : ℝ), 0 < ε → ∃ K,
      ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    Erdos936.EventuallyNotPowerful (2 ^ · + 1) := by
  obtain ⟨K, hK⟩ := habc (1 / 2) (by norm_num)
  set M : ℝ := max 1 (K * (2 : ℝ) ^ ((3 : ℝ) / 2))
  obtain ⟨N, hN⟩ := exists_nat_gt (M ^ (4 : ℕ))
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨max 1 N, fun n hn hpow => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  set c : ℕ := 2 ^ n + 1
  have hc_pos : 0 < c := by positivity
  have hpw : ({1, 2 ^ n, c} : Set ℕ).Pairwise Nat.Coprime := pairwise_coprime_one_add
  have hsum : 1 + 2 ^ n = c := by omega
  have hlt := hK 1 (2 ^ n) c one_pos (by positivity) hc_pos hpw hsum
  have hrad_le : radical (1 * 2 ^ n * c) ≤ 2 * radical c := by
    rw [one_mul]
    calc radical (2 ^ n * c) ≤ radical (2 ^ n) * radical c := radical_mul_le _ _
      _ = 2 * radical c := by rw [radical_two_pow (by omega)]
  have hrc_sq : (radical c : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by
    exact_mod_cast radical_sq_le_of_powerful hc_pos hpow
  have hrc_le : (radical c : ℝ) ≤ (c : ℝ) ^ ((2 : ℝ)⁻¹) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hrc_sq (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa using h1
  have hKpos : 0 < K := pos_of_mul_pos_left ((Nat.cast_pos.mpr hc_pos).trans hlt)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hrad_r : (radical (1 * 2 ^ n * c) : ℝ) ≤ 2 * (c : ℝ) ^ ((2 : ℝ)⁻¹) := by
    calc (radical (1 * 2 ^ n * c) : ℝ)
        ≤ (2 * radical c : ℕ) := by exact_mod_cast hrad_le
      _ = 2 * (radical c : ℝ) := by push_cast; ring
      _ ≤ 2 * (c : ℝ) ^ ((2 : ℝ)⁻¹) := by linarith
  have hc_lt : (c : ℝ) < M * (c : ℝ) ^ ((3 : ℝ) / 4) := by
    have h1 : (radical (1 * 2 ^ n * c) : ℝ) ^ (1 + (1 : ℝ) / 2) ≤
        (2 : ℝ) ^ ((3 : ℝ) / 2) * (c : ℝ) ^ ((3 : ℝ) / 4) := by
      have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 1 + 1 / 2)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← Real.rpow_mul (Nat.cast_nonneg _)] at hp
      convert hp using 2 <;> norm_num
    have hMge : K * (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ M := le_max_right _ _
    calc (c : ℝ)
        < K * (radical (1 * 2 ^ n * c) : ℝ) ^ (1 + (1 : ℝ) / 2) := hlt
      _ ≤ K * ((2 : ℝ) ^ ((3 : ℝ) / 2) * (c : ℝ) ^ ((3 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left h1 hKpos.le
      _ = (K * (2 : ℝ) ^ ((3 : ℝ) / 2)) * (c : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ ≤ M * (c : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hMge (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hc14 : (c : ℝ) ^ ((1 : ℝ) / 4) < M := by
    have hsp : (c : ℝ) ^ ((1 : ℝ) / 4) * (c : ℝ) ^ ((3 : ℝ) / 4) = (c : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hc_pos)]; norm_num
    have hpos34 : 0 < (c : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc_pos) _
    exact lt_of_mul_lt_mul_right (by rwa [hsp]) hpos34.le
  have hc_lt_M4 : (c : ℝ) < M ^ (4 : ℕ) := by
    have hp := pow_lt_pow_left₀ hc14 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num : 4 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at hp
    simpa using hp
  have h2n_ge : (N : ℝ) < (c : ℝ) := by
    have h2 : n < 2 ^ n := Nat.lt_two_pow_self
    have h3 : N < c := by omega
    exact_mod_cast h3
  linarith

private lemma pow_512_le_factorial (k : ℕ) : 512 ^ k ≤ (512 + k).factorial := by
  induction k with
  | zero => exact Nat.factorial_pos 512
  | succ k ih =>
    have h1 : 512 + (k + 1) = (512 + k) + 1 := by omega
    rw [h1, Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul (by omega) ih

theorem factorial_add_one_of_abc
    (habc : ∀ (ε : ℝ), 0 < ε → ∃ K,
      ∀ (a b c : ℕ), 0 < a → 0 < b → 0 < c →
        ({a, b, c} : Set ℕ).Pairwise Nat.Coprime → a + b = c →
        (c : ℝ) < K * (radical (a * b * c) : ℝ) ^ (1 + ε)) :
    Erdos936.EventuallyNotPowerful (fun n => n.factorial + 1) := by
  obtain ⟨K, hK⟩ := habc (1 / 4) (by norm_num)
  set M : ℝ := max 1 K
  obtain ⟨B, hB⟩ := exists_nat_gt (M ^ (3 : ℕ))
  rw [Erdos936.EventuallyNotPowerful, Filter.eventually_atTop]
  refine ⟨512 + 4096 + B, fun n hn hpow => ?_⟩
  set c : ℕ := n.factorial + 1
  have hc_pos : 0 < c := by positivity
  have hpw : ({1, n.factorial, c} : Set ℕ).Pairwise Nat.Coprime := pairwise_coprime_one_add
  have hsum : 1 + n.factorial = c := by omega
  have hlt := hK 1 n.factorial c one_pos (Nat.factorial_pos n) hc_pos hpw hsum
  have hrad_le : radical (1 * n.factorial * c) ≤ 4 ^ n * radical c := by
    rw [one_mul]
    calc radical (n.factorial * c) ≤ radical n.factorial * radical c := radical_mul_le _ _
      _ ≤ 4 ^ n * radical c := Nat.mul_le_mul_right _ (radical_factorial_le_four_pow n)
  have hrc_sq : (radical c : ℝ) ^ (2 : ℕ) ≤ (c : ℝ) := by
    exact_mod_cast radical_sq_le_of_powerful hc_pos hpow
  have hrc_le : (radical c : ℝ) ≤ (c : ℝ) ^ ((2 : ℝ)⁻¹) := by
    have h1 := Real.rpow_le_rpow (sq_nonneg _) hrc_sq (by norm_num : (0 : ℝ) ≤ 2⁻¹)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa using h1
  have hKpos : 0 < K := pos_of_mul_pos_left ((Nat.cast_pos.mpr hc_pos).trans hlt)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hrad_r : (radical (1 * n.factorial * c) : ℝ) ≤ (4 : ℝ) ^ n * (c : ℝ) ^ ((2 : ℝ)⁻¹) := by
    calc (radical (1 * n.factorial * c) : ℝ)
        ≤ (4 ^ n * radical c : ℕ) := by exact_mod_cast hrad_le
      _ = (4 : ℝ) ^ n * (radical c : ℝ) := by push_cast; ring
      _ ≤ (4 : ℝ) ^ n * (c : ℝ) ^ ((2 : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hrc_le (by positivity)
  have hrad_pow : (radical (1 * n.factorial * c) : ℝ) ^ (1 + (1 : ℝ) / 4) ≤
      ((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * (c : ℝ) ^ ((5 : ℝ) / 8) := by
    have hp := Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_r (by norm_num : (0 : ℝ) ≤ 1 + 1 / 4)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
        ← Real.rpow_mul (Nat.cast_nonneg _)] at hp
    convert hp using 2 <;> norm_num
  have hK_le_M : K ≤ M := le_max_right _ _
  have hc_lt : (c : ℝ) < M * ((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * (c : ℝ) ^ ((5 : ℝ) / 8) := by
    calc (c : ℝ)
        < K * (radical (1 * n.factorial * c) : ℝ) ^ (1 + (1 : ℝ) / 4) := hlt
      _ ≤ K * (((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * (c : ℝ) ^ ((5 : ℝ) / 8)) :=
          mul_le_mul_of_nonneg_left hrad_pow hKpos.le
      _ = K * ((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * (c : ℝ) ^ ((5 : ℝ) / 8) := by ring
      _ ≤ M * ((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) * (c : ℝ) ^ ((5 : ℝ) / 8) := by
          gcongr
  have hc38 : (c : ℝ) ^ ((3 : ℝ) / 8) < M * ((4 : ℝ) ^ n) ^ ((5 : ℝ) / 4) := by
    have hsp : (c : ℝ) ^ ((3 : ℝ) / 8) * (c : ℝ) ^ ((5 : ℝ) / 8) = (c : ℝ) := by
      rw [← Real.rpow_add (Nat.cast_pos.mpr hc_pos)]; norm_num
    have hpos58 : 0 < (c : ℝ) ^ ((5 : ℝ) / 8) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hc_pos) _
    exact lt_of_mul_lt_mul_right (by rwa [hsp]) hpos58.le
  have hc3 : (c : ℝ) ^ (3 : ℕ) < (M ^ (3 : ℕ) * (256 : ℝ) ^ n) ^ (3 : ℕ) := by
    have hp := pow_lt_pow_left₀ hc38 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num : 8 ≠ 0)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_pow,
        ← Real.rpow_natCast (((4 : ℝ) ^ n) ^ _), ← Real.rpow_mul (by positivity)] at hp
    have h3 : ((3 : ℝ) / 8) * (8 : ℕ) = (3 : ℕ) := by norm_num
    have h10 : ((5 : ℝ) / 4) * (8 : ℕ) = (10 : ℕ) := by norm_num
    rw [h3, h10, Real.rpow_natCast, Real.rpow_natCast] at hp
    have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hM89 : M ^ (8 : ℕ) ≤ M ^ (9 : ℕ) := pow_le_pow_right₀ hM1 (by norm_num)
    have h4pow : ((4 : ℝ) ^ n) ^ (10 : ℕ) ≤ ((256 : ℝ) ^ n) ^ (3 : ℕ) := by
      have : ((256 : ℝ) ^ n) ^ (3 : ℕ) = ((4 : ℝ) ^ n) ^ (12 : ℕ) := by
        rw [← pow_mul, ← pow_mul, show (256 : ℝ) = 4 ^ (4 : ℕ) by norm_num, ← pow_mul]
        congr 1; ring
      rw [this]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)) (by norm_num)
    have hM9 : (M ^ (3 : ℕ) * (256 : ℝ) ^ n) ^ (3 : ℕ) = M ^ (9 : ℕ) * ((256 : ℝ) ^ n) ^ (3 : ℕ) := by
      ring
    rw [hM9]
    exact lt_of_lt_of_le hp (mul_le_mul hM89 h4pow (by positivity) (by positivity))
  have hc_lt_B : (c : ℝ) < (B : ℝ) * (256 : ℝ) ^ n := by
    have h1 : (c : ℝ) < M ^ (3 : ℕ) * (256 : ℝ) ^ n := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 3
      linarith
    have h2 : M ^ (3 : ℕ) * (256 : ℝ) ^ n < (B : ℝ) * (256 : ℝ) ^ n :=
      mul_lt_mul_of_pos_right hB (by positivity)
    exact lt_trans h1 h2
  have hc_ge_B : (B : ℝ) * (256 : ℝ) ^ n < (c : ℝ) := by
    have hk_eq : n = 512 + (n - 512) := by omega
    set k := n - 512
    have hk_ge : 4096 + B ≤ k := by omega
    have hfact_ge : 512 ^ k ≤ n.factorial := by
      have := pow_512_le_factorial k
      rwa [← hk_eq] at this
    have hpow_ge : B * 256 ^ n < 512 ^ k := by
      have h512 : 512 ^ k = 2 ^ k * 256 ^ k := by
        rw [show (512 : ℕ) = 2 * 256 by norm_num, mul_pow]
      have h2k : 2 ^ k = 2 ^ (k - 4096) * 2 ^ 4096 := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have h256 : 2 ^ 4096 = 256 ^ 512 := by
        have h4096 : (4096 : ℕ) = 8 * 512 := by norm_num
        have h28 : (2 : ℕ) ^ 8 = 256 := by norm_num
        calc (2 : ℕ) ^ 4096 = 2 ^ (8 * 512) := congrArg (2 ^ ·) h4096
          _ = (2 ^ 8) ^ 512 := pow_mul 2 8 512
          _ = 256 ^ 512 := congrArg (· ^ 512) h28
      have h256n : 256 ^ n = 256 ^ 512 * 256 ^ k := by
        rw [← pow_add, ← hk_eq]
      have hB_lt : B < 2 ^ (k - 4096) :=
        lt_of_le_of_lt (by omega : B ≤ k - 4096) Nat.lt_two_pow_self
      rw [h512, h2k, h256, mul_assoc, ← h256n]
      exact Nat.mul_lt_mul_of_pos_right hB_lt (by positivity)
    have hnat : B * 256 ^ n < c := lt_of_lt_of_le hpow_ge (le_trans hfact_ge (by omega))
    exact_mod_cast hnat
  linarith

end OAI.Erdos936Bridge

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_factorial_add_one_R3.H2 :=
  fun habc => OAI.Erdos936Bridge.factorial_add_one_of_abc (fun δ hδ => by
    obtain ⟨K, hK⟩ := habc δ hδ
    refine ⟨K, fun a b c ha hb hc hcop hsum => ?_⟩
    simpa [OAI.Erdos936Bridge.radical] using hK a b c ha hb hc hcop hsum)

