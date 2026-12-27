import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1
import Mathlib

-- Step the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H1.R1.H2.R1.H1
-- Credit: @bigdegenenergy
--
-- Proves H1 of R1.H1.R1.H2.R1: for every k >= 3 and n >= 5 * k, any nonconstant rational vector
-- x : Fin n -> Q with rad (G v) | k is Mixable k x.
-- Method: integer zero-sum scaling E = k * v, dangerous-prime protection (4 * k + d_k(n) <= n),
-- 2-move initialization to two heavy values (mult >= k), quadratic energy descent across four
-- regimes (large background value, >= 4 heavy values, 3 heavy values, and 2 heavy values via
-- general-k Erdos-Ginzburg-Ziv Int.erdos_ginzburg_ziv), terminating at a symmetric triple.

namespace OMA.P_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H1

open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1

/-! Part 1: Affine invariance, integer moves, and quadratic energy -/

private lemma move_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Move k x y) :
    Move k (fun i => a * x i + b) (fun i => a * y i + b) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨S, hS, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  · simp only [hi, ↓reduceIte]

private lemma reach_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) :
    Relation.ReflTransGen (Move k) (fun i => a * x i + b) (fun i => a * y i + b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (move_affine hk a b hm)

private lemma mixable_of_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) (x : Fin n → ℚ)
    (h : Mixable k (fun i => a * x i + b)) (ha : a ≠ 0) : Mixable k x := by
  obtain ⟨y, hxy, hy⟩ := h
  have hback := reach_affine hk a⁻¹ (-(a⁻¹ * b)) hxy
  have hx : (fun i => a⁻¹ * (a * x i + b) + -(a⁻¹ * b)) = x := by
    funext i; field_simp; ring
  rw [hx] at hback
  exact ⟨fun i => a⁻¹ * y i + -(a⁻¹ * b), hback, fun i j => by dsimp only; rw [hy i j]⟩

private def intAvg {n : ℕ} (k : ℕ) (E : Fin n → ℤ) (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i => if i ∈ S then (∑ j ∈ S, E j) / k else E i

private def energy {n : ℕ} (E : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (E i).natAbs ^ 2

private def mult {n : ℕ} (E : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => E i = v).card

private def heavy {n : ℕ} (k : ℕ) (E : Fin n → ℤ) : Finset ℤ :=
  (Finset.univ.image E).filter fun v => k ≤ mult E v

private lemma mem_heavy {n k : ℕ} {E : Fin n → ℤ} (hk : 0 < k) {v : ℤ} :
    v ∈ heavy k E ↔ k ≤ mult E v := by
  simp only [heavy, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have hpos : 0 < (Finset.univ.filter fun i => E i = v).card := by unfold mult at h; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩

private lemma intAvg_move {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    Move k (fun i => (E i : ℚ)) (fun i => (intAvg k E S i : ℚ)) := by
  refine ⟨S, hS, ?_⟩
  funext i
  simp only [intAvg]
  split_ifs
  · obtain ⟨m, hm⟩ := hdvd
    have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
      rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
    rw [hq]
    have hsum : ∑ j ∈ S, (E j : ℚ) = (k : ℚ) * (m : ℚ) := by
      have : ((∑ j ∈ S, E j : ℤ) : ℚ) = ((k : ℤ) * m : ℤ) := by exact_mod_cast hm
      push_cast at this
      exact this
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [hsum]
    field_simp
  · rfl

private lemma intAvg_sum {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j) :
    ∑ i, intAvg k E S i = ∑ i, E i := by
  obtain ⟨m, hm⟩ := hdvd
  have hq : (∑ j ∈ S, E j) / (k : ℤ) = m := by
    rw [hm, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := E)]
  have h1 : ∑ i ∈ S, intAvg k E S i = ∑ j ∈ S, E j := by
    rw [Finset.sum_congr rfl (g := fun _ => m) (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hq]),
      Finset.sum_const, hS, nsmul_eq_mul, hm]
  have h2 : ∑ i ∈ Sᶜ, intAvg k E S i = ∑ i ∈ Sᶜ, E i :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [h1, h2]

private lemma intAvg_energy_lt {n k : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ) (S : Finset (Fin n))
    (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k) :
    energy (intAvg k E S) < energy E := by
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  suffices hlt : ((energy (intAvg k E S) : ℕ) : ℤ) < ((energy E : ℕ) : ℤ) by exact_mod_cast hlt
  have hcast : ∀ f : Fin n → ℤ, ((energy f : ℕ) : ℤ) = ∑ i : Fin n, (f i) ^ 2 := by
    intro f
    unfold energy
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.cast_pow]
    rcases Int.natAbs_eq (f i) with h | h
    · exact congrArg (· ^ 2) h.symm
    · have h' : (f i) ^ 2 = (-((f i).natAbs : ℤ)) ^ 2 := congrArg (· ^ 2) h
      rw [h']; ring
  rw [hcast, hcast, ← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := fun i => (E i) ^ 2)]
  have hcompl : ∑ i ∈ Sᶜ, (intAvg k E S i) ^ 2 = ∑ i ∈ Sᶜ, (E i) ^ 2 :=
    Finset.sum_congr rfl (fun i hi => by simp only [intAvg, Finset.mem_compl.mp hi, ↓reduceIte])
  rw [hcompl]
  have hS_new : ∑ i ∈ S, (intAvg k E S i) ^ 2 = (k : ℤ) * m ^ 2 := by
    rw [Finset.sum_congr rfl (g := fun _ => m ^ 2)
      (fun i hi => by simp only [intAvg, hi, ↓reduceIte, hm_def]),
      Finset.sum_const, hS, nsmul_eq_mul]
  rw [hS_new]
  have hdiff : ∑ i ∈ S, (E i) ^ 2 - (k : ℤ) * m ^ 2 = ∑ i ∈ S, (E i - m) ^ 2 := by
    have h1 : ∑ i ∈ S, (E i - m) ^ 2 =
        ∑ i ∈ S, (E i) ^ 2 - 2 * m * (∑ i ∈ S, E i) + (k : ℤ) * m ^ 2 := by
      have : ∀ i ∈ S, (E i - m) ^ 2 = (E i) ^ 2 - 2 * m * E i + m ^ 2 := fun i _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    rw [h1, ← hkm]
    ring
  obtain ⟨i₀, hi₀, hne⟩ := hnc
  have hpos : (0 : ℤ) < ∑ i ∈ S, (E i - m) ^ 2 := by
    have hterm : (0 : ℤ) < (E i₀ - m) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    have hge := Finset.single_le_sum (f := fun i => (E i - m) ^ 2) (fun i _ => sq_nonneg _) hi₀
    linarith
  linarith

private lemma intAvg_mult_eq {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hv : v = (∑ j ∈ S, E j) / k) :
    k ≤ S.card → k ≤ mult (intAvg k E S) v := by
  intro hS
  unfold mult
  have hsub : S ⊆ Finset.univ.filter fun i => intAvg k E S i = v := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, intAvg, hi, ↓reduceIte, hv]
  exact hS.trans (Finset.card_le_card hsub)

private lemma intAvg_mult_ge_sdiff {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    ((Finset.univ.filter fun i => E i = v) \ S).card ≤ mult (intAvg k E S) v := by
  unfold mult
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_filter] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [intAvg, hi.2, hi.1.2]⟩

private lemma intAvg_mult_ge_sub {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ) :
    mult E v - (S.filter fun i => E i = v).card ≤ mult (intAvg k E S) v := by
  have h1 := intAvg_mult_ge_sdiff (k := k) E S v
  have h2 : ((Finset.univ.filter fun i => E i = v) \ S).card =
      mult E v - (S.filter fun i => E i = v).card := by
    have heq : (Finset.univ.filter fun i => E i = v) ∩ S = S.filter fun i => E i = v := by
      ext i; simp [and_comm]
    have hcard := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun i => E i = v) S
    rw [heq] at hcard
    unfold mult
    omega
  omega

private lemma intAvg_mult_ge_of_disjoint {n k : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n)) (v : ℤ)
    (hdis : ∀ i ∈ S, E i ≠ v) :
    mult E v ≤ mult (intAvg k E S) v := by
  have h := intAvg_mult_ge_sub (k := k) E S v
  have h0 : (S.filter fun i => E i = v).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact hdis
  omega

/-! Part 2: Dangerous primes, legality, and safety lemmas -/

private def dangerPrimes (k n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun p => ¬ p ∣ k)

private def Legal (k n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ p ∈ dangerPrimes k n, ∃ i j : Fin n, ¬ (p : ℤ) ∣ E i - E j

private lemma five_mul_lt_two_pow : ∀ m : ℕ, 3 ≤ m → 5 * m < 2 ^ (m + 1) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_or_ge m 3 with h | h
    · have : m = 2 := by omega
      subst this; norm_num
    · have hih := ih h
      have h2 : 5 ≤ 2 ^ (m + 1) := by
        have : 2 ^ 4 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [pow_succ']
      omega

private lemma dangerPrimes_card_le {k n : ℕ} (hk : 3 ≤ k) (hn : 5 * k ≤ n) :
    4 * k + (dangerPrimes k n).card ≤ n := by
  set m : ℕ := n - 4 * k with hm_def
  have hm3 : 3 ≤ m := by omega
  have hn5m : n ≤ 5 * m := by omega
  have h2pow : 2 ^ (dangerPrimes k n).card ≤ ∏ p ∈ dangerPrimes k n, p := by
    calc 2 ^ (dangerPrimes k n).card
        = ∏ _p ∈ dangerPrimes k n, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ dangerPrimes k n, p := by
          apply Finset.prod_le_prod'
          intro p hp
          exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.two_le
  have hprod_le : ∏ p ∈ dangerPrimes k n, p ≤ n := by
    have hd1 : (∏ p ∈ dangerPrimes k n, p) ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    have hd2 : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
    exact Nat.le_of_dvd (by omega) (hd1.trans hd2)
  have hlt : 2 ^ (dangerPrimes k n).card < 2 ^ (m + 1) :=
    lt_of_le_of_lt (h2pow.trans (hprod_le.trans hn5m)) (five_mul_lt_two_pow m hm3)
  have hcard : (dangerPrimes k n).card < m + 1 :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt
  omega

private lemma legal_init {k n : ℕ} (hk : 3 ≤ k) (hn : 0 < n)
    (x : Fin n → ℚ) (hx : ∃ i j, x i ≠ x j) (v : Fin n → ℤ)
    (hv : IsPrimitiveVector x v) (hrad : rad (G v) ∣ k) :
    (∑ i : Fin n, (k : ℤ) * v i) = 0 ∧ Legal k n (fun i => (k : ℤ) * v i) := by
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hsumv : ∑ i : Fin n, v i = 0 := by
    have hmean_sum : ∑ i : Fin n, (x i - mean x) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mean]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      ring
    have hcv : c * (∑ i : Fin n, (v i : ℚ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ i, c * (v i : ℚ) = ∑ i, (x i - mean x) := Finset.sum_congr rfl (fun i _ => (hc i).symm)
        _ = 0 := hmean_sum
    have hq : ∑ i : Fin n, (v i : ℚ) = 0 := (mul_eq_zero.mp hcv).resolve_left hc0
    exact_mod_cast hq
  refine ⟨by rw [← Finset.mul_sum, hsumv, mul_zero], ?_⟩
  intro p hp
  rw [dangerPrimes, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp_prime, _, _⟩, hpk⟩ := hp
  by_contra hall
  push_neg at hall
  have hvdvd : ∀ i j : Fin n, (p : ℤ) ∣ v i - v j := by
    intro i j
    have h1 : (p : ℤ) ∣ (k : ℤ) * (v i - v j) := by
      have := hall i j
      rwa [← mul_sub] at this
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
    rcases hpz.dvd_or_dvd h1 with h | h
    · exact absurd (Int.natCast_dvd_natCast.mp h) hpk
    · exact h
  have hpG : p ∣ G v := by
    unfold G
    apply Finset.dvd_gcd
    intro q _
    exact Int.natCast_dvd.mp (hvdvd q.1 q.2)
  have hGne : G v ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hx
    have hvne : v i ≠ v j := by
      intro h
      apply hij
      have h1 := hc i
      have h2 := hc j
      rw [h] at h1
      linarith
    have hpos : 0 < (v i - v j).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hvne)
    intro h0
    have hd : G v ∣ (v i - v j).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin n × Fin n => (v q.1 - v q.2).natAbs) (Finset.mem_univ (i, j))
    rw [h0] at hd
    exact hpos.ne' (zero_dvd_iff.mp hd)
  have hpmem : p ∈ (G v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpG, hGne⟩
  have hprad : p ∣ rad (G v) := Finset.dvd_prod_of_mem _ hpmem
  exact hpk (hprad.trans hrad)

/-- Rule S1: If two untouched entries are incongruent mod every dangerous prime, the move is safe. -/
private lemma legal_of_two_untouched {k n : ℕ} (E : Fin n → ℤ) (S : Finset (Fin n))
    (h : ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p : ℤ) ∣ E i - E j) :
    Legal k n (intAvg k E S) := by
  intro p hp
  obtain ⟨i, hi, j, hj, hndvd⟩ := h p hp
  exact ⟨i, j, by simpa [intAvg, hi, hj] using hndvd⟩

/-- Rule S2: If at most one entry of `S` lacks an equal untouched copy outside `S`, the move is safe. -/
private lemma legal_of_at_most_one_unique {k n : ℕ} (hk : k ≠ 0) (E : Fin n → ℤ)
    (S : Finset (Fin n)) (hS : S.card = k) (hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j)
    (hleg : Legal k n E)
    (huniq : ∃ i₀ : Fin n, ∀ i ∈ S, i ≠ i₀ → ∃ j ∉ S, E j = E i) :
    Legal k n (intAvg k E S) := by
  obtain ⟨i₀, hi₀⟩ := huniq
  set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
  have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk)]
  intro p hp
  by_contra hall
  push_neg at hall
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hSne
  have hEa₀ : intAvg k E S a₀ = m := by simp only [intAvg, ha₀, ↓reduceIte, hm_def]
  have hall_m : ∀ a : Fin n, (p : ℤ) ∣ intAvg k E S a - m := fun a => hEa₀ ▸ hall a a₀
  have hout : ∀ j ∉ S, (p : ℤ) ∣ E j - m := fun j hj => by
    have := hall_m j
    simpa [intAvg, hj] using this
  have hin_ne : ∀ i ∈ S, i ≠ i₀ → (p : ℤ) ∣ E i - m := by
    intro i hi hne
    obtain ⟨j, hj, hji⟩ := hi₀ i hi hne
    rw [← hji]
    exact hout j hj
  have hallE : ∀ a : Fin n, (p : ℤ) ∣ E a - m := by
    intro a
    by_cases ha : a ∈ S
    · by_cases ha0 : a = i₀
      · subst ha0
        have hsum_zero : ∑ i ∈ S, (E i - m) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hS, nsmul_eq_mul, hkm, sub_self]
        have hsplit : (E a - m) + ∑ i ∈ S.erase a, (E i - m) = 0 := by
          rw [Finset.add_sum_erase S (fun i => E i - m) ha, hsum_zero]
        have hrest : (p : ℤ) ∣ ∑ i ∈ S.erase a, (E i - m) :=
          Finset.dvd_sum fun i hi => hin_ne i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi)
        have hneg : E a - m = -(∑ i ∈ S.erase a, (E i - m)) := by linarith
        rw [hneg]
        exact dvd_neg.mpr hrest
      · exact hin_ne a ha ha0
    · exact hout a ha
  obtain ⟨i, j, hij⟩ := hleg p hp
  apply hij
  have : E i - E j = (E i - m) - (E j - m) := by ring
  rw [this]
  exact dvd_sub (hallE i) (hallE j)

/-- Rule S3: Removing at most `(dangerPrimes k n).card` elements from any pool `U` yields a pool
`U'` such that every `k`-subset `S ⊆ U'` is safe for `E`. -/
private lemma exists_safe_pool {k n : ℕ} (h2k : 2 * k < n) (E : Fin n → ℤ) (hleg : Legal k n E)
    (U : Finset (Fin n)) :
    ∃ U' ⊆ U, U.card - (dangerPrimes k n).card ≤ U'.card ∧
      ∀ S ⊆ U', S.card = k →
        ∀ p ∈ dangerPrimes k n, ∃ i ∉ S, ∃ j ∉ S, ¬ (p : ℤ) ∣ E i - E j := by
  classical
  -- For each dangerous prime `p`, pick at most one witness in `U` to exclude.
  let chooseW : ℕ → Finset (Fin n) := fun p =>
    if hp : p ∈ dangerPrimes k n then
      if hdom : ∃ r : ZMod p, n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card then
        let r := hdom.choose
        let exc := Finset.univ.filter fun i : Fin n => (E i : ZMod p) ≠ r
        if hex : ∃ w ∈ exc, w ∉ U then ∅
        else
          if hne : exc.Nonempty then {hne.choose} else ∅
      else ∅
    else ∅
  have hW_card : ∀ p, (chooseW p).card ≤ 1 := by
    intro p
    dsimp only [chooseW]
    split_ifs <;> simp
  let W : Finset (Fin n) := (dangerPrimes k n).biUnion chooseW
  have hW_le : W.card ≤ (dangerPrimes k n).card := by
    calc W.card ≤ ∑ p ∈ dangerPrimes k n, (chooseW p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ dangerPrimes k n, 1 := Finset.sum_le_sum (fun p _ => hW_card p)
      _ = (dangerPrimes k n).card := by simp
  refine ⟨U \ W, Finset.sdiff_subset, ?_, ?_⟩
  · have := Finset.le_card_sdiff W U
    omega
  · intro S hSU' hS p hp
    have hprime : p.Prime := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
    haveI : NeZero p := ⟨hprime.ne_zero⟩
    by_cases hdom : ∃ r : ZMod p, n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card
    · set r := hdom.choose
      have hr_card : n - k ≤ (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card := hdom.choose_spec
      set exc := Finset.univ.filter fun i : Fin n => (E i : ZMod p) ≠ r
      have hexc_ne : exc.Nonempty := by
        obtain ⟨i, j, hij⟩ := hleg p hp
        have hne : (E i : ZMod p) ≠ (E j : ZMod p) := by
          intro h
          apply hij
          exact (ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E i) p).mp h.symm
        by_cases hi : (E i : ZMod p) = r
        · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne (hi.trans h.symm)⟩⟩
        · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      -- Find `w ∈ exc` with `w ∉ S`.
      have hw_ex : ∃ w ∈ exc, w ∉ S := by
        by_cases hex : ∃ w ∈ exc, w ∉ U
        · obtain ⟨w, hw1, hw2⟩ := hex
          exact ⟨w, hw1, fun h => hw2 (Finset.sdiff_subset (hSU' h))⟩
        · refine ⟨hexc_ne.choose, hexc_ne.choose_spec, fun h => ?_⟩
          have hnotW : hexc_ne.choose ∉ W := (Finset.mem_sdiff.mp (hSU' h)).2
          apply hnotW
          refine Finset.mem_biUnion.mpr ⟨p, hp, ?_⟩
          dsimp only [chooseW]
          rw [dif_pos hp, dif_pos hdom, dif_neg hex, dif_pos hexc_ne]
          exact Finset.mem_singleton_self _
      obtain ⟨w, hw_exc, hwS⟩ := hw_ex
      -- Find `j ∉ S` with `(E j : ZMod p) = r`.
      have hj_ex : ∃ j ∉ S, (E j : ZMod p) = r := by
        have hlt : S.card < (Finset.univ.filter fun i : Fin n => (E i : ZMod p) = r).card := by omega
        obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨j, hj2, (Finset.mem_filter.mp hj1).2⟩
      obtain ⟨j, hjS, hjr⟩ := hj_ex
      refine ⟨w, hwS, j, hjS, ?_⟩
      intro hdvd
      have heq : (E w : ZMod p) = (E j : ZMod p) :=
        ((ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E w) p).mpr hdvd).symm
      exact (Finset.mem_filter.mp hw_exc).2 (heq.trans hjr)
    · push_neg at hdom
      have hSc_ne : Sᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin, hS]; omega)
      obtain ⟨i, hi⟩ := hSc_ne
      set r : ZMod p := (E i : ZMod p)
      have hlt : (Finset.univ.filter fun j : Fin n => (E j : ZMod p) = r).card < Sᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin, hS]
        exact hdom r
      obtain ⟨j, hjSc, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      refine ⟨i, Finset.mem_compl.mp hi, j, Finset.mem_compl.mp hjSc, ?_⟩
      intro hdvd
      apply hjnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (ZMod.intCast_eq_intCast_iff_dvd_sub (E j) (E i) p).mpr hdvd

/-! Part 3: Initialization to two heavy values -/

private lemma exists_k_subset_sum_ne {n k : ℕ} (hk : 1 ≤ k) (E : Fin n → ℤ) (a : ℤ)
    (U' : Finset (Fin n)) (hU' : k + 1 ≤ U'.card) (hne : ∀ i ∈ U', E i ≠ a) :
    ∃ S ⊆ U', S.card = k ∧ ∑ i ∈ S, E i ≠ (k : ℤ) * a := by
  by_contra hall
  push_neg at hall
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U'.card)
  have h1 : ∀ y ∈ U', E y = E x := by
    intro y hy
    by_cases hxy : y = x
    · rw [hxy]
    · have hrem : k - 1 ≤ ((U'.erase x).erase y).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy, hy⟩),
          Finset.card_erase_of_mem hx]
        omega
      obtain ⟨T, hTU, hT⟩ := Finset.exists_subset_card_eq hrem
      have hxT : x ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hTU h))).1 rfl
      have hyT : y ∉ T := fun h => (Finset.mem_erase.mp (hTU h)).1 rfl
      have hSubX : insert x T ⊆ U' := Finset.insert_subset_iff.mpr
        ⟨hx, hTU.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
      have hSubY : insert y T ⊆ U' := Finset.insert_subset_iff.mpr
        ⟨hy, hTU.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))⟩
      have hEqX := hall (insert x T) hSubX (by rw [Finset.card_insert_of_notMem hxT, hT]; omega)
      have hEqY := hall (insert y T) hSubY (by rw [Finset.card_insert_of_notMem hyT, hT]; omega)
      rw [Finset.sum_insert hxT] at hEqX
      rw [Finset.sum_insert hyT] at hEqY
      linarith
  obtain ⟨S, hSU', hS⟩ := Finset.exists_subset_card_eq (by omega : k ≤ U'.card)
  have hsum := hall S hSU' hS
  have hconst : ∑ i ∈ S, E i = (k : ℤ) * E x := by
    rw [Finset.sum_congr rfl (fun i hi => h1 i (hSU' hi)), Finset.sum_const, hS, nsmul_eq_mul]
  rw [hconst] at hsum
  have heq : E x = a := mul_left_cancel₀ (by exact_mod_cast (by omega : k ≠ 0)) hsum
  exact hne x hx heq

private lemma init_two_heavy {k n : ℕ} (hk : 3 ≤ k)
    (hcap : 4 * k + (dangerPrimes k n).card ≤ n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    (hdiv : ∀ i, (k : ℤ) ∣ E i) (hnc : ∃ i j, E i ≠ E j) :
    ∃ E₁ : Fin n → ℤ,
      Relation.ReflTransGen (Move k) (fun i => (E i : ℚ)) (fun i => (E₁ i : ℚ)) ∧
      ∑ i, E₁ i = 0 ∧ Legal k n E₁ ∧ 2 ≤ (heavy k E₁).card := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k < n := by omega
  by_cases h2 : 2 ≤ (heavy k E).card
  · exact ⟨E, Relation.ReflTransGen.refl, hsum, hleg, h2⟩
  · by_cases h1 : (heavy k E).card = 1
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      have ha_mult : k ≤ mult E a := (mem_heavy (by omega)).mp (ha ▸ Finset.mem_singleton_self a)
      by_cases hbig : 2 * k - 1 ≤ mult E a
      · -- Subcase I2a: pick `k - 1` copies of `a` and one entry `≠ a`.
        have hex : ∃ i₀ : Fin n, E i₀ ≠ a := by
          obtain ⟨i, j, hij⟩ := hnc
          by_cases hi : E i = a
          · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
          · exact ⟨i, hi⟩
        obtain ⟨i₀, hi₀⟩ := hex
        obtain ⟨Ta, hTa, hTac⟩ := Finset.exists_subset_card_eq
          (s := Finset.univ.filter fun i => E i = a) (n := k - 1) (by unfold mult at hbig; omega)
        have hi₀Ta : i₀ ∉ Ta := fun h => hi₀ (Finset.mem_filter.mp (hTa h)).2
        let S : Finset (Fin n) := insert i₀ Ta
        have hS : S.card = k := by rw [Finset.card_insert_of_notMem hi₀Ta, hTac]; omega
        have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := Finset.dvd_sum (fun j _ => hdiv j)
        set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
        have hkm : (k : ℤ) * m = ∑ j ∈ S, E j := by
          obtain ⟨q, hq⟩ := hdvd
          rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
        have hma : m ≠ a := by
          intro h
          have hsumS : ∑ j ∈ S, E j = E i₀ + ((k - 1 : ℕ) : ℤ) * a := by
            rw [Finset.sum_insert hi₀Ta,
              Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hTa hj)).2),
              Finset.sum_const, hTac, nsmul_eq_mul]
          rw [h, hsumS, Nat.cast_sub (by omega), Nat.cast_one] at hkm
          apply hi₀
          linarith
        have hleg' : Legal k n (intAvg k E S) := by
          refine legal_of_at_most_one_unique hk0 E S hS hdvd hleg ⟨i₀, fun i hi hne => ?_⟩
          have hiTa : i ∈ Ta := (Finset.mem_insert.mp hi).resolve_left hne
          have hlt : S.card < (Finset.univ.filter fun j => E j = a).card := by
            unfold mult at hbig; omega
          obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          exact ⟨j, hj2, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hTa hiTa)).2.symm⟩
        have hmult_a : k ≤ mult (intAvg k E S) a := by
          have hle := intAvg_mult_ge_sub (k := k) E S a
          have hfilt : (S.filter fun i => E i = a).card ≤ k - 1 := by
            have hsub : (S.filter fun i => E i = a) ⊆ Ta := by
              intro i hi
              rw [Finset.mem_filter] at hi
              rcases Finset.mem_insert.mp hi.1 with rfl | h
              · exact absurd hi.2 hi₀
              · exact h
            exact (Finset.card_le_card hsub).trans hTac.le
          omega
        have hmult_m : k ≤ mult (intAvg k E S) m := intAvg_mult_eq E S m rfl (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmult_a
            · rw [Finset.mem_singleton.mp hv]; exact hmult_m
          have hpair : ({a, m} : Finset ℤ).card = 2 := Finset.card_pair hma.symm
          exact hpair ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, Relation.ReflTransGen.single (intAvg_move hk0 E S hS hdvd),
          by rw [intAvg_sum hk0 E S hS hdvd, hsum], hleg', h2h⟩
      · -- Subcase I2b: `mult E a ≤ 2 * k - 2`, pick safe `S ⊆ {i | E i ≠ a}` with avg `≠ a`.
        let U : Finset (Fin n) := Finset.univ.filter fun i => E i ≠ a
        have hUc : U.card = n - mult E a := by
          have hcomp : U = (Finset.univ.filter fun i => E i = a)ᶜ := by ext i; simp [U]
          rw [hcomp, Finset.card_compl, Fintype.card_fin]; rfl
        obtain ⟨U', hU'U, hU'c, hU'safe⟩ := exists_safe_pool h2k E hleg U
        have hU'k1 : k + 1 ≤ U'.card := by omega
        obtain ⟨S, hSU', hS, hSne⟩ := exists_k_subset_sum_ne (by omega) E a U' hU'k1
          (fun i hi => (Finset.mem_filter.mp (hU'U hi)).2)
        have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := Finset.dvd_sum (fun j _ => hdiv j)
        set m : ℤ := (∑ j ∈ S, E j) / k with hm_def
        have hma : m ≠ a := by
          intro h
          apply hSne
          obtain ⟨q, hq⟩ := hdvd
          have hqm : q = m := by rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
          rw [hq, hqm, h]
        have hleg' : Legal k n (intAvg k E S) :=
          legal_of_two_untouched E S (hU'safe S hSU' hS)
        have hmult_a : k ≤ mult (intAvg k E S) a :=
          ha_mult.trans (intAvg_mult_ge_of_disjoint E S a (fun i hi => (Finset.mem_filter.mp (hU'U (hSU' hi))).2))
        have hmult_m : k ≤ mult (intAvg k E S) m := intAvg_mult_eq E S m rfl (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmult_a
            · rw [Finset.mem_singleton.mp hv]; exact hmult_m
          exact (Finset.card_pair hma.symm) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, Relation.ReflTransGen.single (intAvg_move hk0 E S hS hdvd),
          by rw [intAvg_sum hk0 E S hS hdvd, hsum], hleg', h2h⟩
    · -- Case I3: `heavy k E = ∅`, do two safe moves.
      have h0 : ∀ v : ℤ, mult E v < k := by
        intro v
        by_contra h
        have hmem : v ∈ heavy k E := (mem_heavy (by omega)).mpr (by omega)
        have hpos : 0 < (heavy k E).card := Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      obtain ⟨U1', _, hU1'c, hU1'safe⟩ := exists_safe_pool h2k E hleg Finset.univ
      have hU1'k : k ≤ U1'.card := by
        rw [Finset.card_univ, Fintype.card_fin] at hU1'c; omega
      obtain ⟨S1, hS1U', hS1⟩ := Finset.exists_subset_card_eq hU1'k
      have hdvd1 : (k : ℤ) ∣ ∑ j ∈ S1, E j := Finset.dvd_sum (fun j _ => hdiv j)
      let E1 := intAvg k E S1
      have hm1 : Move k (fun i => (E i : ℚ)) (fun i => (E1 i : ℚ)) := intAvg_move hk0 E S1 hS1 hdvd1
      have hsum1 : ∑ i, E1 i = 0 := by rw [intAvg_sum hk0 E S1 hS1 hdvd1, hsum]
      have hleg1 : Legal k n E1 := legal_of_two_untouched E S1 (hU1'safe S1 hS1U' hS1)
      set a : ℤ := (∑ j ∈ S1, E j) / k with ha_def
      have ha1_mult : k ≤ mult E1 a := intAvg_mult_eq E S1 a rfl (by omega)
      -- Second move in `U2 = {i | i ∉ S1 ∧ E i ≠ a}`.
      let U2 : Finset (Fin n) := Finset.univ.filter fun i => i ∉ S1 ∧ E i ≠ a
      have hU2_card : n - (2 * k - 1) ≤ U2.card := by
        have hcompl : U2ᶜ ⊆ S1 ∪ (Finset.univ.filter fun i => E i = a) := by
          intro i hi
          simp only [U2, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
            not_and, not_not] at hi
          by_cases hi1 : i ∈ S1
          · exact Finset.mem_union_left _ hi1
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi hi1⟩)
        have hle : U2ᶜ.card ≤ S1.card + mult E a :=
          (Finset.card_le_card hcompl).trans (Finset.card_union_le _ _)
        have hma : mult E a < k := h0 a
        rw [Finset.card_compl, Fintype.card_fin] at hle
        omega
      obtain ⟨U2', hU2'U, hU2'c, hU2'safe⟩ := exists_safe_pool h2k E1 hleg1 U2
      have hU2'k1 : k + 1 ≤ U2'.card := by omega
      have hE1_on_U2 : ∀ i ∈ U2, E1 i = E i := fun i hi => by
        simp only [E1, intAvg, (Finset.mem_filter.mp hi).2.1, ↓reduceIte]
      obtain ⟨S2, hS2U', hS2, hS2ne⟩ := exists_k_subset_sum_ne (by omega) E1 a U2' hU2'k1
        (fun i hi => by rw [hE1_on_U2 i (hU2'U hi)]; exact (Finset.mem_filter.mp (hU2'U hi)).2.2)
      have hdvd2 : (k : ℤ) ∣ ∑ j ∈ S2, E1 j :=
        Finset.dvd_sum fun j hj => by rw [hE1_on_U2 j (hU2'U (hS2U' hj))]; exact hdiv j
      set m2 : ℤ := (∑ j ∈ S2, E1 j) / k with hm2_def
      have hm2a : m2 ≠ a := by
        intro h
        apply hS2ne
        obtain ⟨q, hq⟩ := hdvd2
        have hqm : q = m2 := by rw [hm2_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
        rw [hq, hqm, h]
      let E2 := intAvg k E1 S2
      have hm2 : Move k (fun i => (E1 i : ℚ)) (fun i => (E2 i : ℚ)) := intAvg_move hk0 E1 S2 hS2 hdvd2
      have hsum2 : ∑ i, E2 i = 0 := by rw [intAvg_sum hk0 E1 S2 hS2 hdvd2, hsum1]
      have hleg2 : Legal k n E2 := legal_of_two_untouched E1 S2 (hU2'safe S2 hS2U' hS2)
      have hmult_a2 : k ≤ mult E2 a :=
        ha1_mult.trans (intAvg_mult_ge_of_disjoint E1 S2 a (fun i hi => by
          rw [hE1_on_U2 i (hU2'U (hS2U' hi))]
          exact (Finset.mem_filter.mp (hU2'U (hS2U' hi))).2.2))
      have hmult_m2 : k ≤ mult E2 m2 := intAvg_mult_eq E1 S2 m2 rfl (by omega)
      have h2h : 2 ≤ (heavy k E2).card := by
        have hsub : ({a, m2} : Finset ℤ) ⊆ heavy k E2 := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmult_a2
          · rw [Finset.mem_singleton.mp hv]; exact hmult_m2
        exact (Finset.card_pair hm2a.symm) ▸ Finset.card_le_card hsub
      exact ⟨E2, Relation.ReflTransGen.head hm1 (Relation.ReflTransGen.single hm2), hsum2, hleg2, h2h⟩

/-! Part 4: Non-unit mixing, unit-difference adjustment, and terminal triple -/

/-- Helper A: Mix two heavy values whose difference shares a factor `g > 1` with `k`. -/
private lemma step_nonunit {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hg : 1 < Int.gcd (a - b) k) :
    let g : ℕ := Int.gcd (a - b) k
    let c : ℤ := b + (a - b) / (g : ℤ)
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧
      c ≠ a ∧ c ≠ b ∧ k ≤ mult E' c ∧
      mult E b - (k - k / g) ≤ mult E' b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → mult E w ≤ mult E' w) := by
  intro g c
  have hk0 : k ≠ 0 := by omega
  have hgk : g ∣ k := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (a - b) k)
  have hgab : (g : ℤ) ∣ a - b := Int.gcd_dvd_left (a - b) k
  have hgpos : 0 < g := by omega
  have hgle : g ≤ k := Nat.le_of_dvd (by omega) hgk
  set t : ℕ := k / g with ht_def
  have htg : t * g = k := Nat.div_mul_cancel hgk
  have ht1 : 1 ≤ t := Nat.div_pos hgle hgpos
  have htk : t < k := by nlinarith
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := k - t) (by unfold mult at hb; omega)
  have hdis : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro i hia hib
    exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
  let S : Finset (Fin n) := Sa ∪ Sb
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdis, hSa_card, hSb_card]; omega
  obtain ⟨q, hq⟩ := hgab
  have hq_div : (a - b) / (g : ℤ) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hgpos.ne')]
  have hc_eq : c = b + q := by dsimp only [c]; rw [hq_div]
  have hsumS : ∑ i ∈ S, E i = (k : ℤ) * c := by
    rw [Finset.sum_union hdis]
    have h1 : ∑ i ∈ Sa, E i = (t : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSa_sub hi)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ i ∈ Sb, E i = ((k - t : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), hc_eq]
    have htg' : (t : ℤ) * (g : ℤ) = (k : ℤ) := by exact_mod_cast htg
    calc (t : ℤ) * a + ((k : ℤ) - t) * b = (k : ℤ) * b + (t : ℤ) * (a - b) := by ring
      _ = (k : ℤ) * b + (t : ℤ) * ((g : ℤ) * q) := by rw [hq]
      _ = (k : ℤ) * b + ((t : ℤ) * (g : ℤ)) * q := by ring
      _ = (k : ℤ) * (b + q) := by rw [htg']; ring
  have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨c, hsumS⟩
  have havg : (∑ i ∈ S, E i) / (k : ℤ) = c := by
    rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hqne : q ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hab (sub_eq_zero.mp hq)
  have hcb : c ≠ b := by rw [hc_eq]; intro h; exact hqne (by linarith)
  have hca : c ≠ a := by
    rw [hc_eq]
    intro h
    have : a - b = q := by linarith
    rw [this] at hq
    have : ((g : ℤ) - 1) * q = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · omega
    · exact hqne h2
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
    refine ⟨i, Finset.mem_union_left _ hi, ?_⟩
    rw [havg, (Finset.mem_filter.mp (hSa_sub hi)).2]
    exact hca.symm
  have hleg' : Legal k n (intAvg k E S) := by
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, _⟩ := hSne
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun i hi _ => ?_⟩
    rcases Finset.mem_union.mp hi with hia | hib
    · have hlt : Sa.card < (Finset.univ.filter fun j => E j = a).card := by
        unfold mult at ha; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hj2 h1
        · exact hab ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSa_sub hia)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun j => E j = b).card := by
        unfold mult at hb; omega
      obtain ⟨j, hj1, hj2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjS : j ∉ S := by
        intro hj
        rcases Finset.mem_union.mp hj with h1 | h2
        · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hj1).2)
        · exact hj2 h2
      exact ⟨j, hjS, (Finset.mem_filter.mp hj1).2.trans (Finset.mem_filter.mp (hSb_sub hib)).2.symm⟩
  refine ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, hca, hcb,
    intAvg_mult_eq E S c havg.symm (by omega), ?_, ?_⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun i => E i = b).card ≤ k - t := by
      have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rcases Finset.mem_union.mp hi.1 with h1 | h2
        · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hi.2) hab
        · exact h2
      exact (Finset.card_le_card hsub).trans hSb_card.le
    omega
  · intro w hwa hwb
    exact intAvg_mult_ge_of_disjoint E S w (fun i hi => by
      rcases Finset.mem_union.mp hi with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm)

/-- Helper B: Given heavy `a ≠ b` with `gcd(a - b, k) = 1` and an entry `i₀` with `E i₀ ∉ {a, b}`,
form a safe integer move `(a^i, b^(k-1-i), E i₀)`. -/
private lemma step_unit_adj {k n : ℕ} (hk : 3 ≤ k) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : k ≤ mult E b)
    (hcop : Int.gcd (a - b) k = 1)
    (i₀ : Fin n) (hxa : E i₀ ≠ a) (hxb : E i₀ ≠ b) :
    ∃ (S : Finset (Fin n)) (i : ℕ) (m : ℤ),
      i < k ∧ S.card = k ∧
      Move k (fun j => (E j : ℚ)) (fun j => (intAvg k E S j : ℚ)) ∧
      ∑ j, intAvg k E S j = 0 ∧ Legal k n (intAvg k E S) ∧
      energy (intAvg k E S) < energy E ∧
      (∑ j ∈ S, E j) / (k : ℤ) = m ∧
      (k : ℤ) * m = ∑ j ∈ S, E j ∧
      (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) ∧
      k ≤ mult (intAvg k E S) m ∧
      mult E a - (k - 1) ≤ mult (intAvg k E S) a ∧
      mult E b - (k - 1) ≤ mult (intAvg k E S) b ∧
      (∀ w : ℤ, w ≠ a → w ≠ b → w ≠ E i₀ → mult E w ≤ mult (intAvg k E S) w) ∧
      (∀ j ∈ S, E j = a ∨ E j = b ∨ j = i₀) ∧
      i₀ ∈ S := by
  have hk0 : k ≠ 0 := by omega
  have hkz : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  let inv : ℤ := Int.gcdA (a - b) (k : ℤ)
  have hbez : (1 : ℤ) = (a - b) * inv + (k : ℤ) * Int.gcdB (a - b) (k : ℤ) := by
    have h := Int.gcd_eq_gcd_ab (a - b) (k : ℤ)
    have hgcd : Int.gcd (a - b) (k : ℤ) = 1 := hcop
    rw [hgcd] at h
    exact_mod_cast h
  let i_int : ℤ := (-(E i₀ - b) * inv) % (k : ℤ)
  have hi_nn : 0 ≤ i_int := Int.emod_nonneg _ (ne_of_gt hkz)
  have hi_lt : i_int < k := Int.emod_lt_of_pos _ hkz
  let i : ℕ := i_int.toNat
  have hi_cast : (i : ℤ) = i_int := Int.toNat_of_nonneg hi_nn
  have hi_nat_lt : i < k := by omega
  have hdvd_num : (k : ℤ) ∣ (i : ℤ) * (a - b) + (E i₀ - b) := by
    have hmod : (k : ℤ) ∣ i_int - (-(E i₀ - b) * inv) := by
      apply Int.dvd_iff_emod_eq_zero.mpr
      dsimp only [i_int]
      rw [Int.sub_emod, Int.emod_emod, sub_self, Int.zero_emod]
    obtain ⟨q1, hq1⟩ := hmod
    refine ⟨q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ), ?_⟩
    rw [hi_cast]
    have hi_eq : i_int = -(E i₀ - b) * inv + (k : ℤ) * q1 := by linarith
    rw [hi_eq]
    calc (-(E i₀ - b) * inv + (k : ℤ) * q1) * (a - b) + (E i₀ - b)
        = (E i₀ - b) * (1 - (a - b) * inv) + (k : ℤ) * (q1 * (a - b)) := by ring
      _ = (E i₀ - b) * ((k : ℤ) * Int.gcdB (a - b) (k : ℤ)) + (k : ℤ) * (q1 * (a - b)) := by
          rw [show 1 - (a - b) * inv = (k : ℤ) * Int.gcdB (a - b) (k : ℤ) by linarith]
      _ = (k : ℤ) * (q1 * (a - b) + (E i₀ - b) * Int.gcdB (a - b) (k : ℤ)) := by ring
  obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = a) (n := i) (by unfold mult at ha; omega)
  obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun j => E j = b) (n := k - 1 - i) (by unfold mult at hb; omega)
  have hdis_ab : Disjoint Sa Sb := by
    rw [Finset.disjoint_left]
    intro j hja hjb
    exact hab ((Finset.mem_filter.mp (hSa_sub hja)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hjb)).2)
  have hi₀Sa : i₀ ∉ Sa := fun h => hxa (Finset.mem_filter.mp (hSa_sub h)).2
  have hi₀Sb : i₀ ∉ Sb := fun h => hxb (Finset.mem_filter.mp (hSb_sub h)).2
  let S : Finset (Fin n) := insert i₀ (Sa ∪ Sb)
  have hi₀U : i₀ ∉ Sa ∪ Sb := fun h => (Finset.mem_union.mp h).elim hi₀Sa hi₀Sb
  have hS_card : S.card = k := by
    rw [Finset.card_insert_of_notMem hi₀U, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
    omega
  have hsumS : ∑ j ∈ S, E j = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [Finset.sum_insert hi₀U, Finset.sum_union hdis_ab]
    have h1 : ∑ j ∈ Sa, E j = (i : ℤ) * a := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSa_sub hj)).2),
        Finset.sum_const, hSa_card, nsmul_eq_mul]
    have h2 : ∑ j ∈ Sb, E j = ((k - 1 - i : ℕ) : ℤ) * b := by
      rw [Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp (hSb_sub hj)).2),
        Finset.sum_const, hSb_card, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    ring
  have hdvd : (k : ℤ) ∣ ∑ j ∈ S, E j := by
    rw [hsumS, add_assoc]
    exact dvd_add (dvd_mul_right _ _) hdvd_num
  set m : ℤ := (∑ j ∈ S, E j) / (k : ℤ) with hm_def
  have hkm_sum : (k : ℤ) * m = ∑ j ∈ S, E j := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hm_def, hq, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
  have hkm : (k : ℤ) * m = (k : ℤ) * b + (i : ℤ) * (a - b) + (E i₀ - b) := by
    rw [hkm_sum, hsumS]
  have hnc : ∃ j ∈ S, E j ≠ (∑ l ∈ S, E l) / k := by
    by_contra hall
    push_neg at hall
    have hm_eq : m = E i₀ := (hall i₀ (Finset.mem_insert_self _ _)).symm
    by_cases hi0 : 0 < i
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSa_card]; omega : 0 < Sa.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSa_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxa this.symm
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hSb_card]; omega : 0 < Sb.card)
      have hjS : j ∈ S := Finset.mem_insert_of_mem (Finset.mem_union_right _ hj)
      have := hall j hjS
      rw [(Finset.mem_filter.mp (hSb_sub hj)).2, ← hm_def, hm_eq] at this
      exact hxb this.symm
  have hleg' : Legal k n (intAvg k E S) := by
    refine legal_of_at_most_one_unique hk0 E S hS_card hdvd hleg ⟨i₀, fun j hj hjne => ?_⟩
    rcases Finset.mem_union.mp ((Finset.mem_insert.mp hj).resolve_left hjne) with hja | hjb
    · have hlt : Sa.card < (Finset.univ.filter fun l => E l = a).card := by
        unfold mult at ha; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxa (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hl2 h1
          · exact hab ((Finset.mem_filter.mp hl1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2)).2)
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSa_sub hja)).2.symm⟩
    · have hlt : Sb.card < (Finset.univ.filter fun l => E l = b).card := by
        unfold mult at hb; omega
      obtain ⟨l, hl1, hl2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hlS : l ∉ S := by
        intro hl
        rcases Finset.mem_insert.mp hl with rfl | hlU
        · exact hxb (Finset.mem_filter.mp hl1).2
        · rcases Finset.mem_union.mp hlU with h1 | h2
          · exact hab ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans (Finset.mem_filter.mp hl1).2)
          · exact hl2 h2
      exact ⟨l, hlS, (Finset.mem_filter.mp hl1).2.trans (Finset.mem_filter.mp (hSb_sub hjb)).2.symm⟩
  refine ⟨S, i, m, hi_nat_lt, hS_card, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, rfl, hkm_sum, hkm,
    intAvg_mult_eq E S m rfl (by omega), ?_, ?_, ?_, ?_, Finset.mem_insert_self _ _⟩
  · have hle := intAvg_mult_ge_sub (k := k) E S a
    have hfilt : (S.filter fun j => E j = a).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = a) ⊆ Sa := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxa
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact h1
          · exact absurd ((Finset.mem_filter.mp (hSb_sub h2)).2.symm.trans hj.2) hab.symm
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · have hle := intAvg_mult_ge_sub (k := k) E S b
    have hfilt : (S.filter fun j => E j = b).card ≤ k - 1 := by
      have hsub : (S.filter fun j => E j = b) ⊆ Sb := by
        intro j hj
        rw [Finset.mem_filter] at hj
        rcases Finset.mem_insert.mp hj.1 with rfl | hjU
        · exact absurd hj.2 hxb
        · rcases Finset.mem_union.mp hjU with h1 | h2
          · exact absurd ((Finset.mem_filter.mp (hSa_sub h1)).2.symm.trans hj.2) hab
          · exact h2
      exact (Finset.card_le_card hsub).trans (by omega)
    omega
  · intro w hwa hwb hwx
    refine intAvg_mult_ge_of_disjoint E S w (fun j hj => ?_)
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact hwx.symm
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · rw [(Finset.mem_filter.mp (hSa_sub h1)).2]; exact hwa.symm
      · rw [(Finset.mem_filter.mp (hSb_sub h2)).2]; exact hwb.symm
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hjU
    · exact Or.inr (Or.inr rfl)
    · rcases Finset.mem_union.mp hjU with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp (hSa_sub h1)).2
      · exact Or.inr (Or.inl (Finset.mem_filter.mp (hSb_sub h2)).2)

/-- Terminal symmetric triple: `A` copies of `δ`, `A` copies of `-δ`, and `≥ k - 2` copies of `0`
mix to all zeros in `A` moves. -/
private lemma mixable_symmetric_triple {k n : ℕ} (hk : 3 ≤ k) (δ : ℤ) (hδ : δ ≠ 0) :
    ∀ (A : ℕ) (E : Fin n → ℤ),
      (∀ i, E i = δ ∨ E i = -δ ∨ E i = 0) →
      mult E δ = A → mult E (-δ) = A → k - 2 ≤ mult E 0 →
      Mixable k (fun i => (E i : ℚ)) := by
  intro A
  induction A with
  | zero =>
    intro E hvals hpos hneg _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ l : Fin n, E l = 0 := by
      intro l
      rcases hvals l with h | h | h
      · have : 0 < mult E δ := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · have : 0 < mult E (-δ) := Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        omega
      · exact h
    dsimp only
    rw [h0 i, h0 j]
  | succ A ih =>
    intro E hvals hpos hneg hz
    obtain ⟨i1, hi1⟩ := Finset.card_pos.mp (by unfold mult at hpos; omega : 0 < (Finset.univ.filter fun i => E i = δ).card)
    obtain ⟨i2, hi2⟩ := Finset.card_pos.mp (by unfold mult at hneg; omega : 0 < (Finset.univ.filter fun i => E i = -δ).card)
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = 0) (n := k - 2) (by unfold mult at hz; omega)
    have hE1 : E i1 = δ := (Finset.mem_filter.mp hi1).2
    have hE2 : E i2 = -δ := (Finset.mem_filter.mp hi2).2
    have h12 : i1 ≠ i2 := fun h => hδ (by have := h ▸ hE1; linarith)
    have h1T : i1 ∉ T := fun h => hδ (hE1.symm.trans (Finset.mem_filter.mp (hT_sub h)).2)
    have h2T : i2 ∉ T := fun h => hδ (by have := hE2.symm.trans (Finset.mem_filter.mp (hT_sub h)).2; linarith)
    let S : Finset (Fin n) := insert i1 (insert i2 T)
    have hS_card : S.card = k := by
      rw [Finset.card_insert_of_notMem (by simp [h12, h1T]),
        Finset.card_insert_of_notMem h2T, hT_card]
      omega
    have hsumS : ∑ i ∈ S, E i = 0 := by
      rw [Finset.sum_insert (by simp [h12, h1T]), Finset.sum_insert h2T, hE1, hE2,
        Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hT_sub hi)).2),
        Finset.sum_const_zero]
      ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := by rw [hsumS]; exact dvd_zero _
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = 0 := by rw [hsumS, Int.zero_ediv]
    let E' := intAvg k E S
    have hmv : Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) :=
      intAvg_move (by omega) E S hS_card hdvd
    have hvals' : ∀ i, E' i = δ ∨ E' i = -δ ∨ E' i = 0 := by
      intro i
      by_cases hi : i ∈ S
      · exact Or.inr (Or.inr (by simp only [E', intAvg, hi, ↓reduceIte, havg]))
      · simp only [E', intAvg, hi, ↓reduceIte]; exact hvals i
    have hpos' : mult E' δ = A := by
      have heq : (Finset.univ.filter fun i => E' i = δ) = (Finset.univ.filter fun i => E i = δ).erase i1 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg, hδ.symm, false_iff, not_and]
          intro hne
          rcases Finset.mem_insert.mp hi with rfl | hi'
          · exact absurd rfl hne
          · rcases Finset.mem_insert.mp hi' with rfl | hiT
            · rw [hE2]; intro h; exact hδ (by linarith)
            · rw [(Finset.mem_filter.mp (hT_sub hiT)).2]; exact hδ.symm
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h1 => hi (h1 ▸ Finset.mem_insert_self _ _), h⟩, fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi1]
      unfold mult at hpos; omega
    have hneg' : mult E' (-δ) = A := by
      have heq : (Finset.univ.filter fun i => E' i = -δ) = (Finset.univ.filter fun i => E i = -δ).erase i2 := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, E', intAvg]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, havg]
          constructor
          · intro h; exact absurd (by linarith) hδ
          · rintro ⟨hne, hE⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · rw [hE1] at hE; exact absurd (by linarith) hδ
            · rcases Finset.mem_insert.mp hi' with rfl | hiT
              · exact absurd rfl hne
              · rw [(Finset.mem_filter.mp (hT_sub hiT)).2] at hE; exact absurd (by linarith) hδ
        · simp only [hi, ↓reduceIte]
          exact ⟨fun h => ⟨fun h2 => hi (h2 ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)), h⟩,
            fun h => h.2⟩
      unfold mult
      rw [heq, Finset.card_erase_of_mem hi2]
      unfold mult at hneg; omega
    have hz' : k - 2 ≤ mult E' 0 := by
      have hsub : (Finset.univ.filter fun i => E i = 0) ⊆ (Finset.univ.filter fun i => E' i = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, E', intAvg] at hi ⊢
        split_ifs
        · exact havg
        · exact hi
      exact hz.trans (Finset.card_le_card hsub)
    obtain ⟨y, hy, hconst⟩ := ih E' hvals' hpos' hneg' hz'
    exact ⟨y, Relation.ReflTransGen.head hmv hy, hconst⟩

/-! Part 5: Background lemma (Section 5) -/

private lemma list_sum_cons_head {α : Type} (w : α → ℕ) (l : List α) (hl : 0 < l.length) :
    (l.map w).sum = w l[0] + (l.tail.map w).sum := by
  cases l with
  | nil => simp at hl
  | cons a tl => simp

private lemma list_mul_le_sum (c : ℕ) :
    ∀ l : List ℕ, (∀ a ∈ l, c ≤ a) → l.length * c ≤ l.sum := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a tl ih =>
    intro h
    have ha : c ≤ a := h a (List.mem_cons_self ..)
    have htl : tl.length * c ≤ tl.sum := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons, Nat.succ_mul]
    omega

/-- Greedy prefix packing: given a nonempty finite set `N` of indices with weights `w : Fin n → ℕ`
satisfying `1 ≤ w i < k`, `∃ i ∈ N, 2 ≤ w i`, and `k ≤ ∑ i ∈ N, w i`, there is a subset
`P ⊆ N` with `2 ≤ P.card ≤ k - 1`, `k ≤ ∑ i ∈ P, w i`, `∑ i ∈ P, w i + P.card ≤ 2 * k`,
`∑ i ∈ P, w i - k ≤ k - 2`, and `∃ i ∈ P, 2 ≤ w i`. -/
private lemma exists_prefix_pack {n k : ℕ} (hk : 3 ≤ k) (N : Finset (Fin n)) (w : Fin n → ℕ)
    (hw_lo : ∀ i ∈ N, 1 ≤ w i) (hw_hi : ∀ i ∈ N, w i < k)
    (hge2 : ∃ i ∈ N, 2 ≤ w i) (hsum : k ≤ ∑ i ∈ N, w i) :
    ∃ P ⊆ N, 2 ≤ P.card ∧ P.card ≤ k - 1 ∧
      k ≤ ∑ i ∈ P, w i ∧ ∑ i ∈ P, w i + P.card ≤ 2 * k ∧
      ∑ i ∈ P, w i - k ≤ k - 2 ∧ ∃ i ∈ P, 2 ≤ w i := by
  classical
  -- Sort `N` in non-increasing order of `w`.
  let L : List (Fin n) := N.toList.mergeSort (fun x y => decide (w y ≤ w x))
  have hperm : L.Perm N.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr N.nodup_toList
  have hmemL : ∀ x, x ∈ L ↔ x ∈ N := fun x => by rw [hperm.mem_iff, Finset.mem_toList]
  have hsorted : L.Pairwise (fun x y => w y ≤ w x) := by
    have h1 := List.pairwise_mergeSort' (r := fun x y : Fin n => w y ≤ w x) N.toList
    simpa [L] using h1
  have hsumL : (L.map w).sum = ∑ i ∈ N, w i := by
    rw [List.Perm.sum_eq (hperm.map w)]
    have h1 := List.sum_toFinset w N.nodup_toList
    simpa using h1.symm
  -- Pick minimal `s ≤ L.length` with `k ≤ ((L.take s).map w).sum`.
  have hex_s : ∃ s, s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := ⟨L.length, le_rfl, by simp [hsumL, hsum]⟩
  let s : ℕ := Nat.find hex_s
  have hs_spec : s ≤ L.length ∧ k ≤ ((L.take s).map w).sum := Nat.find_spec hex_s
  have hs_min : ∀ s' < s, ((L.take s').map w).sum < k := by
    intro s' hs'
    have hnot := Nat.find_min hex_s hs'
    push_neg at hnot
    exact hnot (by omega)
  have hs_pos : 0 < s := by
    by_contra h
    have : s = 0 := by omega
    have hge := hs_spec.2
    rw [this] at hge
    simp at hge
    omega
  -- `L` is nonempty and its head has weight `≥ 2`.
  have hLne : 0 < L.length := by omega
  have h0_ge2 : 2 ≤ w L[0] := by
    obtain ⟨i2, hi2N, hwi2⟩ := hge2
    have hi2L : i2 ∈ L := (hmemL i2).mpr hi2N
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hi2L
    rcases Nat.eq_zero_or_pos idx with rfl | hpos
    · exact hwi2
    · have hrel := List.pairwise_iff_getElem.mp hsorted 0 idx hLne hidx hpos
      omega
  have hs_ge2 : 2 ≤ s := by
    by_contra h
    have hs1 : s = 1 := by omega
    have hge := hs_spec.2
    rw [hs1, List.take_one, List.head?_eq_getElem?] at hge
    have hget : L[0]? = some L[0] := List.getElem?_eq_getElem hLne
    rw [hget] at hge
    simp at hge
    have hlt := hw_hi L[0] ((hmemL _).mp (List.getElem_mem hLne))
    omega
  -- Let `prev := L.take (s - 1)` and `last := L[s - 1]`.
  let pref := L.take s
  let prev := L.take (s - 1)
  have hlast_lt : s - 1 < L.length := by omega
  let last := L[s - 1]
  have hpref_eq : pref = prev ++ [last] := by
    dsimp only [pref, prev, last]
    have h1 : s = (s - 1) + 1 := by omega
    conv_lhs => rw [h1, List.take_succ_eq_append_getElem hlast_lt]
  have hprev_sum : (prev.map w).sum < k := hs_min (s - 1) (by omega)
  have hpref_sum : (pref.map w).sum = (prev.map w).sum + w last := by
    rw [hpref_eq, List.map_append, List.sum_append]; simp
  have hprev_len : prev.length = s - 1 := by simp [prev]; omega
  have hpref_len : pref.length = s := by simp [pref]; omega
  -- Every element of `prev` has weight `≥ w last`.
  have hprev_ge_last : (s - 1) * w last ≤ (prev.map w).sum := by
    have h1 : ∀ x ∈ prev, w last ≤ w x := by
      intro x hx
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
      have hidx' : idx < s - 1 := by omega
      have hget : prev[idx] = L[idx] := List.getElem_take
      rw [hget]
      exact List.pairwise_iff_getElem.mp hsorted idx (s - 1) (by omega) hlast_lt hidx'
    have h2 : ∀ a ∈ prev.map w, w last ≤ a := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact h1 x hx
    calc (s - 1) * w last = (prev.map w).length * w last := by rw [List.length_map, hprev_len]
      _ ≤ (prev.map w).sum := list_mul_le_sum (w last) (prev.map w) h2
  -- Also `s ≤ (prev.map w).sum` because `L[0] ∈ prev` has weight `≥ 2` and the rest have weight `≥ 1`.
  have hs_le_prev : s ≤ (prev.map w).sum := by
    have hprev_pos : 0 < prev.length := by omega
    have h0eq : prev[0] = L[0] := List.getElem_take
    have htail_len : prev.tail.length = s - 2 := by rw [List.length_tail, hprev_len]; omega
    have htail_ge : s - 2 ≤ (prev.tail.map w).sum := by
      have h2 : ∀ a ∈ prev.tail.map w, 1 ≤ a := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        have hxL : x ∈ L := List.mem_of_mem_take (List.mem_of_mem_tail hx)
        exact hw_lo x ((hmemL x).mp hxL)
      have h3 := list_mul_le_sum 1 (prev.tail.map w) h2
      rw [List.length_map, htail_len, mul_one] at h3
      exact h3
    have hmap_split : (prev.map w).sum = w prev[0] + (prev.tail.map w).sum :=
      list_sum_cons_head w prev hprev_pos
    calc s = 2 + (s - 2) := by omega
      _ ≤ w L[0] + (prev.tail.map w).sum := by omega
      _ = w prev[0] + (prev.tail.map w).sum := by rw [h0eq]
      _ = (prev.map w).sum := hmap_split.symm
  have hs_le : s ≤ k - 1 := by omega
  -- Key arithmetic inequality: `w last + s ≤ k + 1`.
  have hlast_s : w last + s ≤ k + 1 := by
    have h1 : (s - 1) * (w last + s) ≤ (k - 1) + (s - 1) * s := by
      have : (s - 1) * w last ≤ k - 1 := by omega
      nlinarith
    have h2 : (k - 1) + (s - 1) * s ≤ (s - 1) * (k + 1) := by
      have : 0 ≤ (s - 2 : ℤ) * ((k : ℤ) - s) := mul_nonneg (by omega) (by omega)
      zify [show 1 ≤ k by omega, show 1 ≤ s by omega]
      linarith
    have h3 : (s - 1) * (w last + s) ≤ (s - 1) * (k + 1) := h1.trans h2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  -- Convert `pref` into a `Finset`.
  let P : Finset (Fin n) := pref.toFinset
  have hP_nodup : pref.Nodup := hnodup.sublist (List.take_sublist s L)
  have hP_sub : P ⊆ N := fun x hx => (hmemL x).mp (List.mem_of_mem_take (List.mem_toFinset.mp hx))
  have hP_card : P.card = s := by rw [List.toFinset_card_of_nodup hP_nodup, hpref_len]
  have hP_sum : ∑ i ∈ P, w i = (pref.map w).sum := by
    rw [List.sum_toFinset _ hP_nodup]
  have hlast_lt_k : w last < k := hw_hi last ((hmemL last).mp (List.getElem_mem hlast_lt))
  have h0_mem : L[0] ∈ P := by
    rw [List.mem_toFinset]
    have h0eq : pref[0] = L[0] := List.getElem_take
    rw [← h0eq]
    exact List.getElem_mem (by omega)
  refine ⟨P, hP_sub, by omega, by omega, by rw [hP_sum]; exact hs_spec.2, ?_, ?_, ⟨L[0], h0_mem, h0_ge2⟩⟩
  · rw [hP_sum, hP_card, hpref_sum]; omega
  · rw [hP_sum, hpref_sum]; omega

/-- Helper: if every `E i - b` is a multiple of `δ`, `Legal k n E`, and `gcd(δ, k) = 1`,
then `gcd(δ, n) = 1`. -/
private lemma gcd_delta_n_eq_one {k n : ℕ} (hn : 0 < n) (E : Fin n → ℤ) (hleg : Legal k n E)
    (b δ : ℤ) (hcop : Int.gcd δ k = 1) (hmult : ∀ i : Fin n, δ ∣ E i - b) :
    Int.gcd δ n = 1 := by
  by_contra hne
  have hpos : 0 < Int.gcd δ n := Nat.gcd_pos_of_pos_right _ hn
  have hge2 : 2 ≤ Int.gcd δ n := by omega
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (by omega : Int.gcd δ n ≠ 1)
  have hpd : (p : ℤ) ∣ δ := (Int.natCast_dvd_natCast.mpr hpg).trans (Int.gcd_dvd_left δ n)
  have hpn : p ∣ n := hpg.trans (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right δ n))
  have hpk : ¬ p ∣ k := by
    intro h
    have h1 : p ∣ Int.gcd δ k := Nat.dvd_gcd (Int.natCast_dvd.mp hpd) h
    rw [hcop] at h1
    exact hp.ne_one (Nat.dvd_one.mp h1)
  have hpmem : p ∈ dangerPrimes k n :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩, hpk⟩
  obtain ⟨i, j, hij⟩ := hleg p hpmem
  apply hij
  have : E i - E j = (E i - b) - (E j - b) := by ring
  rw [this]
  exact dvd_sub (hpd.trans (hmult i)) (hpd.trans (hmult j))

/-- Descent Case 1 (Background Lemma): if some `b` has `mult E b ≥ 2 * k - 1` and `|heavy k E| ≥ 2`,
then either `E` is directly mixable (symmetric triple), or there is a safe energy-dropping step
preserving `|heavy k E'| ≥ 2`. -/
private lemma descent_background {k n : ℕ} (hk : 3 ≤ k) (hn : 4 * k ≤ n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E)
    {a b : ℤ} (hab : a ≠ b) (ha : k ≤ mult E a) (hb : 2 * k - 1 ≤ mult E b) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ 2 ≤ (heavy k E').card := by
  have hk0 : k ≠ 0 := by omega
  have hb_k : k ≤ mult E b := by omega
  -- Branch 1: `gcd(a - b, k) > 1`.
  by_cases hgcd : 1 < Int.gcd (a - b) k
  · right
    obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
      step_nonunit hk E hsum hleg hab ha hb_k hgcd
    have hmb' : k ≤ mult E' b := by
      have : 1 ≤ k / Int.gcd (a - b) k :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
      omega
    have h2h : 2 ≤ (heavy k E').card := by
      have hsub : ({b, b + (a - b) / (Int.gcd (a - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmc
      exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
    exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
  -- Now `δ = a - b` is coprime to `k`.
  set δ : ℤ := a - b with hδ_def
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hab
  have hcop : Int.gcd δ k = 1 := by
    have hpos : 0 < Int.gcd δ k := Nat.gcd_pos_of_pos_right _ (by omega)
    omega
  -- Branch 2: some `i₀` has `E i₀ ∉ {a, b}` and `E i₀` is not of the form `b - j * δ` (`1 ≤ j < k`).
  by_cases hbad : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧
      ¬ (∃ j : ℕ, 1 ≤ j ∧ j < k ∧ E i₀ = b - (j : ℤ) * δ)
  · right
    obtain ⟨i₀, hxa, hxb, hnotform⟩ := hbad
    obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have hmb' : k ≤ mult (intAvg k E S) b := by omega
    have hmb_ne : m ≠ b := by
      intro h
      rw [h] at hkm
      have hEq : E i₀ = b - (i : ℤ) * δ := by linarith
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        rw [hi0] at hEq
        simp at hEq
        exact hxb hEq
      exact hnotform ⟨i, hi1, hilt, hEq⟩
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmm
      exact (Finset.card_pair hmb_ne.symm) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push_neg at hbad
  -- Now every `i` has `E i = b + δ`, `E i = b`, or `E i = b - j * δ` for some `1 ≤ j < k`.
  have hmult_δ : ∀ i : Fin n, δ ∣ E i - b := by
    intro i
    by_cases hia : E i = a
    · exact hia ▸ dvd_refl δ
    · by_cases hib : E i = b
      · rw [hib, sub_self]; exact dvd_zero δ
      · obtain ⟨j, _, _, hj⟩ := hbad i hia hib
        exact ⟨-(j : ℤ), by rw [hj]; ring⟩
  have hcop_n : Int.gcd δ n = 1 := gcd_delta_n_eq_one (by omega) E hleg b δ hcop hmult_δ
  -- Branch 3: `2 * k - 1 ≤ mult E a`.
  by_cases ha_big : 2 * k - 1 ≤ mult E a
  · right
    -- There must be a third value `i₀` (else `n ∣ mult E a`).
    have hex3 : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b := by
      by_contra hno
      push_neg at hno
      have hsum_ab : ∑ i : Fin n, (E i - b) = (mult E a : ℤ) * δ := by
        have hpart : ∀ i : Fin n, E i - b = if E i = a then δ else 0 := by
          intro i
          by_cases hi : E i = a
          · rw [if_pos hi, hi, hδ_def]
          · rw [if_neg hi, hno i hi, sub_self]
        rw [Finset.sum_congr rfl (fun i _ => hpart i), Finset.sum_ite, Finset.sum_const_zero,
          add_zero, Finset.sum_const, nsmul_eq_mul]
        rfl
      have hnb : (mult E a : ℤ) * δ = -(n : ℤ) * b := by
        rw [← hsum_ab, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        ring
      have hdvd_n : (n : ℤ) ∣ (mult E a : ℤ) * δ := ⟨-b, by linarith⟩
      have hcop' : Nat.Coprime n δ.natAbs := by
        rw [Nat.coprime_comm]
        exact hcop_n
      have hdvd_nat : n ∣ mult E a := hcop'.dvd_of_dvd_mul_right (by
        have := Int.natCast_dvd.mp hdvd_n
        simpa [Int.natAbs_mul] using this)
      have hlt_n : mult E a < n := by
        have hdis : Disjoint (Finset.univ.filter fun i => E i = a) (Finset.univ.filter fun i => E i = b) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle := Finset.card_le_univ ((Finset.univ.filter fun i => E i = a) ∪ (Finset.univ.filter fun i => E i = b))
        rw [Finset.card_union_of_disjoint hdis, Fintype.card_fin] at hle
        unfold mult at hb ⊢; omega
      have hle_n := Nat.le_of_dvd (by omega) hdvd_nat
      omega
    obtain ⟨i₀, hxa, hxb⟩ := hex3
    obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hma, hmb, _, _, _⟩ :=
      step_unit_adj hk E hsum hleg hab ha hb_k hcop i₀ hxa hxb
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({a, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · omega
        · rw [Finset.mem_singleton.mp hv]; omega
      exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  -- Branch 4: some third value `x ≠ a, b` has `2 * k - 1 ≤ mult E x`.
  by_cases hx_big : ∃ x : ℤ, x ≠ a ∧ x ≠ b ∧ 2 * k - 1 ≤ mult E x
  · right
    obtain ⟨x, hxa, hxb, hx_mult⟩ := hx_big
    by_cases hgx : 1 < Int.gcd (x - b) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, hcb, hmc, hmb, _⟩ :=
        step_nonunit hk E hsum hleg hxb (by omega) hb_k hgx
      have hmb' : k ≤ mult E' b := by
        have : 1 ≤ k / Int.gcd (x - b) k :=
          Nat.div_pos (Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _))) (by omega)
        omega
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({b, b + (x - b) / (Int.gcd (x - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmb'
          · rw [Finset.mem_singleton.mp hv]; exact hmc
        exact (Finset.card_pair hcb.symm) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    · have hcopx : Int.gcd (x - b) k = 1 := by
        have hpos : 0 < Int.gcd (x - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, _, _, _, _, hmv, hsum', hleg', hen', _, _, _, _, hmx, hmb, _, _, _⟩ :=
        step_unit_adj hk E hsum hleg hxb (by omega) hb_k hcopx ia (by rw [hEia]; exact hxa.symm) (by rw [hEia]; exact hab)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({x, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · omega
          · rw [Finset.mem_singleton.mp hv]; omega
        exact (Finset.card_pair hxb) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  push_neg at hx_big
  -- Now `mult E a ≤ 2 * k - 2`, `mult E b ≥ 2 * k - 1`, and every `i` not equal to `a` or `b`
  -- has `E i = b - w i * δ` with `1 ≤ w i < k` and `mult E (E i) ≤ 2 * k - 2`.
  let N : Finset (Fin n) := Finset.univ.filter fun i => E i ≠ a ∧ E i ≠ b
  let w : Fin n → ℕ := fun i => ((b - E i) / δ).toNat
  have hw_eq : ∀ i ∈ N, 1 ≤ w i ∧ w i < k ∧ E i = b - (w i : ℤ) * δ := by
    intro i hi
    obtain ⟨hia, hib⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨j, hj1, hjk, hj⟩ := hbad i hia hib
    have hdiv : (b - E i) / δ = (j : ℤ) := by
      have : b - E i = δ * (j : ℤ) := by rw [hj]; ring
      rw [this, Int.mul_ediv_cancel_left _ hδ0]
    have hwj : w i = j := by simp only [w, hdiv, Int.toNat_natCast]
    rw [hwj]
    exact ⟨hj1, hjk, hj⟩
  -- Compute `0 = ∑ E = n * b + (mult E a - ∑_{i ∈ N} w i) * δ`.
  have hzero_rel : (n : ℤ) * b + ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ = 0 := by
    have hsplit : ∑ i : Fin n, (E i - b) = ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := by
      have h1 : ∀ i : Fin n, E i - b =
          (if E i = a then δ else 0) + (if i ∈ N then -((w i : ℤ) * δ) else 0) := by
        intro i
        by_cases hia : E i = a
        · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.1 hia
          rw [if_pos hia, if_neg hiN, hia, hδ_def, add_zero]
        · by_cases hib : E i = b
          · have hiN : i ∉ N := fun h => (Finset.mem_filter.mp h).2.2 hib
            rw [if_neg hia, if_neg hiN, hib, sub_self, add_zero]
          · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
            have heq := (hw_eq i hiN).2.2
            rw [if_neg hia, if_pos hiN, heq]
            ring
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib]
      have hs1 : ∑ i : Fin n, (if E i = a then δ else 0) = (mult E a : ℤ) * δ := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]; rfl
      have hs2 : ∑ i : Fin n, (if i ∈ N then -((w i : ℤ) * δ) else 0) = -(((∑ i ∈ N, w i : ℕ) : ℤ) * δ) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_neg_distrib, ← Finset.sum_mul]
        push_cast; rfl
      rw [hs1, hs2]; ring
    have h2 : ∑ i : Fin n, (E i - b) = -(n : ℤ) * b := by
      rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  have hdvd_diff : (n : ℤ) ∣ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by
    have hd1 : (n : ℤ) ∣ ((mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ)) * δ := ⟨-b, by linarith⟩
    have hcop' : IsCoprime (n : ℤ) δ := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hcop_n
    exact hcop'.dvd_of_dvd_mul_right hd1
  have hSneg_ge : k ≤ ∑ i ∈ N, w i := by
    by_contra hlt
    have hpos : (0 : ℤ) < (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := by omega
    have hle_n : (n : ℤ) ≤ (mult E a : ℤ) - ((∑ i ∈ N, w i : ℕ) : ℤ) := Int.le_of_dvd hpos hdvd_diff
    omega
  -- Subcase 6a: some `i ∈ N` has `2 ≤ w i`.
  by_cases hge2 : ∃ i ∈ N, 2 ≤ w i
  · right
    obtain ⟨P, hPN, hP2, hPk1, hPT, hPTs, hPtk2, ⟨i2, hi2P, hwi2⟩⟩ :=
      exists_prefix_pack hk N w (fun i hi => (hw_eq i hi).1) (fun i hi => (hw_eq i hi).2.1) hge2 hSneg_ge
    set s : ℕ := P.card
    set T : ℕ := ∑ i ∈ P, w i
    set t : ℕ := T - k
    set z : ℕ := k - s - t
    have hstz : s + t + z = k := by omega
    obtain ⟨Sa, hSa_sub, hSa_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = a) (n := t) (by unfold mult at ha; omega)
    obtain ⟨Sb, hSb_sub, hSb_card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.filter fun i => E i = b) (n := z) (by unfold mult at hb; omega)
    have hdis_Pa : Disjoint P Sa := by
      rw [Finset.disjoint_left]; intro i hiP hia
      exact (Finset.mem_filter.mp (hPN hiP)).2.1 (Finset.mem_filter.mp (hSa_sub hia)).2
    have hdis_Pb : Disjoint P Sb := by
      rw [Finset.disjoint_left]; intro i hiP hib
      exact (Finset.mem_filter.mp (hPN hiP)).2.2 (Finset.mem_filter.mp (hSb_sub hib)).2
    have hdis_ab : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]; intro i hia hib
      exact hab ((Finset.mem_filter.mp (hSa_sub hia)).2.symm.trans (Finset.mem_filter.mp (hSb_sub hib)).2)
    let S : Finset (Fin n) := P ∪ (Sa ∪ Sb)
    have hdis_PU : Disjoint P (Sa ∪ Sb) := Finset.disjoint_union_right.mpr ⟨hdis_Pa, hdis_Pb⟩
    have hS_card : S.card = k := by
      rw [Finset.card_union_of_disjoint hdis_PU, Finset.card_union_of_disjoint hdis_ab, hSa_card, hSb_card]
      omega
    have hsumS : ∑ i ∈ S, E i = (k : ℤ) * (b - δ) := by
      rw [Finset.sum_union hdis_PU, Finset.sum_union hdis_ab]
      have h1 : ∑ i ∈ P, E i = (s : ℤ) * b - (T : ℤ) * δ := by
        rw [Finset.sum_congr rfl (fun i hi => (hw_eq i (hPN hi)).2.2),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
        have hTcast : (∑ i ∈ P, (w i : ℤ)) = (T : ℤ) := by dsimp only [T]; rw [Nat.cast_sum]
        rw [hTcast]
      have h2 : ∑ i ∈ Sa, E i = (t : ℤ) * (b + δ) := by
        rw [Finset.sum_congr rfl (g := fun _ => b + δ)
          (fun i hi => by rw [(Finset.mem_filter.mp (hSa_sub hi)).2, hδ_def]; ring),
          Finset.sum_const, hSa_card, nsmul_eq_mul]
      have h3 : ∑ i ∈ Sb, E i = (z : ℤ) * b := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hSb_sub hi)).2),
          Finset.sum_const, hSb_card, nsmul_eq_mul]
      rw [h1, h2, h3]
      have hstz' : (s : ℤ) + t + z = k := by exact_mod_cast hstz
      have htT' : (t : ℤ) = (T : ℤ) - k := by dsimp only [t]; omega
      calc (s : ℤ) * b - (T : ℤ) * δ + ((t : ℤ) * (b + δ) + (z : ℤ) * b)
          = ((s : ℤ) + t + z) * b + ((t : ℤ) - T) * δ := by ring
        _ = (k : ℤ) * b + (-(k : ℤ)) * δ := by rw [hstz', show (t : ℤ) - T = -(k : ℤ) by linarith]
        _ = (k : ℤ) * (b - δ) := by ring
    have hdvd : (k : ℤ) ∣ ∑ i ∈ S, E i := ⟨b - δ, hsumS⟩
    have havg : (∑ i ∈ S, E i) / (k : ℤ) = b - δ := by
      rw [hsumS, Int.mul_ediv_cancel_left _ (by exact_mod_cast hk0)]
    have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
      refine ⟨i2, Finset.mem_union_left _ hi2P, ?_⟩
      rw [havg, (hw_eq i2 (hPN hi2P)).2.2]
      intro h
      have : ((w i2 : ℤ) - 1) * δ = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · exact hδ0 h2
    -- Untouched copies of `a` and `b` give safety via Rule S1 (since `gcd(δ, n) = 1`).
    have hleg' : Legal k n (intAvg k E S) := by
      have hlta : Sa.card < (Finset.univ.filter fun i => E i = a).card := by unfold mult at ha; omega
      obtain ⟨ia, hia1, hia2⟩ := Finset.exists_mem_notMem_of_card_lt_card hlta
      have hiaS : ia ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.1 (Finset.mem_filter.mp hia1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hia2 h2a
          · exact hab ((Finset.mem_filter.mp hia1).2.symm.trans (Finset.mem_filter.mp (hSb_sub h2b)).2)
      have hltb : Sb.card < (Finset.univ.filter fun i => E i = b).card := by unfold mult at hb; omega
      obtain ⟨ib, hib1, hib2⟩ := Finset.exists_mem_notMem_of_card_lt_card hltb
      have hibS : ib ∉ S := by
        intro h
        rcases Finset.mem_union.mp h with h1 | h2
        · exact (Finset.mem_filter.mp (hPN h1)).2.2 (Finset.mem_filter.mp hib1).2
        · rcases Finset.mem_union.mp h2 with h2a | h2b
          · exact hab ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans (Finset.mem_filter.mp hib1).2)
          · exact hib2 h2b
      refine legal_of_two_untouched E S (fun p hp => ⟨ia, hiaS, ib, hibS, ?_⟩)
      rw [(Finset.mem_filter.mp hia1).2, (Finset.mem_filter.mp hib1).2]
      intro hd
      have hp_mem := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
      have hp1 : p ∣ Int.gcd δ n := Nat.dvd_gcd (Int.natCast_dvd.mp hd) hp_mem.2.1
      rw [hcop_n] at hp1
      exact hp_mem.1.ne_one (Nat.dvd_one.mp hp1)
    have hmb' : k ≤ mult (intAvg k E S) b := by
      have hle := intAvg_mult_ge_sub (k := k) E S b
      have hfilt : (S.filter fun i => E i = b).card ≤ z := by
        have hsub : (S.filter fun i => E i = b) ⊆ Sb := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rcases Finset.mem_union.mp hi.1 with h1 | h2
          · exact absurd hi.2 (Finset.mem_filter.mp (hPN h1)).2.2
          · rcases Finset.mem_union.mp h2 with h2a | h2b
            · exact absurd ((Finset.mem_filter.mp (hSa_sub h2a)).2.symm.trans hi.2) hab
            · exact h2b
        exact (Finset.card_le_card hsub).trans hSb_card.le
      omega
    have hmd' : k ≤ mult (intAvg k E S) (b - δ) := intAvg_mult_eq E S (b - δ) havg.symm (by omega)
    have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
      have hsub : ({b, b - δ} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
        intro v hv
        rw [mem_heavy (by omega)]
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact hmb'
        · rw [Finset.mem_singleton.mp hv]; exact hmd'
      have hne : b ≠ b - δ := fun h => hδ0 (by linarith)
      exact (Finset.card_pair hne) ▸ Finset.card_le_card hsub
    exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
      by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
      intAvg_energy_lt hk0 E S hS_card hdvd hnc, h2h⟩
  -- Subcase 6b: every `i ∈ N` has `w i = 1`, yielding the symmetric triple `(δ^A, (-δ)^A, 0^B)`.
  push_neg at hge2
  left
  have hw1 : ∀ i ∈ N, w i = 1 := fun i hi => by
    have hlo := (hw_eq i hi).1
    have hhi := hge2 i hi
    omega
  have hN_eq : N = Finset.univ.filter fun i => E i = b - δ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hi
      have h := (hw_eq i hi).2.2
      rw [hw1 i hi, Nat.cast_one, one_mul] at h
      exact h
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hia => hδ0 (by rw [hia] at h; linarith),
        fun hib => hδ0 (by linarith)⟩
  have hsumN : ∑ i ∈ N, w i = mult E (b - δ) := by
    rw [Finset.sum_congr rfl (fun i hi => hw1 i hi), Finset.sum_const, smul_eq_mul, mul_one, hN_eq]
    rfl
  rw [hsumN] at hdvd_diff hzero_rel
  have hmc_lt : mult E (b - δ) < 2 * k - 1 := by
    have := hx_big (b - δ) (fun h => hδ0 (by linarith)) (fun h => hδ0 (by linarith))
    omega
  have hAc_eq : mult E a = mult E (b - δ) := by
    by_contra hne
    rcases lt_or_gt_of_ne (show (mult E a : ℤ) - (mult E (b - δ) : ℤ) ≠ 0 by omega) with hlt | hgt
    · have hle := Int.le_of_dvd (by omega : 0 < -((mult E a : ℤ) - (mult E (b - δ) : ℤ))) (dvd_neg.mpr hdvd_diff)
      omega
    · have hle := Int.le_of_dvd hgt hdvd_diff
      omega
  have hb0 : b = 0 := by
    rw [hAc_eq, sub_self, zero_mul, add_zero] at hzero_rel
    exact (mul_eq_zero.mp hzero_rel).resolve_left (by exact_mod_cast (show n ≠ 0 by omega))
  have ha_eq : a = δ := by rw [hδ_def, hb0, sub_zero]
  have hvals : ∀ i : Fin n, E i = δ ∨ E i = -δ ∨ E i = 0 := by
    intro i
    by_cases hia : E i = a
    · exact Or.inl (hia.trans ha_eq)
    · by_cases hib : E i = b
      · exact Or.inr (Or.inr (hib.trans hb0))
      · have hiN : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hia, hib⟩
        rw [hN_eq] at hiN
        have h := (Finset.mem_filter.mp hiN).2
        rw [hb0, zero_sub] at h
        exact Or.inr (Or.inl h)
  rw [hb0, zero_sub] at hAc_eq
  rw [ha_eq] at hAc_eq
  rw [hb0] at hb
  exact mixable_symmetric_triple hk δ hδ0 (mult E δ) E hvals rfl hAc_eq.symm (by omega)

/-! Part 6: Main descent across all heavy-set sizes and strong induction -/

private lemma descent_step {k n : ℕ} (hk : 3 ≤ k) (hcap : 4 * k + (dangerPrimes k n).card ≤ n)
    (E : Fin n → ℤ) (hsum : ∑ i, E i = 0) (hleg : Legal k n E) (h2 : 2 ≤ (heavy k E).card) :
    Mixable k (fun i => (E i : ℚ)) ∨
    ∃ E' : Fin n → ℤ,
      Move k (fun i => (E i : ℚ)) (fun i => (E' i : ℚ)) ∧
      ∑ i, E' i = 0 ∧ Legal k n E' ∧ energy E' < energy E ∧ 2 ≤ (heavy k E').card := by
  have hk0 : k ≠ 0 := by omega
  have h2k : 2 * k < n := by omega
  -- Case 1: some heavy value has multiplicity `≥ 2 * k - 1`.
  by_cases hbg : ∃ b ∈ heavy k E, 2 * k - 1 ≤ mult E b
  · obtain ⟨b, hbH, hb_big⟩ := hbg
    obtain ⟨a, haH, hab⟩ := Finset.exists_mem_ne (by omega : 1 < (heavy k E).card) b
    exact descent_background hk (by omega) E hsum hleg hab ((mem_heavy (by omega)).mp haH) hb_big
  push_neg at hbg
  -- Now every `v ∈ heavy k E` satisfies `k ≤ mult E v ≤ 2 * k - 2`.
  -- Case 2: `4 ≤ (heavy k E).card`.
  by_cases h4 : 4 ≤ (heavy k E).card
  · right
    -- Extract 4 sorted heavy values `a1 < a2 < a3 < a4`.
    let L := (heavy k E).sort (· ≤ ·)
    have hLlen : 4 ≤ L.length := by rw [Finset.length_sort]; exact h4
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a1 := L[0]
    set a2 := L[1]
    set a3 := L[2]
    set a4 := L[3]
    have h12 : a1 < a2 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have h23 : a2 < a3 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have h34 : a3 < a4 := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 2 3 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 2 3 (by omega) (by omega) (by omega))
    have hm1 : k ≤ mult E a1 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hm2 : k ≤ mult E a2 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hm3 : k ≤ mult E a3 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    have hm4 : k ≤ mult E a4 := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 3 < L.length by omega)))
    by_cases hg12 : 1 < Int.gcd (a1 - a2) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, _, _, _, hkeep⟩ :=
        step_nonunit hk E hsum hleg h12.ne hm1 hm2 hg12
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a3, a4} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hm3.trans (hkeep a3 (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hm4.trans (hkeep a4 (by omega) (by omega))
        exact (Finset.card_pair h34.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    · have hcop12 : Int.gcd (a1 - a2) k = 1 := by
        have hpos : 0 < Int.gcd (a1 - a2) k := Nat.gcd_pos_of_pos_right _ (by omega)
        omega
      obtain ⟨i3, hi3⟩ := Finset.card_pos.mp (by unfold mult at hm3; omega : 0 < (Finset.univ.filter fun i => E i = a3).card)
      have hEi3 : E i3 = a3 := (Finset.mem_filter.mp hi3).2
      obtain ⟨S, _, m, _, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg h12.ne hm1 hm2 hcop12 i3 (by rw [hEi3]; omega) (by rw [hEi3]; omega)
      have hm_lt : m < a4 := by
        have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * a4 := by
          calc ∑ j ∈ S, E j < ∑ _j ∈ S, a4 := by
                apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                intro j hj
                rcases hSin j hj with h | h | rfl
                · omega
                · omega
                · rw [hEi3]; exact h34
            _ = (k : ℤ) * a4 := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
        rw [← hkm_sum] at hsum_lt
        exact lt_of_mul_lt_mul_left hsum_lt (by omega)
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, a4} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]
            exact hm4.trans (hkeep a4 (by omega) (by omega) (by rw [hEi3]; omega))
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  -- Case 3: `(heavy k E).card = 3`.
  by_cases h3 : (heavy k E).card = 3
  · right
    let L := (heavy k E).sort (· ≤ ·)
    have hLlen : L.length = 3 := by rw [Finset.length_sort]; exact h3
    have hLle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (heavy k E) (· ≤ ·)
    have hLnd : L.Nodup := Finset.sort_nodup (heavy k E) (· ≤ ·)
    set a := L[0]
    set b := L[1]
    set c := L[2]
    have hab : a < b := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 0 1 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 0 1 (by omega) (by omega) (by omega))
    have hbc : b < c := lt_of_le_of_ne
      (List.pairwise_iff_getElem.mp hLle 1 2 (by omega) (by omega) (by omega))
      (List.pairwise_iff_getElem.mp hLnd 1 2 (by omega) (by omega) (by omega))
    have hma : k ≤ mult E a := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 0 < L.length by omega)))
    have hmb : k ≤ mult E b := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 1 < L.length by omega)))
    have hmc : k ≤ mult E c := (mem_heavy (by omega)).mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (show 2 < L.length by omega)))
    -- Check if `gcd(b - a, k) > 1` or `gcd(c - b, k) > 1`.
    by_cases hgab : 1 < Int.gcd (b - a) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep⟩ :=
        step_nonunit hk E hsum hleg hab.ne' hmb hma hgab
      have hlt_c : a + (b - a) / (Int.gcd (b - a) k : ℤ) < c := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (b - a) k
        have hpos : (0 : ℤ) < (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (b - a) k)
        have hdiv : (b - a) / (Int.gcd (b - a) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hge2 : (2 : ℤ) ≤ (Int.gcd (b - a) k : ℤ) := by exact_mod_cast (by omega : 2 ≤ Int.gcd (b - a) k)
        have hqpos : 0 ≤ q := by nlinarith only [hab, hq, hpos]
        nlinarith only [hab, hbc, hq, hge2, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a + (b - a) / (Int.gcd (b - a) k : ℤ), c} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmv'
          · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega))
        exact (Finset.card_pair hlt_c.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    by_cases hgbc : 1 < Int.gcd (c - b) k
    · obtain ⟨E', hmv, hsum', hleg', hen', _, _, hmv', _, hkeep⟩ :=
        step_nonunit hk E hsum hleg hbc.ne' hmc hmb hgbc
      have hgt_a : a < b + (c - b) / (Int.gcd (c - b) k : ℤ) := by
        obtain ⟨q, hq⟩ := Int.gcd_dvd_left (c - b) k
        have hpos : (0 : ℤ) < (Int.gcd (c - b) k : ℤ) := by exact_mod_cast (by omega : 0 < Int.gcd (c - b) k)
        have hdiv : (c - b) / (Int.gcd (c - b) k : ℤ) = q := by
          conv_lhs => arg 1; rw [hq]
          exact Int.mul_ediv_cancel_left _ hpos.ne'
        rw [hdiv]
        have hqpos : 0 ≤ q := by nlinarith only [hbc, hq, hpos]
        linarith only [hab, hqpos]
      have h2h : 2 ≤ (heavy k E').card := by
        have hsub : ({a, b + (c - b) / (Int.gcd (c - b) k : ℤ)} : Finset ℤ) ⊆ heavy k E' := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma.trans (hkeep a (by omega) (by omega))
          · rw [Finset.mem_singleton.mp hv]; exact hmv'
        exact (Finset.card_pair hgt_a.ne) ▸ Finset.card_le_card hsub
      exact ⟨E', hmv, hsum', hleg', hen', h2h⟩
    -- Now `gcd(a - b, k) = 1` and `gcd(b - c, k) = 1`.
    have hcop_ab : Int.gcd (a - b) k = 1 := by
      have heq : Int.gcd (a - b) k = Int.gcd (b - a) k := by
        unfold Int.gcd; rw [show a - b = -(b - a) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (b - a) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    have hcop_bc : Int.gcd (b - c) k = 1 := by
      have heq : Int.gcd (b - c) k = Int.gcd (c - b) k := by
        unfold Int.gcd; rw [show b - c = -(c - b) by ring, Int.natAbs_neg]
      have hpos : 0 < Int.gcd (c - b) k := Nat.gcd_pos_of_pos_right _ (by omega)
      omega
    -- Subcase 3a: some entry `i₀` has `E i₀ ∉ {a, b, c}`.
    by_cases hex_out : ∃ i₀ : Fin n, E i₀ ≠ a ∧ E i₀ ≠ b ∧ E i₀ ≠ c
    · obtain ⟨i₀, hxa, hxb, hxc⟩ := hex_out
      by_cases hlt : E i₀ < c
      · obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab i₀ hxa hxb
        have hm_lt : m < c := by
          have hsum_lt : ∑ j ∈ S, E j < (k : ℤ) * c := by
            calc ∑ j ∈ S, E j < ∑ _j ∈ S, c := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hlt
              _ = (k : ℤ) * c := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
          rw [← hkm_sum] at hsum_lt
          exact lt_of_mul_lt_mul_left hsum_lt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hmm
            · rw [Finset.mem_singleton.mp hv]; exact hmc.trans (hkeep c (by omega) (by omega) hxc.symm)
          exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
      · have hgt : a < E i₀ := by omega
        obtain ⟨S, i, m, hilt, hSc, hmv, hsum', hleg', hen', _, hkm_sum, _, hmm, _, _, hkeep, hSin, _⟩ :=
          step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc i₀ hxb hxc
        have hm_gt : a < m := by
          have hsum_gt : (k : ℤ) * a < ∑ j ∈ S, E j := by
            calc (k : ℤ) * a = ∑ _j ∈ S, a := by rw [Finset.sum_const, hSc, nsmul_eq_mul]
              _ < ∑ j ∈ S, E j := by
                  apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega))
                  intro j hj
                  rcases hSin j hj with h | h | rfl
                  · omega
                  · omega
                  · exact hgt
          rw [← hkm_sum] at hsum_gt
          exact lt_of_mul_lt_mul_left hsum_gt (by omega)
        have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
          have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
            intro v hv
            rw [mem_heavy (by omega)]
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hma.trans (hkeep a (by omega) (by omega) hxa.symm)
            · rw [Finset.mem_singleton.mp hv]; exact hmm
          exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
        exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
    push_neg at hex_out
    -- Subcase 3b: every entry is in `{a, b, c}`. Since `mult E b < 2 * k - 1` and `n ≥ 4 * k`,
    -- either `k + 1 ≤ mult E a` or `k + 1 ≤ mult E c`.
    have hsum_mult : mult E a + mult E b + mult E c = n := by
      have hunion : (Finset.univ.filter fun i => E i = a) ∪
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h1 : E i = a
        · exact Or.inl h1
        · by_cases h2 : E i = b
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hex_out i h1 h2))
      have hd1 : Disjoint (Finset.univ.filter fun i => E i = a)
          ((Finset.univ.filter fun i => E i = b) ∪ (Finset.univ.filter fun i => E i = c)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        rcases Finset.mem_union.mp h2 with h2b | h2c
        · exact hab.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2b).2)
        · exact (hab.trans hbc).ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2c).2)
      have hd2 : Disjoint (Finset.univ.filter fun i => E i = b) (Finset.univ.filter fun i => E i = c) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        exact hbc.ne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
        Finset.card_univ, Fintype.card_fin] at hcard
      unfold mult; omega
    have hmb_small : mult E b < 2 * k - 1 := hbg b ((mem_heavy (by omega)).mpr hmb)
    by_cases ha_gt : k + 1 ≤ mult E a
    · obtain ⟨ia, hia⟩ := Finset.card_pos.mp (by unfold mult at ha_gt; omega : 0 < (Finset.univ.filter fun i => E i = a).card)
      have hEia : E ia = a := (Finset.mem_filter.mp hia).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hbc.ne hmb hmc hcop_bc ia (by rw [hEia]; omega) (by rw [hEia]; omega)
      have hm_gt : a < m := by
        rw [hEia] at hkm
        have h1 : (i : ℤ) * (b - c) = -((i : ℤ) * (c - b)) := by ring
        have h2 : (k : ℤ) * m - (k : ℤ) * a = ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) + (i : ℤ) * (b - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (b - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (b - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * a < (k : ℤ) * m) (by omega)
      have hma' : k ≤ mult (intAvg k E S) a := by
        have hle := intAvg_mult_ge_sub (k := k) E S a
        have hfilt : (S.filter fun j => E j = a).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = a) ⊆ {ia} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({a, m} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hma'
          · rw [Finset.mem_singleton.mp hv]; exact hmm
        exact (Finset.card_pair hm_gt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
    · have hc_gt : k + 1 ≤ mult E c := by omega
      obtain ⟨ic, hic⟩ := Finset.card_pos.mp (by unfold mult at hc_gt; omega : 0 < (Finset.univ.filter fun i => E i = c).card)
      have hEic : E ic = c := (Finset.mem_filter.mp hic).2
      obtain ⟨S, i, m, hilt, _, hmv, hsum', hleg', hen', _, _, hkm, hmm, _, _, _, hSin, _⟩ :=
        step_unit_adj hk E hsum hleg hab.ne hma hmb hcop_ab ic (by rw [hEic]; omega) (by rw [hEic]; omega)
      have hm_lt : m < c := by
        rw [hEic] at hkm
        have h2 : (k : ℤ) * c - (k : ℤ) * m = ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; linarith
        have h3 : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) + (i : ℤ) * (c - a) := by
          have hge1 : (0 : ℤ) ≤ ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_nonneg (by positivity) (by omega)
          have hge2 : (0 : ℤ) ≤ (i : ℤ) * (c - a) := mul_nonneg (by positivity) (by omega)
          by_cases hi0 : i = 0
          · have hpos : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < k - 1 - i)
            have : (0 : ℤ) < ((k - 1 - i : ℕ) : ℤ) * (c - b) := mul_pos hpos (by omega)
            linarith
          · have hpos : (0 : ℤ) < (i : ℤ) := by exact_mod_cast (by omega : 0 < i)
            have : (0 : ℤ) < (i : ℤ) * (c - a) := mul_pos hpos (by omega)
            linarith
        exact lt_of_mul_lt_mul_left (by linarith only [h2, h3] : (k : ℤ) * m < (k : ℤ) * c) (by omega)
      have hmc' : k ≤ mult (intAvg k E S) c := by
        have hle := intAvg_mult_ge_sub (k := k) E S c
        have hfilt : (S.filter fun j => E j = c).card ≤ 1 := by
          have hsub : (S.filter fun j => E j = c) ⊆ {ic} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            rcases hSin j hj.1 with h1 | h2 | rfl
            · omega
            · omega
            · exact Finset.mem_singleton_self _
          exact (Finset.card_le_card hsub).trans (by simp)
        omega
      have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
        have hsub : ({m, c} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
          intro v hv
          rw [mem_heavy (by omega)]
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hmm
          · rw [Finset.mem_singleton.mp hv]; exact hmc'
        exact (Finset.card_pair hm_lt.ne) ▸ Finset.card_le_card hsub
      exact ⟨intAvg k E S, hmv, hsum', hleg', hen', h2h⟩
  -- Case 4: `(heavy k E).card = 2`, both multiplicities `≤ 2 * k - 2`. Use general-`k` EGZ!
  right
  have h2eq : (heavy k E).card = 2 := by omega
  obtain ⟨a, b, hab, hHab⟩ := Finset.card_eq_two.mp h2eq
  have hma : k ≤ mult E a := (mem_heavy (by omega)).mp (hHab ▸ Finset.mem_insert_self _ _)
  have hmb : k ≤ mult E b := (mem_heavy (by omega)).mp (hHab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hma_hi : mult E a < 2 * k - 1 := hbg a (hHab ▸ Finset.mem_insert_self _ _)
  have hmb_hi : mult E b < 2 * k - 1 := hbg b (hHab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨Ra, hRa_sub, hRa_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = a) (n := k) (by unfold mult at hma; omega)
  obtain ⟨Rb, hRb_sub, hRb_card⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => E i = b) (n := k) (by unfold mult at hmb; omega)
  have hdis_R : Disjoint Ra Rb := by
    rw [Finset.disjoint_left]; intro i h1 h2
    exact hab ((Finset.mem_filter.mp (hRa_sub h1)).2.symm.trans (Finset.mem_filter.mp (hRb_sub h2)).2)
  let U : Finset (Fin n) := (Ra ∪ Rb)ᶜ
  have hU_card : U.card = n - 2 * k := by
    rw [Finset.card_compl, Finset.card_union_of_disjoint hdis_R, Fintype.card_fin, hRa_card, hRb_card]
    omega
  obtain ⟨U', hU'U, hU'c, hU'safe⟩ := exists_safe_pool h2k E hleg U
  have hU'egz : 2 * k - 1 ≤ U'.card := by omega
  obtain ⟨S, hSU', hS_card, hdvd⟩ := Int.erdos_ginzburg_ziv E (s := U') (n := k) hU'egz
  -- Check that `E` is non-constant on `S`: no value appears `k` times in `U`.
  have hnc : ∃ i ∈ S, E i ≠ (∑ j ∈ S, E j) / k := by
    by_contra hall
    push_neg at hall
    set m : ℤ := (∑ j ∈ S, E j) / k
    have hSsub : S ⊆ U.filter fun i => E i = m := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨hU'U (hSU' hi), hall i hi⟩
    have hkle : k ≤ (U.filter fun i => E i = m).card := hS_card ▸ Finset.card_le_card hSsub
    by_cases hma_eq : m = a
    · subst hma_eq
      have hdis : Disjoint Ra (U.filter fun i => E i = m) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        exact Finset.mem_compl.mp (Finset.mem_filter.mp hi2).1 (Finset.mem_union_left _ hi1)
      have hunion : Ra ∪ (U.filter fun i => E i = m) ⊆ Finset.univ.filter fun i => E i = m := by
        intro i hi
        rcases Finset.mem_union.mp hi with h1 | h2
        · exact hRa_sub h1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
      have hle := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdis, hRa_card] at hle
      unfold mult at hma_hi; omega
    · by_cases hmb_eq : m = b
      · subst hmb_eq
        have hdis : Disjoint Rb (U.filter fun i => E i = m) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          exact Finset.mem_compl.mp (Finset.mem_filter.mp hi2).1 (Finset.mem_union_right _ hi1)
        have hunion : Rb ∪ (U.filter fun i => E i = m) ⊆ Finset.univ.filter fun i => E i = m := by
          intro i hi
          rcases Finset.mem_union.mp hi with h1 | h2
          · exact hRb_sub h1
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h2).2⟩
        have hle := Finset.card_le_card hunion
        rw [Finset.card_union_of_disjoint hdis, hRb_card] at hle
        unfold mult at hmb_hi; omega
      · have hnotH : m ∉ heavy k E := by
          rw [hHab]; simp [hma_eq, hmb_eq]
        have hlt : mult E m < k := by
          by_contra h
          exact hnotH ((mem_heavy (by omega)).mpr (by omega))
        have hsub : (U.filter fun i => E i = m) ⊆ Finset.univ.filter fun i => E i = m :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have hle := Finset.card_le_card hsub
        unfold mult at hlt; omega
  have hleg' : Legal k n (intAvg k E S) := legal_of_two_untouched E S (hU'safe S hSU' hS_card)
  have hRa_keep : k ≤ mult (intAvg k E S) a := by
    have hsub : Ra ⊆ Finset.univ.filter fun i => intAvg k E S i = a := by
      intro i hi
      have hiS : i ∉ S := fun h => Finset.mem_compl.mp (hU'U (hSU' h)) (Finset.mem_union_left _ hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [intAvg, hiS, (Finset.mem_filter.mp (hRa_sub hi)).2]⟩
    unfold mult
    exact hRa_card.symm.le.trans (Finset.card_le_card hsub)
  have hRb_keep : k ≤ mult (intAvg k E S) b := by
    have hsub : Rb ⊆ Finset.univ.filter fun i => intAvg k E S i = b := by
      intro i hi
      have hiS : i ∉ S := fun h => Finset.mem_compl.mp (hU'U (hSU' h)) (Finset.mem_union_right _ hi)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [intAvg, hiS, (Finset.mem_filter.mp (hRb_sub hi)).2]⟩
    unfold mult
    exact hRb_card.symm.le.trans (Finset.card_le_card hsub)
  have h2h : 2 ≤ (heavy k (intAvg k E S)).card := by
    have hsub : ({a, b} : Finset ℤ) ⊆ heavy k (intAvg k E S) := by
      intro v hv
      rw [mem_heavy (by omega)]
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact hRa_keep
      · rw [Finset.mem_singleton.mp hv]; exact hRb_keep
    exact (Finset.card_pair hab) ▸ Finset.card_le_card hsub
  exact ⟨intAvg k E S, intAvg_move hk0 E S hS_card hdvd,
    by rw [intAvg_sum hk0 E S hS_card hdvd, hsum], hleg',
    intAvg_energy_lt hk0 E S hS_card hdvd hnc, h2h⟩

private lemma mixable_of_two_heavy {k n : ℕ} (hk : 3 ≤ k)
    (hcap : 4 * k + (dangerPrimes k n).card ≤ n) :
    ∀ (e : ℕ) (E : Fin n → ℤ), energy E ≤ e →
      ∑ i, E i = 0 → Legal k n E → 2 ≤ (heavy k E).card →
      Mixable k (fun i => (E i : ℚ)) := by
  intro e
  induction e with
  | zero =>
    intro E he _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ l : Fin n, E l = 0 := by
      intro l
      have hle : (E l).natAbs ^ 2 ≤ energy E :=
        Finset.single_le_sum (f := fun i => (E i).natAbs ^ 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      have hsq : (E l).natAbs ^ 2 = 0 := by omega
      exact Int.natAbs_eq_zero.mp (by nlinarith)
    dsimp only
    rw [h0 i, h0 j]
  | succ e ih =>
    intro E he hsum hleg h2
    rcases descent_step hk hcap E hsum hleg h2 with hmix | ⟨E', hmv, hsum', hleg', hen', h2'⟩
    · exact hmix
    · obtain ⟨y, hy, hconst⟩ := ih E' (by omega) hsum' hleg' h2'
      exact ⟨y, Relation.ReflTransGen.head hmv hy, hconst⟩

end OMA.P_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1.H1 := by
  open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027 in
  open OMA.P_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1_H1 in
  intro k hk n hn x hx v hv hrad
  have hk0 : k ≠ 0 := by omega
  have hcap := dangerPrimes_card_le hk hn
  obtain ⟨hsum0, hleg0⟩ := legal_init hk (by omega) x hx v hv hrad
  let E0 : Fin n → ℤ := fun i => (k : ℤ) * v i
  have hnc0 : ∃ i j, E0 i ≠ E0 j := by
    obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨i, j, fun h => hij ?_⟩
    have hveq : v i = v j := mul_left_cancel₀ (by exact_mod_cast hk0) h
    have h1 := hc i
    have h2 := hc j
    rw [hveq] at h1
    linarith
  obtain ⟨E1, hreach1, hsum1, hleg1, h2_1⟩ :=
    init_two_heavy hk hcap E0 hsum0 hleg0 (fun i => dvd_mul_right _ _) hnc0
  obtain ⟨y, hreach2, hconst⟩ :=
    mixable_of_two_heavy hk hcap (energy E1) E1 le_rfl hsum1 hleg1 h2_1
  have hmixE0 : Mixable k (fun i => (E0 i : ℚ)) := ⟨y, hreach1.trans hreach2, hconst⟩
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hkc : (k : ℚ) / c ≠ 0 := div_ne_zero (by exact_mod_cast hk0) hc0
  refine mixable_of_affine hk0 ((k : ℚ) / c) (-((k : ℚ) / c * OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027.mean x)) x ?_ hkc
  have heq : (fun i => (k : ℚ) / c * x i + -((k : ℚ) / c * OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027.mean x)) =
      fun i => (E0 i : ℚ) := by
    funext i
    simp only [E0, Int.cast_mul, Int.cast_natCast]
    have hci := hc i
    field_simp
    linarith
  rwa [heq]
