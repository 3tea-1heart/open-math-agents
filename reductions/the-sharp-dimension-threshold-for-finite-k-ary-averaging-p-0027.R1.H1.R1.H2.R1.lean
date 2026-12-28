import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1
import Mathlib

-- Reduction the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy
--
-- Proved here, with no gaps:
-- * For every prime q >= 2, Sk (q * (q - 1)) = q, so when delta k = 1 the lower threshold is
--   k + Sk k + 1 - delta k = q * q.
-- * Fixed 4-move mixing network (Theorem B): for every m >= 2, k = m * (m - 1), and n = m * m,
--   every vector x : Fin (m * m) -> Q is Mixable (m * (m - 1)) x.
--
-- This splits R1.H1.R1.H2 into two hypotheses:
-- * H1: the infinite tail n >= 5 * k for all k >= 3 (proved in sibling step R1.H1 using
--   general-k Erdos-Ginzburg-Ziv, dangerous-prime protection, and quadratic energy descent).
-- * H2: the bounded intermediate band k + Sk k + 1 <= n < 5 * k (non-power of k) for k >= 3.
--   H2 is clearly easier than R1.H1.R1.H2 because it eliminates both the entire infinite tail
--   n >= 5 * k (leaving fewer than 4 * k dimensions for each k) and the delta k = 1 boundary.

namespace OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1

open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1

/-- Linear tail: for every `k ≥ 3` and `n ≥ 5 * k`, `rad (G v) ∣ k` implies `Mixable k x`. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, 5 * k ≤ n →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x

/-- Bounded intermediate band: `k ≥ 3` and `k + Sk k + 1 ≤ n < 5 * k`, not a power of `k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, k + Sk k + 1 ≤ n → n < 5 * k → (∀ m : ℕ, n ≠ k ^ m) →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x

/-- For any prime `q`, `Sk (q * (q - 1)) = q`. -/
theorem sk_prime_mul_pred {q : ℕ} (hq : q.Prime) : Sk (q * (q - 1)) = q := by
  have hq2 : 2 ≤ q := hq.two_le
  have hkpos : 0 < q * (q - 1) := Nat.mul_pos hq.pos (by omega)
  have hqndvd : ¬ q ∣ q - 1 := by
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hfacq : (q * (q - 1)).factorization q = 1 := by
    rw [Nat.factorization_mul hq.ne_zero (by omega), Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hqndvd]
  have hge : q ≤ Sk (q * (q - 1)) := by
    unfold Sk
    have hmem : q ∈ (q * (q - 1)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_right q _, hkpos.ne'⟩
    have hle := Finset.le_sup (f := fun p => p ^ (((q * (q - 1)).factorization p + 1) / 2)) hmem
    rw [hfacq] at hle
    simpa using hle
  have hle : Sk (q * (q - 1)) ≤ q := by
    unfold Sk
    apply Finset.sup_le
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rcases hp.1.dvd_mul.mp hp.2.1 with hpq | hpq1
    · have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hp.1 hq).mp hpq
      subst hpeq
      rw [hfacq]
      norm_num
    · have hpne : p ≠ q := by
        rintro rfl
        exact hqndvd hpq1
      have hfacp : (q * (q - 1)).factorization p = (q - 1).factorization p := by
        rw [Nat.factorization_mul hq.ne_zero (by omega), Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd (fun h => hpne ((Nat.prime_dvd_prime_iff_eq hp.1 hq).mp h)),
          zero_add]
      rw [hfacp]
      have h1 : ((q - 1).factorization p + 1) / 2 ≤ (q - 1).factorization p := by
        have hpos : 1 ≤ (q - 1).factorization p := hp.1.factorization_pos_of_dvd (by omega) hpq1
        omega
      have h2 : p ^ (((q - 1).factorization p + 1) / 2) ≤ p ^ (q - 1).factorization p :=
        Nat.pow_le_pow_right hp.1.pos h1
      have h3 : p ^ (q - 1).factorization p ≤ q - 1 :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q - 1) p)
      omega
  omega

/-- Fixed 4-move mixing network: for `m ≥ 2`, every vector of length `m * m` is mixable by
`m * (m - 1)`-ary averaging. -/
theorem mixable_sq_mul_pred {m : ℕ} (hm : 2 ≤ m) (x : Fin (m * m) → ℚ) :
    Mixable (m * (m - 1)) x := by
  set k : ℕ := m * (m - 1) with hk_def
  have hkq : (k : ℚ) = (m : ℚ) * ((m : ℚ) - 1) := by
    rw [hk_def, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hk0 : (k : ℚ) ≠ 0 := by rw [hkq]; exact mul_ne_zero hm0 hm1
  have hkn : k + m = m * m := by
    rw [hk_def, Nat.mul_sub_left_distrib, mul_one]
    have : m ≤ m * m := Nat.le_mul_self m
    omega
  have hmk : m ≤ k := by
    rw [hk_def]
    exact Nat.le_mul_of_pos_right m (by omega)
  -- Move 1: average a block `A0` of size `k`.
  obtain ⟨A0, _, hA0⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (m * m))))
    (n := k) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let R0 : Finset (Fin (m * m)) := A0ᶜ
  have hR0 : R0.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hA0]; omega
  set a : ℚ := (∑ j ∈ A0, x j) / k with ha_def
  set c : ℚ := (∑ j ∈ R0, x j) / m with hc_def
  let x1 : Fin (m * m) → ℚ := fun i => if i ∈ A0 then (∑ j ∈ A0, x j) / k else x i
  have hm1_move : Move k x x1 := ⟨A0, hA0, rfl⟩
  -- Move 2: pick `P ⊆ A0` of size `m`, and average `S2 = (A0 \ P) ∪ R0`.
  obtain ⟨P, hPA0, hP⟩ := Finset.exists_subset_card_eq (s := A0) (n := m) (by omega)
  let S2 : Finset (Fin (m * m)) := (A0 \ P) ∪ R0
  have hdis_S2 : Disjoint (A0 \ P) R0 :=
    Finset.disjoint_of_subset_left Finset.sdiff_subset disjoint_compl_right
  have hS2_card : S2.card = k := by
    rw [Finset.card_union_of_disjoint hdis_S2, Finset.card_sdiff_of_subset hPA0, hA0, hP, hR0]
    omega
  have hS2_compl : S2 = Pᶜ := by
    ext i
    simp only [S2, R0, Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    constructor
    · rintro (⟨_, hiP⟩ | hiA0)
      · exact hiP
      · exact fun h => hiA0 (hPA0 h)
    · intro hiP
      by_cases hiA0 : i ∈ A0
      · exact Or.inl ⟨hiA0, hiP⟩
      · exact Or.inr hiA0
  set b : ℚ := (((m : ℚ) - 2) * a + c) / ((m : ℚ) - 1) with hb_def
  have hsum_S2 : (∑ j ∈ S2, x1 j) / k = b := by
    rw [Finset.sum_union hdis_S2]
    have h1 : ∑ j ∈ A0 \ P, x1 j = ((k - m : ℕ) : ℚ) * a := by
      rw [Finset.sum_congr rfl (g := fun _ => a) (fun j hj => by simp only [x1, (Finset.mem_sdiff.mp hj).1, ↓reduceIte, ha_def]),
        Finset.sum_const, Finset.card_sdiff_of_subset hPA0, hA0, hP, nsmul_eq_mul]
    have h2 : ∑ j ∈ R0, x1 j = (m : ℚ) * c := by
      rw [Finset.sum_congr rfl (g := x) (fun j hj => by simp only [x1, Finset.mem_compl.mp hj, ↓reduceIte])]
      rw [hc_def]; field_simp
    rw [h1, h2, Nat.cast_sub hmk, hkq, hb_def]
    field_simp
    ring
  let x2 : Fin (m * m) → ℚ := fun i => if i ∈ S2 then (∑ j ∈ S2, x1 j) / k else x1 i
  have hm2_move : Move k x1 x2 := ⟨S2, hS2_card, rfl⟩
  have hx2_P : ∀ i ∈ P, x2 i = a := by
    intro i hi
    have hiS2 : i ∉ S2 := by rw [hS2_compl]; exact Finset.notMem_compl.mpr hi
    simp only [x2, hiS2, ↓reduceIte, x1, hPA0 hi, ↓reduceIte, ha_def]
  have hx2_S2 : ∀ i ∈ S2, x2 i = b := by
    intro i hi
    simp only [x2, hi, ↓reduceIte, hsum_S2]
  -- Move 3: pick `P1 ⊆ P` of size `m - 1` and `Q1 ⊆ S2` of size `k - (m - 1)`.
  obtain ⟨P1, hP1P, hP1⟩ := Finset.exists_subset_card_eq (s := P) (n := m - 1) (by omega)
  obtain ⟨Q1, hQ1S2, hQ1⟩ := Finset.exists_subset_card_eq (s := S2) (n := k - (m - 1)) (by omega)
  let S3 : Finset (Fin (m * m)) := P1 ∪ Q1
  have hdis_S3 : Disjoint P1 Q1 := by
    apply Finset.disjoint_of_subset_left hP1P
    apply Finset.disjoint_of_subset_right hQ1S2
    rw [hS2_compl]
    exact disjoint_compl_right
  have hS3_card : S3.card = k := by
    rw [Finset.card_union_of_disjoint hdis_S3, hP1, hQ1]; omega
  set M : ℚ := (((m : ℚ) - 1) * a + c) / (m : ℚ) with hM_def
  have hM_rel : a + ((m : ℚ) - 1) * b = (m : ℚ) * M := by
    rw [hb_def, hM_def]
    field_simp
    ring
  have hsum_S3 : (∑ j ∈ S3, x2 j) / k = M := by
    rw [Finset.sum_union hdis_S3]
    have h1 : ∑ j ∈ P1, x2 j = ((m - 1 : ℕ) : ℚ) * a := by
      rw [Finset.sum_congr rfl (fun j hj => hx2_P j (hP1P hj)), Finset.sum_const, hP1, nsmul_eq_mul]
    have h2 : ∑ j ∈ Q1, x2 j = ((k - (m - 1) : ℕ) : ℚ) * b := by
      rw [Finset.sum_congr rfl (fun j hj => hx2_S2 j (hQ1S2 hj)), Finset.sum_const, hQ1, nsmul_eq_mul]
    have hm1q : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hkm1q : ((k - (m - 1) : ℕ) : ℚ) = (k : ℚ) - ((m : ℚ) - 1) := by
      rw [Nat.cast_sub (by omega), hm1q]
    rw [h1, h2, hm1q, hkm1q, hkq, hb_def, hM_def]
    field_simp
    ring
  let x3 : Fin (m * m) → ℚ := fun i => if i ∈ S3 then (∑ j ∈ S3, x2 j) / k else x2 i
  have hm3_move : Move k x2 x3 := ⟨S3, hS3_card, rfl⟩
  have hx3_S3 : ∀ i ∈ S3, x3 i = M := by
    intro i hi; simp only [x3, hi, ↓reduceIte, hsum_S3]
  -- Move 4: take `S3ᶜ` (size `m`, containing `1` element of `P` and `m - 1` of `S2`) plus `k - m` elements of `S3`.
  have hS3c_card : S3ᶜ.card = m := by
    rw [Finset.card_compl, Fintype.card_fin, hS3_card]; omega
  obtain ⟨T3, hT3S3, hT3⟩ := Finset.exists_subset_card_eq (s := S3) (n := k - m) (by omega)
  let S4 : Finset (Fin (m * m)) := S3ᶜ ∪ T3
  have hdis_S4 : Disjoint S3ᶜ T3 :=
    Finset.disjoint_of_subset_right hT3S3 disjoint_compl_left
  have hS4_card : S4.card = k := by
    rw [Finset.card_union_of_disjoint hdis_S4, hS3c_card, hT3]; omega
  have hS3c_eq : S3ᶜ = (P \ P1) ∪ (S2 \ Q1) := by
    ext i
    simp only [S3, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff, not_or]
    constructor
    · rintro ⟨hiP1, hiQ1⟩
      by_cases hiP : i ∈ P
      · exact Or.inl ⟨hiP, hiP1⟩
      · exact Or.inr ⟨by rw [hS2_compl]; exact Finset.mem_compl.mpr hiP, hiQ1⟩
    · rintro (⟨hiP, hiP1⟩ | ⟨hiS2, hiQ1⟩)
      · exact ⟨hiP1, fun h => by
          have := hQ1S2 h
          rw [hS2_compl] at this
          exact Finset.mem_compl.mp this hiP⟩
      · exact ⟨fun h => by
          have := hP1P h
          rw [hS2_compl] at hiS2
          exact Finset.mem_compl.mp hiS2 this, hiQ1⟩
  have hdis_PQ : Disjoint (P \ P1) (S2 \ Q1) := by
    apply Finset.disjoint_of_subset_left Finset.sdiff_subset
    apply Finset.disjoint_of_subset_right Finset.sdiff_subset
    rw [hS2_compl]
    exact disjoint_compl_right
  have hsum_S3c : ∑ j ∈ S3ᶜ, x3 j = (m : ℚ) * M := by
    rw [Finset.sum_congr rfl (g := x2) (fun j hj => by simp only [x3, Finset.mem_compl.mp hj, ↓reduceIte]),
      hS3c_eq, Finset.sum_union hdis_PQ]
    have h1 : ∑ j ∈ P \ P1, x2 j = a := by
      rw [Finset.sum_congr rfl (fun j hj => hx2_P j (Finset.mem_sdiff.mp hj).1),
        Finset.sum_const, Finset.card_sdiff_of_subset hP1P, hP, hP1]
      have : m - (m - 1) = 1 := by omega
      rw [this, one_nsmul]
    have h2 : ∑ j ∈ S2 \ Q1, x2 j = ((m - 1 : ℕ) : ℚ) * b := by
      rw [Finset.sum_congr rfl (fun j hj => hx2_S2 j (Finset.mem_sdiff.mp hj).1),
        Finset.sum_const, Finset.card_sdiff_of_subset hQ1S2, hS2_card, hQ1]
      have : k - (k - (m - 1)) = m - 1 := by omega
      rw [this, nsmul_eq_mul]
    rw [h1, h2, Nat.cast_sub (by omega), Nat.cast_one, hM_rel]
  have hsum_S4 : (∑ j ∈ S4, x3 j) / k = M := by
    rw [Finset.sum_union hdis_S4, hsum_S3c]
    have h1 : ∑ j ∈ T3, x3 j = ((k - m : ℕ) : ℚ) * M := by
      rw [Finset.sum_congr rfl (fun j hj => hx3_S3 j (hT3S3 hj)), Finset.sum_const, hT3, nsmul_eq_mul]
    rw [h1, Nat.cast_sub hmk]
    field_simp
    ring
  let x4 : Fin (m * m) → ℚ := fun i => if i ∈ S4 then (∑ j ∈ S4, x3 j) / k else x3 i
  have hm4_move : Move k x3 x4 := ⟨S4, hS4_card, rfl⟩
  have hx4_all : ∀ i : Fin (m * m), x4 i = M := by
    intro i
    by_cases hi : i ∈ S4
    · simp only [x4, hi, ↓reduceIte, hsum_S4]
    · simp only [x4, hi, ↓reduceIte]
      have hiS3 : i ∈ S3 := by
        by_contra h
        exact hi (Finset.mem_union_left _ (Finset.mem_compl.mpr h))
      exact hx3_S3 i hiS3
  refine ⟨x4, ?_, fun i j => by rw [hx4_all i, hx4_all j]⟩
  exact Relation.ReflTransGen.head hm1_move
    (Relation.ReflTransGen.head hm2_move
      (Relation.ReflTransGen.head hm3_move
        (Relation.ReflTransGen.single hm4_move)))

theorem main :
    H1 → H2 → OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1.H2 := by
  intro h1 h2 k hk n hn hnpow x hx v hv hrad
  by_cases h5 : 5 * k ≤ n
  · exact h1 k hk n h5 x hx v hv hrad
  · by_cases hlow : k + Sk k + 1 ≤ n
    · exact h2 k hk n hlow (by omega) hnpow x hx v hv hrad
    · have hex : ∃ q, q.Prime ∧ k = q * (q - 1) := by
        by_contra h
        have hdelta0 : delta k = 0 := by unfold delta; exact if_neg h
        rw [hdelta0] at hn
        omega
      have hdelta : delta k = 1 := by unfold delta; exact if_pos hex
      obtain ⟨q, hq, rfl⟩ := hex
      have hSk := sk_prime_mul_pred hq
      have hq2 := hq.two_le
      have hneq : n = q * q := by
        rw [hSk, hdelta] at hn
        rw [hSk] at hlow
        have : q * (q - 1) + q = q * q := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have := Nat.le_mul_self q
          omega
        omega
      subst hneq
      exact mixable_sq_mul_pred hq2 x

end OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1_H2_R1
