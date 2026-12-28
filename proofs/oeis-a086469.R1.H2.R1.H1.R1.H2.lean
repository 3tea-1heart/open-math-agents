import OMAReductions.R_oeis_a086469_R1_H2_R1_H1_R1

open Finset
open scoped Classical BigOperators
open OMA.S_oeis_a086469

namespace A086469H2

/-! ### Prime signature of `p^i * q^j` and exact representative sums -/

private lemma sig_pow_mul_pow {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    primeSignature (p ^ i * q ^ j) =
      (if i = 0 then 0 else {i}) + (if j = 0 then 0 else {j}) := by
  have h0 : p ^ i * q ^ j ≠ 0 := mul_ne_zero (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero)
  have hf : (p ^ i * q ^ j).factorization =
      Finsupp.single p i + Finsupp.single q j := by
    rw [Nat.factorization_mul (pow_ne_zero i hp.ne_zero) (pow_ne_zero j hq.ne_zero),
      hp.factorization_pow, hq.factorization_pow]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    simp [primeSignature]
  · subst hi
    simp only [pow_zero, one_mul, ↓reduceIte, zero_add, primeSignature, hq.factorization_pow,
      Finsupp.support_single _ hj]
    simp [hj]
  · subst hj
    simp only [pow_zero, mul_one, ↓reduceIte, add_zero, primeSignature, hp.factorization_pow,
      Finsupp.support_single _ hi]
    simp [hi]
  · simp only [hi, hj, ↓reduceIte, primeSignature, hf]
    have hdisj : Disjoint (Finsupp.single p i).support (Finsupp.single q j).support := by
      rw [Finsupp.support_single _ hi, Finsupp.support_single _ hj]
      simp [hpq]
    have hsupp : (Finsupp.single p i + Finsupp.single q j).support = {p, q} := by
      rw [Finsupp.support_add_eq_union, Finsupp.support_single _ hi, Finsupp.support_single _ hj]
      ext x; simp
    rw [hsupp]
    have hpair : ({p, q} : Finset ℕ).val = p ::ₘ {q} := by
      simp [Finset.insert_val, hpq]
    rw [hpair, Multiset.map_cons, Multiset.map_singleton]
    simp [Finsupp.single_eq_of_ne hpq, Finsupp.single_eq_of_ne hpq.symm]

private lemma sig_pow_mul_pow_eq {p q i j i' j' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hi : 0 < i) (hj : 0 < j) (h : primeSignature (p ^ i * q ^ j) = primeSignature (p ^ i' * q ^ j')) :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  rw [sig_pow_mul_pow hp hq hpq, sig_pow_mul_pow hp hq hpq] at h
  have h1 : i ≠ 0 := hi.ne'
  have h2 : j ≠ 0 := hj.ne'
  simp only [h1, h2, ↓reduceIte] at h
  have hcard : ((if i' = 0 then (0 : Multiset ℕ) else {i'}) +
      (if j' = 0 then 0 else {j'})).card = 2 := by
    rw [← h]; simp
  by_cases hi' : i' = 0 <;> by_cases hj' : j' = 0
  · simp [hi', hj'] at hcard
  · simp [hi', hj'] at hcard
  · simp [hi', hj'] at hcard
  · simp only [hi', hj', ↓reduceIte] at h
    have hmem : i' = i ∨ i' = j := by
      have : i' ∈ ({i'} : Multiset ℕ) + {j'} := by simp
      rw [← h] at this
      simpa using this
    have hsum : i + j = i' + j' := by
      have := congrArg Multiset.sum h
      simpa using this
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨rfl, by omega⟩
    · exact Or.inr ⟨rfl, by omega⟩

private lemma sig_pow_eq_one_pair {p q e i' j' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (he : 0 < e) (h : primeSignature (p ^ e) = primeSignature (p ^ i' * q ^ j')) :
    (i' = e ∧ j' = 0) ∨ (i' = 0 ∧ j' = e) := by
  have h0 : primeSignature (p ^ e * q ^ 0) = primeSignature (p ^ i' * q ^ j') := by
    simpa using h
  rw [sig_pow_mul_pow hp hq hpq, sig_pow_mul_pow hp hq hpq] at h0
  simp only [he.ne', ↓reduceIte, add_zero] at h0
  by_cases hi' : i' = 0 <;> by_cases hj' : j' = 0
  · simp [hi', hj'] at h0
  · right
    simp only [hi', hj', ↓reduceIte, zero_add] at h0
    exact ⟨hi', (by simpa using h0.symm)⟩
  · left
    simp only [hi', hj', ↓reduceIte, add_zero] at h0
    exact ⟨(by simpa using h0.symm), hj'⟩
  · have hcard : (({i'} : Multiset ℕ) + {j'}).card = 1 := by
      simp only [hi', hj', ↓reduceIte] at h0
      rw [← h0]; simp
    simp at hcard

private lemma sig_card_pow_mul_pow {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (primeSignature (p ^ i * q ^ j)).card = (if i = 0 then 0 else 1) + (if j = 0 then 0 else 1) := by
  rw [sig_pow_mul_pow hp hq hpq]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]

private lemma mem_divisors_two_primes {p q a b d : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    d ∈ (p ^ a * q ^ b).divisors ↔ ∃ i ∈ Icc 0 a, ∃ j ∈ Icc 0 b, d = p ^ i * q ^ j := by
  constructor
  · intro hd
    have hcop : Nat.Coprime (p ^ a) (q ^ b) := ((Nat.coprime_primes hp hq).mpr hpq).pow a b
    have hdvd : d ∣ p ^ a * q ^ b := (Nat.mem_divisors.mp hd).1
    have hd1 : d.gcd (p ^ a) * d.gcd (q ^ b) = d := by
      have := hcop.gcd_mul d
      rw [Nat.gcd_eq_left hdvd] at this
      exact this.symm
    obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ a))
    obtain ⟨j, hj, hdj⟩ := (Nat.dvd_prime_pow hq).mp (Nat.gcd_dvd_right d (q ^ b))
    refine ⟨i, mem_Icc.mpr ⟨Nat.zero_le _, hi⟩, j, mem_Icc.mpr ⟨Nat.zero_le _, hj⟩, ?_⟩
    rw [← hd1, hdi, hdj]
  · rintro ⟨i, hi, j, hj, rfl⟩
    rw [Nat.mem_divisors]
    refine ⟨Nat.mul_dvd_mul (Nat.pow_dvd_pow p (mem_Icc.mp hi).2)
      (Nat.pow_dvd_pow q (mem_Icc.mp hj).2),
      mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩

private lemma min_rep_sum (n : ℕ) (D : Finset ℕ) (keep : Multiset ℕ → Prop)
    (good : ∀ d ∈ D, d ∈ n.divisors ∧ keep (primeSignature d) ∧
      ∀ e ∈ n.divisors, primeSignature e = primeSignature d → d ≤ e)
    (cover : ∀ e ∈ n.divisors, keep (primeSignature e) →
      ∃ d ∈ D, primeSignature d = primeSignature e) :
    (∑ s ∈ (n.divisors.image primeSignature).filter keep,
      sInf {e : ℕ | e ∈ n.divisors ∧ primeSignature e = s}) = ∑ d ∈ D, d := by
  symm
  refine sum_bij (fun d _ => primeSignature d) ?_ ?_ ?_ ?_
  · intro d hd
    exact mem_filter.mpr ⟨mem_image_of_mem _ (good d hd).1, (good d hd).2.1⟩
  · intro d hd e he h
    exact le_antisymm ((good d hd).2.2 e (good e he).1 h.symm)
      ((good e he).2.2 d (good d hd).1 h)
  · intro s hs
    obtain ⟨hi, hk⟩ := mem_filter.mp hs
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    obtain ⟨d, hd, h⟩ := cover e he hk
    exact ⟨d, hd, h⟩
  · intro d hd
    have hm : d ∈ {e : ℕ | e ∈ n.divisors ∧ primeSignature e = primeSignature d} :=
      ⟨(good d hd).1, rfl⟩
    have hmin := Nat.sInf_mem (Set.nonempty_of_mem hm)
    exact le_antisymm ((good d hd).2.2 _ hmin.1 hmin.2) (Nat.sInf_le hm)

private lemma pow_swap_le {p q i j : ℕ} (hpq : p < q) (hji : j ≤ i) :
    p ^ i * q ^ j ≤ p ^ j * q ^ i := by
  have h : i = j + (i - j) := by omega
  conv_lhs => rw [h, pow_add]
  conv_rhs => rw [h, pow_add]
  calc p ^ j * p ^ (i - j) * q ^ j = (p ^ j * q ^ j) * p ^ (i - j) := by ring
    _ ≤ (p ^ j * q ^ j) * q ^ (i - j) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpq.le _)
    _ = p ^ j * (q ^ j * q ^ (i - j)) := by ring

private lemma exact_sums {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hab : a ≤ b) :
    let m := p ^ a * q ^ b
    let A := ∑ i ∈ Icc 1 a, p ^ i
    let B := ∑ j ∈ Icc (a + 1) b, q ^ j
    let T := ∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j
    (∑ s ∈ (m.divisors.image primeSignature).filter (fun s => s.card = 2),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) = A * B + T ∧
    psigma m = (1 + A) * (1 + B) + T := by
  intro m A B T
  have hne : p ≠ q := hpq.ne
  let D_tri : Finset ℕ := (Icc 1 a).biUnion (fun i => (Icc 1 i).image (fun j => p ^ i * q ^ j))
  let D_rect : Finset ℕ := (Icc 1 a).biUnion (fun i => (Icc (a + 1) b).image (fun j => p ^ i * q ^ j))
  let D2 : Finset ℕ := D_tri ∪ D_rect
  let D1 : Finset ℕ := (Icc 1 a).image (fun i => p ^ i) ∪ (Icc (a + 1) b).image (fun j => q ^ j)
  let D_all : Finset ℕ := {1} ∪ D1 ∪ D2
  have hmul_inj : ∀ i₁ j₁ i₂ j₂ : ℕ, p ^ i₁ * q ^ j₁ = p ^ i₂ * q ^ j₂ → i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ heq
    have hf1 := congrArg (fun n => n.factorization p) heq
    have hf2 := congrArg (fun n => n.factorization q) heq
    rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        hp.factorization_pow, hq.factorization_pow,
        hp.factorization_pow, hq.factorization_pow] at hf1 hf2
    simp [Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm] at hf1 hf2
    exact ⟨hf1, hf2⟩
  have hD2_mem : ∀ d ∈ D2, ∃ i ∈ Icc 1 a, ∃ j ∈ Icc 1 b, (j ≤ i ∨ a + 1 ≤ j) ∧ d = p ^ i * q ^ j := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨i, hi, hj'⟩ := mem_biUnion.mp h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hj'
      have hi' := mem_Icc.mp hi
      have hj'' := mem_Icc.mp hj
      exact ⟨i, hi, j, mem_Icc.mpr ⟨hj''.1, hj''.2.trans (hi'.2.trans hab)⟩, Or.inl hj''.2, rfl⟩
    · obtain ⟨i, hi, hj'⟩ := mem_biUnion.mp h
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hj'
      have hj'' := mem_Icc.mp hj
      exact ⟨i, hi, j, mem_Icc.mpr ⟨by omega, hj''.2⟩, Or.inr hj''.1, rfl⟩
  have hD2_good : ∀ d ∈ D2, d ∈ m.divisors ∧ (primeSignature d).card = 2 ∧
      ∀ e ∈ m.divisors, primeSignature e = primeSignature d → d ≤ e := by
    intro d hd
    obtain ⟨i, hi, j, hj, hcond, rfl⟩ := hD2_mem d hd
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    refine ⟨(mem_divisors_two_primes hp hq hne).mpr
      ⟨i, mem_Icc.mpr ⟨by omega, hi'.2⟩, j, mem_Icc.mpr ⟨by omega, hj'.2⟩, rfl⟩, ?_, ?_⟩
    · rw [sig_card_pow_mul_pow hp hq hne]
      have h1 : i ≠ 0 := by omega
      have h2 : j ≠ 0 := by omega
      simp [h1, h2]
    · intro e he hsig
      obtain ⟨i', hi'', j', hj'', rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
      have hcases := sig_pow_mul_pow_eq hp hq hne (by omega) (by omega) hsig.symm
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact le_rfl
      · rcases hcond with hji | haj
        · exact pow_swap_le hpq hji
        · have hi''m := (mem_Icc.mp hi'').2
          omega
  have hD2_cover : ∀ e ∈ m.divisors, (primeSignature e).card = 2 →
      ∃ d ∈ D2, primeSignature d = primeSignature e := by
    intro e he hcard
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    rw [sig_card_pow_mul_pow hp hq hne] at hcard
    have hi0 : 1 ≤ i := by
      by_contra h; simp [show i = 0 by omega] at hcard; (split_ifs at hcard; omega)
    have hj0 : 1 ≤ j := by
      by_contra h; simp [show j = 0 by omega] at hcard; (split_ifs at hcard; omega)
    by_cases hja : j ≤ a
    · by_cases hji : j ≤ i
      · refine ⟨p ^ i * q ^ j, mem_union_left _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi0, hi'.2⟩,
          mem_image_of_mem _ (mem_Icc.mpr ⟨hj0, hji⟩)⟩), rfl⟩
      · refine ⟨p ^ j * q ^ i, mem_union_left _ (mem_biUnion.mpr ⟨j, mem_Icc.mpr ⟨hj0, hja⟩,
          mem_image_of_mem _ (mem_Icc.mpr ⟨hi0, by omega⟩)⟩), ?_⟩
        rw [sig_pow_mul_pow hp hq hne, sig_pow_mul_pow hp hq hne]
        simp [show i ≠ 0 by omega, show j ≠ 0 by omega, Multiset.add_comm]
    · refine ⟨p ^ i * q ^ j, mem_union_right _ (mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi0, hi'.2⟩,
        mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, hj'.2⟩)⟩), rfl⟩
  have hS2_eq : (∑ s ∈ (m.divisors.image primeSignature).filter (fun s => s.card = 2),
      sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) = ∑ d ∈ D2, d := by
    have h := min_rep_sum m D2 (fun s => s.card = 2) hD2_good hD2_cover
    exact (Finset.sum_congr (by ext s; simp) (fun _ _ => rfl)).trans h
  have hD2_disj : Disjoint D_tri D_rect := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i₁, hi₁, hj₁'⟩ := mem_biUnion.mp h1
    obtain ⟨j₁, hj₁, rfl⟩ := mem_image.mp hj₁'
    obtain ⟨i₂, hi₂, hj₂'⟩ := mem_biUnion.mp h2
    obtain ⟨j₂, hj₂, heq⟩ := mem_image.mp hj₂'
    have ⟨rfl, rfl⟩ := hmul_inj _ _ _ _ heq
    have := (mem_Icc.mp hi₁).2
    have := (mem_Icc.mp hj₁).2
    have := (mem_Icc.mp hj₂).1
    omega
  have hsum_tri : ∑ d ∈ D_tri, d = T := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_image]
      intro j₁ _ j₂ _ heq
      exact (hmul_inj i j₁ i j₂ heq).2
    · intro i₁ _ i₂ _ hi
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨j₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨j₂, _, heq⟩ := mem_image.mp h2
      exact hi (hmul_inj _ _ _ _ heq).1.symm
  have hsum_rect : ∑ d ∈ D_rect, d = A * B := by
    rw [Finset.sum_biUnion]
    · calc ∑ i ∈ Icc 1 a, ∑ d ∈ (Icc (a + 1) b).image (fun j => p ^ i * q ^ j), d
          = ∑ i ∈ Icc 1 a, ∑ j ∈ Icc (a + 1) b, p ^ i * q ^ j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ heq
              exact (hmul_inj i j₁ i j₂ heq).2
        _ = ∑ i ∈ Icc 1 a, p ^ i * B := by
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
        _ = A * B := by rw [Finset.sum_mul]
    · intro i₁ _ i₂ _ hi
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro d h1 h2
      obtain ⟨j₁, _, rfl⟩ := mem_image.mp h1
      obtain ⟨j₂, _, heq⟩ := mem_image.mp h2
      exact hi (hmul_inj _ _ _ _ heq).1.symm
  have hD2_sum : ∑ d ∈ D2, d = A * B + T := by
    rw [Finset.sum_union hD2_disj, hsum_tri, hsum_rect, add_comm]
  have hD1_good : ∀ d ∈ D1, d ∈ m.divisors ∧ (primeSignature d).card = 1 ∧
      ∀ e ∈ m.divisors, primeSignature e = primeSignature d → d ≤ e := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have hi' := mem_Icc.mp hi
      refine ⟨(mem_divisors_two_primes hp hq hne).mpr
        ⟨i, mem_Icc.mpr ⟨by omega, hi'.2⟩, 0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, by simp⟩, ?_, ?_⟩
      · have h0 := sig_card_pow_mul_pow hp hq hne (i := i) (j := 0)
        simp [show i ≠ 0 by omega] at h0
        exact h0
      · intro e he hsig
        obtain ⟨i', hi'', j', hj'', rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
        rcases sig_pow_eq_one_pair hp hq hne (by omega) hsig.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · simp [Nat.pow_le_pow_left hpq.le]
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      have hj' := mem_Icc.mp hj
      refine ⟨(mem_divisors_two_primes hp hq hne).mpr
        ⟨0, mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, j, mem_Icc.mpr ⟨by omega, hj'.2⟩, by simp⟩, ?_, ?_⟩
      · have h0 := sig_card_pow_mul_pow hp hq hne (i := 0) (j := j)
        simp [show j ≠ 0 by omega] at h0
        exact h0
      · intro e he hsig
        obtain ⟨i', hi'', j', hj'', rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
        have hsig' : primeSignature (q ^ j) = primeSignature (q ^ j' * p ^ i') := by
          rw [mul_comm]; exact hsig.symm
        rcases sig_pow_eq_one_pair hq hp hne.symm (by omega) hsig' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp
        · have := (mem_Icc.mp hi'').2; omega
  have hD1_cover : ∀ e ∈ m.divisors, (primeSignature e).card = 1 →
      ∃ d ∈ D1, primeSignature d = primeSignature e := by
    intro e he hcard
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
    have hi' := mem_Icc.mp hi
    have hj' := mem_Icc.mp hj
    rw [sig_card_pow_mul_pow hp hq hne] at hcard
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, zero_add] at hcard
      have hj0 : 1 ≤ j := by by_contra h; simp [show j = 0 by omega] at hcard
      by_cases hja : j ≤ a
      · refine ⟨p ^ j, mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨hj0, hja⟩)), ?_⟩
        have h1 := sig_pow_mul_pow hp hq hne (i := j) (j := 0)
        have h2 := sig_pow_mul_pow hp hq hne (i := 0) (j := j)
        simp only [show j ≠ 0 by omega, ↓reduceIte, pow_zero, mul_one, one_mul, add_zero, zero_add] at h1 h2 ⊢
        rw [h1, h2]
      · refine ⟨q ^ j, mem_union_right _ (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, hj'.2⟩)), by simp⟩
    · simp only [hi0, ↓reduceIte] at hcard
      have hj0 : j = 0 := by by_contra h; simp [h] at hcard
      subst hj0
      refine ⟨p ^ i, mem_union_left _ (mem_image_of_mem _ (mem_Icc.mpr ⟨by omega, hi'.2⟩)), by simp⟩
  have hD1_disj : Disjoint ((Icc 1 a).image (fun i => p ^ i)) ((Icc (a + 1) b).image (fun j => q ^ j)) := by
    rw [Finset.disjoint_left]
    intro d h1 h2
    obtain ⟨i, _, rfl⟩ := mem_image.mp h1
    obtain ⟨j, _, heq⟩ := mem_image.mp h2
    have heq' : p ^ i * q ^ 0 = p ^ 0 * q ^ j := by simpa using heq.symm
    have := (hmul_inj i 0 0 j heq').2
    have := (mem_Icc.mp ‹_›).1
    omega
  have hD1_sum : ∑ d ∈ D1, d = A + B := by
    rw [Finset.sum_union hD1_disj]
    rw [Finset.sum_image (fun i₁ _ i₂ _ h => (Nat.pow_right_injective hp.two_le h))]
    rw [Finset.sum_image (fun j₁ _ j₂ _ h => (Nat.pow_right_injective hq.two_le h))]
  have hDall_good : ∀ d ∈ D_all, d ∈ m.divisors ∧ True ∧
      ∀ e ∈ m.divisors, primeSignature e = primeSignature d → d ≤ e := by
    intro d hd
    rcases mem_union.mp hd with h1 | h2
    · rcases mem_union.mp h1 with h0 | h1'
      · have hd1 : d = 1 := mem_singleton.mp h0
        subst hd1
        refine ⟨Nat.one_mem_divisors.mpr (mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)),
          trivial, fun e he _ => Nat.pos_of_mem_divisors he⟩
      · exact ⟨(hD1_good d h1').1, trivial, (hD1_good d h1').2.2⟩
    · exact ⟨(hD2_good d h2).1, trivial, (hD2_good d h2).2.2⟩
  have hDall_cover : ∀ e ∈ m.divisors, True →
      ∃ d ∈ D_all, primeSignature d = primeSignature e := by
    intro e he _
    obtain ⟨i, hi, j, hj, rfl⟩ := (mem_divisors_two_primes hp hq hne).mp he
    have hc := sig_card_pow_mul_pow hp hq hne (i := i) (j := j)
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · refine ⟨1, mem_union_left _ (mem_union_left _ (mem_singleton_self 1)), ?_⟩
      subst hi0; subst hj0; simp
    · obtain ⟨d, hd, hsig⟩ := hD1_cover _ he (by rw [hc]; simp [hi0, hj0])
      exact ⟨d, mem_union_left _ (mem_union_right _ hd), hsig⟩
    · obtain ⟨d, hd, hsig⟩ := hD1_cover _ he (by rw [hc]; simp [hi0, hj0])
      exact ⟨d, mem_union_left _ (mem_union_right _ hd), hsig⟩
    · obtain ⟨d, hd, hsig⟩ := hD2_cover _ he (by rw [hc]; simp [hi0, hj0])
      exact ⟨d, mem_union_right _ hd, hsig⟩
  have hps_eq : psigma m = ∑ d ∈ D_all, d := by
    have h := min_rep_sum m D_all (fun _ => True) hDall_good hDall_cover
    simp only [filter_true] at h
    exact h
  have hdisj_01 : Disjoint ({1} : Finset ℕ) D1 := by
    rw [Finset.disjoint_left]
    intro d h0 h1
    have hd1 : d = 1 := mem_singleton.mp h0
    subst hd1
    have := (hD1_good 1 h1).2.1
    simp [primeSignature] at this
  have hdisj_012 : Disjoint ({1} ∪ D1) D2 := by
    rw [Finset.disjoint_left]
    intro d h01 h2
    have hcard2 := (hD2_good d h2).2.1
    rcases mem_union.mp h01 with h0 | h1
    · have hd1 : d = 1 := mem_singleton.mp h0
      subst hd1
      simp [primeSignature] at hcard2
    · have hcard1 := (hD1_good d h1).2.1
      omega
  refine ⟨hS2_eq.trans hD2_sum, ?_⟩
  rw [hps_eq, Finset.sum_union hdisj_012, Finset.sum_union hdisj_01, Finset.sum_singleton,
      hD1_sum, hD2_sum]
  ring

/-! ### Elementary geometric sum identities and bounds -/

private lemma geom_sum_Icc_one (x n : ℕ) (hx : 1 ≤ x) :
    (x - 1) * (∑ i ∈ Icc 1 n, x ^ i) = x * (x ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext k; simp; omega
    have hnot : n + 1 ∉ Icc 1 n := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    have hpow : 1 ≤ x ^ n := Nat.one_le_pow n x hx
    zify [hx, hpow, Nat.one_le_pow (n + 1) x hx]
    ring

private lemma geom_sum_Icc_shift (q a b : ℕ) (hq : 1 ≤ q) (hab : a ≤ b) :
    (q - 1) * (∑ j ∈ Icc (a + 1) b, q ^ j) = q * (q ^ b - q ^ a) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hsplit : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
      ext k; simp; omega
    have hnot : b + 1 ∉ Icc (a + 1) b := by simp
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]
    have hpow : q ^ a ≤ q ^ b := Nat.pow_le_pow_right hq hab
    have hpow' : q ^ a ≤ q ^ (b + 1) := Nat.pow_le_pow_right hq (by omega)
    zify [hq, hpow, hpow']
    ring

private lemma tri_sum_bound (p q a : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    (q - 1) * (p * q - 1) * (∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j) ≤
      p * q ^ 2 * (p ^ a * q ^ a) := by
  have hinner : ∀ i : ℕ, (q - 1) * (∑ j ∈ Icc 1 i, p ^ i * q ^ j) ≤ p ^ i * (q * q ^ i) := by
    intro i
    rw [← Finset.mul_sum]
    calc (q - 1) * (p ^ i * ∑ j ∈ Icc 1 i, q ^ j)
        = p ^ i * ((q - 1) * ∑ j ∈ Icc 1 i, q ^ j) := by ring
      _ = p ^ i * (q * (q ^ i - 1)) := by rw [geom_sum_Icc_one q i (by omega)]
      _ ≤ p ^ i * (q * q ^ i) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h1 : (q - 1) * (∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j) ≤
      q * ∑ i ∈ Icc 1 a, (p * q) ^ i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    calc (q - 1) * ∑ j ∈ Icc 1 i, p ^ i * q ^ j
        ≤ p ^ i * (q * q ^ i) := hinner i
      _ = q * (p ^ i * q ^ i) := by ring
      _ = q * (p * q) ^ i := by rw [mul_pow]
  have hpq : 1 ≤ p * q := by nlinarith
  calc (q - 1) * (p * q - 1) * (∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j)
      = (p * q - 1) * ((q - 1) * ∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j) := by ring
    _ ≤ (p * q - 1) * (q * ∑ i ∈ Icc 1 a, (p * q) ^ i) := Nat.mul_le_mul_left _ h1
    _ = q * ((p * q - 1) * ∑ i ∈ Icc 1 a, (p * q) ^ i) := by ring
    _ = q * (p * q * ((p * q) ^ a - 1)) := by rw [geom_sum_Icc_one (p * q) a hpq]
    _ ≤ q * (p * q * (p * q) ^ a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    _ = p * q ^ 2 * (p ^ a * q ^ a) := by rw [mul_pow]; ring

private lemma two_pow_le_pred (k : ℕ) (hk : 3 ≤ k) : 2 ^ k + 1 ≤ 2 ^ (2 * k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 2 * (k + 1) - 2 = (2 * k - 2) + 2 := by omega
    rw [h1, pow_succ]
    calc 2 ^ k * 2 ^ 1 + 1 ≤ 4 * (2 ^ k + 1) := by ring_nf; omega
      _ ≤ 4 * 2 ^ (2 * k - 2) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * k - 2) * 2 ^ 2 := by ring
      _ = 2 ^ (2 * k - 2 + 2) := by rw [← pow_add]

private lemma mod3_one_add_B (a b : ℕ) (ha : Even (a + 1)) (hab : a + 1 ≤ b) :
    (1 + ∑ j ∈ Icc (a + 1) b, 5 ^ j) % 3 = if Even (b - a) then 1 else 2 := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Icc_self, Finset.sum_singleton]
    have h5 : (5 ^ (a + 1)) % 3 = 1 := by
      obtain ⟨k, hk⟩ := ha
      rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
      norm_num
    simp
    omega
  | succ b hab ih =>
    have hsplit : Icc (a + 1) (b + 1) = insert (b + 1) (Icc (a + 1) b) := by
      ext k; simp; omega
    have hnot : b + 1 ∉ Icc (a + 1) b := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hrew : 1 + (5 ^ (b + 1) + ∑ j ∈ Icc (a + 1) b, 5 ^ j) =
        (1 + ∑ j ∈ Icc (a + 1) b, 5 ^ j) + 5 ^ (b + 1) := by ring
    rw [hrew, Nat.add_mod, ih]
    have h5mod : (5 ^ (b + 1)) % 3 = if Even (b + 1) then 1 else 2 := by
      by_cases hb : Even (b + 1)
      · obtain ⟨k, hk⟩ := hb
        simp only [show Even (b + 1) from ⟨k, hk⟩, ↓reduceIte]
        rw [hk, ← two_mul, pow_mul, Nat.pow_mod]
        norm_num
      · simp only [hb, ↓reduceIte]
        have hodd : Odd (b + 1) := Nat.not_even_iff_odd.mp hb
        obtain ⟨k, hk⟩ := hodd
        rw [hk, pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod]
        norm_num
    rw [h5mod]
    obtain ⟨m, hm⟩ := ha
    have hba1 : b + 1 - a = (b - a) + 1 := by omega
    by_cases he : Even (b - a)
    · obtain ⟨r, hr⟩ := he
      have hne : ¬ Even (b + 1 - a) := by
        rw [hba1]; intro ⟨s, hs⟩; omega
      have hb_even : Even (b + 1) := ⟨m + r, by omega⟩
      rw [if_pos ⟨r, hr⟩, if_neg hne, if_pos hb_even]
    · obtain ⟨r, hr⟩ := Nat.not_even_iff_odd.mp he
      have he' : Even (b + 1 - a) := by
        rw [hba1]; exact ⟨r + 1, by omega⟩
      have hb_odd : ¬ Even (b + 1) := by
        intro ⟨s, hs⟩; omega
      rw [if_neg he, if_pos he', if_neg hb_odd]

private lemma four_dvd_of_five_dvd_three_pow_sub_one (n : ℕ) (h : 5 ∣ 3 ^ n - 1) : 4 ∣ n := by
  have hmod : 3 ^ n % 5 = 1 := by
    have h1 : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by omega)
    omega
  have hr : n % 4 = 0 := by
    have hpow : 3 ^ n % 5 = 3 ^ (n % 4) % 5 := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
      norm_num
    rw [hpow] at hmod
    have : n % 4 < 4 := Nat.mod_lt n (by omega)
    interval_cases n % 4 <;> norm_num at hmod; rfl
  exact Nat.dvd_of_mod_eq_zero hr

set_option maxHeartbeats 800000 in
private lemma main_two_primes {p q a b P : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 2 ≤ a) (hab : a < b) (hP : P.Prime) (hqP : q < P) :
    let m := p ^ a * q ^ b
    psigma m ≠ P * (2 * m -
      ∑ s ∈ (m.divisors.image primeSignature).filter (fun s => s.card = 2),
        sInf {d : ℕ | d ∈ m.divisors ∧ primeSignature d = s}) := by
  intro m heq
  set A : ℕ := ∑ i ∈ Icc 1 a, p ^ i
  set B : ℕ := ∑ j ∈ Icc (a + 1) b, q ^ j
  set T : ℕ := ∑ i ∈ Icc 1 a, ∑ j ∈ Icc 1 i, p ^ i * q ^ j
  obtain ⟨hS2, hps⟩ := exact_sums hp hq hpq hab.le
  rw [hS2, hps] at heq
  set S2 : ℕ := A * B + T
  -- Step 1: S2 < 2 * m
  have hS2_lt : S2 < 2 * m := by
    by_contra h
    push Not at h
    have hz : 2 * m - S2 = 0 := Nat.sub_eq_zero_of_le h
    rw [hz, mul_zero] at heq
    have hpos : 0 < (1 + A) * (1 + B) + T := by positivity
    rw [heq] at hpos
    exact lt_irrefl 0 hpos
  -- Step 2: p ∣ 1 + B and q ∣ 1 + A
  have hpA : p ∣ A := Finset.dvd_sum fun i hi => dvd_pow_self p (by have := (mem_Icc.mp hi).1; omega)
  have hqB : q ∣ B := Finset.dvd_sum fun j hj => dvd_pow_self q (by have := (mem_Icc.mp hj).1; omega)
  have hpT : p ∣ T := Finset.dvd_sum fun i hi => Finset.dvd_sum fun j _ =>
    dvd_mul_of_dvd_left (dvd_pow_self p (by have := (mem_Icc.mp hi).1; omega)) _
  have hqT : q ∣ T := Finset.dvd_sum fun i _ => Finset.dvd_sum fun j hj =>
    dvd_mul_of_dvd_right (dvd_pow_self q (by have := (mem_Icc.mp hj).1; omega)) _
  have hpS2 : p ∣ S2 := dvd_add (dvd_mul_of_dvd_left hpA _) hpT
  have hqS2 : q ∣ S2 := dvd_add (dvd_mul_of_dvd_right hqB _) hqT
  have hpm : p ∣ m := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
  have hqm : q ∣ m := dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
  have hp_ps : p ∣ (1 + A) * (1 + B) + T := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.dvd_sub (dvd_mul_of_dvd_right hpm 2) hpS2) _
  have hq_ps : q ∣ (1 + A) * (1 + B) + T := by
    rw [heq]
    exact dvd_mul_of_dvd_right (Nat.dvd_sub (dvd_mul_of_dvd_right hqm 2) hqS2) _
  have hp_1B : p ∣ 1 + B := by
    have h1 : p ∣ 1 + A + B + S2 := by
      convert hp_ps using 1; ring
    have h2 : p ∣ 1 + A + B := (Nat.dvd_add_left hpS2).mp h1
    exact (Nat.dvd_add_right hpA).mp (by convert h2 using 1; ring)
  have hq_1A : q ∣ 1 + A := by
    have h1 : q ∣ 1 + A + B + S2 := by
      convert hq_ps using 1; ring
    have h2 : q ∣ 1 + A + B := (Nat.dvd_add_left hqS2).mp h1
    exact (Nat.dvd_add_left hqB).mp h2
  -- Case split on p
  have hp2 : 2 ≤ p := hp.two_le
  by_cases hp_eq2 : p = 2
  · -- Case 1: p = 2
    subst hp_eq2
    have hA_eq : A = 2 ^ (a + 1) - 2 := by
      have h := geom_sum_Icc_one 2 a (by omega)
      simp only [show 2 - 1 = 1 by omega, one_mul] at h
      change (∑ i ∈ Icc 1 a, 2 ^ i) = 2 ^ (a + 1) - 2
      rw [h]
      have : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      rw [pow_succ']
      omega
    have h1A_eq : 1 + A = 2 ^ (a + 1) - 1 := by
      rw [hA_eq]
      have : 2 ≤ 2 ^ (a + 1) := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ a + 1 by omega)
        simpa using this
      omega
    have hq_dvd : q ∣ 2 ^ (a + 1) - 1 := h1A_eq ▸ hq_1A
    have hS2_big_if_q_le : q ≤ 2 ^ (a - 1) → False := by
      intro hqle
      by_cases hb1 : b = a + 1
      · subst hb1
        have hB_eq : B = q ^ (a + 1) := by simp [B]
        have hT_ge : 2 ^ a * q ^ a < T := by
          have ha_mem : a ∈ Icc 1 a := mem_Icc.mpr ⟨by omega, le_rfl⟩
          have h1_mem : 1 ∈ Icc 1 a := mem_Icc.mpr ⟨le_rfl, by omega⟩
          have h1_ne : (1 : ℕ) ≠ a := by omega
          have hsub : 2 ^ 1 * q ^ 1 + 2 ^ a * q ^ a ≤ T := by
            have h1 : 2 ^ 1 * q ^ 1 ≤ ∑ j ∈ Icc 1 1, 2 ^ 1 * q ^ j := by simp
            have h2 : 2 ^ a * q ^ a ≤ ∑ j ∈ Icc 1 a, 2 ^ a * q ^ j :=
              Finset.single_le_sum (f := fun j => 2 ^ a * q ^ j) (fun _ _ => Nat.zero_le _) ha_mem
            have h3 : (∑ j ∈ Icc 1 1, 2 ^ 1 * q ^ j) + (∑ j ∈ Icc 1 a, 2 ^ a * q ^ j) ≤ T := by
              have := Finset.sum_le_sum_of_subset (s := {1, a}) (t := Icc 1 a)
                (f := fun i => ∑ j ∈ Icc 1 i, 2 ^ i * q ^ j) (by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> assumption)
              rw [Finset.sum_pair h1_ne] at this
              exact this
            omega
          have : 0 < 2 ^ 1 * q ^ 1 := by positivity
          omega
        have h2a_ge : 2 * q ≤ 2 ^ a := by
          have : 2 * 2 ^ (a - 1) = 2 ^ a := by
            conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
          omega
        have hS2_ge : 2 * m < S2 := by
          change 2 * (2 ^ a * q ^ (a + 1)) < A * B + T
          rw [hA_eq, hB_eq]
          have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
          have hqa1 : q ^ (a + 1) = q * q ^ a := by rw [pow_succ']
          have h2le : 2 ≤ 2 ^ (a + 1) := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ a + 1 by omega)
            simpa using this
          zify [h2le] at hT_ge h2a_ge h2a1 hqa1 ⊢
          have hq_pos : (0 : ℤ) ≤ q ^ a := by positivity
          have h2a_pos : (0 : ℤ) ≤ 2 ^ a := by positivity
          nlinarith [mul_nonneg (show (0 : ℤ) ≤ 2 ^ a - 2 * q by linarith) hq_pos]
        omega
      · have hb2 : a + 2 ≤ b := by omega
        have hB_ge : q ^ b + q ^ (b - 1) ≤ B := by
          have hsub := Finset.sum_le_sum_of_subset (s := {b - 1, b}) (t := Icc (a + 1) b)
            (f := fun j => q ^ j) (by
              intro x hx; simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact mem_Icc.mpr ⟨by omega, by omega⟩)
          rw [Finset.sum_pair (by omega)] at hsub
          omega
        have h2a_ge : 2 * q ≤ 2 ^ a := by
          have : 2 * 2 ^ (a - 1) = 2 ^ a := by
            conv_rhs => rw [show a = (a - 1) + 1 by omega, pow_succ']
          omega
        have h2a1 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ']
        have hqb1 : q ^ b = q * q ^ (b - 1) := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
        have h2le : 2 ≤ 2 ^ (a + 1) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ a + 1 by omega)
          simpa using this
        have h4le : 4 ≤ 2 ^ a := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) ha
          simpa using this
        have hAB_ge : 2 * m ≤ A * B := by
          change 2 * (2 ^ a * q ^ b) ≤ A * B
          rw [hA_eq]
          calc 2 * (2 ^ a * q ^ b)
              ≤ (2 ^ (a + 1) - 2) * (q ^ b + q ^ (b - 1)) := by
                  zify [h2le] at h2a_ge h2a1 hqb1 h4le ⊢
                  have hqb_pos : (0 : ℤ) ≤ q ^ (b - 1) := by positivity
                  have hrew : ((2 : ℤ) ^ (a + 1) - 2) * (q ^ b + q ^ (b - 1)) - 2 * (2 ^ a * q ^ b) =
                      ((2 ^ a - 2 * q) + (2 ^ a - 2)) * q ^ (b - 1) := by
                    rw [h2a1, hqb1]; ring
                  have h1 : (0 : ℤ) ≤ (2 ^ a - 2) * q ^ (b - 1) :=
                    mul_nonneg (by linarith only [h4le]) hqb_pos
                  have h2 : (0 : ℤ) ≤ (2 ^ a - 2 * q) * q ^ (b - 1) :=
                    mul_nonneg (by linarith only [h2a_ge]) hqb_pos
                  linarith only [hrew, h1, h2]
            _ ≤ (2 ^ (a + 1) - 2) * B := Nat.mul_le_mul_left _ hB_ge
        omega
    by_cases hq_le : q ≤ 2 ^ (a - 1)
    · exact hS2_big_if_q_le hq_le
    · push Not at hq_le
      by_cases ha_even : Even a
      · -- Subcase 1c: a is even, so q = 2^(a+1) - 1 (Mersenne prime)
        have h3ndvd : ¬ 3 ∣ 2 ^ (a + 1) - 1 := by
          obtain ⟨k, hk⟩ := ha_even
          have hmod : 2 ^ (a + 1) % 3 = 2 := by
            rw [hk, ← two_mul, pow_succ, Nat.mul_mod, pow_mul, Nat.pow_mod]
            norm_num
          have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by omega)
          omega
        have hq_eq : q = 2 ^ (a + 1) - 1 := by
          obtain ⟨c, hc⟩ := hq_dvd
          have hc_pos : 1 ≤ c := by
            by_contra h
            have : c = 0 := by omega
            subst this
            have := Nat.one_le_pow (a + 1) 2 (by omega)
            have : 4 ≤ 2 ^ (a + 1) := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 2 ≤ a + 1 by omega)
              simpa using this
            omega
          have hc_odd : c % 2 = 1 := by
            have hodd : (2 ^ (a + 1) - 1) % 2 = 1 := by
              have h2 : 2 ∣ 2 ^ (a + 1) := dvd_pow_self 2 (by omega)
              have h1 : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by omega)
              omega
            rw [hc, Nat.mul_mod] at hodd
            have hq_odd : q % 2 = 1 := by
              have := hq.eq_two_or_odd.resolve_left (by omega)
              omega
            rw [hq_odd, one_mul, Nat.mod_mod] at hodd
            exact hodd
          have hc_ne3 : c ≠ 3 := by
            intro hc3; subst hc3; exact h3ndvd ⟨q, by linarith⟩
          by_cases hc1 : c = 1
          · rw [hc1, mul_one] at hc; exact hc.symm
          · have hc5 : 5 ≤ c := by omega
            have h2a1 : 2 ^ (a + 1) = 4 * 2 ^ (a - 1) := by
              conv_lhs => rw [show a + 1 = (a - 1) + 2 by omega, pow_add]
              ring
            have hgt : 5 * 2 ^ (a - 1) < q * c :=
              calc 5 * 2 ^ (a - 1) < 5 * q := by omega
                _ ≤ c * q := Nat.mul_le_mul_right _ hc5
                _ = q * c := by ring
            omega
        -- Now prove psigma m < (q + 2) * (2 * m - S2)
        have hq7 : 7 ≤ q := by
          have : 8 ≤ 2 ^ (a + 1) := by
            have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 3 ≤ a + 1 by omega)
            simpa using this
          omega
        have hP_ge : q + 2 ≤ P := by
          have hq_odd := hq.eq_two_or_odd.resolve_left (by omega)
          have hP_odd := hP.eq_two_or_odd.resolve_left (by omega)
          omega
        have h2a_eq : 2 * 2 ^ a = q + 1 := by
          rw [hq_eq, pow_succ']
          have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_pow _ 2 (by omega)
          rw [pow_succ'] at this
          omega
        have hA_is : A = q - 1 := by rw [hA_eq, hq_eq]; omega
        have h1A_is : 1 + A = q := by rw [h1A_eq, hq_eq]
        have hB_geom : (q - 1) * B = q * (q ^ b - q ^ a) :=
          geom_sum_Icc_shift q a b (by omega) hab.le
        have hT_bound : (q - 1) * (2 * q - 1) * T ≤ q * (q + 1) * q ^ (a + 1) := by
          have htb := tri_sum_bound 2 q a (by omega) (by omega)
          calc (q - 1) * (2 * q - 1) * T
              ≤ 2 * q ^ 2 * (2 ^ a * q ^ a) := htb
            _ = q * (2 * 2 ^ a) * (q * q ^ a) := by ring
            _ = q * (q + 1) * q ^ (a + 1) := by rw [h2a_eq, pow_succ']
        have hlt : (1 + A) * (1 + B) + T < (q + 2) * (2 * m - (A * B + T)) := by
          have hmul : (q - 1) * ((1 + A) * (1 + B) + T) <
              (q - 1) * ((q + 2) * (2 * m - (A * B + T))) := by
            have hqb_ge : q ^ a ≤ q ^ b := Nat.pow_le_pow_right hq.pos hab.le
            have hq2_ge : q ^ 3 ≤ q ^ b := Nat.pow_le_pow_right hq.pos (by omega)
            have hq1_le : 1 ≤ q := by omega
            have h2q_le : 1 ≤ 2 * q := by omega
            have hAB_eq : (q - 1) * (A * B) = (q - 1) * (q * (q ^ b - q ^ a)) := by
              rw [hA_is]
              calc (q - 1) * ((q - 1) * B) = (q - 1) * ((q - 1) * B) := rfl
                _ = (q - 1) * (q * (q ^ b - q ^ a)) := by rw [hB_geom]
            have h2m_eq : 2 * m = (q + 1) * q ^ b := by
              change 2 * (2 ^ a * q ^ b) = (q + 1) * q ^ b
              rw [← mul_assoc, h2a_eq]
            have h1AB_eq : (q - 1) * ((1 + A) * (1 + B)) = q * (q - 1 + q * (q ^ b - q ^ a)) := by
              rw [h1A_is]
              calc (q - 1) * (q * (1 + B)) = q * ((q - 1) + (q - 1) * B) := by ring
                _ = q * ((q - 1) + q * (q ^ b - q ^ a)) := by rw [hB_geom]
            zify [hS2_lt.le, hq1_le, h2q_le, hqb_ge] at hAB_eq h1AB_eq h2m_eq hT_bound ⊢
            have hqa1 : (q : ℤ) ^ (a + 1) = q * q ^ a := by rw [pow_succ']
            have hgap : (q - 1 : ℤ) * ((q + 2) * (2 * m - (A * B + T)) - ((1 + A) * (1 + B) + T)) =
                ((q - 2) * q ^ b + (q ^ 2 + 2 * q - 2) * q ^ (a + 1) - q ^ 2 + q) -
                (q - 1) * (q + 3) * T := by
              have hAB_exact : (A : ℤ) * B = q * (q ^ b - q ^ a) :=
                mul_left_cancel₀ (show (q : ℤ) - 1 ≠ 0 by linarith) hAB_eq
              have h1AB_exact : (q - 1 : ℤ) * ((1 + A) * (1 + B)) = q * (q - 1 + q * (q ^ b - q ^ a)) :=
                h1AB_eq
              rw [h2m_eq, hqa1]
              calc (q - 1 : ℤ) * ((q + 2) * ((q + 1) * q ^ b - (A * B + T)) - ((1 + A) * (1 + B) + T))
                  = (q - 1) * ((q + 2) * ((q + 1) * q ^ b - (A * B))) -
                    (q - 1) * ((1 + A) * (1 + B)) - (q - 1) * (q + 3) * T := by ring
                _ = (q - 1) * ((q + 2) * ((q + 1) * q ^ b - q * (q ^ b - q ^ a))) -
                    q * (q - 1 + q * (q ^ b - q ^ a)) - (q - 1) * (q + 3) * T := by
                      rw [hAB_exact, h1AB_exact]
                _ = ((q - 2) * q ^ b + (q ^ 2 + 2 * q - 2) * (q * q ^ a) - q ^ 2 + q) -
                    (q - 1) * (q + 3) * T := by ring
            have hpoly : (q : ℤ) * (q + 1) * (q + 3) < (2 * q - 1) * (q ^ 2 + 2 * q - 2) := by
              have hq7z : (7 : ℤ) ≤ q := by exact_mod_cast hq7
              have hd : (2 * (q : ℤ) - 1) * (q ^ 2 + 2 * q - 2) - q * (q + 1) * (q + 3) =
                  (q - 7) * (q ^ 2 + 6 * q + 33) + 233 := by ring
              have hpos : (0 : ℤ) ≤ (q - 7) * (q ^ 2 + 6 * q + 33) :=
                mul_nonneg (by linarith only [hq7z]) (by positivity)
              linarith only [hd, hpos]
            have htail : (q : ℤ) ^ 2 < (q - 2) * q ^ b + q := by
              have hq7z : (7 : ℤ) ≤ q := by exact_mod_cast hq7
              have hq3z : (q : ℤ) ^ 3 ≤ q ^ b := by exact_mod_cast hq2_ge
              have h1 : (q - 2 : ℤ) * q ^ 3 ≤ (q - 2) * q ^ b :=
                mul_le_mul_of_nonneg_left hq3z (by linarith only [hq7z])
              have h2 : (q : ℤ) ^ 2 < (q - 2) * q ^ 3 := by
                have hq2pos : (0 : ℤ) < q ^ 2 := by positivity
                have h1lt : (1 : ℤ) < (q - 2) * q := by nlinarith only [hq7z]
                calc (q : ℤ) ^ 2 = (1 : ℤ) * (q : ℤ) ^ 2 := by ring
                  _ < ((q - 2 : ℤ) * (q : ℤ)) * (q : ℤ) ^ 2 := mul_lt_mul_of_pos_right h1lt hq2pos
                  _ = (q - 2 : ℤ) * (q : ℤ) ^ 3 := by ring
              linarith only [h1, h2, hq7z]
            have h2qm1_pos : (0 : ℤ) < 2 * q - 1 := by linarith only [hq7]
            have hmul_gap : (0 : ℤ) < (2 * q - 1) * ((q - 1) * ((q + 2) * (2 * m - (A * B + T)) -
                ((1 + A) * (1 + B) + T))) := by
              rw [hgap]
              have hT_z : (q - 1 : ℤ) * (2 * q - 1) * (q + 3) * T ≤
                  q * (q + 1) * (q + 3) * q ^ (a + 1) := by
                have hq3pos : (0 : ℤ) ≤ q + 3 := by linarith only [hq7]
                calc (q - 1 : ℤ) * (2 * q - 1) * (q + 3) * T
                    = (q + 3) * ((q - 1) * (2 * q - 1) * T) := by ring
                  _ ≤ (q + 3) * (q * (q + 1) * q ^ (a + 1)) :=
                      mul_le_mul_of_nonneg_left hT_bound hq3pos
                  _ = q * (q + 1) * (q + 3) * q ^ (a + 1) := by ring
              have hqa_pos : (0 : ℤ) < q ^ (a + 1) := by positivity
              have hdiff1 : (0 : ℤ) < ((2 * q - 1) * (q ^ 2 + 2 * q - 2) - q * (q + 1) * (q + 3)) * q ^ (a + 1) :=
                mul_pos (by linarith only [hpoly]) hqa_pos
              have hdiff2 : (0 : ℤ) < (2 * q - 1) * ((q - 2) * q ^ b - q ^ 2 + q) :=
                mul_pos h2qm1_pos (by linarith only [htail])
              linarith only [hT_z, hdiff1, hdiff2]
            have hq1_pos : (0 : ℤ) < q - 1 := by linarith only [hq7]
            have hsub_pos : (0 : ℤ) < (q + 2) * (2 * m - (A * B + T)) - ((1 + A) * (1 + B) + T) := by
              have hprod_pos : (0 : ℤ) < (2 * q - 1) * (q - 1) := mul_pos h2qm1_pos hq1_pos
              exact pos_of_mul_pos_right (by linarith only [hmul_gap]) hprod_pos.le
            have hsub_eq : (↑(2 * m - (A * B + T)) : ℤ) = 2 * (m : ℤ) - ((A : ℤ) * B + T) := by
              rw [Nat.cast_sub hS2_lt.le]; push_cast; rfl
            rw [hsub_eq]
            have : (0 : ℤ) < (q - 1) * ((q + 2) * (2 * m - (A * B + T)) - ((1 + A) * (1 + B) + T)) :=
              mul_pos hq1_pos hsub_pos
            linarith only [this]
          exact Nat.lt_of_mul_lt_mul_left hmul
        have hge : (q + 2) * (2 * m - (A * B + T)) ≤ P * (2 * m - (A * B + T)) :=
          Nat.mul_le_mul_right _ hP_ge
        exact ne_of_lt (hlt.trans_le hge) heq
      · -- Subcase 1b: a is odd
        have ha_odd : Odd a := Nat.not_even_iff_odd.mp ha_even
        obtain ⟨t, ht⟩ := ha_odd
        set k : ℕ := t + 1
        have hk2 : 2 ≤ k := by omega
        have hfac : 2 ^ (a + 1) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
          have ha1 : a + 1 = 2 * k := by omega
          rw [ha1, mul_comm 2 k, pow_mul]
          have h1 : 1 ≤ (2 ^ k) ^ 2 := by
            have := Nat.one_le_pow k 2 (by omega)
            nlinarith
          have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
          zify [h1, h2]
          ring
        have hq_le_k : q ≤ 2 ^ k + 1 := by
          rw [hfac] at hq_dvd
          rcases hq.dvd_mul.mp hq_dvd with h1 | h2
          · have hpos : 0 < 2 ^ k - 1 := by
              have : 4 ≤ 2 ^ k := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk2
                simpa using this
              omega
            exact (Nat.le_of_dvd hpos h1).trans (by omega)
          · exact Nat.le_of_dvd (by positivity) h2
        by_cases hk3 : 3 ≤ k
        · have hle := two_pow_le_pred k hk3
          have heqa : 2 * k - 2 = a - 1 := by omega
          rw [heqa] at hle
          omega
        · have hk_eq : k = 2 := by omega
          have ha3 : a = 3 := by omega
          have hq5 : q = 5 := by
            subst ha3
            norm_num at hq_dvd hq_le
            have hq_le15 : q ≤ 15 := Nat.le_of_dvd (by norm_num) hq_dvd
            have hq_gt4 : 4 < q := hq_le
            have hq_cases : q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨
                q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
            rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · rfl
            · norm_num at hq
            · norm_num at hq_dvd
            · norm_num at hq
            · norm_num at hq
            · norm_num at hq
            · norm_num at hq_dvd
            · norm_num at hq
            · norm_num at hq_dvd
            · norm_num at hq
            · norm_num at hq
          subst ha3; subst hq5
          by_cases hb4 : b = 4
          · subst hb4
            have hA3 : A = 14 := by decide +kernel
            have hB4 : B = 625 := by decide +kernel
            have hT3 : 1250 < T := by
              have : T = 2 * 5 + 4 * 5 + 4 * 25 + 8 * 5 + 8 * 25 + 8 * 125 := by decide +kernel
              omega
            have hm4 : m = 5000 := by decide +kernel
            have hS2_ge : 10000 < S2 := by
              change 10000 < A * B + T
              rw [hA3, hB4]
              omega
            omega
          · have hb5 : 5 ≤ b := by omega
            have hA3 : A = 14 := by decide +kernel
            have hB_ge : 5 ^ b + 5 ^ (b - 1) ≤ B := by
              have hsub := Finset.sum_le_sum_of_subset (s := {b - 1, b}) (t := Icc 4 b)
                (f := fun j => 5 ^ j) (by
                  intro x hx; simp only [mem_insert, mem_singleton] at hx
                  rcases hx with rfl | rfl <;> exact mem_Icc.mpr ⟨by omega, by omega⟩)
              rw [Finset.sum_pair (by omega)] at hsub
              have hBdef : B = ∑ j ∈ Icc 4 b, 5 ^ j := rfl
              omega
            have h5b : 5 ^ b = 5 * 5 ^ (b - 1) := by
              conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ']
            have h2m_le : 2 * m ≤ A * B := by
              calc 2 * m = 2 * (2 ^ 3 * 5 ^ b) := rfl
                _ = 80 * 5 ^ (b - 1) := by rw [h5b]; ring
                _ ≤ 84 * 5 ^ (b - 1) := Nat.mul_le_mul_right _ (by omega)
                _ = 14 * (5 ^ b + 5 ^ (b - 1)) := by rw [h5b]; ring
                _ ≤ 14 * B := Nat.mul_le_mul_left 14 hB_ge
                _ = A * B := by rw [hA3]
            have hleS2 : A * B ≤ S2 := Nat.le_add_right _ _
            exact absurd (h2m_le.trans hleS2) (not_le_of_gt hS2_lt)
  · -- Case p ≥ 3
    have hp3 : 3 ≤ p := by
      have := hp.eq_two_or_odd; omega
    by_cases hp3q5 : p = 3 ∧ q = 5
    · -- Case 2: p = 3, q = 5
      obtain ⟨rfl, rfl⟩ := hp3q5
      have h5dvd : 5 ∣ 3 ^ (a + 1) - 1 := by
        have hgeom := geom_sum_Icc_one 3 a (by omega)
        simp only [show 3 - 1 = 2 by omega] at hgeom
        have h2 : 2 * (1 + A) = 3 ^ (a + 1) - 1 := by
          have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
          have h3 : 1 ≤ 3 * 3 ^ a := by omega
          rw [pow_succ']
          change 2 * ∑ i ∈ Icc 1 a, 3 ^ i = 3 * (3 ^ a - 1) at hgeom
          have hAdef : (A : ℕ) = ∑ i ∈ Icc 1 a, 3 ^ i := rfl
          rw [← hAdef] at hgeom
          zify [h1, h3] at hgeom ⊢
          linarith only [hgeom]
        rw [← h2]
        exact dvd_mul_of_dvd_right hq_1A 2
      have h4dvd : 4 ∣ a + 1 := four_dvd_of_five_dvd_three_pow_sub_one (a + 1) h5dvd
      have ha_even : Even (a + 1) := by
        obtain ⟨k, hk⟩ := h4dvd
        exact ⟨2 * k, by omega⟩
      have hmod := mod3_one_add_B a b ha_even (by omega)
      have h0 : (1 + B) % 3 = 0 := Nat.mod_eq_zero_of_dvd hp_1B
      rw [h0] at hmod
      by_cases he : Even (b - a) <;> simp [he] at hmod
    · -- Case 3 & 4: prove psigma m < q * (2 * m - S2)
      have hA_geom : (p - 1) * A = p * (p ^ a - 1) := geom_sum_Icc_one p a (by omega)
      have hB_geom : (q - 1) * B = q * (q ^ b - q ^ a) := geom_sum_Icc_shift q a b (by omega) hab.le
      have hT_bound : (q - 1) * (p * q - 1) * T ≤ p * q * m := by
        have htb := tri_sum_bound p q a (by omega) (by omega)
        have hqa_le : q * q ^ a ≤ q ^ b := by
          rw [← pow_succ']
          exact Nat.pow_le_pow_right hq.pos (by omega)
        calc (q - 1) * (p * q - 1) * T
            ≤ p * q ^ 2 * (p ^ a * q ^ a) := htb
          _ = p * q * (p ^ a * (q * q ^ a)) := by ring
          _ ≤ p * q * (p ^ a * q ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqa_le)
      have hlt : (1 + A) * (1 + B) + T < q * (2 * m - (A * B + T)) := by
        have hgoal : (q + 1) * (A * B + T) + (1 + A + B) < 2 * q * m := by
          by_cases hp3q7 : p = 3 ∧ q = 7
          · -- Case 3: p = 3, q = 7
            obtain ⟨rfl, rfl⟩ := hp3q7
            have hA_exact : 2 * A = 3 ^ (a + 1) - 3 := by
              have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
              have h3 : 3 ≤ 3 * 3 ^ a := by omega
              rw [pow_succ']
              zify [h1, h3] at hA_geom ⊢
              linarith only [hA_geom]
            have hB_exact : 6 * B = 7 ^ (b + 1) - 7 ^ (a + 1) := by
              have h1 : 7 ^ a ≤ 7 ^ b := Nat.pow_le_pow_right (by omega) hab.le
              have h7 : 7 * 7 ^ a ≤ 7 * 7 ^ b := Nat.mul_le_mul_left 7 h1
              rw [pow_succ', pow_succ']
              zify [h1, h7] at hB_geom ⊢
              linarith only [hB_geom]
            have hT_exact : 120 * T ≤ 147 * (3 ^ a * 7 ^ a) := by
              have := tri_sum_bound 3 7 a (by omega) (by omega)
              simpa using this
            have h3a_ge : 9 ≤ 3 ^ a := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) ha
              simpa using this
            have h7a_ge : 49 ≤ 7 ^ a := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 7) ha
              simpa using this
            have h7b_ge : 7 * 7 ^ a ≤ 7 ^ b := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have hAB_12 : 96 * (A * B) + 168 * (3 ^ a * 7 ^ a) + 168 * 7 ^ b =
                168 * m + 168 * 7 ^ a := by
              have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
              have h2 : 7 ^ a ≤ 7 ^ b := Nat.pow_le_pow_right (by omega) hab.le
              have h3a3 : 3 ≤ 3 ^ (a + 1) := by
                have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (show 1 ≤ a + 1 by omega)
                simpa using this
              have h7ab : 7 ^ (a + 1) ≤ 7 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
              zify [h1, h2, h3a3, h7ab] at hA_exact hB_exact ⊢
              change 96 * ((A : ℤ) * B) + 168 * (3 ^ a * 7 ^ a) + 168 * 7 ^ b =
                168 * (3 ^ a * 7 ^ b) + 168 * 7 ^ a
              have h3a1 : (3 : ℤ) ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
              have h7a1 : (7 : ℤ) ^ (a + 1) = 7 * 7 ^ a := by rw [pow_succ']
              have h7b1 : (7 : ℤ) ^ (b + 1) = 7 * 7 ^ b := by rw [pow_succ']
              have h2AB : 2 * (A : ℤ) = 3 * 3 ^ a - 3 := by linarith only [hA_exact, h3a1]
              have h6B : 6 * (B : ℤ) = 7 * 7 ^ b - 7 * 7 ^ a := by linarith only [hB_exact, h7a1, h7b1]
              calc 96 * ((A : ℤ) * B) + 168 * (3 ^ a * 7 ^ a) + 168 * 7 ^ b
                  = 8 * (2 * A) * (6 * B) + 168 * 3 ^ a * 7 ^ a + 168 * 7 ^ b := by ring
                _ = 8 * (3 * 3 ^ a - 3) * (7 * 7 ^ b - 7 * 7 ^ a) + 168 * 3 ^ a * 7 ^ a + 168 * 7 ^ b := by
                      rw [h2AB, h6B]
                _ = 168 * (3 ^ a * 7 ^ b) + 168 * 7 ^ a := by ring
            have hT_z : 96 * (T : ℤ) ≤ 118 * (3 ^ a * 7 ^ a) := by
              have htz : 120 * (T : ℤ) ≤ 147 * (3 ^ a * 7 ^ a) := by exact_mod_cast hT_exact
              linarith only [htz]
            have h1 : 1 ≤ 3 ^ a := Nat.one_le_pow a 3 (by omega)
            have h3 : 3 ≤ 3 ^ (a + 1) := by
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 3) (show 1 ≤ a + 1 by omega)
              simpa using this
            have h7ab : 7 ^ (a + 1) ≤ 7 ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            zify [h3, h7ab] at hAB_12 hA_exact hB_exact h3a_ge h7a_ge h7b_ge ⊢
            have h3a1 : (3 : ℤ) ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ']
            have h7a1 : (7 : ℤ) ^ (a + 1) = 7 * 7 ^ a := by rw [pow_succ']
            have h7b1 : (7 : ℤ) ^ (b + 1) = 7 * 7 ^ b := by rw [pow_succ']
            have h2AB : 2 * (A : ℤ) = 3 * 3 ^ a - 3 := by linarith only [hA_exact, h3a1]
            have h6B : 6 * (B : ℤ) = 7 * 7 ^ b - 7 * 7 ^ a := by linarith only [hB_exact, h7a1, h7b1]
            have hA_ub : 2 * (A : ℤ) ≤ 3 * 3 ^ a := by linarith only [h2AB]
            have hB_ub : 6 * (B : ℤ) ≤ 7 * 7 ^ b := by
              have : (0 : ℤ) ≤ 7 ^ a := by positivity
              linarith only [h6B, this]
            have hpos1 : (0 : ℤ) ≤ 3 ^ a * (7 ^ a - 1) :=
              mul_nonneg (by positivity) (by linarith only [h7a_ge])
            have hpos2 : (0 : ℤ) ≤ 7 ^ b - 7 * 7 ^ a := by linarith only [h7b_ge]
            have hpos3 : (0 : ℤ) ≤ 7 ^ a := by positivity
            linarith only [hAB_12, hT_z, hA_ub, hB_ub, h3a_ge, h7a_ge, h7b_ge, hpos1, hpos2, hpos3]
          · -- Case 4: (p = 3 ∧ q ≥ 11) ∨ (p ≥ 5 ∧ q ≥ 7)
            have hpq_cases : (p = 3 ∧ 11 ≤ q) ∨ (5 ≤ p ∧ 7 ≤ q) := by
              by_cases h3 : p = 3
              · left
                refine ⟨h3, ?_⟩
                have hq_odd := hq.eq_two_or_odd.resolve_left (by omega)
                have hq5 : q ≠ 5 := fun h => hp3q5 ⟨h3, h⟩
                have hq7 : q ≠ 7 := fun h => hp3q7 ⟨h3, h⟩
                have hq9 : q ≠ 9 := fun h => by subst h; norm_num at hq
                omega
              · right
                have hp_odd := hp.eq_two_or_odd.resolve_left (by omega)
                have hq_odd := hq.eq_two_or_odd.resolve_left (by omega)
                exact ⟨by omega, by omega⟩
            have hpa_ge : p ^ 2 ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
            have hqb_ge : q ^ 3 ≤ q ^ b := Nat.pow_le_pow_right hq.pos (by omega)
            have hAB_le : (p - 1) * (q - 1) * (A * B) ≤ p * q * m := by
              calc (p - 1) * (q - 1) * (A * B)
                  = ((p - 1) * A) * ((q - 1) * B) := by ring
                _ = (p * (p ^ a - 1)) * (q * (q ^ b - q ^ a)) := by rw [hA_geom, hB_geom]
                _ ≤ (p * p ^ a) * (q * q ^ b) :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
                      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
                _ = p * q * m := by ring
            have hA_le : (p - 1) * A ≤ p * p ^ a := by
              rw [hA_geom]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            have hB_le : (q - 1) * B ≤ q * q ^ b := by
              rw [hB_geom]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
            have h1_le : (p - 1) * (q - 1) * (1 + A + B) ≤
                p * (q - 1) * p ^ a + q * (p - 1) * q ^ b + (p - 1) * (q - 1) := by
              calc (p - 1) * (q - 1) * (1 + A + B)
                  = (q - 1) * ((p - 1) * A) + (p - 1) * ((q - 1) * B) + (p - 1) * (q - 1) := by ring
                _ ≤ (q - 1) * (p * p ^ a) + (p - 1) * (q * q ^ b) + (p - 1) * (q - 1) := by
                    gcongr
                _ = p * (q - 1) * p ^ a + q * (p - 1) * q ^ b + (p - 1) * (q - 1) := by ring
            have hp2_1 : p ^ 2 * ((p - 1) * (q - 1) * (1 + A + B)) ≤ 3 * p * q * m := by
              have ht1 : p ^ 2 * (p * (q - 1) * p ^ a) ≤ p * q * m := by
                have h1 : p ^ 2 * (q - 1) ≤ q * q ^ 3 :=
                  calc p ^ 2 * (q - 1)
                      ≤ q ^ 2 * q := Nat.mul_le_mul (Nat.pow_le_pow_left hpq.le 2) (Nat.sub_le _ _)
                    _ = q ^ 3 := by ring
                    _ ≤ q * q ^ 3 := Nat.le_mul_of_pos_left _ hq.pos
                calc p ^ 2 * (p * (q - 1) * p ^ a)
                    = p * p ^ a * (p ^ 2 * (q - 1)) := by ring
                  _ ≤ p * p ^ a * (q * q ^ 3) := Nat.mul_le_mul_left _ h1
                  _ ≤ p * p ^ a * (q * q ^ b) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hqb_ge)
                  _ = p * q * m := by ring
              have ht2 : p ^ 2 * (q * (p - 1) * q ^ b) ≤ p * q * m := by
                calc p ^ 2 * (q * (p - 1) * q ^ b)
                    = (p - 1) * q * (p ^ 2 * q ^ b) := by ring
                  _ ≤ p * q * (p ^ a * q ^ b) :=
                      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
                        (Nat.mul_le_mul_right _ hpa_ge)
                  _ = p * q * m := by ring
              have ht3 : p ^ 2 * ((p - 1) * (q - 1)) ≤ p * q * m := by
                have h1 : (p - 1) * (q - 1) ≤ p * q := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
                have h2 : p ^ 2 ≤ p ^ a * q ^ b :=
                  hpa_ge.trans (Nat.le_mul_of_pos_right _ (pow_pos hq.pos b))
                calc p ^ 2 * ((p - 1) * (q - 1))
                    ≤ (p ^ a * q ^ b) * (p * q) := Nat.mul_le_mul h2 h1
                  _ = p * q * m := by ring
              calc p ^ 2 * ((p - 1) * (q - 1) * (1 + A + B))
                  ≤ p ^ 2 * (p * (q - 1) * p ^ a + q * (p - 1) * q ^ b + (p - 1) * (q - 1)) :=
                      Nat.mul_le_mul_left _ h1_le
                _ = p ^ 2 * (p * (q - 1) * p ^ a) + p ^ 2 * (q * (p - 1) * q ^ b) +
                      p ^ 2 * ((p - 1) * (q - 1)) := by ring
                _ ≤ p * q * m + p * q * m + p * q * m := by omega
                _ = 3 * p * q * m := by ring
            have hcoeff : (q + 1) * p * q * (p * q - 1) * p ^ 2 +
                (q + 1) * (p - 1) * p * q * p ^ 2 +
                3 * p * q * (p * q - 1) <
                2 * q * (p - 1) * (q - 1) * (p * q - 1) * p ^ 2 := by
              have h1p : 1 ≤ p := by omega
              have h1q : 1 ≤ q := by omega
              have h1pq : 1 ≤ p * q := by nlinarith
              zify [h1p, h1q, h1pq]
              rcases hpq_cases with ⟨rfl, hq11⟩ | ⟨hp5, hq7⟩
              · have hqz : (11 : ℤ) ≤ q := by exact_mod_cast hq11
                have hfac : 2 * (q : ℤ) * (3 - 1) * (q - 1) * (3 * q - 1) * 3 ^ 2 -
                    ((q + 1) * 3 * q * (3 * q - 1) * 3 ^ 2 +
                     (q + 1) * (3 - 1) * 3 * q * 3 ^ 2 +
                     3 * 3 * q * (3 * q - 1)) =
                    3 * q * (9 * (q - 11) ^ 2 + 105 * (q - 11) + 72) := by ring
                have hpos : (0 : ℤ) < 3 * q * (9 * (q - 11) ^ 2 + 105 * (q - 11) + 72) :=
                  mul_pos (by linarith only [hqz]) (by
                    have : (0 : ℤ) ≤ (q - 11) ^ 2 := sq_nonneg _
                    linarith only [hqz, this])
                push_cast
                linarith only [hfac, hpos]
              · have hpz : (5 : ℤ) ≤ p := by exact_mod_cast hp5
                have hqz : (7 : ℤ) ≤ q := by exact_mod_cast hq7
                have hpq_ge : (35 : ℤ) ≤ p * q :=
                  mul_le_mul hpz hqz (by norm_num) (by linarith only [hpz])
                have hp2pq : (0 : ℤ) < p ^ 2 * (p * q - 1) :=
                  mul_pos (by positivity) (by linarith only [hpq_ge])
                have hta : (4 * p - 12 : ℤ) ≤ 2 * (p - 1) * (q - 1) - p * (q + 1) := by
                  have h1 : 2 * ((p : ℤ) - 1) * (q - 1) - p * (q + 1) = (p - 2) * (q - 3) - 4 := by ring
                  have h2 : (p - 2 : ℤ) * 4 ≤ (p - 2) * (q - 3) :=
                    mul_le_mul_of_nonneg_left (by linarith only [hqz]) (by linarith only [hpz])
                  linarith only [h1, h2]
                have ht1 : (16 * p - 48 : ℤ) * (p ^ 2 * (p * q - 1)) ≤
                    4 * (p ^ 2 * (p * q - 1) * (2 * (p - 1) * (q - 1) - p * (q + 1))) := by
                  have := mul_le_mul_of_nonneg_left hta hp2pq.le
                  linarith only [this]
                have ht2 : 4 * ((p : ℤ) ^ 3 * (p - 1) * (q + 1)) ≤
                    5 * (p - 1) * (p ^ 2 * (p * q - 1)) := by
                  have hq_ineq : 4 * (p : ℤ) * (q + 1) ≤ 5 * (p * q - 1) := by
                    have h7p : 7 * (p : ℤ) ≤ p * q :=
                      by have := mul_le_mul_of_nonneg_left hqz (by linarith only [hpz]); linarith only [this]
                    linarith only [h7p, hpz]
                  have hfac_pos : (0 : ℤ) ≤ p ^ 2 * (p - 1) :=
                    mul_nonneg (by positivity) (by linarith only [hpz])
                  have := mul_le_mul_of_nonneg_left hq_ineq hfac_pos
                  linarith only [this]
                have ht3 : 4 * (3 * (p : ℤ) * (p * q - 1)) ≤ 3 * (p ^ 2 * (p * q - 1)) := by
                  have h12 : 12 * (p : ℤ) ≤ 3 * p ^ 2 := by
                    have := mul_le_mul_of_nonneg_left (show (4 : ℤ) ≤ p by linarith only [hpz])
                      (show (0 : ℤ) ≤ 3 * p by linarith only [hpz])
                    linarith only [this]
                  have := mul_le_mul_of_nonneg_right h12 (show (0 : ℤ) ≤ p * q - 1 by linarith only [hpq_ge])
                  linarith only [this]
                have hgap_p : (0 : ℤ) < (16 * p - 48) - (5 * (p - 1) + 3) := by linarith only [hpz]
                have hinner4 : (0 : ℤ) < 4 * (p ^ 2 * (p * q - 1) * (2 * (p - 1) * (q - 1) - p * (q + 1)) -
                    p ^ 3 * (p - 1) * (q + 1) - 3 * p * (p * q - 1)) := by
                  linarith only [ht1, ht2, ht3, mul_pos hgap_p hp2pq]
                have hfact : 2 * (q : ℤ) * (p - 1) * (q - 1) * (p * q - 1) * p ^ 2 -
                    ((q + 1) * p * q * (p * q - 1) * p ^ 2 +
                     (q + 1) * (p - 1) * p * q * p ^ 2 +
                     3 * p * q * (p * q - 1)) =
                    q * (p ^ 2 * (p * q - 1) * (2 * (p - 1) * (q - 1) - p * (q + 1)) -
                      p ^ 3 * (p - 1) * (q + 1) - 3 * p * (p * q - 1)) := by ring
                have hinner : (0 : ℤ) < p ^ 2 * (p * q - 1) * (2 * (p - 1) * (q - 1) - p * (q + 1)) -
                    p ^ 3 * (p - 1) * (q + 1) - 3 * p * (p * q - 1) := by linarith only [hinner4]
                linarith only [hfact, mul_pos (show (0 : ℤ) < q by linarith only [hqz]) hinner]
            have hscaled : p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) *
                ((q + 1) * (A * B + T) + (1 + A + B)) <
                p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * (2 * q * m) := by
              have hm_pos : 0 < m := mul_pos (pow_pos hp.pos a) (pow_pos hq.pos b)
              have hs1 : p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * (A * B)) ≤
                  (q + 1) * p * q * (p * q - 1) * p ^ 2 * m := by
                calc p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * (A * B))
                    = (q + 1) * (p * q - 1) * p ^ 2 * ((p - 1) * (q - 1) * (A * B)) := by ring
                  _ ≤ (q + 1) * (p * q - 1) * p ^ 2 * (p * q * m) := Nat.mul_le_mul_left _ hAB_le
                  _ = (q + 1) * p * q * (p * q - 1) * p ^ 2 * m := by ring
              have hs2 : p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * T) ≤
                  (q + 1) * (p - 1) * p * q * p ^ 2 * m := by
                calc p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * T)
                    = (q + 1) * (p - 1) * p ^ 2 * ((q - 1) * (p * q - 1) * T) := by ring
                  _ ≤ (q + 1) * (p - 1) * p ^ 2 * (p * q * m) := Nat.mul_le_mul_left _ hT_bound
                  _ = (q + 1) * (p - 1) * p * q * p ^ 2 * m := by ring
              have hs3 : p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * (1 + A + B) ≤
                  3 * p * q * (p * q - 1) * m := by
                calc p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * (1 + A + B)
                    = (p * q - 1) * (p ^ 2 * ((p - 1) * (q - 1) * (1 + A + B))) := by ring
                  _ ≤ (p * q - 1) * (3 * p * q * m) := Nat.mul_le_mul_left _ hp2_1
                  _ = 3 * p * q * (p * q - 1) * m := by ring
              calc p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) *
                    ((q + 1) * (A * B + T) + (1 + A + B))
                  = p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * (A * B)) +
                    p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * ((q + 1) * T) +
                    p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * (1 + A + B) := by ring
                _ ≤ ((q + 1) * p * q * (p * q - 1) * p ^ 2 +
                      (q + 1) * (p - 1) * p * q * p ^ 2 +
                      3 * p * q * (p * q - 1)) * m := by nlinarith
                _ < (2 * q * (p - 1) * (q - 1) * (p * q - 1) * p ^ 2) * m :=
                    Nat.mul_lt_mul_of_pos_right hcoeff hm_pos
                _ = p ^ 2 * (p - 1) * (q - 1) * (p * q - 1) * (2 * q * m) := by ring
            exact Nat.lt_of_mul_lt_mul_left hscaled
        have hsub_eq : (↑(2 * m - (A * B + T)) : ℤ) = 2 * (m : ℤ) - ((A : ℤ) * B + T) := by
          rw [Nat.cast_sub hS2_lt.le]; push_cast; rfl
        zify at hgoal ⊢
        rw [hsub_eq]
        linarith only [hgoal]
      have hge : q * (2 * m - (A * B + T)) ≤ P * (2 * m - (A * B + T)) :=
        Nat.mul_le_mul_right _ hqP.le
      exact ne_of_lt (hlt.trans_le hge) heq

end A086469H2

theorem OMA.solution : OMA.R_oeis_a086469_R1_H2_R1_H1_R1.H2 := by
  intro m P _ hm1 hcard hp2 ⟨r, hr, hrdvd, hrlt⟩ hP hltP
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpr : p ≠ r := by
    intro h; rw [h] at hrlt; exact lt_irrefl _ hrlt
  have hplt : p < r := lt_of_le_of_ne (Nat.minFac_le_of_dvd hr.two_le hrdvd) hpr
  set a := m.factorization p
  set b := m.factorization r
  have hab : a < b := hrlt
  have hmem_p : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd m, by omega⟩
  have hmem_r : r ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrdvd, by omega⟩
  have hpf_eq : m.primeFactors = {p, r} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hcard, Finset.card_pair hpr]
  have hm_eq : m = p ^ a * r ^ b := by
    have hprod := Nat.prod_factorization_pow_eq_self (n := m) (by omega)
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_pair hpr] at hprod
    exact hprod.symm
  have hrP : r < P := hltP r hmem_r
  rw [hcard, hm_eq]
  exact A086469H2.main_two_primes hp hr hplt hp2 hab hP hrP
