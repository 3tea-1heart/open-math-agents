import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H3.R1.H4.R1.H2.R1.H2.R2.H2.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1`.

For each prime `p ∈ P` with `n ∣ p + 2` whose quotient `m = (p + 2) / n` is coprime to all odd
primes below `w` and has no square divisor `r^2` with `r > y`, if `S_p = {q ∈ R | q ∣ m}` has at
least 3 elements, let `a < b` be the two smallest elements of `S_p`. Mapping each remaining
`c ∈ (S_p.erase a).erase b` to `(n, a, b, c, m / (a * b * c))` produces `S_p.card - 2` tuples in
the target set, disjoint across distinct `p` since `n * (a * b * c * k) - 2 = p`.
-/

open Finset
open scoped Classical BigOperators

private lemma prime_dvd_mul_of_coprime_distinct {a b c m : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ham : a ∣ m) (hbm : b ∣ m) (hcm : c ∣ m) : a * b * c ∣ m := by
  have hab_cop : Nat.Coprime a b := (ha.coprime_iff_not_dvd).mpr fun h =>
    hab ((hb.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one)
  have habm : a * b ∣ m := hab_cop.mul_dvd_of_dvd_of_dvd ham hbm
  have habc_cop : Nat.Coprime (a * b) c := by
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (ha.coprime_iff_not_dvd).mpr fun h =>
        hac ((hc.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one)
    · exact (hb.coprime_iff_not_dvd).mpr fun h =>
        hbc ((hc.eq_one_or_self_of_dvd b h).resolve_left hb.ne_one)
  exact habc_cop.mul_dvd_of_dvd_of_dvd habm hcm

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H3_R1_H4_R1_H2_R1_H2_R2_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro x w z y hx hw hyw n
  dsimp only
  set B : ℝ → Finset ℕ := fun t => (range (⌊t⌋₊ + 1)).filter fun p : ℕ => p.Prime ∧ 2 < p ∧ (p : ℝ) < t
  set W : Finset ℕ := B w
  set R : Finset ℕ := B z \ W
  set P : Finset ℕ := (Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter Nat.Prime
  set T : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
    ({n} ×ˢ (R ×ˢ (R ×ˢ (R ×ˢ Icc 1 (⌊2 * x⌋₊ + 2))))).filter
      fun ⟨d, a, b, c, k⟩ => a < b ∧ b < c ∧ (∀ p ∈ k.primeFactors, b ≤ p) ∧ d * (a * b * c * k) - 2 ∈ P
  set S : ℕ → Finset ℕ := fun p => R.filter fun q => q ∣ (p + 2) / n
  set Pgood : Finset ℕ :=
    (P.filter fun p => n ∣ p + 2).filter fun p =>
      let m := (p + 2) / n
      Nat.Coprime m (W.prod id) ∧ ¬(∃ r : ℕ, y < (r : ℝ) ∧ r ^ 2 ∣ m) ∧ 3 ≤ (S p).card
  -- Rewrite the LHS sum over Pgood in ℕ
  have hlhs :
      (∑ p ∈ P with n ∣ p + 2,
        let m := (p + 2) / n
        if Nat.Coprime m (W.prod id) ∧ ¬(∃ r : ℕ, y < (r : ℝ) ∧ r ^ 2 ∣ m) then
          (((S p).card - 2 : ℕ) : ℝ)
        else 0) =
      ((∑ p ∈ Pgood, ((S p).card - 2) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    rw [← sum_filter_of_ne (p := fun p =>
      let m := (p + 2) / n
      Nat.Coprime m (W.prod id) ∧ ¬(∃ r : ℕ, y < (r : ℝ) ∧ r ^ 2 ∣ m) ∧ 3 ≤ (S p).card)]
    · refine sum_congr rfl fun p hp => ?_
      have hcond := (mem_filter.mp hp).2
      rw [if_pos ⟨hcond.1, hcond.2.1⟩]
    · intro p _ hne
      by_cases hcond : Nat.Coprime ((p + 2) / n) (W.prod id) ∧
          ¬(∃ r : ℕ, y < (r : ℝ) ∧ r ^ 2 ∣ (p + 2) / n)
      · rw [if_pos hcond] at hne
        have hpos : (S p).card - 2 ≠ 0 := by
          intro h0
          apply hne
          simp [h0]
        exact ⟨hcond.1, hcond.2, by omega⟩
      · rw [if_neg hcond] at hne
        exact absurd rfl hne
  rw [hlhs]
  norm_cast
  -- Define for each p ∈ Pgood its image Finset inside T
  let fiber : ℕ → Finset (ℕ × ℕ × ℕ × ℕ × ℕ) := fun p =>
    if h : 3 ≤ (S p).card then
      have hne1 : (S p).Nonempty := Finset.card_pos.mp (by omega)
      let a := (S p).min' hne1
      have ha_mem : a ∈ S p := Finset.min'_mem _ hne1
      have hne2 : ((S p).erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem]
        omega
      let b := ((S p).erase a).min' hne2
      (((S p).erase a).erase b).image fun c => (n, a, b, c, ((p + 2) / n) / (a * b * c))
    else ∅
  have hfiber_card : ∀ p ∈ Pgood, (fiber p).card = (S p).card - 2 := by
    intro p hp
    have h3 : 3 ≤ (S p).card := (mem_filter.mp hp).2.2.2
    simp only [fiber, dif_pos h3]
    have hne1 : (S p).Nonempty := Finset.card_pos.mp (by omega)
    set a := (S p).min' hne1
    have ha_mem : a ∈ S p := Finset.min'_mem _ hne1
    have hne2 : ((S p).erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem]
      omega
    set b := ((S p).erase a).min' hne2
    have hb_mem : b ∈ (S p).erase a := Finset.min'_mem _ hne2
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha_mem]
      omega
    · intro c₁ c₂ heq
      have := congrArg (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => t.2.2.2.1) heq
      exact this
  have hfiber_sub : ∀ p ∈ Pgood, fiber p ⊆ T := by
    intro p hp t ht
    have hp_filt := mem_filter.mp hp
    have hp_P : p ∈ P := (mem_filter.mp hp_filt.1).1
    have hndvd : n ∣ p + 2 := (mem_filter.mp hp_filt.1).2
    have hcop : Nat.Coprime ((p + 2) / n) (W.prod id) := hp_filt.2.1
    have hsqf : ¬(∃ r : ℕ, y < (r : ℝ) ∧ r ^ 2 ∣ (p + 2) / n) := hp_filt.2.2.1
    have h3 : 3 ≤ (S p).card := hp_filt.2.2.2
    simp only [fiber, dif_pos h3, mem_image] at ht
    obtain ⟨c, hc_mem, rfl⟩ := ht
    have hne1 : (S p).Nonempty := Finset.card_pos.mp (by omega)
    set a := (S p).min' hne1
    have ha_S : a ∈ S p := Finset.min'_mem _ hne1
    have hne2 : ((S p).erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ha_S]
      omega
    set b := ((S p).erase a).min' hne2
    have hb_erase : b ∈ (S p).erase a := Finset.min'_mem _ hne2
    have hb_ne_a : b ≠ a := (mem_erase.mp hb_erase).1
    have hb_S : b ∈ S p := (mem_erase.mp hb_erase).2
    have hc_ne_b : c ≠ b := (mem_erase.mp hc_mem).1
    have hc_erase : c ∈ (S p).erase a := (mem_erase.mp hc_mem).2
    have hc_ne_a : c ≠ a := (mem_erase.mp hc_erase).1
    have hc_S : c ∈ S p := (mem_erase.mp hc_erase).2
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le _ b hb_S) hb_ne_a.symm
    have hbc : b < c := lt_of_le_of_ne (Finset.min'_le _ c hc_erase) hc_ne_b.symm
    have ha_R : a ∈ R := (mem_filter.mp ha_S).1
    have hb_R : b ∈ R := (mem_filter.mp hb_S).1
    have hc_R : c ∈ R := (mem_filter.mp hc_S).1
    have ha_dvd : a ∣ (p + 2) / n := (mem_filter.mp ha_S).2
    have hb_dvd : b ∣ (p + 2) / n := (mem_filter.mp hb_S).2
    have hc_dvd : c ∣ (p + 2) / n := (mem_filter.mp hc_S).2
    have ha_B : a ∈ B z := (mem_sdiff.mp ha_R).1
    have ha_notW : a ∉ W := (mem_sdiff.mp ha_R).2
    have hb_B : b ∈ B z := (mem_sdiff.mp hb_R).1
    have hc_B : c ∈ B z := (mem_sdiff.mp hc_R).1
    have ha_pr : a.Prime := (mem_filter.mp ha_B).2.1
    have ha_gt2 : 2 < a := (mem_filter.mp ha_B).2.2.1
    have hb_pr : b.Prime := (mem_filter.mp hb_B).2.1
    have hb_ltz : (b : ℝ) < z := (mem_filter.mp hb_B).2.2.2
    have hc_pr : c.Prime := (mem_filter.mp hc_B).2.1
    set m := (p + 2) / n
    have hnm : n * m = p + 2 := Nat.mul_div_cancel' hndvd
    have hp_Ioc : p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ := (mem_filter.mp hp_P).1
    have hp_pr : p.Prime := (mem_filter.mp hp_P).2
    have hfloor_x : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
    have hp_gt2 : 2 < p := lt_of_le_of_lt hfloor_x (mem_Ioc.mp hp_Ioc).1
    have hp_le : p ≤ ⌊2 * x⌋₊ := (mem_Ioc.mp hp_Ioc).2
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
      rw [hm_eq, mul_zero] at hnm
      omega
    have habc_dvd : a * b * c ∣ m :=
      prime_dvd_mul_of_coprime_distinct ha_pr hb_pr hc_pr hab.ne (lt_trans hab hbc).ne hbc.ne
        ha_dvd hb_dvd hc_dvd
    set k := m / (a * b * c)
    have hmul_k : a * b * c * k = m := Nat.mul_div_cancel' habc_dvd
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos (fun h => hk0 h)
      rw [hk_eq, mul_zero] at hmul_k
      omega
    have hk_le : k ≤ ⌊2 * x⌋₊ + 2 := by
      have hk_le_m : k ≤ m := Nat.div_le_self m (a * b * c)
      have hm_le_p2 : m ≤ p + 2 := Nat.div_le_self (p + 2) n
      omega
    have hprod_eq : n * (a * b * c * k) - 2 = p := by
      rw [hmul_k, hnm]
      omega
    have hprime_factors : ∀ q ∈ k.primeFactors, b ≤ q := by
      intro q hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd_k : q ∣ k := Nat.dvd_of_mem_primeFactors hq
      have hq_dvd_m : q ∣ m := dvd_trans hq_dvd_k ⟨a * b * c, by rw [← hmul_k, mul_comm]⟩
      by_contra hlt_b
      have hlt_b : q < b := lt_of_not_ge hlt_b
      have hq_ne2 : q ≠ 2 := by
        intro hq2
        rw [hq2] at hq_dvd_m
        have h2p2 : 2 ∣ p + 2 := dvd_trans hq_dvd_m ⟨n, by rw [← hnm, mul_comm]⟩
        have h2p : 2 ∣ p := by omega
        have hp2 : 2 = p := (hp_pr.eq_one_or_self_of_dvd 2 h2p).resolve_left (by norm_num)
        omega
      have hq_gt2 : 2 < q := lt_of_le_of_ne hq_pr.two_le hq_ne2.symm
      have hq_ltz : (q : ℝ) < z := lt_trans (by exact_mod_cast hlt_b) hb_ltz
      have hq_Bz : q ∈ B z := by
        refine mem_filter.mpr ⟨mem_range.mpr ?_, hq_pr, hq_gt2, hq_ltz⟩
        have hz_pos : (0 : ℝ) ≤ z := le_trans (by positivity) hq_ltz.le
        have : q ≤ ⌊z⌋₊ := Nat.le_floor hq_ltz.le
        omega
      have hq_notW : q ∉ W := by
        intro hqW
        have hq_dvd_W : q ∣ W.prod id := Finset.dvd_prod_of_mem id hqW
        have hq_dvd_gcd : q ∣ Nat.gcd m (W.prod id) := Nat.dvd_gcd hq_dvd_m hq_dvd_W
        rw [hcop.gcd_eq_one] at hq_dvd_gcd
        exact hq_pr.not_dvd_one hq_dvd_gcd
      have hq_S : q ∈ S p := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq_Bz, hq_notW⟩, hq_dvd_m⟩
      have hq_eq_a : q = a := by
        by_contra hq_ne_a
        have hq_erase : q ∈ (S p).erase a := mem_erase.mpr ⟨hq_ne_a, hq_S⟩
        have hb_le_q : b ≤ q := Finset.min'_le _ q hq_erase
        omega
      rw [hq_eq_a] at hq_dvd_k
      have ha2_dvd : a ^ 2 ∣ m := by
        obtain ⟨k', hk'⟩ := hq_dvd_k
        refine ⟨b * c * k', ?_⟩
        rw [← hmul_k, hk']
        ring
      have ha_ge_w : w ≤ (a : ℝ) := by
        by_contra hlt_w
        have hlt_w' : (a : ℝ) < w := lt_of_not_ge hlt_w
        apply ha_notW
        refine mem_filter.mpr ⟨mem_range.mpr ?_, ha_pr, ha_gt2, hlt_w'⟩
        have : a ≤ ⌊w⌋₊ := Nat.le_floor hlt_w'.le
        omega
      exact hsqf ⟨a, lt_of_lt_of_le hyw ha_ge_w, ha2_dvd⟩
    refine mem_filter.mpr ⟨?_, hab, hbc, hprime_factors, by rwa [hprod_eq]⟩
    exact mem_product.mpr ⟨mem_singleton_self n, mem_product.mpr ⟨ha_R, mem_product.mpr ⟨hb_R,
      mem_product.mpr ⟨hc_R, mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩⟩⟩⟩
  have hfiber_disj : Set.PairwiseDisjoint (Pgood : Set ℕ) fiber := by
    intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (fiber p₁) (fiber p₂)
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    have heq1 : t.1 * (t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2) - 2 = p₁ := by
      have hp_filt := mem_filter.mp (mem_coe.mp hp₁)
      have hndvd : n ∣ p₁ + 2 := (mem_filter.mp hp_filt.1).2
      have h3 : 3 ≤ (S p₁).card := hp_filt.2.2.2
      simp only [fiber, dif_pos h3, mem_image] at ht₁
      obtain ⟨c, hc_mem, rfl⟩ := ht₁
      have hne1 : (S p₁).Nonempty := Finset.card_pos.mp (by omega)
      set a := (S p₁).min' hne1
      have ha_S : a ∈ S p₁ := Finset.min'_mem _ hne1
      have hne2 : ((S p₁).erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha_S]
        omega
      set b := ((S p₁).erase a).min' hne2
      have hb_erase : b ∈ (S p₁).erase a := Finset.min'_mem _ hne2
      have hb_S : b ∈ S p₁ := (mem_erase.mp hb_erase).2
      have hc_erase : c ∈ (S p₁).erase a := (mem_erase.mp hc_mem).2
      have hc_S : c ∈ S p₁ := (mem_erase.mp hc_erase).2
      have hab : a ≠ b := (mem_erase.mp hb_erase).1.symm
      have hac : a ≠ c := (mem_erase.mp hc_erase).1.symm
      have hbc : b ≠ c := (mem_erase.mp hc_mem).1.symm
      have ha_pr : a.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ha_S).1).1).2.1
      have hb_pr : b.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb_S).1).1).2.1
      have hc_pr : c.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hc_S).1).1).2.1
      have habc : a * b * c ∣ (p₁ + 2) / n :=
        prime_dvd_mul_of_coprime_distinct ha_pr hb_pr hc_pr hab hac hbc
          (mem_filter.mp ha_S).2 (mem_filter.mp hb_S).2 (mem_filter.mp hc_S).2
      change n * (a * b * c * ((p₁ + 2) / n / (a * b * c))) - 2 = p₁
      rw [Nat.mul_div_cancel' habc, Nat.mul_div_cancel' hndvd]
      omega
    have heq2 : t.1 * (t.2.1 * t.2.2.1 * t.2.2.2.1 * t.2.2.2.2) - 2 = p₂ := by
      have hp_filt := mem_filter.mp (mem_coe.mp hp₂)
      have hndvd : n ∣ p₂ + 2 := (mem_filter.mp hp_filt.1).2
      have h3 : 3 ≤ (S p₂).card := hp_filt.2.2.2
      simp only [fiber, dif_pos h3, mem_image] at ht₂
      obtain ⟨c, hc_mem, rfl⟩ := ht₂
      have hne1 : (S p₂).Nonempty := Finset.card_pos.mp (by omega)
      set a := (S p₂).min' hne1
      have ha_S : a ∈ S p₂ := Finset.min'_mem _ hne1
      have hne2 : ((S p₂).erase a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem ha_S]
        omega
      set b := ((S p₂).erase a).min' hne2
      have hb_erase : b ∈ (S p₂).erase a := Finset.min'_mem _ hne2
      have hb_S : b ∈ S p₂ := (mem_erase.mp hb_erase).2
      have hc_erase : c ∈ (S p₂).erase a := (mem_erase.mp hc_mem).2
      have hc_S : c ∈ S p₂ := (mem_erase.mp hc_erase).2
      have hab : a ≠ b := (mem_erase.mp hb_erase).1.symm
      have hac : a ≠ c := (mem_erase.mp hc_erase).1.symm
      have hbc : b ≠ c := (mem_erase.mp hc_mem).1.symm
      have ha_pr : a.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp ha_S).1).1).2.1
      have hb_pr : b.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hb_S).1).1).2.1
      have hc_pr : c.Prime := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hc_S).1).1).2.1
      have habc : a * b * c ∣ (p₂ + 2) / n :=
        prime_dvd_mul_of_coprime_distinct ha_pr hb_pr hc_pr hab hac hbc
          (mem_filter.mp ha_S).2 (mem_filter.mp hb_S).2 (mem_filter.mp hc_S).2
      change n * (a * b * c * ((p₂ + 2) / n / (a * b * c))) - 2 = p₂
      rw [Nat.mul_div_cancel' habc, Nat.mul_div_cancel' hndvd]
      omega
    exact hne (heq1.symm.trans heq2)
  calc
    ∑ p ∈ Pgood, ((S p).card - 2)
        = ∑ p ∈ Pgood, (fiber p).card := sum_congr rfl fun p hp => (hfiber_card p hp).symm
    _ = (Pgood.biUnion fiber).card := (Finset.card_biUnion hfiber_disj).symm
    _ ≤ T.card := Finset.card_le_card (Finset.biUnion_subset.mpr hfiber_sub)
