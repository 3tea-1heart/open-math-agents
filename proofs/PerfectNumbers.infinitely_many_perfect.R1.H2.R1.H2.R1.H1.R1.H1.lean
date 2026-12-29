import OMAReductions.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1

-- Proof PerfectNumbers.infinitely_many_perfect.R1.H2.R1.H2.R1.H1.R1.H1:
-- Toggling a prime q ∈ (mersenne p).primeFactors with Nat.log 2 (q ^ 4) < p
-- preserves both cut s < p and secondCut s < p while negating (-1)^s.card,
-- forcing score p = 0 whenever such a q exists (in particular for all composite p ≥ 16).
-- Otherwise p ≥ 16 is odd prime and every prime factor satisfies mersenne p < q ^ 4,
-- so only s = ∅ contributes to cut and only |s| ≤ 1 with q^2 ≤ mersenne p to secondCut,
-- yielding 1 + 20 * (1 - |small p|) = 21 - 20 * |small p|.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H1

open Finset

private def cut (s : Finset ℕ) : ℕ := s.sup fun q => Nat.log 2 (q ^ 4)

private def secondCut (s : Finset ℕ) : ℕ :=
  max (s.sup fun q => Nat.log 2 (q ^ 2))
    (s.sup fun q => s.sup fun r =>
      if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)))

private def term (p : ℕ) (s : Finset ℕ) : ℤ :=
  (-1 : ℤ) ^ s.card *
    ((if cut s < p then 1 else 0) + (if secondCut s < p then 20 else 0))

private lemma cut_insert_lt {q p : ℕ} {s : Finset ℕ}
    (hq : Nat.log 2 (q ^ 4) < p) :
    cut (insert q s) < p ↔ cut s < p := by
  unfold cut
  rw [Finset.sup_insert, max_lt_iff]
  exact ⟨fun h => h.2, fun h => ⟨hq, h⟩⟩

private lemma secondCut_insert_lt {q p : ℕ} {s : Finset ℕ}
    (hq : Nat.log 2 (q ^ 4) < p) (hp : 0 < p) :
    secondCut (insert q s) < p ↔ secondCut s < p := by
  have hq2 : Nat.log 2 (q ^ 2) < p := by
    have hle : q ^ 2 ≤ q ^ 4 := by
      calc q ^ 2 = q ^ 2 * 1 := by ring
        _ ≤ q ^ 2 * q ^ 2 := by
            by_cases hq0 : q = 0
            · simp [hq0]
            · gcongr; exact Nat.one_le_pow 2 q (Nat.pos_of_ne_zero hq0)
        _ = q ^ 4 := by ring
    exact lt_of_le_of_lt (Nat.log_mono_right hle) hq
  unfold secondCut
  simp only [max_lt_iff, Finset.sup_lt_iff hp, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => h1 x (Or.inr hx), fun x hx y hy => h2 x (Or.inr hx) y (Or.inr hy)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rintro x (rfl | hx)
      · exact hq2
      · exact h1 x hx
    · rintro x (rfl | hx) y (rfl | hy)
      · simpa using hp
      · split_ifs
        · exact hp
        · exact lt_of_le_of_lt (min_le_left _ _) hq
      · split_ifs
        · exact hp
        · exact lt_of_le_of_lt (min_le_right _ _) hq
      · exact h2 x hx y hy

private lemma sum_powerset_eq_zero_of_toggle {p q : ℕ} {S : Finset ℕ}
    (hqS : q ∈ S) (hq : Nat.log 2 (q ^ 4) < p) (hp : 0 < p) :
    (∑ s ∈ S.powerset, term p s) = 0 := by
  let S0 := S.powerset.filter (q ∉ ·)
  let S1 := S.powerset.filter (q ∈ ·)
  have hsplit : (∑ s ∈ S.powerset, term p s) =
      (∑ s ∈ S0, term p s) + ∑ s ∈ S1, term p s := by
    rw [← sum_union]
    · congr 1
      ext s
      simp only [S0, S1, mem_union, mem_filter]
      tauto
    · rw [disjoint_left]
      intro s h0 h1
      exact (mem_filter.mp h0).2 (mem_filter.mp h1).2
  have hbij : (∑ s ∈ S1, term p s) = ∑ s ∈ S0, term p (insert q s) := by
    refine sum_bij (fun s _ => insert q s) ?_ ?_ ?_ (fun _ _ => rfl) |>.symm
    · intro s hs
      obtain ⟨hsp, _⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hqS (mem_powerset.mp hsp)), mem_insert_self q s⟩
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 : q ∉ s₁ := (mem_filter.mp hs₁).2
      have h2 : q ∉ s₂ := (mem_filter.mp hs₂).2
      have := congrArg (·.erase q) heq
      simpa [erase_insert h1, erase_insert h2] using this
    · intro s hs
      obtain ⟨hsp, hqs⟩ := mem_filter.mp hs
      refine ⟨s.erase q, mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset q s).trans (mem_powerset.mp hsp)), notMem_erase q s⟩,
        insert_erase hqs⟩
  have hneg : ∀ s ∈ S0, term p (insert q s) = - term p s := by
    intro s hs
    have hnot : q ∉ s := (mem_filter.mp hs).2
    unfold term
    rw [card_insert_of_notMem hnot, pow_succ]
    simp only [cut_insert_lt hq, secondCut_insert_lt hq hp]
    ring
  rw [hsplit, hbij, sum_congr rfl hneg, sum_neg_distrib, add_neg_cancel]

private lemma sum_sf_eq_sum_powerset (m : ℕ) (hm : 0 < m) (f : Finset ℕ → ℤ) :
    (∑ d ∈ m.divisors.filter Squarefree, f d.primeFactors) =
      ∑ s ∈ m.primeFactors.powerset, f s := by
  refine sum_bij (fun d _ => d.primeFactors) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    obtain ⟨hdv, _⟩ := mem_filter.mp hd
    exact mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hdv) hm.ne')
  · intro d₁ hd₁ d₂ hd₂ heq
    obtain ⟨hv1, hs1⟩ := mem_filter.mp hd₁
    obtain ⟨hv2, hs2⟩ := mem_filter.mp hd₂
    rw [← Nat.prod_primeFactors_of_squarefree hs1, ← Nat.prod_primeFactors_of_squarefree hs2, heq]
  · intro s hs
    have hsub := mem_powerset.mp hs
    have hpr : ∀ q ∈ s, q.Prime := fun q hq => Nat.prime_of_mem_primeFactors (hsub hq)
    let d := ∏ q ∈ s, q
    have hsf : Squarefree d := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hdvd
      have hd1 : p ∣ d := (dvd_pow_self p (by decide : 2 ≠ 0)).trans (by simpa [sq] using hdvd)
      obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hpr q hqs)).mp hpq
      subst heq
      have hprod : d = p * ∏ r ∈ s.erase p, r := (Finset.mul_prod_erase s id hqs).symm
      rw [hprod] at hdvd
      have hrest : p ∣ ∏ r ∈ s.erase p, r := by
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
      obtain ⟨r, hrs, hpr'⟩ := (hp.prime.dvd_finsetProd_iff _).mp hrest
      have her := mem_erase.mp hrs
      exact her.1 ((Nat.prime_dvd_prime_iff_eq hp (hpr r her.2)).mp hpr').symm
    have hdd : d ∣ m := by
      calc d = ∏ q ∈ s, q := rfl
        _ ∣ ∏ q ∈ m.primeFactors, q := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ ∣ m := by
            have := Nat.prod_primeFactors_dvd m
            exact this
    have hpf : d.primeFactors = s := by
      ext q
      rw [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hq, hqd, _⟩
        obtain ⟨r, hrs, hqr⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqd
        rwa [(Nat.prime_dvd_prime_iff_eq hq (hpr r hrs)).mp hqr]
      · intro hq
        exact ⟨hpr q hq, Finset.dvd_prod_of_mem _ hq, (Finset.prod_ne_zero_iff.mpr fun r hr => (hpr r hr).ne_zero)⟩
    exact ⟨d, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdd, hm.ne'⟩, hsf⟩, hpf⟩

private lemma exists_small_pf_of_not_prime {p : ℕ} (hp : 16 ≤ p) (hnp : ¬ p.Prime) :
    ∃ q ∈ (mersenne p).primeFactors, Nat.log 2 (q ^ 4) < p := by
  let a := p.minFac
  have ha_prime : a.Prime := Nat.minFac_prime (by omega)
  have ha_dvd : a ∣ p := Nat.minFac_dvd p
  have ha_ge : 2 ≤ a := ha_prime.two_le
  have ha_sq : a ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hm_dvd : mersenne a ∣ mersenne p := by
    have := Nat.pow_sub_one_dvd_pow_sub_one 2 ha_dvd
    simpa [mersenne] using this
  have hma_gt1 : 1 < mersenne a := by
    have : 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) ha_ge
    simp [mersenne]; omega
  obtain ⟨q, hq_prime, hq_dvd_a⟩ := Nat.exists_prime_and_dvd hma_gt1.ne'
  have hq_mem : q ∈ (mersenne p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_a.trans hm_dvd, by
      have : 1 < 2 ^ p := Nat.one_lt_pow (by omega) (by decide)
      simp [mersenne]; omega⟩
  have hq_lt : q < 2 ^ a := by
    have hle := Nat.le_of_dvd (by omega : 0 < mersenne a) hq_dvd_a
    have hma : mersenne a = 2 ^ a - 1 := rfl
    have hpos : 0 < 2 ^ a := by positivity
    omega
  have h4a_le : 4 * a ≤ p := by
    by_cases h4 : 4 ≤ a
    · nlinarith
    · interval_cases a
      · omega
      · omega
  have hq4_lt : q ^ 4 < 2 ^ p := by
    calc q ^ 4 < (2 ^ a) ^ 4 := Nat.pow_lt_pow_left hq_lt (by decide)
      _ = 2 ^ (4 * a) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) h4a_le
  have hlog : Nat.log 2 (q ^ 4) < p :=
    Nat.log_lt_of_lt_pow (pow_pos hq_prime.pos 4).ne' hq4_lt
  exact ⟨q, hq_mem, hlog⟩

end OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H1

open Finset OMA.P_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_PerfectNumbers_infinitely_many_perfect_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p hp
  have hmp_pos : 0 < mersenne p := by
    have : 2 ≤ 2 ^ p := Nat.le_self_pow (by omega) 2
    simp [mersenne]; omega
  change (∑ d ∈ (mersenne p).divisors with Squarefree d, term p d.primeFactors) = _
  rw [sum_sf_eq_sum_powerset (mersenne p) hmp_pos (term p)]
  by_cases hcond : p.Prime ∧ p % 2 = 1 ∧ 0 < mersenne p ∧
      ∀ q ∈ (mersenne p).primeFactors, mersenne p < q ^ 4
  · rw [if_pos hcond]
    obtain ⟨_, _, _, hbig⟩ := hcond
    have hge_p : ∀ q ∈ (mersenne p).primeFactors, p ≤ Nat.log 2 (q ^ 4) := by
      intro q hq
      have h1 : 2 ^ p ≤ q ^ 4 := by
        have := hbig q hq
        simp [mersenne] at this
        omega
      exact Nat.le_log_of_pow_le (by decide) h1
    have hcut_iff : ∀ s ∈ (mersenne p).primeFactors.powerset, cut s < p ↔ s = ∅ := by
      intro s hs
      have hsub := mem_powerset.mp hs
      constructor
      · intro hlt
        by_contra hne
        obtain ⟨q, hqs⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hql : Nat.log 2 (q ^ 4) < p :=
          lt_of_le_of_lt (Finset.le_sup (f := fun r => Nat.log 2 (r ^ 4)) hqs) hlt
        exact not_lt_of_ge (hge_p q (hsub hqs)) hql
      · rintro rfl; simp [cut]; omega
    have hsec_iff : ∀ s ∈ (mersenne p).primeFactors.powerset,
        secondCut s < p ↔ s = ∅ ∨ ∃ q ∈ (mersenne p).primeFactors.filter (fun q => q * q ≤ mersenne p), s = {q} := by
      intro s hs
      have hsub := mem_powerset.mp hs
      have h2_iff : ∀ q ∈ (mersenne p).primeFactors, Nat.log 2 (q ^ 2) < p ↔ q * q ≤ mersenne p := by
        intro q hq
        have hqp : 0 < q ^ 2 := by exact pow_pos (Nat.prime_of_mem_primeFactors hq).pos 2
        have hlt : Nat.log 2 (q ^ 2) < p ↔ q ^ 2 < 2 ^ p :=
          ⟨fun h => Nat.lt_pow_of_log_lt (by decide) h, fun h => Nat.log_lt_of_lt_pow hqp.ne' h⟩
        rw [hlt, sq]
        have hm : mersenne p = 2 ^ p - 1 := rfl
        have hpos : 0 < 2 ^ p := by positivity
        omega
      constructor
      · intro hlt
        unfold secondCut at hlt
        obtain ⟨h1, h2⟩ := max_lt_iff.mp hlt
        have hle1 : s.card ≤ 1 := by
          by_contra hgt
          obtain ⟨q, hqs, r, hrs, hqr⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
          have hpair : min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4)) < p := by
            have := lt_of_le_of_lt
              (Finset.le_sup (f := fun r => if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4))) hrs)
              (lt_of_le_of_lt
                (Finset.le_sup (f := fun q => s.sup fun r => if q = r then 0 else min (Nat.log 2 (q ^ 4)) (Nat.log 2 (r ^ 4))) hqs)
                h2)
            rwa [if_neg hqr] at this
          have := le_min (hge_p q (hsub hqs)) (hge_p r (hsub hrs))
          omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1c
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp h1c
          have hqmem : q ∈ (mersenne p).primeFactors := hsub (mem_singleton_self q)
          have hql : Nat.log 2 (q ^ 2) < p := by simpa using h1
          exact Or.inr ⟨q, mem_filter.mpr ⟨hqmem, (h2_iff q hqmem).mp hql⟩, rfl⟩
      · rintro (rfl | ⟨q, hqf, rfl⟩)
        · simp [secondCut]; omega
        · obtain ⟨hqm, hqle⟩ := mem_filter.mp hqf
          unfold secondCut
          simp only [sup_singleton, ite_true, max_lt_iff]
          exact ⟨(h2_iff q hqm).mpr hqle, by omega⟩
    let sm := (mersenne p).primeFactors.filter fun q => q * q ≤ mersenne p
    have hsum1 : (∑ s ∈ (mersenne p).primeFactors.powerset,
        (-1 : ℤ) ^ s.card * (if cut s < p then 1 else 0)) = 1 := by
      rw [sum_congr rfl fun s hs => by rw [if_congr (hcut_iff s hs) rfl rfl]]
      simp [mem_powerset]
    have hsum2 : (∑ s ∈ (mersenne p).primeFactors.powerset,
        (-1 : ℤ) ^ s.card * (if secondCut s < p then 20 else 0)) = 20 - 20 * (sm.card : ℤ) := by
      have hterm : ∀ s ∈ (mersenne p).primeFactors.powerset,
          (-1 : ℤ) ^ s.card * (if secondCut s < p then 20 else 0) =
            (if s = ∅ then 20 else 0) - ∑ q ∈ sm, if s = {q} then 20 else 0 := by
        intro s hs
        by_cases he : s = ∅
        · subst he
          have hsc : secondCut ∅ < p := (hsec_iff ∅ hs).mpr (Or.inl rfl)
          simp [hsc]
        · by_cases h1 : ∃ q ∈ sm, s = {q}
          · obtain ⟨q, hq, rfl⟩ := h1
            have hsc : secondCut {q} < p := (hsec_iff {q} hs).mpr (Or.inr ⟨q, hq, rfl⟩)
            simp [hsc, hq, Finset.singleton_ne_empty]
          · have hsc : ¬ secondCut s < p := by
              intro h; exact (hsec_iff s hs).mp h |>.elim he h1
            have h0 : (∑ q ∈ sm, if s = {q} then (20 : ℤ) else 0) = 0 :=
              sum_eq_zero fun q hq => if_neg fun h => h1 ⟨q, hq, h⟩
            simp [hsc, he, h0]
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_comm]
      have hA : (∑ s ∈ (mersenne p).primeFactors.powerset, if s = ∅ then (20 : ℤ) else 0) = 20 := by
        simp
      have hB : (∑ q ∈ sm, ∑ s ∈ (mersenne p).primeFactors.powerset, if s = {q} then (20 : ℤ) else 0) =
          20 * (sm.card : ℤ) := by
        have hin : ∀ q ∈ sm,
            (∑ s ∈ (mersenne p).primeFactors.powerset, if s = {q} then (20 : ℤ) else 0) = 20 := by
          intro q hq
          have hqm := (mem_filter.mp hq).1
          simp [mem_powerset, Finset.singleton_subset_iff.mpr hqm]
        rw [sum_congr rfl hin, sum_const, nsmul_eq_mul, mul_comm]
      rw [hA, hB]
    have hsplit_t : (∑ s ∈ (mersenne p).primeFactors.powerset, term p s) =
        (∑ s ∈ (mersenne p).primeFactors.powerset, (-1 : ℤ) ^ s.card * (if cut s < p then 1 else 0)) +
        (∑ s ∈ (mersenne p).primeFactors.powerset, (-1 : ℤ) ^ s.card * (if secondCut s < p then 20 else 0)) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun s _ => by unfold term; ring
    rw [hsplit_t, hsum1, hsum2]
    ring
  · rw [if_neg hcond]
    by_cases hpr : p.Prime
    · have hodd : p % 2 = 1 := hpr.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have hex : ∃ q ∈ (mersenne p).primeFactors, q ^ 4 ≤ mersenne p := by
        by_contra h
        push Not at h
        exact hcond ⟨hpr, hodd, hmp_pos, h⟩
      obtain ⟨q, hqm, hq4⟩ := hex
      have hlt : q ^ 4 < 2 ^ p := by
        have hm : mersenne p = 2 ^ p - 1 := rfl
        have hpos : 0 < 2 ^ p := by positivity
        omega
      have hlog : Nat.log 2 (q ^ 4) < p := Nat.log_lt_of_lt_pow (by
        exact (pow_pos (Nat.prime_of_mem_primeFactors hqm).pos 4).ne') hlt
      exact sum_powerset_eq_zero_of_toggle hqm hlog (by omega)
    · obtain ⟨q, hqm, hlog⟩ := exists_small_pf_of_not_prime hp hpr
      exact sum_powerset_eq_zero_of_toggle hqm hlog (by omega)
