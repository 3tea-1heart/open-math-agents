import OMAReductions.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1

-- Proof Erdos828.erdos_828.variants.lehmer_conjecture.R1.H1.R2.H2.R1.H2.R1.H1
-- For odd squarefree m ≤ 600, ω(m) ≤ 3, so φ(m)/m ≥ 16/35 while p > maxFac m forces c < m/10
-- (or similarly for ω(m) ∈ {1, 2}), giving m + c < 3 * φ(m) ≤ k * φ(m).
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution : OMA.R_Erdos828_erdos_828_variants_lehmer_conjecture_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro m p c k _ h600 hm1 hsf hp hlt hc hmc hk heq
  have hodd : m % 2 = 1 := by
    by_contra! hne
    have h2dvd : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have h2lt : 2 < p := hlt 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, by omega⟩)
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    have h2m1 : 2 ∣ m - 1 := by
      refine ⟨t * c, ?_⟩
      have hp1 : p - 1 = 2 * t := by omega
      rw [hmc, hp1]
      ring
    omega
  have h2not : 2 ∉ m.primeFactors := by
    intro h2
    have h2d := Nat.dvd_of_mem_primeFactors h2
    omega
  have hm_prod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsf
  have htot : m.totient = ∏ q ∈ m.primeFactors, (q - 1) := by
    have h := Nat.totient_eq_prod_factorization (n := m) (by omega)
    rw [h]
    apply Finset.prod_congr rfl
    intro q hq
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hne : m.factorization q ≠ 0 := by
      rw [Finsupp.mem_support_iff] at hq; exact hq
    have hle1 : m.factorization q ≤ 1 := by
      by_contra! h2
      have hsq : q ^ 2 ∣ m :=
        dvd_trans (Nat.pow_dvd_pow q h2) (Nat.ordProj_dvd m q)
      have := hsf q (by simpa [sq] using hsq)
      exact hq_pr.not_isUnit this
    have he1 : m.factorization q = 1 := by omega
    simp [he1]
  have hcard : m.primeFactors.card ≤ 3 := by
    by_contra! h4
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ m.primeFactors.card by omega)
    have hTdvd : (∏ q ∈ T, q) ∣ m :=
      hm_prod ▸ Finset.prod_dvd_prod_of_subset T m.primeFactors id hTsub
    have hTle : ∏ q ∈ T, q ≤ 600 := le_trans (Nat.le_of_dvd (by omega) hTdvd) h600
    have hoddT : ∀ q ∈ T, 3 ≤ q ∧ q % 2 = 1 := by
      intro q hq
      have hqm := hTsub hq
      have hqpr := Nat.prime_of_mem_primeFactors hqm
      have hqd := Nat.dvd_of_mem_primeFactors hqm
      have hne2 : q ≠ 2 := fun h => h2not (h ▸ hqm)
      have hq2 := hqpr.two_le
      refine ⟨by omega, ?_⟩
      by_contra! hqeven
      have : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have : 2 ∣ m := dvd_trans this hqd
      omega
    obtain ⟨a, b, d, e, hab, had, hae, hbd, hbe, hde, rfl⟩ := Finset.card_eq_four.mp hTcard
    have hprod_eq : ∏ q ∈ ({a, b, d, e} : Finset ℕ), q = a * b * d * e := by
      simp [Finset.prod_insert, hab, had, hae, hbd, hbe, hde, mul_assoc]
    rw [hprod_eq] at hTle
    have ha := hoddT a (by simp)
    have hb := hoddT b (by simp)
    have hd := hoddT d (by simp)
    have he := hoddT e (by simp)
    have hstep4 : ∀ x y z w : ℕ, 3 ≤ x → x < y → y < z → z < w →
        x % 2 = 1 → y % 2 = 1 → z % 2 = 1 → w % 2 = 1 → 3 * 5 * 7 * 9 ≤ x * y * z * w := by
      intro x y z w hx hxy hyz hzw hxo hyo hzo hwo
      have hy5 : 5 ≤ y := by omega
      have hz7 : 7 ≤ z := by omega
      have hw9 : 9 ≤ w := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy5) hz7) hw9
    have sort4 : ∃ x y z w : ℕ,
        x * y * z * w = a * b * d * e ∧
        3 ≤ x ∧ x < y ∧ y < z ∧ z < w ∧
        x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 ∧ w % 2 = 1 := by
      let L := ({a, b, d, e} : Finset ℕ).sort (· ≤ ·)
      have hlen : L.length = 4 := by simp [L, Finset.length_sort, hab, had, hae, hbd, hbe, hde]
      have hpw_le : L.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hpw_ne : L.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup _ _)
      have hprodL : L.prod = a * b * d * e := by
        rw [← Multiset.prod_coe, show (↑L : Multiset ℕ) = ({a, b, d, e} : Finset ℕ).val from Finset.sort_eq _ _]
        simpa [Finset.prod] using hprod_eq
      match hL : L with
      | [x, y, z, w] =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hpw_le hpw_ne
        simp only [List.prod_cons, List.prod_nil, mul_one] at hprodL
        have hmem : ∀ u ∈ ([x, y, z, w] : List ℕ), u ∈ ({a, b, d, e} : Finset ℕ) := by
          intro u hu
          exact (Finset.mem_sort _).mp (hL ▸ hu)
        have hx := hoddT x (hmem x (by simp))
        have hy := hoddT y (hmem y (by simp))
        have hz := hoddT z (hmem z (by simp))
        have hw := hoddT w (hmem w (by simp))
        refine ⟨x, y, z, w, by linarith, hx.1, ?_, ?_, ?_, hx.2, hy.2, hz.2, hw.2⟩
        · exact lt_of_le_of_ne (hpw_le.1 y (Or.inl rfl)) (hpw_ne.1 y (Or.inl rfl))
        · exact lt_of_le_of_ne (hpw_le.2.1 z (Or.inl rfl)) (hpw_ne.2.1 z (Or.inl rfl))
        · exact lt_of_le_of_ne (hpw_le.2.2.1 w rfl) (hpw_ne.2.2.1 w rfl)
      | [] => simp at hlen
      | [_] => simp at hlen
      | [_, _] => simp at hlen
      | [_, _, _] => simp at hlen
      | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
    obtain ⟨x, y, z, w, hpeq, hx, hxy, hyz, hzw, hxo, hyo, hzo, hwo⟩ := sort4
    have := hstep4 x y z w hx hxy hyz hzw hxo hyo hzo hwo
    omega
  have hodd_mem : ∀ q ∈ m.primeFactors, 3 ≤ q ∧ q % 2 = 1 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hne2 : q ≠ 2 := fun h => h2not (h ▸ hq)
    have hq2 := hqpr.two_le
    refine ⟨by omega, ?_⟩
    by_contra! hqe
    have : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    have : 2 ∣ m := dvd_trans this hqd
    omega
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by
      have hpos : 0 < m.primeFactors.card :=
        Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm1)
      obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
      have := (hodd_mem q hq).1
      have := hlt q hq
      omega
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hne2
    omega
  have hp_ge_of_mem : ∀ q ∈ m.primeFactors, q + 2 ≤ p := by
    intro q hq
    have hqodd := (hodd_mem q hq).2
    have hqp := hlt q hq
    omega
  have hpos : 0 < m.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr hm1)
  have hcases : m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 ∨ m.primeFactors.card = 3 := by
    omega
  have hbound : m + c < 3 * m.totient := by
    rw [htot]
    rcases hcases with h1 | h2 | h3c
    · obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
      have hSm : a = m := by simpa [ha_eq] using hm_prod
      have hphi_eq : ∏ q ∈ m.primeFactors, (q - 1) = a - 1 := by simp [ha_eq]
      rw [hphi_eq]
      have ha_mem : a ∈ m.primeFactors := by simp [ha_eq]
      have ha3 : 3 ≤ a := (hodd_mem a ha_mem).1
      have hp5 : 5 ≤ p := by have := hp_ge_of_mem a ha_mem; omega
      have hcm : 4 * c < m := by
        have : 4 * c ≤ (p - 1) * c := Nat.mul_le_mul_right c (by omega)
        omega
      omega
    · obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp h2
      have hSm : a * b = m := by simpa [hab_eq, Finset.prod_pair hab] using hm_prod
      have hphi_eq : ∏ q ∈ m.primeFactors, (q - 1) = (a - 1) * (b - 1) := by
        simp [hab_eq, Finset.prod_pair hab]
      rw [hphi_eq]
      have ha_mem : a ∈ m.primeFactors := by simp [hab_eq]
      have hb_mem : b ∈ m.primeFactors := by simp [hab_eq]
      have ha := hodd_mem a ha_mem
      have hb := hodd_mem b hb_mem
      have hp7 : 7 ≤ p := by
        have hpa := hp_ge_of_mem a ha_mem
        have hpb := hp_ge_of_mem b hb_mem
        omega
      have hcm : 6 * c < m := by
        have : 6 * c ≤ (p - 1) * c := Nat.mul_le_mul_right c (by omega)
        omega
      have step2 : ∀ x y : ℕ, 3 ≤ x → 5 ≤ y → 8 * (x * y) ≤ 15 * ((x - 1) * (y - 1)) := by
        intro x y hx hy
        have h1 : 2 * x ≤ 3 * (x - 1) := by omega
        have h2 : 4 * y ≤ 5 * (y - 1) := by omega
        have := Nat.mul_le_mul h1 h2
        linarith
      have hphi : 8 * m ≤ 15 * ((a - 1) * (b - 1)) := by
        rw [← hSm]
        rcases lt_or_gt_of_ne hab with hlt_ab | hgt_ab
        · exact step2 a b ha.1 (by omega)
        · have := step2 b a hb.1 (by omega); linarith
      omega
    · obtain ⟨a, b, d, hab, had, hbd, habd_eq⟩ := Finset.card_eq_three.mp h3c
      have hSm : a * b * d = m := by
        simpa [habd_eq, Finset.prod_insert, hab, had, hbd, mul_assoc] using hm_prod
      have hphi_eq : ∏ q ∈ m.primeFactors, (q - 1) = (a - 1) * (b - 1) * (d - 1) := by
        simp [habd_eq, Finset.prod_insert, hab, had, hbd, mul_assoc]
      rw [hphi_eq]
      have ha_mem : a ∈ m.primeFactors := by simp [habd_eq]
      have hb_mem : b ∈ m.primeFactors := by simp [habd_eq]
      have hd_mem : d ∈ m.primeFactors := by simp [habd_eq]
      have ha := hodd_mem a ha_mem
      have hb := hodd_mem b hb_mem
      have hd := hodd_mem d hd_mem
      have hp9 : 9 ≤ p := by
        have hpa := hp_ge_of_mem a ha_mem
        have hpb := hp_ge_of_mem b hb_mem
        have hpd := hp_ge_of_mem d hd_mem
        omega
      have hcm : 8 * c < m := by
        have : 8 * c ≤ (p - 1) * c := Nat.mul_le_mul_right c (by omega)
        omega
      have step3 : ∀ x y z : ℕ, 3 ≤ x → 5 ≤ y → 7 ≤ z →
          16 * (x * y * z) ≤ 35 * ((x - 1) * (y - 1) * (z - 1)) := by
        intro x y z hx hy hz
        have h1 : 2 * x ≤ 3 * (x - 1) := by omega
        have h2 : 4 * y ≤ 5 * (y - 1) := by omega
        have h3' : 6 * z ≤ 7 * (z - 1) := by omega
        have h12 : 8 * (x * y) ≤ 15 * ((x - 1) * (y - 1)) := by
          have := Nat.mul_le_mul h1 h2; linarith
        have h123 : 48 * (x * y * z) ≤ 105 * ((x - 1) * (y - 1) * (z - 1)) := by
          have := Nat.mul_le_mul h12 h3'; linarith
        omega
      have hphi : 16 * m ≤ 35 * ((a - 1) * (b - 1) * (d - 1)) := by
        rw [← hSm]
        by_cases h1 : a < b
        · by_cases h2 : b < d
          · exact step3 a b d ha.1 (by omega) (by omega)
          · by_cases h3' : a < d
            · have := step3 a d b ha.1 (by omega) (by omega); linarith
            · have := step3 d a b hd.1 (by omega) (by omega); linarith
        · by_cases h2 : a < d
          · have := step3 b a d hb.1 (by omega) (by omega); linarith
          · by_cases h3' : b < d
            · have := step3 b d a hb.1 (by omega) (by omega); linarith
            · have := step3 d b a hd.1 (by omega) (by omega); linarith
      omega
  have : 3 * m.totient ≤ k * m.totient := Nat.mul_le_mul_right _ hk
  omega
