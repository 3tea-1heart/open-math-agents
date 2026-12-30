import OMAReductions.R_oeis_a399821_R1

-- Step oeis-a399821.R1.H2: hypothesis H2 of reduction oeis-a399821.R1
-- Credit: @ebastos

namespace A399821H2Proof

open Finset

private lemma prod_primes_primeFactors (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp_nm ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ S, q ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun q hq => (hS' q hq).ne_zero
    rw [Finset.prod_insert hp_nm, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hS']
    simp

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp_nm ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp_nm]
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq' : q.Prime := hS' q hq
      have hne : p ≠ q := fun h => hp_nm (h ▸ hq)
      exact (Nat.coprime_primes hp hq').mpr hne
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hS'⟩

private lemma eq_prod_primeFactors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hn0 : n ≠ 0 := hn.ne_zero
  have h1 : ∀ p ∈ n.primeFactors, n.factorization p = 1 := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpos : 0 < n.factorization p := hpr.factorization_pos_of_dvd hn0 hdvd
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : p * p ∣ n := by
        have hpow : p ^ 2 ∣ n := (pow_dvd_pow p (by omega : 2 ≤ n.factorization p)).trans (Nat.ordProj_dvd n p)
        simpa [sq] using hpow
      exact hpr.not_isUnit (hn p h2)
    omega
  calc ∏ p ∈ n.primeFactors, p
      = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_congr rfl (fun p hp => by rw [h1 p hp, pow_one])
    _ = n := Nat.prod_factorization_pow_eq_self hn0

private lemma divisors_eq_image_powerset_of_squarefree {n : ℕ} (hn : Squarefree n) :
    n.divisors = n.primeFactors.powerset.image (fun S => ∏ p ∈ S, p) := by
  have hn0 : n ≠ 0 := hn.ne_zero
  ext d
  simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_powerset]
  constructor
  · rintro ⟨hdvd, _⟩
    have hd_sq : Squarefree d := hn.squarefree_of_dvd hdvd
    refine ⟨d.primeFactors, Nat.primeFactors_mono hdvd hn0, eq_prod_primeFactors_of_squarefree hd_sq⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨?_, hn0⟩
    rw [← eq_prod_primeFactors_of_squarefree hn]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hS

private lemma injOn_prod_powerset_primeFactors (n : ℕ) :
    Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) (n.primeFactors.powerset : Set (Finset ℕ)) := by
  intro S1 hS1 S2 hS2 heq
  rw [Finset.mem_coe, Finset.mem_powerset] at hS1 hS2
  dsimp only at heq
  have h1 : (∏ p ∈ S1, p).primeFactors = S1 :=
    prod_primes_primeFactors S1 (fun p hp => Nat.prime_of_mem_primeFactors (hS1 hp))
  have h2 : (∏ p ∈ S2, p).primeFactors = S2 :=
    prod_primes_primeFactors S2 (fun p hp => Nat.prime_of_mem_primeFactors (hS2 hp))
  rw [← h1, ← h2, heq]

private lemma sum_divisors_eq_prod_one_add {n : ℕ} (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, (∏ p ∈ d.primeFactors, f p) = ∏ p ∈ n.primeFactors, (1 + f p) := by
  rw [divisors_eq_image_powerset_of_squarefree hn, Finset.sum_image (injOn_prod_powerset_primeFactors n)]
  have hcongr : ∑ S ∈ n.primeFactors.powerset, (∏ p ∈ (∏ q ∈ S, q).primeFactors, f p) =
      ∑ S ∈ n.primeFactors.powerset, (∏ p ∈ S, f p) := by
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [prod_primes_primeFactors S (fun p hp => Nat.prime_of_mem_primeFactors (hS hp))]
  rw [hcongr, Finset.prod_one_add]

private lemma sum_mu_divisors_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card = if n = 1 then 1 else 0 := by
  have h1 : ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card =
      ∑ d ∈ n.divisors, (∏ _p ∈ d.primeFactors, (-1 : ℝ)) :=
    Finset.sum_congr rfl (fun d _ => (Finset.prod_const (-1 : ℝ)).symm)
  rw [h1, sum_divisors_eq_prod_one_add hn (fun _ => (-1 : ℝ))]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := hn.ne_zero; omega)
    rcases hne with ⟨p, hp⟩
    exact Finset.prod_eq_zero hp (by ring)

private def badResidue (Ω : ℕ → Finset ℕ) (d a : ℕ) : Prop :=
  ∀ p ∈ d.primeFactors, a % p ∈ Ω p

private instance (Ω : ℕ → Finset ℕ) (d a : ℕ) : Decidable (badResidue Ω d a) :=
  inferInstanceAs (Decidable (∀ p ∈ d.primeFactors, a % p ∈ Ω p))

private lemma badResidue_one (Ω : ℕ → Finset ℕ) (a : ℕ) : badResidue Ω 1 a := by
  intro p hp; simp at hp

private lemma badResidue_lcm_iff (Ω : ℕ → Finset ℕ) {d1 d2 a : ℕ} (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    badResidue Ω (Nat.lcm d1 d2) a ↔ badResidue Ω d1 a ∧ badResidue Ω d2 a := by
  have hlcm : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq]
    have hl0 : Nat.lcm d1 d2 ≠ 0 := Nat.lcm_ne_zero h1 h2
    constructor
    · rintro ⟨hp, hdvd, _⟩
      have hmul : p ∣ d1 * d2 := dvd_trans hdvd (Nat.lcm_dvd_mul d1 d2)
      rcases hp.dvd_mul.mp hmul with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, hdvd, _⟩ | ⟨hp, hdvd, _⟩)
      · exact ⟨hp, dvd_trans hdvd (Nat.dvd_lcm_left d1 d2), hl0⟩
      · exact ⟨hp, dvd_trans hdvd (Nat.dvd_lcm_right d1 d2), hl0⟩
  simp only [badResidue, hlcm, Finset.mem_union]
  constructor
  · intro h
    exact ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩
  · rintro ⟨h1', h2'⟩ p (hp | hp)
    · exact h1' p hp
    · exact h2' p hp

private lemma badResidue_mod_iff (Ω : ℕ → Finset ℕ) {m a : ℕ} :
    badResidue Ω m a ↔ badResidue Ω m (a % m) := by
  simp only [badResidue]
  constructor <;> intro h p hp
  · have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    rw [Nat.mod_mod_of_dvd a hdvd]
    exact h p hp
  · have hdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have := h p hp
    rwa [Nat.mod_mod_of_dvd a hdvd] at this

private lemma card_badResidue_range_aux (Ω : ℕ → Finset ℕ) (r : ℕ) :
    ∀ k m : ℕ, Squarefree m →
      (∀ p ∈ m.primeFactors, (∀ x ∈ Ω p, x < p) ∧ (Ω p).card = r) →
      m.primeFactors.card = k →
      ((Finset.range m).filter (badResidue Ω m)).card = r ^ k := by
  intro k
  induction k with
  | zero =>
    intro m hsq _ hk
    have hm1 : m = 1 := by
      by_contra h1
      have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
        have := hsq.ne_zero; omega)
      have := hne.card_pos; omega
    subst hm1
    have hfilt : (Finset.range 1).filter (badResidue Ω 1) = {0} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · intro h; omega
      · rintro rfl; exact ⟨by omega, badResidue_one Ω 0⟩
    rw [hfilt]
    simp
  | succ k ih =>
    intro m hsq hΩ hk
    have hm0 : m ≠ 0 := hsq.ne_zero
    have hne : m.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    rcases hne with ⟨p, hp_mem⟩
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    set m' := m / p
    have hm_eq : p * m' = m := Nat.mul_div_cancel' hpdvd
    have hm'_sq : Squarefree m' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, hm_eq]⟩
    have hm'0 : m' ≠ 0 := hm'_sq.ne_zero
    have hp_not_dvd : ¬ p ∣ m' := by
      intro hd
      have hpp : p * p ∣ m := by
        rcases hd with ⟨c, hc⟩
        exact ⟨c, by rw [← hm_eq, hc]; ring⟩
      exact hp.not_isUnit (hsq p hpp)
    have hcop : Nat.Coprime p m' := hp.coprime_iff_not_dvd.mpr hp_not_dvd
    have hpf_eq : m.primeFactors = insert p m'.primeFactors := by
      rw [← hm_eq, Nat.primeFactors_mul hp.ne_zero hm'0, hp.primeFactors]
      simp
    have hp_nm : p ∉ m'.primeFactors := fun h => hp_not_dvd (Nat.dvd_of_mem_primeFactors h)
    have hm'k : m'.primeFactors.card = k := by
      rw [hpf_eq, Finset.card_insert_of_notMem hp_nm] at hk
      omega
    have hΩ' : ∀ q ∈ m'.primeFactors, (∀ x ∈ Ω q, x < q) ∧ (Ω q).card = r := by
      intro q hq
      exact hΩ q (hpf_eq ▸ Finset.mem_insert_of_mem hq)
    have hih := ih m' hm'_sq hΩ' hm'k
    set Sm := (Finset.range m).filter (badResidue Ω m)
    set Sp := Ω p
    set Sm' := (Finset.range m').filter (badResidue Ω m')
    have hbij : Sm.card = (Sp ×ˢ Sm').card := by
      refine Finset.card_bij (fun x _ => (x % p, x % m')) ?_ ?_ ?_
      · intro x hx
        simp only [Sm, Finset.mem_filter, Finset.mem_range] at hx
        simp only [Sp, Sm', Finset.mem_product, Finset.mem_filter, Finset.mem_range]
        refine ⟨hx.2 p hp_mem, Nat.mod_lt x (Nat.pos_of_ne_zero hm'0), ?_⟩
        intro q hq
        have hqdvd : q ∣ m' := Nat.dvd_of_mem_primeFactors hq
        rw [Nat.mod_mod_of_dvd x hqdvd]
        exact hx.2 q (hpf_eq ▸ Finset.mem_insert_of_mem hq)
      · intro x1 hx1 x2 hx2 heq
        simp only [Sm, Finset.mem_filter, Finset.mem_range] at hx1 hx2
        rcases Prod.mk.inj heq with ⟨hp_eq, hm'_eq⟩
        have hmod : x1 ≡ x2 [MOD p * m'] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hp_eq, hm'_eq⟩
        rw [hm_eq, Nat.ModEq, Nat.mod_eq_of_lt hx1.1, Nat.mod_eq_of_lt hx2.1] at hmod
        exact hmod
      · intro ⟨u, v⟩ huv
        simp only [Sp, Sm', Finset.mem_product, Finset.mem_filter, Finset.mem_range] at huv
        rcases huv with ⟨hu_mem, hv_lt, hv_bad⟩
        have hu_lt : u < p := (hΩ p hp_mem).1 u hu_mem
        let cr := Nat.chineseRemainder hcop u v
        have hcr_lt : cr.val < m := by
          rw [← hm_eq]
          exact Nat.chineseRemainder_lt_mul hcop u v hp.ne_zero hm'0
        have hcr_p : cr.val % p = u := by
          have := cr.property.1
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hu_lt] at this
        have hcr_m' : cr.val % m' = v := by
          have := cr.property.2
          rwa [Nat.ModEq, Nat.mod_eq_of_lt hv_lt] at this
        refine ⟨cr.val, ?_, Prod.ext hcr_p hcr_m'⟩
        simp only [Sm, Finset.mem_filter, Finset.mem_range]
        refine ⟨hcr_lt, ?_⟩
        intro q hq
        rw [hpf_eq, Finset.mem_insert] at hq
        rcases hq with rfl | hqm'
        · rwa [hcr_p]
        · have hqdvd : q ∣ m' := Nat.dvd_of_mem_primeFactors hqm'
          rw [← Nat.mod_mod_of_dvd cr.val hqdvd, hcr_m']
          exact hv_bad q hqm'
    rw [hbij, Finset.card_product, (hΩ p hp_mem).2, hih, pow_succ']

private lemma card_Ioc_mod_bounds (y m u : ℕ) (hm : 0 < m) (hu : u < m) :
    y / m ≤ ((Finset.Ioc y (2 * y)).filter (fun a => a % m = u)).card ∧
    ((Finset.Ioc y (2 * y)).filter (fun a => a % m = u)).card ≤ y / m + 1 := by
  set F := (Finset.Ioc y (2 * y)).filter (fun a => a % m = u)
  constructor
  · by_cases hq0 : y / m = 0
    · rw [hq0]; exact Nat.zero_le _
    · let q0 : ℕ := (y + m - u) / m
      have hq0_lb : y < m * q0 + u := by
        have h1 : y + m - u < m * q0 + m := by
          have hda := Nat.div_add_mod (y + m - u) m
          have hml := Nat.mod_lt (y + m - u) hm
          change m * ((y + m - u) / m) + (y + m - u) % m = y + m - u at hda
          dsimp only [q0]
          omega
        omega
      have hq0_ub : m * q0 + u ≤ y + m := by
        have h1 : m * q0 ≤ y + m - u := Nat.mul_div_le (y + m - u) m
        omega
      let φ : ℕ → ℕ := fun j => m * (q0 + j) + u
      have hmaps : ∀ j ∈ Finset.range (y / m), φ j ∈ F := by
        intro j hj
        simp only [Finset.mem_range] at hj
        simp only [F, Finset.mem_filter, Finset.mem_Ioc, φ]
        have h1 : y < m * (q0 + j) + u := by
          have : m * q0 ≤ m * (q0 + j) := Nat.mul_le_mul_left m (Nat.le_add_right q0 j)
          omega
        have h2 : m * (q0 + j) + u ≤ 2 * y := by
          have hjm : m * (j + 1) ≤ m * (y / m) := Nat.mul_le_mul_left m (by omega)
          have hdiv : m * (y / m) ≤ y := Nat.mul_div_le y m
          have : m * (q0 + j) + u = (m * q0 + u) + m * j := by ring
          have : m * (j + 1) = m * j + m := by ring
          omega
        have hmod : (m * (q0 + j) + u) % m = u := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
        exact ⟨⟨h1, h2⟩, hmod⟩
      have hinj : Set.InjOn φ (Finset.range (y / m)) := by
        intro j1 _ j2 _ h
        dsimp only [φ] at h
        have hmul : m * (q0 + j1) = m * (q0 + j2) := by omega
        have := Nat.eq_of_mul_eq_mul_left hm hmul
        omega
      calc y / m = (Finset.range (y / m)).card := (Finset.card_range _).symm
        _ = ((Finset.range (y / m)).image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ F.card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
            exact hmaps j hj)
  · by_cases hne : F.Nonempty
    · set a0 := F.min' hne
      have ha0_mem : a0 ∈ F := Finset.min'_mem F hne
      have ha0_le : ∀ a ∈ F, a0 ≤ a := fun a ha => Finset.min'_le F a ha
      simp only [F, Finset.mem_filter, Finset.mem_Ioc] at ha0_mem
      have hcard_le : F.card ≤ (Finset.range (y / m + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun a => (a - a0) / m) ?_ ?_
        · intro a ha
          rw [Finset.mem_coe] at ha ⊢
          have hle := ha0_le a ha
          simp only [F, Finset.mem_filter, Finset.mem_Ioc] at ha
          simp only [Finset.mem_range]
          have hdiff_lt : a - a0 < y := by omega
          have hq_le : (a - a0) / m ≤ y / m := Nat.div_le_div_right (by omega)
          omega
        · intro a1 ha1 a2 ha2 heq
          rw [Finset.mem_coe] at ha1 ha2
          dsimp only at heq
          have hle1 := ha0_le a1 ha1
          have hle2 := ha0_le a2 ha2
          simp only [F, Finset.mem_filter, Finset.mem_Ioc] at ha1 ha2
          have hd1 : m ∣ a1 - a0 := by
            have := Nat.div_add_mod a1 m
            have := Nat.div_add_mod a0 m
            refine ⟨a1 / m - a0 / m, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hd2 : m ∣ a2 - a0 := by
            have := Nat.div_add_mod a2 m
            have := Nat.div_add_mod a0 m
            refine ⟨a2 / m - a0 / m, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have h1 : m * ((a1 - a0) / m) = a1 - a0 := Nat.mul_div_cancel' hd1
          have h2 : m * ((a2 - a0) / m) = a2 - a0 := Nat.mul_div_cancel' hd2
          have hsub : a1 - a0 = a2 - a0 := by rw [← h1, ← h2, heq]
          omega
      simpa using hcard_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

private lemma card_Ioc_badResidue_approx (Ω : ℕ → Finset ℕ) (y r m : ℕ)
    (hsq : Squarefree m)
    (hΩ : ∀ p ∈ m.primeFactors, (∀ x ∈ Ω p, x < p) ∧ (Ω p).card = r) :
    |(((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card : ℝ) -
      (y : ℝ) * ((r : ℝ) ^ m.primeFactors.card / (m : ℝ))| ≤
      (r : ℝ) ^ m.primeFactors.card := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero hsq.ne_zero
  set Rm := (Finset.range m).filter (badResidue Ω m)
  have hRm_card : Rm.card = r ^ m.primeFactors.card :=
    card_badResidue_range_aux Ω r m.primeFactors.card m hsq hΩ rfl
  have hmaps : ∀ a ∈ (Finset.Ioc y (2 * y)).filter (badResidue Ω m), a % m ∈ Rm := by
    intro a ha
    simp only [Finset.mem_filter] at ha
    simp only [Rm, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt a hm0, (badResidue_mod_iff Ω).mp ha.2⟩
  have hpart : ((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card =
      ∑ u ∈ Rm, ((Finset.Ioc y (2 * y)).filter (fun a => a % m = u)).card := by
    have h1 : ((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card =
        ∑ _a ∈ (Finset.Ioc y (2 * y)).filter (badResidue Ω m), 1 := by simp
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro u hu
    simp only [Rm, Finset.mem_filter, Finset.mem_range] at hu
    have hfilt : ((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).filter (fun a => a % m = u) =
        (Finset.Ioc y (2 * y)).filter (fun a => a % m = u) := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨ha, _⟩, hmod⟩; exact ⟨ha, hmod⟩
      · rintro ⟨ha, hmod⟩
        exact ⟨⟨ha, (badResidue_mod_iff Ω).mpr (hmod.symm ▸ hu.2)⟩, hmod⟩
    rw [hfilt]
    simp
  have hlb_nat : Rm.card * (y / m) ≤ ((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card := by
    rw [hpart]
    calc Rm.card * (y / m) = ∑ _u ∈ Rm, (y / m) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ Rm, ((Finset.Ioc y (2 * y)).filter (fun a => a % m = u)).card := by
        apply Finset.sum_le_sum
        intro u hu
        simp only [Rm, Finset.mem_filter, Finset.mem_range] at hu
        exact (card_Ioc_mod_bounds y m u hm0 hu.1).1
  have hub_nat : ((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card ≤ Rm.card * (y / m + 1) := by
    rw [hpart]
    calc ∑ u ∈ Rm, ((Finset.Ioc y (2 * y)).filter (fun a => a % m = u)).card
        ≤ ∑ _u ∈ Rm, (y / m + 1) := by
          apply Finset.sum_le_sum
          intro u hu
          simp only [Rm, Finset.mem_filter, Finset.mem_range] at hu
          exact (card_Ioc_mod_bounds y m u hm0 hu.1).2
      _ = Rm.card * (y / m + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hdiv_le : ((y / m : ℕ) : ℝ) ≤ (y : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast Nat.div_mul_le_self y m
  have hdiv_ge : (y : ℝ) / (m : ℝ) - 1 ≤ ((y / m : ℕ) : ℝ) := by
    have h1 : y < m * (y / m) + m := by
      have := Nat.div_add_mod y m
      have := Nat.mod_lt y hm0
      omega
    have h1R : (y : ℝ) ≤ (m : ℝ) * ((y / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast h1.le
    rw [sub_le_iff_le_add, div_le_iff₀ hmR]
    nlinarith
  have hRmR : (Rm.card : ℝ) = (r : ℝ) ^ m.primeFactors.card := by exact_mod_cast hRm_card
  have hlbR : (Rm.card : ℝ) * ((y / m : ℕ) : ℝ) ≤
      (((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card : ℝ) := by exact_mod_cast hlb_nat
  have hubR : (((Finset.Ioc y (2 * y)).filter (badResidue Ω m)).card : ℝ) ≤
      (Rm.card : ℝ) * (((y / m : ℕ) : ℝ) + 1) := by exact_mod_cast hub_nat
  have hR_nn : (0 : ℝ) ≤ (Rm.card : ℝ) := by positivity
  rw [abs_le]
  constructor
  · have : (Rm.card : ℝ) * ((y : ℝ) / (m : ℝ) - 1) ≤ (Rm.card : ℝ) * ((y / m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge hR_nn
    rw [hRmR] at this hlbR
    have heq : (y : ℝ) * ((r : ℝ) ^ m.primeFactors.card / (m : ℝ)) =
        (r : ℝ) ^ m.primeFactors.card * ((y : ℝ) / (m : ℝ)) := by ring
    linarith
  · have : (Rm.card : ℝ) * (((y / m : ℕ) : ℝ) + 1) ≤ (Rm.card : ℝ) * ((y : ℝ) / (m : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hR_nn
    rw [hRmR] at this hubR
    have heq : (y : ℝ) * ((r : ℝ) ^ m.primeFactors.card / (m : ℝ)) =
        (r : ℝ) ^ m.primeFactors.card * ((y : ℝ) / (m : ℝ)) := by ring
    linarith

private noncomputable def selbergRho (r d : ℕ) : ℝ :=
  (r : ℝ) ^ d.primeFactors.card / (d : ℝ)

private noncomputable def selbergH (r d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, (r : ℝ) / ((p : ℝ) - (r : ℝ))

private noncomputable def selbergMu (d : ℕ) : ℝ :=
  (-1 : ℝ) ^ d.primeFactors.card

private lemma selbergH_pos (r d : ℕ) (hr : 1 ≤ r)
    (hgt : ∀ p ∈ d.primeFactors, r < p) : 0 < selbergH r d := by
  dsimp only [selbergH]
  apply Finset.prod_pos
  intro p hp
  have hpr : (r : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  exact div_pos hrpos (by linarith)

private lemma selbergH_mul_coprime (r d1 d2 : ℕ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (hcop : Nat.Coprime d1 d2) :
    selbergH r (d1 * d2) = selbergH r d1 * selbergH r d2 := by
  dsimp only [selbergH]
  rw [Nat.primeFactors_mul h1 h2, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpdvd : p ∣ Nat.gcd d1 d2 :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
  rw [hcop.gcd_eq_one] at hpdvd
  exact (Nat.prime_of_mem_primeFactors hp1).not_dvd_one hpdvd

private lemma selbergMu_mul_coprime (d1 d2 : ℕ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (hcop : Nat.Coprime d1 d2) :
    selbergMu (d1 * d2) = selbergMu d1 * selbergMu d2 := by
  dsimp only [selbergMu]
  rw [Nat.primeFactors_mul h1 h2, Finset.card_union_of_disjoint, pow_add]
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  have hpdvd : p ∣ Nat.gcd d1 d2 :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
  rw [hcop.gcd_eq_one] at hpdvd
  exact (Nat.prime_of_mem_primeFactors hp1).not_dvd_one hpdvd

private lemma selbergRho_lcm (r d1 d2 : ℕ) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) :
    selbergRho r (Nat.lcm d1 d2) * selbergRho r (Nat.gcd d1 d2) =
      selbergRho r d1 * selbergRho r d2 := by
  dsimp only [selbergRho]
  have hg0 : Nat.gcd d1 d2 ≠ 0 := Nat.gcd_ne_zero_left h1
  have hl0 : Nat.lcm d1 d2 ≠ 0 := Nat.lcm_ne_zero h1 h2
  have hmul : (Nat.lcm d1 d2 : ℝ) * (Nat.gcd d1 d2 : ℝ) = (d1 : ℝ) * (d2 : ℝ) := by
    exact_mod_cast (by rw [mul_comm]; exact Nat.gcd_mul_lcm d1 d2)
  have hpf_union : (Nat.lcm d1 d2).primeFactors = d1.primeFactors ∪ d2.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      rcases hp.dvd_mul.mp (dvd_trans hdvd (Nat.lcm_dvd_mul d1 d2)) with h | h
      · exact Or.inl ⟨hp, h, h1⟩
      · exact Or.inr ⟨hp, h, h2⟩
    · rintro (⟨hp, hdvd, _⟩ | ⟨hp, hdvd, _⟩)
      · exact ⟨hp, dvd_trans hdvd (Nat.dvd_lcm_left d1 d2), hl0⟩
      · exact ⟨hp, dvd_trans hdvd (Nat.dvd_lcm_right d1 d2), hl0⟩
  have hpf_inter : (Nat.gcd d1 d2).primeFactors = d1.primeFactors ∩ d2.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, ne_eq]
    constructor
    · rintro ⟨hp, hdvd, _⟩
      exact ⟨⟨hp, dvd_trans hdvd (Nat.gcd_dvd_left d1 d2), h1⟩,
        ⟨hp, dvd_trans hdvd (Nat.gcd_dvd_right d1 d2), h2⟩⟩
    · rintro ⟨⟨hp, hd1, _⟩, ⟨_, hd2, _⟩⟩
      exact ⟨hp, Nat.dvd_gcd hd1 hd2, hg0⟩
  have hcard : (Nat.lcm d1 d2).primeFactors.card + (Nat.gcd d1 d2).primeFactors.card =
      d1.primeFactors.card + d2.primeFactors.card := by
    rw [hpf_union, hpf_inter]
    exact Finset.card_union_add_card_inter d1.primeFactors d2.primeFactors
  have h1R : (d1 : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2R : (d2 : ℝ) ≠ 0 := by exact_mod_cast h2
  have hgR : (Nat.gcd d1 d2 : ℝ) ≠ 0 := by exact_mod_cast hg0
  have hlR : (Nat.lcm d1 d2 : ℝ) ≠ 0 := by exact_mod_cast hl0
  rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hcard, hmul]

private lemma inv_selbergRho_eq_sum_inv_selbergH (r g : ℕ) (hr : 1 ≤ r)
    (hsq : Squarefree g) :
    (selbergRho r g)⁻¹ = ∑ e ∈ g.divisors, (selbergH r e)⁻¹ := by
  have hg_eq : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, eq_prod_primeFactors_of_squarefree hsq]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hLHS : (selbergRho r g)⁻¹ = ∏ p ∈ g.primeFactors, (1 + ((p : ℝ) - (r : ℝ)) / (r : ℝ)) := by
    dsimp only [selbergRho]
    rw [inv_div, hg_eq, ← Finset.prod_const, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    field_simp [hrpos.ne']
    ring
  rw [hLHS, ← sum_divisors_eq_prod_one_add hsq]
  apply Finset.sum_congr rfl
  intro e he
  dsimp only [selbergH]
  rw [← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [inv_div]

private lemma selbergH_div_rho_eq_sum_divisors (r d : ℕ) (hr : 1 ≤ r)
    (hsq : Squarefree d) (hgt : ∀ p ∈ d.primeFactors, r < p) :
    selbergH r d / selbergRho r d = ∑ c ∈ d.divisors, selbergH r c := by
  have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, eq_prod_primeFactors_of_squarefree hsq]
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hLHS : selbergH r d / selbergRho r d =
      ∏ p ∈ d.primeFactors, (1 + (r : ℝ) / ((p : ℝ) - (r : ℝ))) := by
    dsimp only [selbergH, selbergRho]
    rw [div_div_eq_mul_div, hd_eq, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hpr : (r : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
    have hsub : (p : ℝ) - (r : ℝ) ≠ 0 := by linarith
    field_simp [hrpos.ne', hsub]
    ring
  rw [hLHS, ← sum_divisors_eq_prod_one_add hsq]
  rfl

private noncomputable def selbergLam (r : ℕ) (D : Finset ℕ) (G : ℝ) (d : ℕ) : ℝ :=
  (selbergMu d / G) * (selbergH r d / selbergRho r d) *
    ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r (m / d)

private lemma selbergLam_one (r : ℕ) (D : Finset ℕ) (G : ℝ) (hG : G ≠ 0)
    (hG_eq : G = ∑ m ∈ D, selbergH r m) :
    selbergLam r D G 1 = 1 := by
  have hH1 : selbergH r 1 = 1 := by simp [selbergH]
  dsimp only [selbergLam, selbergMu, selbergRho]
  simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.cast_one,
    div_one, one_dvd, Finset.filter_true, Nat.div_one, hH1]
  rw [← hG_eq]
  field_simp [hG]

private lemma selbergLam_mul_rho (r : ℕ) (D : Finset ℕ) (G : ℝ) (d : ℕ)
    (hr : 1 ≤ r) (hsq : ∀ m ∈ D, Squarefree m) (hd : d ∈ D) :
    selbergLam r D G d * selbergRho r d =
      (selbergMu d / G) * ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r m := by
  have hd_sq : Squarefree d := hsq d hd
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hrho_ne : selbergRho r d ≠ 0 := by
    dsimp only [selbergRho]
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
    positivity
  dsimp only [selbergLam]
  calc (selbergMu d / G) * (selbergH r d / selbergRho r d) *
        (∑ m ∈ D.filter (fun m => d ∣ m), selbergH r (m / d)) * selbergRho r d
      = (selbergMu d / G) * (selbergH r d *
          ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r (m / d)) := by
        field_simp [hrho_ne]
    _ = (selbergMu d / G) * ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r d * selbergH r (m / d) := by
        rw [Finset.mul_sum]
    _ = (selbergMu d / G) * ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r m := by
        congr 1
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_filter] at hm
        have hm_sq : Squarefree m := hsq m hm.1
        have hmd_eq : d * (m / d) = m := Nat.mul_div_cancel' hm.2
        have hq0 : m / d ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hmd_eq; exact hm_sq.ne_zero hmd_eq.symm
        have hcop : Nat.Coprime d (m / d) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
          have hpd : p ∣ d := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
          have hpq : p ∣ m / d := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
          have hpp : p * p ∣ m := by rw [← hmd_eq]; exact mul_dvd_mul hpd hpq
          exact hp.not_isUnit (hm_sq p hpp)
        rw [← selbergH_mul_coprime r d (m / d) hd0 hq0 hcop, hmd_eq]

private lemma selbergLam_abs_le_one (r z Pprod : ℕ) (hr : 1 ≤ r)
    (hPprod_sq : Squarefree Pprod)
    (hPprod_gt : ∀ p ∈ Pprod.primeFactors, r < p)
    (d : ℕ) (hd : d ∈ Pprod.divisors.filter (· ≤ z)) :
    let D := Pprod.divisors.filter (· ≤ z)
    let G := ∑ m ∈ D, selbergH r m
    |selbergLam r D G d| ≤ 1 := by
  intro D G
  have hD_sq : ∀ m ∈ D, Squarefree m := fun m hm =>
    hPprod_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
  have hD_gt : ∀ m ∈ D, ∀ p ∈ m.primeFactors, r < p := fun m hm p hp =>
    hPprod_gt p (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
      hPprod_sq.ne_zero hp)
  have hd_sq : Squarefree d := hD_sq d hd
  have hd0 : d ≠ 0 := hd_sq.ne_zero
  have hd_gt : ∀ p ∈ d.primeFactors, r < p := hD_gt d hd
  have hH_pos : ∀ m ∈ D, 0 < selbergH r m := fun m hm => selbergH_pos r m hr (hD_gt m hm)
  have hG_pos : 0 < G := by
    have h1 : selbergH r d ≤ G :=
      Finset.single_le_sum (fun m hm => (hH_pos m hm).le) hd
    linarith [hH_pos d hd]
  have hmu_abs : |selbergMu d| = 1 := by
    dsimp only [selbergMu]
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum_div : selbergH r d / selbergRho r d = ∑ c ∈ d.divisors, selbergH r c :=
    selbergH_div_rho_eq_sum_divisors r d hr hd_sq hd_gt
  have hsum1_nn : 0 ≤ ∑ c ∈ d.divisors, selbergH r c := by
    apply Finset.sum_nonneg
    intro c hc
    have hcdvd : c ∣ d := (Nat.mem_divisors.mp hc).1
    exact (selbergH_pos r c hr (fun p hp => hd_gt p (Nat.primeFactors_mono hcdvd hd0 hp))).le
  have hsum2_nn : 0 ≤ ∑ m ∈ D.filter (fun m => d ∣ m), selbergH r (m / d) := by
    apply Finset.sum_nonneg
    intro m hm
    simp only [Finset.mem_filter] at hm
    have hqdvd : m / d ∣ m := ⟨d, by rw [mul_comm]; exact (Nat.mul_div_cancel' hm.2).symm⟩
    exact (selbergH_pos r (m / d) hr (fun p hp =>
      hD_gt m hm.1 p (Nat.primeFactors_mono hqdvd (hD_sq m hm.1).ne_zero hp))).le
  have habs : |selbergLam r D G d| =
      (1 / G) * ((∑ c ∈ d.divisors, selbergH r c) *
        (∑ m ∈ D.filter (fun m => d ∣ m), selbergH r (m / d))) := by
    dsimp only [selbergLam]
    rw [hsum_div, abs_mul, abs_mul, abs_div, hmu_abs, abs_of_pos hG_pos,
      abs_of_nonneg hsum1_nn, abs_of_nonneg hsum2_nn, mul_assoc]
  rw [habs]
  set S2 := D.filter (fun m => d ∣ m)
  let φ : ℕ × ℕ → ℕ := fun cm => cm.1 * (cm.2 / d)
  have hmaps : ∀ cm ∈ d.divisors ×ˢ S2, φ cm ∈ D := by
    intro ⟨c, m⟩ hcm
    simp only [Finset.mem_product, Nat.mem_divisors, S2, D, Finset.mem_filter] at hcm
    rcases hcm with ⟨⟨hcdvd, _⟩, ⟨⟨hmdvd, hP0⟩, hm_le⟩, hdm⟩
    have hcle : c ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hcdvd
    have hmd_eq : d * (m / d) = m := Nat.mul_div_cancel' hdm
    have hmul_dvd : c * (m / d) ∣ m := by
      conv_rhs => rw [← hmd_eq]
      exact mul_dvd_mul_right hcdvd (m / d)
    have hmul_le : c * (m / d) ≤ m := by
      calc c * (m / d) ≤ d * (m / d) := Nat.mul_le_mul_right (m / d) hcle
        _ = m := hmd_eq
    simp only [D, φ, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨dvd_trans hmul_dvd hmdvd, hP0⟩, le_trans hmul_le hm_le⟩
  have hcop_cm : ∀ cm ∈ d.divisors ×ˢ S2, Nat.Coprime cm.1 (cm.2 / d) := by
    intro ⟨c, m⟩ hcm
    simp only [Finset.mem_product, Nat.mem_divisors, S2, Finset.mem_filter] at hcm
    rcases hcm with ⟨⟨hcdvd, _⟩, hmD, hdm⟩
    have hm_sq : Squarefree m := hD_sq m hmD
    have hmd_eq : d * (m / d) = m := Nat.mul_div_cancel' hdm
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : p ∣ c := dvd_trans hpdvd (Nat.gcd_dvd_left _ _)
    have hpd : p ∣ d := dvd_trans hpc hcdvd
    have hpq : p ∣ m / d := dvd_trans hpdvd (Nat.gcd_dvd_right _ _)
    exact hp.not_isUnit (hm_sq p (by rw [← hmd_eq]; exact mul_dvd_mul hpd hpq))
  have hinj : Set.InjOn φ ((d.divisors ×ˢ S2 : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro ⟨c1, m1⟩ h1 ⟨c2, m2⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    simp only [φ] at heq
    have hcop_dm : ∀ m ∈ S2, Nat.Coprime d (m / d) := by
      intro m hm
      simp only [S2, Finset.mem_filter] at hm
      have hm_sq : Squarefree m := hD_sq m hm.1
      have hmd_eq : d * (m / d) = m := Nat.mul_div_cancel' hm.2
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      exact hp.not_isUnit (hm_sq p (by
        rw [← hmd_eq]
        exact mul_dvd_mul (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
          (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))))
    simp only [Finset.mem_product, Nat.mem_divisors, S2, Finset.mem_filter] at h1 h2
    have hcop1 : Nat.Coprime d (m1 / d) := hcop_dm m1 (Finset.mem_filter.mpr h1.2)
    have hcop2 : Nat.Coprime d (m2 / d) := hcop_dm m2 (Finset.mem_filter.mpr h2.2)
    have hgcd1 : Nat.gcd (c1 * (m1 / d)) d = c1 := by
      apply Nat.dvd_antisymm
      · have hg_cop : Nat.Coprime (Nat.gcd (c1 * (m1 / d)) d) (m1 / d) :=
          hcop1.coprime_dvd_left (Nat.gcd_dvd_right _ _)
        exact hg_cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
      · exact Nat.dvd_gcd (dvd_mul_right c1 _) h1.1.1
    have hgcd2 : Nat.gcd (c2 * (m2 / d)) d = c2 := by
      apply Nat.dvd_antisymm
      · have hg_cop : Nat.Coprime (Nat.gcd (c2 * (m2 / d)) d) (m2 / d) :=
          hcop2.coprime_dvd_left (Nat.gcd_dvd_right _ _)
        exact hg_cop.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
      · exact Nat.dvd_gcd (dvd_mul_right c2 _) h2.1.1
    have hc_eq : c1 = c2 := by rw [← hgcd1, heq, hgcd2]
    subst hc_eq
    have hc1_pos : 0 < c1 := Nat.pos_of_dvd_of_pos h1.1.1 (Nat.pos_of_ne_zero hd0)
    have hq_eq : m1 / d = m2 / d := Nat.eq_of_mul_eq_mul_left hc1_pos heq
    have hm_eq : m1 = m2 := by
      rw [← Nat.mul_div_cancel' h1.2.2, ← Nat.mul_div_cancel' h2.2.2, hq_eq]
    subst hm_eq
    rfl
  have hprod_le : (∑ c ∈ d.divisors, selbergH r c) * (∑ m ∈ S2, selbergH r (m / d)) ≤ G := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    calc ∑ cm ∈ d.divisors ×ˢ S2, selbergH r cm.1 * selbergH r (cm.2 / d)
        = ∑ cm ∈ d.divisors ×ˢ S2, selbergH r (φ cm) := by
          apply Finset.sum_congr rfl
          intro ⟨c, m⟩ hcm
          have hcop := hcop_cm (c, m) hcm
          simp only [Finset.mem_product, Nat.mem_divisors, S2, Finset.mem_filter] at hcm
          have hc0 : c ≠ 0 := (Nat.pos_of_dvd_of_pos hcm.1.1 (Nat.pos_of_ne_zero hd0)).ne'
          have hq0 : m / d ≠ 0 := by
            intro h0
            have hmd := Nat.mul_div_cancel' hcm.2.2
            rw [h0, mul_zero] at hmd
            exact (hD_sq m hcm.2.1).ne_zero hmd.symm
          exact (selbergH_mul_coprime r c (m / d) hc0 hq0 hcop).symm
      _ = ∑ n ∈ (d.divisors ×ˢ S2).image φ, selbergH r n := (Finset.sum_image hinj).symm
      _ ≤ ∑ n ∈ D, selbergH r n := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro n hn
            rcases Finset.mem_image.mp hn with ⟨cm, hcm, rfl⟩
            exact hmaps cm hcm
          · intro n hn _
            exact (hH_pos n hn).le
  have : (1 / G) * ((∑ c ∈ d.divisors, selbergH r c) * (∑ m ∈ S2, selbergH r (m / d))) ≤
      (1 / G) * G :=
    mul_le_mul_of_nonneg_left hprod_le (by positivity)
  rw [one_div_mul_cancel hG_pos.ne'] at this
  exact this

private lemma selberg_linear_sum (r z Pprod : ℕ) (hr : 1 ≤ r)
    (hPprod_sq : Squarefree Pprod)
    (e : ℕ) (he : e ∈ Pprod.divisors.filter (· ≤ z)) :
    let D := Pprod.divisors.filter (· ≤ z)
    let G := ∑ m ∈ D, selbergH r m
    ∑ d ∈ D.filter (fun d => e ∣ d), selbergLam r D G d * selbergRho r d =
      selbergMu e * selbergH r e / G := by
  intro D G
  have hD_sq : ∀ m ∈ D, Squarefree m := fun m hm =>
    hPprod_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
  have hstep1 : ∑ d ∈ D.filter (fun d => e ∣ d), selbergLam r D G d * selbergRho r d =
      (1 / G) * ∑ d ∈ D.filter (fun d => e ∣ d),
        ∑ m ∈ D.filter (fun m => d ∣ m), selbergMu d * selbergH r m := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    rw [selbergLam_mul_rho r D G d hr hD_sq hdD, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hstep1]
  have hswap : ∑ d ∈ D.filter (fun d => e ∣ d),
      ∑ m ∈ D.filter (fun m => d ∣ m), selbergMu d * selbergH r m =
      ∑ m ∈ D.filter (fun m => e ∣ m),
        selbergH r m * ∑ c ∈ (m / e).divisors, selbergMu (e * c) := by
    have hL : ∑ d ∈ D.filter (fun d => e ∣ d),
        ∑ m ∈ D.filter (fun m => d ∣ m), selbergMu d * selbergH r m =
        ∑ d ∈ D, ∑ m ∈ D, if e ∣ d ∧ d ∣ m then selbergMu d * selbergH r m else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      split_ifs with hed
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro m _
        simp [hed]
      · simp [hed]
    have hR : ∑ m ∈ D, ∑ d ∈ D, (if e ∣ d ∧ d ∣ m then selbergMu d * selbergH r m else 0) =
        ∑ m ∈ D.filter (fun m => e ∣ m),
          selbergH r m * ∑ c ∈ (m / e).divisors, selbergMu (e * c) := by
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro m hmD
      by_cases hem : e ∣ m
      · rw [if_pos hem]
        have hm_sq : Squarefree m := hD_sq m hmD
        have hm0 : m ≠ 0 := hm_sq.ne_zero
        have hm_le : m ≤ z := (Finset.mem_filter.mp hmD).2
        have hm_dvdP : m ∣ Pprod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hmD).1).1
        have hfilt_eq : D.filter (fun d => e ∣ d ∧ d ∣ m) =
            (m / e).divisors.image (fun c => e * c) := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors, D]
          constructor
          · rintro ⟨_, ⟨⟨c, rfl⟩, hdm⟩⟩
            have hq0 : m / e ≠ 0 := by
              intro h0
              have := Nat.mul_div_cancel' hem
              rw [h0, mul_zero] at this
              exact hm0 this.symm
            have hcdvd : c ∣ m / e := by
              rcases hdm with ⟨k, hk⟩
              have he_pos : 0 < e := Nat.pos_of_ne_zero (hD_sq e he).ne_zero
              refine ⟨k, ?_⟩
              apply Nat.eq_of_mul_eq_mul_left he_pos
              rw [Nat.mul_div_cancel' hem, ← mul_assoc, hk]
            exact ⟨c, ⟨hcdvd, hq0⟩, rfl⟩
          · rintro ⟨c, ⟨hcdvd, _⟩, rfl⟩
            have hdm : e * c ∣ m := by
              rw [← Nat.mul_div_cancel' hem]
              exact mul_dvd_mul_left e hcdvd
            have hd_le : e * c ≤ z := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdm) hm_le
            exact ⟨⟨⟨dvd_trans hdm hm_dvdP, hPprod_sq.ne_zero⟩, hd_le⟩, ⟨dvd_mul_right e c, hdm⟩⟩
        rw [← Finset.sum_filter, hfilt_eq, Finset.sum_image (fun c1 _ c2 _ h =>
          Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (hD_sq e he).ne_zero) h), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        ring
      · rw [if_neg hem]
        apply Finset.sum_eq_zero
        intro d _
        rw [if_neg (fun h => hem (dvd_trans h.1 h.2))]
    rw [hL, Finset.sum_comm, hR]
  rw [hswap]
  have hcollapse : ∑ m ∈ D.filter (fun m => e ∣ m),
      selbergH r m * ∑ c ∈ (m / e).divisors, selbergMu (e * c) =
      selbergMu e * selbergH r e := by
    have hterm : ∀ m ∈ D.filter (fun m => e ∣ m),
        selbergH r m * ∑ c ∈ (m / e).divisors, selbergMu (e * c) =
        if m = e then selbergMu e * selbergH r e else 0 := by
      intro m hm
      simp only [Finset.mem_filter] at hm
      have hm_sq : Squarefree m := hD_sq m hm.1
      have he0 : e ≠ 0 := (hD_sq e he).ne_zero
      have hme_eq : e * (m / e) = m := Nat.mul_div_cancel' hm.2
      have hq_sq : Squarefree (m / e) := hm_sq.squarefree_of_dvd ⟨e, by rw [mul_comm, hme_eq]⟩
      have hcop_eq : Nat.Coprime e (m / e) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
        exact hp.not_isUnit (hm_sq p (by
          rw [← hme_eq]
          exact mul_dvd_mul (dvd_trans hpdvd (Nat.gcd_dvd_left _ _))
            (dvd_trans hpdvd (Nat.gcd_dvd_right _ _))))
      have hsum_c : ∑ c ∈ (m / e).divisors, selbergMu (e * c) =
          selbergMu e * ∑ c ∈ (m / e).divisors, (-1 : ℝ) ^ c.primeFactors.card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c hc
        have hcdvd : c ∣ m / e := (Nat.mem_divisors.mp hc).1
        have hc0 : c ≠ 0 := (Nat.pos_of_dvd_of_pos hcdvd (Nat.pos_of_ne_zero hq_sq.ne_zero)).ne'
        have hcop_ec : Nat.Coprime e c := hcop_eq.coprime_dvd_right hcdvd
        exact selbergMu_mul_coprime e c he0 hc0 hcop_ec
      rw [hsum_c, sum_mu_divisors_of_squarefree hq_sq]
      by_cases hme : m = e
      · subst hme
        rw [Nat.div_self (Nat.pos_of_ne_zero he0), if_pos rfl, if_pos rfl]
        ring
      · have hq_ne1 : m / e ≠ 1 := by
          intro h1; rw [h1, mul_one] at hme_eq; exact hme hme_eq.symm
        rw [if_neg hq_ne1, if_neg hme]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have he_mem : e ∈ D.filter (fun m => e ∣ m) := Finset.mem_filter.mpr ⟨he, dvd_refl e⟩
    rw [if_pos he_mem]
  rw [hcollapse]
  ring

private lemma selberg_quad_form (r z Pprod : ℕ) (hr : 1 ≤ r)
    (hPprod_sq : Squarefree Pprod)
    (hPprod_gt : ∀ p ∈ Pprod.primeFactors, r < p) :
    let D := Pprod.divisors.filter (· ≤ z)
    let G := ∑ m ∈ D, selbergH r m
    ∑ d1 ∈ D, ∑ d2 ∈ D,
      selbergLam r D G d1 * selbergLam r D G d2 * selbergRho r (Nat.lcm d1 d2) =
      if D.Nonempty then 1 / G else 0 := by
  intro D G
  have hD_sq : ∀ m ∈ D, Squarefree m := fun m hm =>
    hPprod_sq.squarefree_of_dvd (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
  have hD_gt : ∀ m ∈ D, ∀ p ∈ m.primeFactors, r < p := fun m hm p hp =>
    hPprod_gt p (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1).1
      hPprod_sq.ne_zero hp)
  have hH_pos : ∀ m ∈ D, 0 < selbergH r m := fun m hm => selbergH_pos r m hr (hD_gt m hm)
  by_cases hne : D.Nonempty
  · rw [if_pos hne]
    rcases hne with ⟨d0, hd0⟩
    have hG_pos : 0 < G := by
      have : selbergH r d0 ≤ G := Finset.single_le_sum (fun m hm => (hH_pos m hm).le) hd0
      linarith [hH_pos d0 hd0]
    have hstep1 : ∑ d1 ∈ D, ∑ d2 ∈ D,
        selbergLam r D G d1 * selbergLam r D G d2 * selbergRho r (Nat.lcm d1 d2) =
        ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e ∈ D,
          if e ∣ d1 ∧ e ∣ d2 then
            (selbergH r e)⁻¹ * (selbergLam r D G d1 * selbergRho r d1) *
              (selbergLam r D G d2 * selbergRho r d2)
          else 0 := by
      apply Finset.sum_congr rfl
      intro d1 hd1
      apply Finset.sum_congr rfl
      intro d2 hd2
      have hd1_sq := hD_sq d1 hd1
      have hd2_sq := hD_sq d2 hd2
      have hd1_0 := hd1_sq.ne_zero
      have hd2_0 := hd2_sq.ne_zero
      set g := Nat.gcd d1 d2
      have hg_dvd1 : g ∣ d1 := Nat.gcd_dvd_left d1 d2
      have hg_sq : Squarefree g := hd1_sq.squarefree_of_dvd hg_dvd1
      have hg_gt : ∀ p ∈ g.primeFactors, r < p := fun p hp =>
        hD_gt d1 hd1 p (Nat.primeFactors_mono hg_dvd1 hd1_0 hp)
      have hrho_g_ne : selbergRho r g ≠ 0 := by
        dsimp only [selbergRho]
        have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        have hgpos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hg_sq.ne_zero)
        positivity
      have hlcm_eq : selbergRho r (Nat.lcm d1 d2) =
          (selbergRho r g)⁻¹ * selbergRho r d1 * selbergRho r d2 := by
        have h := selbergRho_lcm r d1 d2 hd1_0 hd2_0
        field_simp [hrho_g_ne]
        linarith
      rw [hlcm_eq, inv_selbergRho_eq_sum_inv_selbergH r g hr hg_sq]
      have hg_div_eq : g.divisors = D.filter (fun e => e ∣ d1 ∧ e ∣ d2) := by
        ext e
        simp only [Nat.mem_divisors, Finset.mem_filter, D]
        have hd1_dvdP : d1 ∣ Pprod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
        have hd1_le : d1 ≤ z := (Finset.mem_filter.mp hd1).2
        constructor
        · rintro ⟨heg, _⟩
          have hed1 : e ∣ d1 := dvd_trans heg (Nat.gcd_dvd_left d1 d2)
          have hed2 : e ∣ d2 := dvd_trans heg (Nat.gcd_dvd_right d1 d2)
          have he_le : e ≤ z := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd1_0) hed1) hd1_le
          exact ⟨⟨⟨dvd_trans hed1 hd1_dvdP, hPprod_sq.ne_zero⟩, he_le⟩, hed1, hed2⟩
        · rintro ⟨_, hed1, hed2⟩
          exact ⟨Nat.dvd_gcd hed1 hed2, hg_sq.ne_zero⟩
      rw [← Finset.sum_filter, ← hg_div_eq]
      calc selbergLam r D G d1 * selbergLam r D G d2 *
            ((∑ e ∈ g.divisors, (selbergH r e)⁻¹) * selbergRho r d1 * selbergRho r d2)
          = (∑ e ∈ g.divisors, (selbergH r e)⁻¹) *
              ((selbergLam r D G d1 * selbergRho r d1) * (selbergLam r D G d2 * selbergRho r d2)) := by
            ring
        _ = ∑ e ∈ g.divisors, (selbergH r e)⁻¹ *
              ((selbergLam r D G d1 * selbergRho r d1) * (selbergLam r D G d2 * selbergRho r d2)) := by
            rw [Finset.sum_mul]
        _ = ∑ e ∈ g.divisors, (selbergH r e)⁻¹ * (selbergLam r D G d1 * selbergRho r d1) *
              (selbergLam r D G d2 * selbergRho r d2) := by
            apply Finset.sum_congr rfl; intro e _; ring
    rw [hstep1]
    have hswap : ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ e ∈ D,
          (if e ∣ d1 ∧ e ∣ d2 then
            (selbergH r e)⁻¹ * (selbergLam r D G d1 * selbergRho r d1) *
              (selbergLam r D G d2 * selbergRho r d2)
          else 0) =
        ∑ e ∈ D, (selbergH r e)⁻¹ *
          (∑ d ∈ D.filter (fun d => e ∣ d), selbergLam r D G d * selbergRho r d) ^ 2 := by
      have h1 : ∀ d1 ∈ D, ∑ d2 ∈ D, ∑ e ∈ D,
          (if e ∣ d1 ∧ e ∣ d2 then
            (selbergH r e)⁻¹ * (selbergLam r D G d1 * selbergRho r d1) *
              (selbergLam r D G d2 * selbergRho r d2)
          else 0) =
          ∑ e ∈ D, ∑ d2 ∈ D,
            (if e ∣ d1 ∧ e ∣ d2 then
              (selbergH r e)⁻¹ * (selbergLam r D G d1 * selbergRho r d1) *
                (selbergLam r D G d2 * selbergRho r d2)
            else 0) := fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d1 _
      split_ifs with hed1
      · rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d2 _
        by_cases hed2 : e ∣ d2
        · simp only [hed1, hed2, and_self, ite_true]; ring
        · simp only [hed1, hed2, and_false, ite_false]
      · apply Finset.sum_eq_zero
        intro d2 _
        simp only [hed1, false_and, ite_false]
    rw [hswap]
    have hfin : ∑ e ∈ D, (selbergH r e)⁻¹ *
        (∑ d ∈ D.filter (fun d => e ∣ d), selbergLam r D G d * selbergRho r d) ^ 2 =
        ∑ e ∈ D, selbergH r e / G ^ 2 := by
      apply Finset.sum_congr rfl
      intro e he
      have hlin := selberg_linear_sum r z Pprod hr hPprod_sq e he
      dsimp only at hlin
      change ∑ d ∈ D.filter (fun d => e ∣ d), selbergLam r D G d * selbergRho r d =
        selbergMu e * selbergH r e / G at hlin
      rw [hlin]
      have hHe_ne : selbergH r e ≠ 0 := (hH_pos e he).ne'
      have hmu_sq : selbergMu e ^ 2 = 1 := by
        dsimp only [selbergMu]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hHe_ne, hG_pos.ne']
      rw [hmu_sq]
    rw [hfin, ← Finset.sum_div]
    change G / G ^ 2 = 1 / G
    field_simp [hG_pos.ne']
  · rw [if_neg hne]
    rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma selberg_upper_bound (y z P0 r : ℕ) (hr : 1 ≤ r) (hP0 : r < P0) (hz : 1 ≤ z)
    (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ (Finset.Ioc P0 z).filter Nat.Prime, (∀ x ∈ Ω p, x < p) ∧ (Ω p).card = r) :
    let P := (Finset.Ioc P0 z).filter Nat.Prime
    let Pprod := ∏ p ∈ P, p
    let D := Pprod.divisors.filter (· ≤ z)
    let G := ∑ d ∈ D, selbergH r d
    (((Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ω p)).card : ℝ) ≤
      (y : ℝ) / G + (z : ℝ) ^ 4 := by
  intro P Pprod D G
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPprod_sq : Squarefree Pprod := squarefree_prod_primes P hP_prime
  have hPprod_ne : Pprod ≠ 0 := hPprod_sq.ne_zero
  have hPprod_pf : Pprod.primeFactors = P := prod_primes_primeFactors P hP_prime
  have hPprod_gt : ∀ p ∈ Pprod.primeFactors, r < p := by
    intro p hp
    rw [hPprod_pf] at hp
    have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    omega
  have h1D : 1 ∈ D := by
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd Pprod, hPprod_ne⟩, hz⟩
  have hD_ne : D.Nonempty := ⟨1, h1D⟩
  have hH_pos : ∀ d ∈ D, 0 < selbergH r d := fun d hd =>
    selbergH_pos r d hr (fun p hp =>
      hPprod_gt p (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1 hPprod_ne hp))
  have hG_pos : 0 < G := by
    have : selbergH r 1 ≤ G := Finset.single_le_sum (fun d hd => (hH_pos d hd).le) h1D
    linarith [hH_pos 1 h1D]
  let lam : ℕ → ℝ := selbergLam r D G
  have hlam1 : lam 1 = 1 := selbergLam_one r D G hG_pos.ne' rfl
  set S := (Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ω p)
  have hS_le_sq : (S.card : ℝ) ≤
      ∑ a ∈ Finset.Ioc y (2 * y), (∑ d ∈ D.filter (fun d => badResidue Ω d a), lam d) ^ 2 := by
    have h1 : (S.card : ℝ) = ∑ _a ∈ S, (1 : ℝ) := by simp
    rw [h1]
    have h2 : ∑ _a ∈ S, (1 : ℝ) =
        ∑ a ∈ S, (∑ d ∈ D.filter (fun d => badResidue Ω d a), lam d) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [S, Finset.mem_filter] at ha
      have hfilt_eq : D.filter (fun d => badResidue Ω d a) = {1} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hdD, hbad⟩
          by_contra hd1
          have hd0 : d ≠ 0 := (hPprod_sq.squarefree_of_dvd
            (Nat.mem_divisors.mp (Finset.mem_filter.mp hdD).1).1).ne_zero
          have hne : d.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
          rcases hne with ⟨p, hp⟩
          have hpP : p ∈ P := by
            rw [← hPprod_pf]
            exact Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hdD).1).1 hPprod_ne hp
          exact ha.2 p hpP (hbad p hp)
        · rintro rfl
          exact ⟨h1D, badResidue_one Ω a⟩
      rw [hfilt_eq, Finset.sum_singleton, hlam1, one_pow]
    rw [h2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hexpand : ∑ a ∈ Finset.Ioc y (2 * y), (∑ d ∈ D.filter (fun d => badResidue Ω d a), lam d) ^ 2 =
      ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Finset.Ioc y (2 * y)).filter (badResidue Ω (Nat.lcm d1 d2))).card : ℝ) := by
    have hstep : ∀ a ∈ Finset.Ioc y (2 * y),
        (∑ d ∈ D.filter (fun d => badResidue Ω d a), lam d) ^ 2 =
        ∑ d1 ∈ D, ∑ d2 ∈ D,
          if badResidue Ω (Nat.lcm d1 d2) a then lam d1 * lam d2 else 0 := by
      intro a _
      rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d1 hd1
      have hd1_0 : d1 ≠ 0 := (hPprod_sq.squarefree_of_dvd
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1).ne_zero
      split_ifs with h1
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d2 hd2
        have hd2_0 : d2 ≠ 0 := (hPprod_sq.squarefree_of_dvd
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1).ne_zero
        simp only [badResidue_lcm_iff Ω hd1_0 hd2_0, h1, true_and]
      · apply Eq.symm
        apply Finset.sum_eq_zero
        intro d2 hd2
        have hd2_0 : d2 ≠ 0 := (hPprod_sq.squarefree_of_dvd
          (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1).ne_zero
        simp only [badResidue_lcm_iff Ω hd1_0 hd2_0, h1, false_and, ite_false]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d2 _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err : ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 *
        (((Finset.Ioc y (2 * y)).filter (badResidue Ω (Nat.lcm d1 d2))).card : ℝ) ≤
      (y : ℝ) * (∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * selbergRho r (Nat.lcm d1 d2)) +
      ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d1 hd1
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d2 hd2
    have hd1_dvd : d1 ∣ Pprod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
    have hd2_dvd : d2 ∣ Pprod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
    have hlcm_dvd : Nat.lcm d1 d2 ∣ Pprod := Nat.lcm_dvd hd1_dvd hd2_dvd
    have hlcm_sq : Squarefree (Nat.lcm d1 d2) := hPprod_sq.squarefree_of_dvd hlcm_dvd
    have hlcm_Ω : ∀ p ∈ (Nat.lcm d1 d2).primeFactors, (∀ x ∈ Ω p, x < p) ∧ (Ω p).card = r := by
      intro p hp
      have hpP : p ∈ P := by
        rw [← hPprod_pf]
        exact Nat.primeFactors_mono hlcm_dvd hPprod_ne hp
      exact hΩ p hpP
    have happrox := card_Ioc_badResidue_approx Ω y r (Nat.lcm d1 d2) hlcm_sq hlcm_Ω
    set C := (((Finset.Ioc y (2 * y)).filter (badResidue Ω (Nat.lcm d1 d2))).card : ℝ)
    set M := (y : ℝ) * selbergRho r (Nat.lcm d1 d2)
    set E := (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card
    have hdiff : |lam d1 * lam d2 * (C - M)| ≤ |lam d1| * |lam d2| * E := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left happrox (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hle := (abs_le.mp hdiff).2
    have heq : (y : ℝ) * (lam d1 * lam d2 * selbergRho r (Nat.lcm d1 d2)) =
        lam d1 * lam d2 * M := by dsimp only [M]; ring
    linarith
  have hquad := selberg_quad_form r z Pprod hr hPprod_sq hPprod_gt
  dsimp only at hquad
  rw [if_pos hD_ne] at hquad
  change ∑ d1 ∈ D, ∑ d2 ∈ D, lam d1 * lam d2 * selbergRho r (Nat.lcm d1 d2) = 1 / G at hquad
  have herr : ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤
      (z : ℝ) ^ 4 := by
    have h1 : ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤
        (∑ d ∈ D, (r : ℝ) ^ d.primeFactors.card) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_le_sum
      intro d1 hd1
      apply Finset.sum_le_sum
      intro d2 hd2
      have hlam1_le : |lam d1| ≤ 1 := selbergLam_abs_le_one r z Pprod hr hPprod_sq hPprod_gt d1 hd1
      have hlam2_le : |lam d2| ≤ 1 := selbergLam_abs_le_one r z Pprod hr hPprod_sq hPprod_gt d2 hd2
      have hmul_lam : |lam d1| * |lam d2| ≤ 1 := by nlinarith [abs_nonneg (lam d1), abs_nonneg (lam d2)]
      have hd1_0 : d1 ≠ 0 := (hPprod_sq.squarefree_of_dvd
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1).ne_zero
      have hd2_0 : d2 ≠ 0 := (hPprod_sq.squarefree_of_dvd
        (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1).ne_zero
      have hlcm_card : (Nat.lcm d1 d2).primeFactors.card ≤ d1.primeFactors.card + d2.primeFactors.card := by
        have hsub : (Nat.lcm d1 d2).primeFactors ⊆ d1.primeFactors ∪ d2.primeFactors := by
          intro p hp
          have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp
          have hpdvd : p ∣ d1 * d2 := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.lcm_dvd_mul d1 d2)
          rw [Finset.mem_union]
          rcases hp_pr.dvd_mul.mp hpdvd with h | h
          · exact Or.inl (Nat.mem_primeFactors.mpr ⟨hp_pr, h, hd1_0⟩)
          · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp_pr, h, hd2_0⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpow_le : (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card ≤
          (r : ℝ) ^ d1.primeFactors.card * (r : ℝ) ^ d2.primeFactors.card := by
        rw [← pow_add]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        exact pow_le_pow_right₀ hr1 hlcm_card
      calc |lam d1| * |lam d2| * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card
          ≤ 1 * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card :=
            mul_le_mul_of_nonneg_right hmul_lam (by positivity)
        _ = (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card := one_mul _
        _ ≤ (r : ℝ) ^ d1.primeFactors.card * (r : ℝ) ^ d2.primeFactors.card := hpow_le
    have h2 : ∑ d ∈ D, (r : ℝ) ^ d.primeFactors.card ≤ (z : ℝ) ^ 2 := by
      have hterm : ∀ d ∈ D, (r : ℝ) ^ d.primeFactors.card ≤ (z : ℝ) := by
        intro d hd
        have hd_dvd : d ∣ Pprod := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hd_le : d ≤ z := (Finset.mem_filter.mp hd).2
        have hd_sq : Squarefree d := hPprod_sq.squarefree_of_dvd hd_dvd
        have hnat : r ^ d.primeFactors.card ≤ d := by
          calc r ^ d.primeFactors.card
              = ∏ _p ∈ d.primeFactors, r := (Finset.prod_const r).symm
            _ ≤ ∏ p ∈ d.primeFactors, p := by
                apply Finset.prod_le_prod'
                intro p hp
                exact (hPprod_gt p (Nat.primeFactors_mono hd_dvd hPprod_ne hp)).le
            _ = d := eq_prod_primeFactors_of_squarefree hd_sq
        exact_mod_cast le_trans hnat hd_le
      have hD_card : D.card ≤ z := by
        have hsub : D ⊆ Finset.Icc 1 z := by
          intro d hd
          have hd_sq : Squarefree d := hPprod_sq.squarefree_of_dvd
            (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hd_le : d ≤ z := (Finset.mem_filter.mp hd).2
          exact Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd_sq.ne_zero, hd_le⟩
        calc D.card ≤ (Finset.Icc 1 z).card := Finset.card_le_card hsub
          _ = z := by simp
      calc ∑ d ∈ D, (r : ℝ) ^ d.primeFactors.card
          ≤ ∑ _d ∈ D, (z : ℝ) := Finset.sum_le_sum hterm
        _ = (D.card : ℝ) * (z : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (z : ℝ) := mul_le_mul_of_nonneg_right (by exact_mod_cast hD_card) (by positivity)
        _ = (z : ℝ) ^ 2 := by ring
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, |lam d1| * |lam d2| * (r : ℝ) ^ (Nat.lcm d1 d2).primeFactors.card
        ≤ (∑ d ∈ D, (r : ℝ) ^ d.primeFactors.card) ^ 2 := h1
      _ ≤ ((z : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => by positivity)) h2 2
      _ = (z : ℝ) ^ 4 := by ring
  have hmain_eq : (y : ℝ) * (1 / G) = (y : ℝ) / G := by ring
  rw [hquad, hmain_eq] at hmain_err
  linarith


private lemma harmonic_dyadic (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((j : ℝ)⁻¹) := by
  induction m with
  | zero =>
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ 0), ((j : ℝ)⁻¹) :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    simp only [Nat.cast_zero, zero_div]
    exact hnn
  | succ m ih =>
    set S1 := Finset.Icc (1 : ℕ) (2 ^ m)
    set S2 := Finset.Ioc (2 ^ m) (2 ^ (m + 1))
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [S1, S2, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    have hunion : S1 ∪ S2 = Finset.Icc (1 : ℕ) (2 ^ (m + 1)) := by
      ext x
      simp only [S1, S2, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h1pow : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, le_trans h2 hpow⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ 2 ^ m
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨by omega, h2⟩
    rw [← hunion, Finset.sum_union hdisj]
    have hS2 : (1 : ℝ) / 2 ≤ ∑ j ∈ S2, ((j : ℝ)⁻¹) := by
      have hle : ∑ _j ∈ S2, ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ ≤ ∑ j ∈ S2, ((j : ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [S2, Finset.mem_Ioc] at hj
        have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by
          have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num); omega)
        exact inv_anti₀ hj_pos (by exact_mod_cast hj.2)
      rw [Finset.sum_const, nsmul_eq_mul] at hle
      have hcard : S2.card = 2 ^ m := by
        dsimp only [S2]
        rw [Nat.card_Ioc]
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        omega
      rw [hcard] at hle
      have hpow_eq : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ^ (m + 1) = 2 * 2 ^ m by rw [pow_succ'])
      have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
      have heq : ((2 ^ m : ℕ) : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ)⁻¹ = 1 / 2 := by
        rw [hpow_eq]; field_simp [hpos.ne']
      linarith
    push_cast
    linarith

private lemma arith_prog_harmonic_lower (M P0 m : ℕ)
    (hm : 2 ^ m * (P0.factorial + 1) ≤ M) :
    (m : ℝ) / (2 * ((P0.factorial : ℝ) + 1)) ≤
      ∑ a ∈ (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, P0 < p), ((a : ℝ)⁻¹) := by
  set Q := P0.factorial
  set A := (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, P0 < p)
  let φ : ℕ → ℕ := fun j => 1 + j * Q
  have hQ_pos : 0 < Q := Nat.factorial_pos P0
  have hmaps : ∀ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), φ j ∈ A := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    simp only [A, Finset.mem_filter, Finset.mem_Icc, φ]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : 1 + j * Q ≤ j * (Q + 1) := by nlinarith
      have h2 : j * (Q + 1) ≤ 2 ^ m * (Q + 1) := Nat.mul_le_mul_right (Q + 1) hj.2
      omega
    · intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ 1 + j * Q := Nat.dvd_of_mem_primeFactors hp
      by_contra hle
      have hp_le : p ≤ P0 := by omega
      have hpQ : p ∣ Q := Nat.dvd_factorial hpr.pos hp_le
      have hpjQ : p ∣ j * Q := dvd_mul_of_dvd_right hpQ j
      have hp1 : p ∣ 1 := (Nat.dvd_add_left hpjQ).mp hpdvd
      exact hpr.not_dvd_one hp1
  have hinj : Set.InjOn φ (Finset.Icc (1 : ℕ) (2 ^ m)) := by
    intro j1 _ j2 _ h
    dsimp only [φ] at h
    have hmul : j1 * Q = j2 * Q := by omega
    exact Nat.eq_of_mul_eq_mul_right hQ_pos hmul
  have h1 : ∑ a ∈ (Finset.Icc (1 : ℕ) (2 ^ m)).image φ, ((a : ℝ)⁻¹) ≤ ∑ a ∈ A, ((a : ℝ)⁻¹) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      exact hmaps j hj
    · intro _ _ _; positivity
  rw [Finset.sum_image hinj] at h1
  have h2 : ((Q : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((j : ℝ)⁻¹) ≤
      ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((φ j : ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have hle : (φ j : ℝ) ≤ ((Q : ℝ) + 1) * (j : ℝ) := by
      dsimp only [φ]
      have hnat : 1 + j * Q ≤ (Q + 1) * j := by nlinarith
      exact_mod_cast hnat
    have hpos : (0 : ℝ) < (φ j : ℝ) := by dsimp only [φ]; positivity
    have hinv : (((Q : ℝ) + 1) * (j : ℝ))⁻¹ ≤ ((φ j : ℝ)⁻¹) := inv_anti₀ hpos hle
    rwa [mul_inv] at hinv
  have hharm := harmonic_dyadic m
  have hQ1_pos : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  have h3 : (m : ℝ) / (2 * ((Q : ℝ) + 1)) ≤
      ((Q : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ m), ((j : ℝ)⁻¹) := by
    have heq : (m : ℝ) / (2 * ((Q : ℝ) + 1)) = ((Q : ℝ) + 1)⁻¹ * ((m : ℝ) / 2) := by
      field_simp [hQ1_pos.ne']
    rw [heq]
    exact mul_le_mul_of_nonneg_left hharm (by positivity)
  linarith

private lemma geom_sum_inv_le (p E : ℕ) (hp : 2 ≤ p) :
    ∑ e ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ e)⁻¹ ≤ 1 / ((p : ℝ) - 1) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hmul : ((p : ℝ) - 1) * ∑ e ∈ Finset.Icc (1 : ℕ) E, ((p : ℝ) ^ e)⁻¹ = 1 - ((p : ℝ) ^ E)⁻¹ := by
    induction E with
    | zero => simp
    | succ E ih =>
      have hsplit : Finset.Icc (1 : ℕ) (E + 1) = insert (E + 1) (Finset.Icc (1 : ℕ) E) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnm : E + 1 ∉ Finset.Icc (1 : ℕ) E := by simp
      rw [hsplit, Finset.sum_insert hnm, mul_add, ih]
      have hp_ne : (p : ℝ) ≠ 0 := by linarith
      have hpow_ne : (p : ℝ) ^ E ≠ 0 := pow_ne_zero E hp_ne
      rw [pow_succ]
      field_simp [hp_ne, hpow_ne]
      ring
  have hle1 : 1 - ((p : ℝ) ^ E)⁻¹ ≤ 1 := by
    have : (0 : ℝ) ≤ ((p : ℝ) ^ E)⁻¹ := by positivity
    linarith
  rw [le_div_iff₀ hp1, mul_comm]
  linarith

private lemma bernoulli_local_bound (p r E : ℕ) (hr : 1 ≤ r) (hrp : r < p) :
    (∑ e ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ e)⁻¹) ^ r - 1 ≤
      (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
  have hp2 : 2 ≤ p := by omega
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hrpR : (r : ℝ) < (p : ℝ) := by exact_mod_cast hrp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpr_pos : (0 : ℝ) < (p : ℝ) - (r : ℝ) := by linarith
  have hIcc0 : Finset.Icc (0 : ℕ) E = insert 0 (Finset.Icc (1 : ℕ) E) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have h0nm : (0 : ℕ) ∉ Finset.Icc (1 : ℕ) E := by simp
  have hsum_le : ∑ e ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ e)⁻¹ ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    rw [hIcc0, Finset.sum_insert h0nm]
    have hgeom := geom_sum_inv_le p E hp2
    have heq : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
      field_simp [hp1_pos.ne']; ring
    simp only [pow_zero, inv_one]
    linarith
  have hsum_nn : 0 ≤ ∑ e ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ e)⁻¹ :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hpow_le : (∑ e ∈ Finset.Icc (0 : ℕ) E, ((p : ℝ) ^ e)⁻¹) ^ r ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ r := pow_le_pow_left₀ hsum_nn hsum_le r
  have hbern : 1 + (r : ℝ) * (-(1 : ℝ) / (p : ℝ)) ≤ (1 + (-(1 : ℝ) / (p : ℝ))) ^ r := by
    apply one_add_mul_le_pow
    have h1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one hp_pos]; linarith
    rw [neg_div]
    linarith
  have hLHS_eq : 1 + (r : ℝ) * (-(1 : ℝ) / (p : ℝ)) = ((p : ℝ) - (r : ℝ)) / (p : ℝ) := by
    field_simp [hp_pos.ne']; ring
  have hRHS_eq : 1 + (-(1 : ℝ) / (p : ℝ)) = ((p : ℝ) - 1) / (p : ℝ) := by
    field_simp [hp_pos.ne']; ring
  rw [hLHS_eq, hRHS_eq] at hbern
  have hinv := inv_anti₀ (div_pos hpr_pos hp_pos) hbern
  have hinvL : ((((p : ℝ) - 1) / (p : ℝ)) ^ r)⁻¹ = ((p : ℝ) / ((p : ℝ) - 1)) ^ r := by
    rw [← inv_pow, inv_div]
  have hinvR : (((p : ℝ) - (r : ℝ)) / (p : ℝ))⁻¹ = 1 + (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
    rw [inv_div]
    field_simp [hpr_pos.ne']
    ring
  rw [hinvL, hinvR] at hinv
  linarith

private lemma selberg_denom_lower (z P0 r M : ℕ) (hr : 1 ≤ r) (hP0 : r < P0)
    (hM1 : 1 ≤ M) (hMr : M ^ r ≤ z) :
    let P := (Finset.Ioc P0 z).filter Nat.Prime
    let Pprod := ∏ p ∈ P, p
    let D := Pprod.divisors.filter (· ≤ z)
    let A := (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, P0 < p)
    (∑ a ∈ A, ((a : ℝ)⁻¹)) ^ r ≤ ∑ d ∈ D, selbergH r d := by
  intro P Pprod D A
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hPprod_ne : Pprod ≠ 0 := by
    dsimp only [Pprod]
    rw [Finset.prod_ne_zero_iff]
    exact fun p hp => (hP_prime p hp).ne_zero
  have hPprod_pf : Pprod.primeFactors = P := prod_primes_primeFactors P hP_prime
  set V := Fintype.piFinset (fun _ : Fin r => A)
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hLHS_eq : (∑ a ∈ A, ((a : ℝ)⁻¹)) ^ r =
      ∑ v ∈ V, ∏ i : Fin r, ((v i : ℝ)⁻¹) := by
    calc (∑ a ∈ A, ((a : ℝ)⁻¹)) ^ r
        = ∏ _i : Fin r, ∑ a ∈ A, ((a : ℝ)⁻¹) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = ∑ v ∈ V, ∏ i : Fin r, ((v i : ℝ)⁻¹) := by
          rw [Finset.prod_univ_sum]
  have hmaps : ∀ v ∈ V, rad (∏ i : Fin r, v i) ∈ D := by
    intro v hv
    rw [Fintype.mem_piFinset] at hv
    have hv_prop : ∀ i : Fin r, 1 ≤ v i ∧ v i ≤ M ∧ ∀ p ∈ (v i).primeFactors, P0 < p := by
      intro i
      have hi := hv i
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hi
      exact ⟨hi.1.1, hi.1.2, hi.2⟩
    set n := ∏ i : Fin r, v i
    have hn_pos : 0 < n := Finset.prod_pos (fun i _ => (hv_prop i).1)
    have hn_le : n ≤ z := by
      calc n = ∏ i : Fin r, v i := rfl
        _ ≤ ∏ _i : Fin r, M := Finset.prod_le_prod' (fun i _ => (hv_prop i).2.1)
        _ = M ^ r := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ z := hMr
    have hpf_sub : n.primeFactors ⊆ P := by
      intro p hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpdvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp_le : p ≤ z := le_trans (Nat.le_of_dvd hn_pos hpdvd) hn_le
      obtain ⟨i, _, hpvi⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hvi0 : v i ≠ 0 := by have := (hv_prop i).1; omega
      have hp_mem_vi : p ∈ (v i).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpr, hpvi, hvi0⟩
      have hp_gt : P0 < p := (hv_prop i).2.2 p hp_mem_vi
      simp only [P, Finset.mem_filter, Finset.mem_Ioc]
      exact ⟨⟨hp_gt, hp_le⟩, hpr⟩
    have hrad_dvd_P : rad n ∣ Pprod := Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    have hrad_dvd_n : rad n ∣ n := Nat.prod_primeFactors_dvd n
    have hrad_le : rad n ≤ z := le_trans (Nat.le_of_dvd hn_pos hrad_dvd_n) hn_le
    simp only [D, Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hrad_dvd_P, hPprod_ne⟩, hrad_le⟩
  rw [hLHS_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
  have hd_pf_sub : d.primeFactors ⊆ P := by
    rw [← hPprod_pf]
    exact Nat.primeFactors_mono hd.1.1 hPprod_ne
  set Fd := V.filter (fun v => rad (∏ i : Fin r, v i) = d)
  set Box : Finset (Fin r → ℕ) := (Fintype.piFinset (fun _ : Fin r => Finset.Icc (0 : ℕ) z)).erase (fun _ => 0)
  let ι : (Fin r → ℕ) → (p : ℕ) → p ∈ d.primeFactors → (Fin r → ℕ) :=
    fun v p _ i => (v i).factorization p
  have hM_le_z : M ≤ z := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ r := Nat.pow_le_pow_right hM1 hr
      _ ≤ z := hMr
  have hmaps_pi : ∀ v ∈ Fd, ι v ∈ d.primeFactors.pi (fun _ => Box) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV, hrad⟩
    rw [Fintype.mem_piFinset] at hvV
    have hv_pos : ∀ i : Fin r, 1 ≤ v i ∧ v i ≤ M := fun i =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hvV i)).1)
    have hpf_eq : (∏ i : Fin r, v i).primeFactors = d.primeFactors := by
      rw [← hrad]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    rw [Finset.mem_pi]
    intro p hp_d
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_d
    simp only [Box, Finset.mem_erase, Fintype.mem_piFinset, Finset.mem_Icc]
    refine ⟨?_, fun i => ⟨Nat.zero_le _, ?_⟩⟩
    · intro hzero
      have hpdvd : p ∣ ∏ i : Fin r, v i :=
        Nat.dvd_of_mem_primeFactors (hpf_eq.symm ▸ hp_d)
      obtain ⟨i, _, hpvi⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hpdvd
      have hvi0 : v i ≠ 0 := by have := (hv_pos i).1; omega
      have hpos : 0 < (v i).factorization p :=
        hpr.factorization_pos_of_dvd hvi0 hpvi
      have h0 : (v i).factorization p = 0 := congrFun hzero i
      omega
    · dsimp only [ι]
      have hlt : (v i).factorization p < 2 ^ (v i).factorization p := Nat.lt_two_pow_self
      have h2p : 2 ^ (v i).factorization p ≤ p ^ (v i).factorization p :=
        Nat.pow_le_pow_left hpr.two_le _
      have hple : p ^ (v i).factorization p ≤ v i :=
        Nat.le_of_dvd (hv_pos i).1 (Nat.ordProj_dvd (v i) p)
      have hviM := (hv_pos i).2
      omega
  have hinj_pi : Set.InjOn ι Fd := by
    intro v1 hv1 v2 hv2 heq
    rw [Finset.mem_coe] at hv1 hv2
    rcases Finset.mem_filter.mp hv1 with ⟨hv1V, hrad1⟩
    rcases Finset.mem_filter.mp hv2 with ⟨hv2V, hrad2⟩
    rw [Fintype.mem_piFinset] at hv1V hv2V
    have hpf1 : (∏ i : Fin r, v1 i).primeFactors = d.primeFactors := by
      rw [← hrad1]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    have hpf2 : (∏ i : Fin r, v2 i).primeFactors = d.primeFactors := by
      rw [← hrad2]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    funext i
    have hv1_pos : 1 ≤ v1 i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv1V i)).1).1
    have hv2_pos : 1 ≤ v2 i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv2V i)).1).1
    have hn1_pos : 0 < ∏ j : Fin r, v1 j := Finset.prod_pos (fun j _ =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv1V j)).1).1)
    have hn2_pos : 0 < ∏ j : Fin r, v2 j := Finset.prod_pos (fun j _ =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hv2V j)).1).1)
    have hs1 : (v1 i).primeFactors ⊆ d.primeFactors := by
      rw [← hpf1]
      exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem v1 (Finset.mem_univ i)) hn1_pos.ne'
    have hs2 : (v2 i).primeFactors ⊆ d.primeFactors := by
      rw [← hpf2]
      exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem v2 (Finset.mem_univ i)) hn2_pos.ne'
    have h1 : ∏ p ∈ d.primeFactors, p ^ (v1 i).factorization p = v1 i := by
      have := Finset.prod_subset hs1 (f := fun p => p ^ (v1 i).factorization p) (fun p _ hp_nm => by
        have : (v1 i).factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp_nm
        rw [this, pow_zero])
      rw [← this]
      exact Nat.prod_factorization_pow_eq_self (by omega : v1 i ≠ 0)
    have h2 : ∏ p ∈ d.primeFactors, p ^ (v2 i).factorization p = v2 i := by
      have := Finset.prod_subset hs2 (f := fun p => p ^ (v2 i).factorization p) (fun p _ hp_nm => by
        have : (v2 i).factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp_nm
        rw [this, pow_zero])
      rw [← this]
      exact Nat.prod_factorization_pow_eq_self (by omega : v2 i ≠ 0)
    rw [← h1, ← h2]
    apply Finset.prod_congr rfl
    intro p hp
    have hpt := congrFun (congrFun (congrFun heq p) hp) i
    dsimp only [ι] at hpt
    rw [hpt]
  have hval : ∀ v ∈ Fd,
      ∏ i : Fin r, ((v i : ℝ)⁻¹) =
        ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ (∑ i : Fin r, ι v p.1 p.2 i))⁻¹ := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV, hrad⟩
    rw [Fintype.mem_piFinset] at hvV
    have hpf : (∏ i : Fin r, v i).primeFactors = d.primeFactors := by
      rw [← hrad]
      exact (prod_primes_primeFactors _ (fun q hq => Nat.prime_of_mem_primeFactors hq)).symm
    have hn_pos : 0 < ∏ j : Fin r, v j := Finset.prod_pos (fun j _ =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (hvV j)).1).1)
    rw [Finset.prod_attach d.primeFactors (fun p => ((p : ℝ) ^ (∑ i : Fin r, (v i).factorization p))⁻¹)]
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    congr 1
    have hpow_sum : ∀ p ∈ d.primeFactors,
        (p : ℝ) ^ (∑ i : Fin r, (v i).factorization p) =
          ∏ i : Fin r, (p : ℝ) ^ (v i).factorization p := fun p _ => Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
    rw [Finset.prod_congr rfl hpow_sum, Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro i _
    have hvi_pos : 1 ≤ v i := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hvV i)).1).1
    have hsi : (v i).primeFactors ⊆ d.primeFactors := by
      rw [← hpf]
      exact Nat.primeFactors_mono (Finset.dvd_prod_of_mem v (Finset.mem_univ i)) hn_pos.ne'
    have hnat : ∏ p ∈ d.primeFactors, p ^ (v i).factorization p = v i := by
      have := Finset.prod_subset hsi (f := fun p => p ^ (v i).factorization p) (fun p _ hp_nm => by
        have : (v i).factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp_nm
        rw [this, pow_zero])
      rw [← this]
      exact Nat.prod_factorization_pow_eq_self (by omega : v i ≠ 0)
    exact_mod_cast hnat.symm
  calc ∑ v ∈ Fd, ∏ i : Fin r, ((v i : ℝ)⁻¹)
      = ∑ v ∈ Fd, ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ (∑ i : Fin r, ι v p.1 p.2 i))⁻¹ :=
        Finset.sum_congr rfl hval
    _ = ∑ φ ∈ Fd.image ι, ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ (∑ i : Fin r, φ p.1 p.2 i))⁻¹ := by
        rw [Finset.sum_image hinj_pi]
    _ ≤ ∑ φ ∈ d.primeFactors.pi (fun _ => Box),
          ∏ p ∈ d.primeFactors.attach, ((p.1 : ℝ) ^ (∑ i : Fin r, φ p.1 p.2 i))⁻¹ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro φ hφ
          rcases Finset.mem_image.mp hφ with ⟨v, hv, rfl⟩
          exact hmaps_pi v hv
        · intro _ _ _
          exact Finset.prod_nonneg (fun _ _ => by positivity)
    _ = ∏ p ∈ d.primeFactors, ∑ e ∈ Box, ((p : ℝ) ^ (∑ i : Fin r, e i))⁻¹ := by
        symm
        exact Finset.prod_sum d.primeFactors (fun _ => Box) (fun p e => ((p : ℝ) ^ (∑ i : Fin r, e i))⁻¹)
    _ ≤ ∏ p ∈ d.primeFactors, (r : ℝ) / ((p : ℝ) - (r : ℝ)) := by
        apply Finset.prod_le_prod
        · intro _ _; exact Finset.sum_nonneg (fun _ _ => by positivity)
        · intro p hp
          have hpP := hd_pf_sub hp
          have hp_gt : P0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hpP).1).1
          have h0_mem : (fun _ : Fin r => (0 : ℕ)) ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (0 : ℕ) z) := by
            rw [Fintype.mem_piFinset]; intro _; simp
          have hbox_sum : ∑ e ∈ Box, ((p : ℝ) ^ (∑ i : Fin r, e i))⁻¹ =
              (∑ u ∈ Finset.Icc (0 : ℕ) z, ((p : ℝ) ^ u)⁻¹) ^ r - 1 := by
            dsimp only [Box]
            rw [Finset.sum_erase_eq_sub h0_mem]
            have h0val : ((p : ℝ) ^ (∑ _i : Fin r, (0 : ℕ)))⁻¹ = 1 := by simp
            rw [h0val]
            congr 1
            calc ∑ e ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (0 : ℕ) z),
                  ((p : ℝ) ^ (∑ i : Fin r, e i))⁻¹
                = ∑ e ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (0 : ℕ) z),
                    ∏ i : Fin r, ((p : ℝ) ^ (e i))⁻¹ := by
                  apply Finset.sum_congr rfl
                  intro e _
                  rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
              _ = ∏ _i : Fin r, ∑ u ∈ Finset.Icc (0 : ℕ) z, ((p : ℝ) ^ u)⁻¹ := by
                  rw [Finset.prod_univ_sum]
              _ = (∑ u ∈ Finset.Icc (0 : ℕ) z, ((p : ℝ) ^ u)⁻¹) ^ r := by
                  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [hbox_sum]
          exact bernoulli_local_bound p r z hr (by omega)

private lemma sq_le_two_pow (t : ℕ) (ht : 4 ≤ t) : t ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    have h1 : (t + 1) ^ 2 ≤ 2 * t ^ 2 := by nlinarith
    have h2 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
    omega

private lemma poly_le_two_pow_div_five (K d : ℕ) :
    ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m → K * (m + 1) ^ d ≤ 2 ^ (m / 5) := by
  set S : ℕ := max 4 (6 * (d + 1) + K + 10)
  refine ⟨5 * (d + 1) * S, ?_⟩
  intro m hm
  set s : ℕ := m / (5 * (d + 1))
  have hs_ge : S ≤ s := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
    rw [mul_comm]; exact hm)
  have hm_lt : m < 5 * (d + 1) * (s + 1) := by
    have hda := Nat.div_add_mod m (5 * (d + 1))
    have hml := Nat.mod_lt m (show 0 < 5 * (d + 1) by positivity)
    dsimp only [s]
    nlinarith
  have hm1_le : m + 1 ≤ 2 ^ s := by
    have hsq : m + 1 ≤ s ^ 2 := by
      have : 6 * (d + 1) + 10 ≤ s := by omega
      nlinarith
    exact le_trans hsq (sq_le_two_pow s (by omega))
  have hK_le : K ≤ 2 ^ s := by
    have h1 : K ≤ s := by omega
    have h2 : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
    exact le_trans (le_trans h1 h2) (sq_le_two_pow s (by omega))
  have hpow_le : s * (d + 1) ≤ m / 5 := by
    have h1 : 5 * (s * (d + 1)) ≤ m := by
      have hdm := Nat.mul_div_le m (5 * (d + 1))
      dsimp only [s]
      linarith
    exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  calc K * (m + 1) ^ d
      ≤ 2 ^ s * (2 ^ s) ^ d := Nat.mul_le_mul hK_le (Nat.pow_le_pow_left hm1_le d)
    _ = (2 ^ s) ^ (d + 1) := by rw [pow_succ']
    _ = 2 ^ (s * (d + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ (m / 5) := Nat.pow_le_pow_right (by norm_num) hpow_le


private lemma selberg_level_finish (card y z G cQ m : ℝ) (r : ℕ)
    (hy_nn : 0 ≤ y) (hcQ1 : 1 ≤ cQ) (hm1_pos : 0 < m + 1) (hr1 : 1 ≤ r)
    (hub : card ≤ y / G + z ^ 4)
    (hG_lb : ((m + 1) / (20 * (r : ℝ) * cQ)) ^ r ≤ G)
    (hz4_mul : z ^ 4 * (m + 1) ^ r ≤ y) :
    card ≤ 2 * ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hden_pos : 0 < 20 * (r : ℝ) * cQ := by nlinarith
  have hpos_lb : 0 < ((m + 1) / (20 * (r : ℝ) * cQ)) ^ r := pow_pos (div_pos hm1_pos hden_pos) r
  have hy_div_G : y / G ≤ ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) := by
    have hle1 : y / G ≤ y / (((m + 1) / (20 * (r : ℝ) * cQ)) ^ r) :=
      div_le_div_of_nonneg_left hy_nn hpos_lb hG_lb
    have heq : y / (((m + 1) / (20 * (r : ℝ) * cQ)) ^ r) =
        ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) := by
      rw [div_pow]
      field_simp [hm1_pos.ne', hden_pos.ne']
    linarith
  have hz4_le : z ^ 4 ≤ ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) := by
    have hge1 : (1 : ℝ) ≤ (20 * (r : ℝ) * cQ) ^ r := one_le_pow₀ (by nlinarith)
    have hmul_R2 : z ^ 4 * (m + 1) ^ r ≤ ((20 * (r : ℝ) * cQ) ^ r) * y := by
      calc z ^ 4 * (m + 1) ^ r ≤ y := hz4_mul
        _ = 1 * y := (one_mul _).symm
        _ ≤ ((20 * (r : ℝ) * cQ) ^ r) * y := mul_le_mul_of_nonneg_right hge1 hy_nn
    exact (le_div_iff₀ (pow_pos hm1_pos r)).mpr hmul_R2
  calc card ≤ y / G + z ^ 4 := hub
    _ ≤ ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) +
        ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) :=
      add_le_add hy_div_G hz4_le
    _ = 2 * ((20 * (r : ℝ) * cQ) ^ r) * y / ((m + 1) ^ r) := by ring

private lemma selberg_level_bound (y P0 r : ℕ) (hr : 1 ≤ r) (hP0 : r < P0)
    (hm_large : 20 * r * (Nat.log 2 (P0.factorial + 1) + 10) ≤ Nat.log 2 y)
    (hpoly : (Nat.log 2 y + 1) ^ r ≤ 2 ^ (Nat.log 2 y / 5))
    (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ p ∈ (Finset.Ioc P0 (2 ^ (Nat.log 2 y / 5))).filter Nat.Prime,
      (∀ x ∈ Ω p, x < p) ∧ (Ω p).card = r) :
    let m := Nat.log 2 y
    let z := 2 ^ (m / 5)
    let P := (Finset.Ioc P0 z).filter Nat.Prime
    let cQ : ℕ := 2 * (P0.factorial + 1)
    (((Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ω p)).card : ℝ) ≤
      2 * ((20 * r * cQ : ℝ) ^ r) * (y : ℝ) / ((m + 1 : ℝ) ^ r) := by
  intro m z P cQ
  have hz1 : 1 ≤ z := Nat.one_le_pow _ 2 (by norm_num)
  have hy_ge : 2 ^ m ≤ y := by
    have hy0 : y ≠ 0 := by
      intro h0; subst h0; simp only [Nat.log_zero_right] at hm_large; nlinarith
    exact Nat.pow_log_le_self 2 hy0
  set Pprod := ∏ p ∈ P, p
  set D := Pprod.divisors.filter (· ≤ z)
  set G := ∑ d ∈ D, selbergH r d
  have hub := selberg_upper_bound y z P0 r hr hP0 hz1 Ω hΩ
  dsimp only at hub
  change (((Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ω p)).card : ℝ) ≤
    (y : ℝ) / G + (z : ℝ) ^ 4 at hub
  set q := (m / 5) / r
  set M := 2 ^ q
  have hM1 : 1 ≤ M := Nat.one_le_pow q 2 (by norm_num)
  have hMr : M ^ r ≤ z := by
    dsimp only [M, z, q]
    rw [← pow_mul, mul_comm]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le (m / 5) r)
  have hdenom := selberg_denom_lower z P0 r M hr hP0 hM1 hMr
  dsimp only at hdenom
  set A := (Finset.Icc (1 : ℕ) M).filter (fun a => ∀ p ∈ a.primeFactors, P0 < p)
  change (∑ a ∈ A, ((a : ℝ)⁻¹)) ^ r ≤ G at hdenom
  set L0 := Nat.log 2 (P0.factorial + 1) + 1
  have hq_ge : 2 * L0 + 2 ≤ q := by
    have h1 : 4 * r * (L0 + 9) ≤ m / 5 := by
      have : 5 * (4 * r * (L0 + 9)) ≤ m := by dsimp only [L0]; nlinarith
      exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
    have h2 : r * (2 * L0 + 2) ≤ m / 5 := by nlinarith
    exact (Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr (by linarith)
  set t := q - L0
  have ht_pos : 1 ≤ t := by omega
  have h2t_le : 2 ^ t * (P0.factorial + 1) ≤ M := by
    have hlt : P0.factorial + 1 < 2 ^ L0 := Nat.lt_pow_succ_log_self (by norm_num) (P0.factorial + 1)
    calc 2 ^ t * (P0.factorial + 1)
        ≤ 2 ^ t * 2 ^ L0 := Nat.mul_le_mul_left _ hlt.le
      _ = 2 ^ (t + L0) := (pow_add 2 t L0).symm
      _ = M := by dsimp only [M, t]; congr 1; omega
  have hS1 := arith_prog_harmonic_lower M P0 t h2t_le
  have hS1_nn : (0 : ℝ) ≤ (t : ℝ) / (cQ : ℝ) := by positivity
  have hS1' : (t : ℝ) / (cQ : ℝ) ≤ ∑ a ∈ A, ((a : ℝ)⁻¹) := by
    have heq : (cQ : ℝ) = 2 * ((P0.factorial : ℝ) + 1) := by dsimp only [cQ]; push_cast; ring
    rw [heq]
    exact hS1
  have hG_lb1 : ((t : ℝ) / (cQ : ℝ)) ^ r ≤ G :=
    le_trans (pow_le_pow_left₀ hS1_nn hS1' r) hdenom
  have hm_le_t : m + 1 ≤ 20 * r * t := by
    have hdiv1 : m < 5 * (m / 5 + 1) := by
      have := Nat.div_add_mod m 5
      have := Nat.mod_lt m (by norm_num : 0 < 5)
      omega
    have hdiv2 : m / 5 < r * (q + 1) := by
      have hda := Nat.div_add_mod (m / 5) r
      have hml := Nat.mod_lt (m / 5) (by omega : 0 < r)
      dsimp only [q]
      nlinarith
    have hq_le_2t : q ≤ 2 * t := by omega
    nlinarith
  have hcQ_pos : (0 : ℝ) < (cQ : ℝ) := by dsimp only [cQ]; positivity
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hG_lb : (((m : ℝ) + 1) / (20 * (r : ℝ) * (cQ : ℝ))) ^ r ≤ G := by
    have h1 : ((m : ℝ) + 1) / (20 * (r : ℝ) * (cQ : ℝ)) ≤ (t : ℝ) / (cQ : ℝ) := by
      have hden_pos : (0 : ℝ) < 20 * (r : ℝ) * (cQ : ℝ) := by
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        nlinarith
      rw [div_le_div_iff₀ hden_pos hcQ_pos]
      have hmR : (m : ℝ) + 1 ≤ 20 * (r : ℝ) * (t : ℝ) := by exact_mod_cast hm_le_t
      nlinarith
    exact le_trans (pow_le_pow_left₀ (by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
      exact div_nonneg hm1_pos.le (by nlinarith)) h1 r) hG_lb1
  have hz4_mul : (z : ℝ) ^ 4 * ((m : ℝ) + 1) ^ r ≤ (y : ℝ) := by
    have h5 : z ^ 4 * 2 ^ (m / 5) ≤ y := by
      calc z ^ 4 * 2 ^ (m / 5)
          = (2 ^ (m / 5)) ^ 4 * 2 ^ (m / 5) := rfl
        _ = 2 ^ (5 * (m / 5)) := by rw [← pow_mul, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.mul_div_le m 5)
        _ ≤ y := hy_ge
    have hmul_nat : z ^ 4 * (m + 1) ^ r ≤ y :=
      le_trans (Nat.mul_le_mul_left _ hpoly) h5
    exact_mod_cast hmul_nat
  have hcQ1 : (1 : ℝ) ≤ (cQ : ℝ) := by
    have : 1 ≤ cQ := by dsimp only [cQ]; omega
    exact_mod_cast this
  exact selberg_level_finish _ (y : ℝ) (z : ℝ) G (cQ : ℝ) (m : ℝ) r
    (Nat.cast_nonneg y) hcQ1 hm1_pos hr hub hG_lb hz4_mul

private lemma tuple_omega_props (T : Finset ℕ) (t b P0 p : ℕ)
    (ht : t ∈ T) (hP0 : T.sup id + 2 ≤ P0) (hp : p.Prime) (hpP0 : P0 < p) (hpb : ¬ p ∣ b) :
    let Ωp : Finset ℕ := insert 0 ((T.erase t).image (fun u : ℕ =>
      if h : p.Prime then
        (have : Fact p.Prime := ⟨h⟩; (((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹).val)
      else 0))
    (∀ x ∈ Ωp, x < p) ∧ Ωp.card = T.card ∧
    (∀ a : ℕ, ¬ p ∣ a → (∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p) → a % p ∉ Ωp) := by
  intro Ωp
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    intro h0; exact hpb ((ZMod.natCast_eq_zero_iff b p).mp h0)
  have hlt_T : ∀ u ∈ T, u < p := by
    intro u hu
    have : u ≤ T.sup id := Finset.le_sup (f := id) hu
    omega
  have h0_not_img : (0 : ℕ) ∉ (T.erase t).image (fun u : ℕ =>
      if h : p.Prime then
        (have : Fact p.Prime := ⟨h⟩; (((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹).val)
      else 0) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
    simp only [dif_pos hp] at heq
    have hz : ((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹ = 0 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) heq
      simpa using this
    have hdiff : (t : ZMod p) - (u : ZMod p) = 0 :=
      (mul_eq_zero.mp hz).resolve_right (inv_ne_zero hb_ne)
    have htu : (t : ZMod p) = (u : ZMod p) := sub_eq_zero.mp hdiff
    have hmod : t % p = u % p := (ZMod.natCast_eq_natCast_iff' t u p).mp htu
    have ht_lt : t < p := hlt_T t ht
    have hu_lt : u < p := hlt_T u (Finset.mem_of_mem_erase hu)
    rw [Nat.mod_eq_of_lt ht_lt, Nat.mod_eq_of_lt hu_lt] at hmod
    exact (Finset.mem_erase.mp hu).1 hmod.symm
  have hinj : Set.InjOn (fun u : ℕ =>
      if h : p.Prime then
        (have : Fact p.Prime := ⟨h⟩; (((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹).val)
      else 0) (T.erase t) := by
    intro u1 hu1 u2 hu2 heq
    rw [Finset.mem_coe] at hu1 hu2
    dsimp only at heq
    simp only [dif_pos hp] at heq
    have hz : ((t : ZMod p) - (u1 : ZMod p)) * (b : ZMod p)⁻¹ =
        ((t : ZMod p) - (u2 : ZMod p)) * (b : ZMod p)⁻¹ := by
      have := congrArg (Nat.cast : ℕ → ZMod p) heq
      simpa using this
    have hdiff : (t : ZMod p) - (u1 : ZMod p) = (t : ZMod p) - (u2 : ZMod p) :=
      mul_right_cancel₀ (inv_ne_zero hb_ne) hz
    have hu_eq : (u1 : ZMod p) = (u2 : ZMod p) := by linear_combination -hdiff
    have hmod : u1 % p = u2 % p := (ZMod.natCast_eq_natCast_iff' u1 u2 p).mp hu_eq
    have h1_lt : u1 < p := hlt_T u1 (Finset.mem_of_mem_erase hu1)
    have h2_lt : u2 < p := hlt_T u2 (Finset.mem_of_mem_erase hu2)
    rwa [Nat.mod_eq_of_lt h1_lt, Nat.mod_eq_of_lt h2_lt] at hmod
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simp only [Ωp, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | ⟨u, _, rfl⟩
    · exact hp.pos
    · simp only [dif_pos hp]
      exact ZMod.val_lt _
  · dsimp only [Ωp]
    rw [Finset.card_insert_of_notMem h0_not_img, Finset.card_image_of_injOn hinj,
      Finset.card_erase_of_mem ht]
    have : 1 ≤ T.card := Finset.card_pos.mpr ⟨t, ht⟩
    omega
  · intro a hpa hu_cond hmem
    simp only [Ωp, Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h0 | ⟨u, hu, heq⟩
    · exact hpa (Nat.dvd_of_mod_eq_zero h0)
    · simp only [dif_pos hp] at heq
      have ha_zmod : (a : ZMod p) = ((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹ := by
        have h1 : ((a % p : ℕ) : ZMod p) = (a : ZMod p) := by
          rw [ZMod.natCast_mod]
        have h2 := congrArg (Nat.cast : ℕ → ZMod p) heq
        rw [h1] at h2
        simpa using h2.symm
      have hmul : (a : ZMod p) * (b : ZMod p) + (u : ZMod p) = (t : ZMod p) := by
        rw [ha_zmod, mul_assoc, inv_mul_cancel₀ hb_ne, mul_one]
        ring
      have hcast : ((a * b + u : ℕ) : ZMod p) = (t : ZMod p) := by
        push_cast; exact hmul
      exact hu_cond u hu ((ZMod.natCast_eq_natCast_iff' (a * b + u) t p).mp hcast)

private lemma h2_proof :
    ∀ T : Finset ℕ, 0 ∈ T → (∀ p : ℕ, Nat.Prime p → (T.image (fun t : ℕ => t % p)).card < p) →
      ∀ C : ℕ, 0 < C →
      ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
        C * (Nat.log 2 y + 1) ^ T.card *
          (((T.erase 0) ×ˢ (Finset.Ioc y (2 * y) ×ˢ Finset.Ioc y (2 * y))).filter (fun z =>
            ∀ p ∈ Nat.primesLE y, ¬ p ∣ z.2.1 ∧ ¬ p ∣ z.2.2 ∧
              ∀ u ∈ T.erase z.1, (z.2.1 * z.2.2 + u) % p ≠ z.1 % p)).card ≤ y ^ 2 := by
  intro T h0 _ C _
  set k := T.card
  by_cases hk1 : k ≤ 1
  · refine ⟨0, fun y _ => ?_⟩
    have herase : T.erase 0 = ∅ := by
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨t, ht⟩
      have ht_ne : t ≠ 0 := (Finset.mem_erase.mp ht).1
      have ht_T : t ∈ T := Finset.mem_of_mem_erase ht
      have hsub : ({0, t} : Finset ℕ) ⊆ T := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have h2 : 2 ≤ T.card := by
        calc 2 = ({0, t} : Finset ℕ).card := by rw [Finset.card_pair ht_ne.symm]
          _ ≤ T.card := Finset.card_le_card hsub
      omega
    rw [herase]
    simp
  · have hk2 : 2 ≤ k := by omega
    have hk_pos : 1 ≤ k := by omega
    set P0 := max (k + 2) (T.sup id + 2)
    have hP0_1 : 1 < P0 := by omega
    have hP0_k : k < P0 := by omega
    have hP0_sup : T.sup id + 2 ≤ P0 := le_max_right _ _
    set cQ : ℕ := 2 * (P0.factorial + 1)
    obtain ⟨M_poly1, hM_poly1⟩ := poly_le_two_pow_div_five 1 1
    obtain ⟨M_polyk, hM_polyk⟩ := poly_le_two_pow_div_five 1 k
    set K_const : ℕ := 4 * C * k * (20 * cQ) * (20 * k * cQ) ^ k
    set M0 : ℕ := max (max M_poly1 M_polyk)
      (max (20 * k * (Nat.log 2 (P0.factorial + 1) + 10)) (K_const + 10))
    refine ⟨2 ^ M0, ?_⟩
    intro y hy
    set m := Nat.log 2 y
    have hm_ge : M0 ≤ m := Nat.le_log_of_pow_le (by norm_num) hy
    set z := 2 ^ (m / 5)
    have hz_le_y : z ≤ y := by
      have hy0 : y ≠ 0 := by
        have : 1 ≤ 2 ^ M0 := Nat.one_le_pow M0 2 (by norm_num)
        omega
      calc z = 2 ^ (m / 5) := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self m 5)
        _ ≤ y := Nat.pow_log_le_self 2 hy0
    set P := (Finset.Ioc P0 z).filter Nat.Prime
    have hP_sub : P ⊆ Nat.primesLE y := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Ioc] at hp
      exact Nat.mem_primesLE.mpr ⟨le_trans hp.1.2 hz_le_y, hp.2⟩
    have hm_1 : 20 * 1 * (Nat.log 2 (P0.factorial + 1) + 10) ≤ m := by
      have : 20 * k * (Nat.log 2 (P0.factorial + 1) + 10) ≤ m := by omega
      nlinarith
    have hm_k : 20 * k * (Nat.log 2 (P0.factorial + 1) + 10) ≤ m := by omega
    have hpoly1 : (m + 1) ^ 1 ≤ 2 ^ (m / 5) := by
      have := hM_poly1 m (by omega); simpa using this
    have hpolyk : (m + 1) ^ k ≤ 2 ^ (m / 5) := by
      have := hM_polyk m (by omega); simpa using this
    -- Bound B_exact (valid b)
    set B_exact := (Finset.Ioc y (2 * y)).filter (fun b => ∀ p ∈ Nat.primesLE y, ¬ p ∣ b)
    set B_sieve := (Finset.Ioc y (2 * y)).filter (fun b => ∀ p ∈ P, b % p ∉ ({0} : Finset ℕ))
    have hB_sub : B_exact ⊆ B_sieve := by
      intro b hb
      simp only [B_exact, Finset.mem_filter] at hb
      simp only [B_sieve, Finset.mem_filter, Finset.mem_singleton]
      refine ⟨hb.1, fun p hp h0 => hb.2 p (hP_sub hp) (Nat.dvd_of_mod_eq_zero h0)⟩
    have hB_bound : (B_exact.card : ℝ) ≤ 2 * (20 * (cQ : ℝ)) * (y : ℝ) / ((m + 1 : ℝ)) := by
      have hΩ1 : ∀ p ∈ P, (∀ x ∈ ({0} : Finset ℕ), x < p) ∧ ({0} : Finset ℕ).card = 1 := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        exact ⟨fun x hx => by rw [Finset.mem_singleton.mp hx]; exact hpr.pos, Finset.card_singleton 0⟩
      have hsel := selberg_level_bound y P0 1 le_rfl hP0_1 hm_1 hpoly1 (fun _ => {0}) hΩ1
      dsimp only at hsel
      have hcard_le : (B_exact.card : ℝ) ≤ (B_sieve.card : ℝ) := by
        exact_mod_cast Finset.card_le_card hB_sub
      have hsimp : 2 * ((20 * (1 : ℕ) * (cQ : ℝ)) ^ 1) * (y : ℝ) / ((m + 1 : ℝ) ^ 1) =
          2 * (20 * (cQ : ℝ)) * (y : ℝ) / ((m + 1 : ℝ)) := by
        simp [pow_one]
      linarith
    -- Bound card_E via double sum over (t, b)
    set E := ((T.erase 0) ×ˢ (Finset.Ioc y (2 * y) ×ˢ Finset.Ioc y (2 * y))).filter (fun z =>
      ∀ p ∈ Nat.primesLE y, ¬ p ∣ z.2.1 ∧ ¬ p ∣ z.2.2 ∧
        ∀ u ∈ T.erase z.1, (z.2.1 * z.2.2 + u) % p ≠ z.1 % p)
    have hE_sum : (E.card : ℝ) ≤ ∑ t ∈ T.erase 0, ∑ b ∈ B_exact,
        (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k)) := by
      have hE_nat : E.card ≤ ∑ t ∈ T.erase 0, ∑ b ∈ B_exact,
          ((Finset.Ioc y (2 * y)).filter (fun a =>
            ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p)).card := by
        have h1 : E.card = ∑ t ∈ T.erase 0, ∑ a ∈ Finset.Ioc y (2 * y), ∑ b ∈ Finset.Ioc y (2 * y),
            if (∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ¬ p ∣ b ∧
              ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p) then 1 else 0 := by
          rw [Finset.card_eq_sum_ones]
          dsimp only [E]
          rw [Finset.sum_filter, Finset.sum_product]
          apply Finset.sum_congr rfl
          intro t _
          rw [Finset.sum_product]
        rw [h1]
        apply Finset.sum_le_sum
        intro t _
        rw [Finset.sum_comm]
        calc ∑ b ∈ Finset.Ioc y (2 * y), ∑ a ∈ Finset.Ioc y (2 * y),
              (if ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ¬ p ∣ b ∧
                ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p then 1 else 0)
            ≤ ∑ b ∈ Finset.Ioc y (2 * y),
                if (∀ p ∈ Nat.primesLE y, ¬ p ∣ b) then
                  ((Finset.Ioc y (2 * y)).filter (fun a =>
                    ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p)).card
                else 0 := by
              apply Finset.sum_le_sum
              intro b _
              split_ifs with hb_good
              · rw [Finset.card_eq_sum_ones, Finset.sum_filter]
                apply Finset.sum_le_sum
                intro a _
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; exact h2 (fun p hp => ⟨(h1 p hp).1, (h1 p hp).2.2⟩)
                · exact Nat.zero_le _
                · exact le_rfl
              · have hzero : ∀ a ∈ Finset.Ioc y (2 * y),
                    (if ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ¬ p ∣ b ∧
                      ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p then 1 else 0) = 0 := by
                  intro a _
                  rw [if_neg]
                  intro hall
                  exact hb_good (fun p hp => (hall p hp).2.1)
                rw [Finset.sum_eq_zero hzero]
          _ = ∑ b ∈ B_exact, ((Finset.Ioc y (2 * y)).filter (fun a =>
                ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p)).card := by
              rw [← Finset.sum_filter]
      have hE_R : (E.card : ℝ) ≤ ∑ t ∈ T.erase 0, ∑ b ∈ B_exact,
          (((Finset.Ioc y (2 * y)).filter (fun a =>
            ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p)).card : ℝ) := by
        exact_mod_cast hE_nat
      refine le_trans hE_R ?_
      apply Finset.sum_le_sum
      intro t ht
      apply Finset.sum_le_sum
      intro b hb
      have htT : t ∈ T := Finset.mem_of_mem_erase ht
      have hb_cond : ∀ p ∈ Nat.primesLE y, ¬ p ∣ b := (Finset.mem_filter.mp hb).2
      let Ωk : ℕ → Finset ℕ := fun p => insert 0 ((T.erase t).image (fun u : ℕ =>
        if h : p.Prime then
          (have : Fact p.Prime := ⟨h⟩; (((t : ZMod p) - (u : ZMod p)) * (b : ZMod p)⁻¹).val)
        else 0))
      have hΩk : ∀ p ∈ P, (∀ x ∈ Ωk p, x < p) ∧ (Ωk p).card = k := by
        intro p hp
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_gt : P0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hpb : ¬ p ∣ b := hb_cond p (hP_sub hp)
        have hprops := tuple_omega_props T t b P0 p htT hP0_sup hp_pr hp_gt hpb
        exact ⟨hprops.1, hprops.2.1⟩
      have hA_sub : (Finset.Ioc y (2 * y)).filter (fun a =>
          ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p) ⊆
          (Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ωk p) := by
        intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        refine ⟨ha.1, fun p hp => ?_⟩
        have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_gt : P0 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
        have hpb : ¬ p ∣ b := hb_cond p (hP_sub hp)
        have hprops := tuple_omega_props T t b P0 p htT hP0_sup hp_pr hp_gt hpb
        have ha_p := ha.2 p (hP_sub hp)
        exact hprops.2.2 a ha_p.1 ha_p.2
      have hsel := selberg_level_bound y P0 k hk_pos hP0_k hm_k hpolyk Ωk hΩk
      dsimp only at hsel
      have hle_card : (((Finset.Ioc y (2 * y)).filter (fun a =>
          ∀ p ∈ Nat.primesLE y, ¬ p ∣ a ∧ ∀ u ∈ T.erase t, (a * b + u) % p ≠ t % p)).card : ℝ) ≤
          (((Finset.Ioc y (2 * y)).filter (fun a => ∀ p ∈ P, a % p ∉ Ωk p)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hA_sub
      exact le_trans hle_card hsel
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul] at hE_sum
    have hT_le : ((T.erase 0).card : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.erase_subset 0 T)
    have hE_bound : (E.card : ℝ) ≤
        ((4 * (k : ℝ) * (20 * (cQ : ℝ)) * (20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) ^ 2) /
          ((m + 1 : ℝ) ^ (k + 1)) := by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have h1 : ((T.erase 0).card : ℝ) * ((B_exact.card : ℝ) *
          (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k))) ≤
          (k : ℝ) * ((2 * (20 * (cQ : ℝ)) * (y : ℝ) / (m + 1 : ℝ)) *
            (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k))) := by
        have hinner : (B_exact.card : ℝ) *
            (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k)) ≤
            (2 * (20 * (cQ : ℝ)) * (y : ℝ) / (m + 1 : ℝ)) *
            (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k)) :=
          mul_le_mul_of_nonneg_right hB_bound (by positivity)
        exact mul_le_mul hT_le hinner (by positivity) (by positivity)
      have heq : (k : ℝ) * ((2 * (20 * (cQ : ℝ)) * (y : ℝ) / (m + 1 : ℝ)) *
            (2 * ((20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) / ((m + 1 : ℝ) ^ k))) =
          ((4 * (k : ℝ) * (20 * (cQ : ℝ)) * (20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) ^ 2) /
            ((m + 1 : ℝ) ^ (k + 1)) := by
        rw [pow_succ]
        field_simp [hm1_pos.ne']
        ring
      linarith
    have hgoal_R : ((C : ℝ) * ((m + 1 : ℝ) ^ k)) * (E.card : ℝ) ≤ (y : ℝ) ^ 2 := by
      have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hE_bound (show (0 : ℝ) ≤ (C : ℝ) * ((m + 1 : ℝ) ^ k) by positivity)
      have hsimp : ((C : ℝ) * ((m + 1 : ℝ) ^ k)) *
          (((4 * (k : ℝ) * (20 * (cQ : ℝ)) * (20 * (k : ℝ) * (cQ : ℝ)) ^ k) * (y : ℝ) ^ 2) /
            ((m + 1 : ℝ) ^ (k + 1))) =
          ((K_const : ℝ) / (m + 1 : ℝ)) * (y : ℝ) ^ 2 := by
        have hKR : (K_const : ℝ) = 4 * (C : ℝ) * (k : ℝ) * (20 * (cQ : ℝ)) * (20 * (k : ℝ) * (cQ : ℝ)) ^ k := by
          dsimp only [K_const]; push_cast; ring
        rw [hKR, pow_succ]
        field_simp [hm1_pos.ne']
        ring
      rw [hsimp] at hmul
      have hK_le : (K_const : ℝ) / (m + 1 : ℝ) ≤ 1 := by
        rw [div_le_one hm1_pos]
        have : K_const ≤ m + 1 := by omega
        exact_mod_cast this
      have hle_y2 : ((K_const : ℝ) / (m + 1 : ℝ)) * (y : ℝ) ^ 2 ≤ 1 * (y : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hK_le (by positivity)
      linarith
    exact_mod_cast hgoal_R

end A399821H2Proof

theorem OMA.solution : OMA.R_oeis_a399821_R1.H2 := by
  exact A399821H2Proof.h2_proof
