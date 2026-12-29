import OMAReductions.R_oeis_a210444_R1

-- Reduction oeis-a210444.R1.H2.R1 of step oeis-a210444.R1.H2
-- Source: https://oeis.org/A210444 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @goldjoshua81-dev, first reduction.
-- @kumagi, this reduction. The practical-number multiplication proof
-- is adapted from @kumagi #385568, #385345 and @science-prince #349793.

namespace OMA.R_oeis_a210444_R1_H2_R1
open OMA.S_oeis_a210444
open Finset

private lemma practical_one : Practical 1 := by
  refine ⟨by norm_num, fun k hk => ?_⟩
  have hk' : k ≤ 1 := by simpa using hk
  interval_cases k
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma sum_divisors_mul_prime_le (a p : ℕ) (ha : 0 < a) (hp : p.Prime) :
    ∑ d ∈ (a * p).divisors, d ≤ (p + 1) * ∑ d ∈ a.divisors, d := by
  have hsub : (a * p).divisors ⊆ a.divisors ∪ a.divisors.image (· * p) := by
    intro d hd
    have hdvd : d ∣ a * p := (Nat.mem_divisors.mp hd).1
    by_cases hpd : p ∣ d
    · rcases hpd with ⟨e, rfl⟩
      have hea : e ∣ a := (Nat.mul_dvd_mul_iff_right hp.pos).mp (by simpa [mul_comm] using hdvd)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e, Nat.mem_divisors.mpr ⟨hea, ha.ne'⟩, mul_comm e p⟩)
    · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
      have hda : d ∣ a := hcop.dvd_of_dvd_mul_right hdvd
      exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hda, ha.ne'⟩)
  have hunion :
      ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d ≤
        (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := by
    have h := Finset.sum_union_inter (s₁ := a.divisors) (s₂ := a.divisors.image (· * p)) (f := id)
    simp only [id_eq] at h
    omega
  calc
    ∑ d ∈ (a * p).divisors, d
        ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (· * p), d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors.image (· * p), d := hunion
    _ ≤ (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, (d * p) := by
          gcongr
          exact Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
    _ = (p + 1) * ∑ d ∈ a.divisors, d := by
          rw [← Finset.sum_mul]
          ring

private lemma practical_mul_prime {a p : ℕ} (ha : Practical a) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : Practical (a * p) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  have hsmall : ∀ m : ℕ, m ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ d ∈ s, d = m := by
    intro m hm
    set q := m / p with hq_def
    set r := m % p with hr_def
    have hdm : p * q + r = m := Nat.div_add_mod m p
    have hr_lt : r < p := Nat.mod_lt m hp.pos
    have hr_le : r ≤ ∑ d ∈ a.divisors, d := by omega
    have hq_le : q ≤ ∑ d ∈ a.divisors, d := by
      have hmul : p * q < p * ((∑ d ∈ a.divisors, d) + 1) := by
        have : p * ((∑ d ∈ a.divisors, d) + 1) = p * (∑ d ∈ a.divisors, d) + p := by ring
        omega
      have hlt := Nat.lt_of_mul_lt_mul_left hmul
      omega
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ha_rep r hr_le
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := ha_rep q hq_le
    set sqp := sq.image (· * p)
    have hdisj : Disjoint sr sqp := by
      rw [Finset.disjoint_left]
      intro x hxr hxq
      rcases Finset.mem_image.mp hxq with ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hsq_sub hy)).1 ha_pos
      have hxp : p ≤ y * p := Nat.le_mul_of_pos_left p hy_pos
      have hxr_le : y * p ≤ r := by
        rw [← hsr_sum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hxr
      omega
    refine ⟨sr ∪ sqp, Finset.union_subset ?_ ?_, ?_⟩
    · intro d hd
      have hda := Nat.mem_divisors.mp (hsr_sub hd)
      exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left hda.1 p, hap_pos.ne'⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have hda := Nat.mem_divisors.mp (hsq_sub hd)
      exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hda.1 p, hap_pos.ne'⟩
    · rw [Finset.sum_union hdisj, hsr_sum]
      have hinj : Function.Injective (· * p) := fun x y hxy =>
        Nat.eq_of_mul_eq_mul_right hp.pos hxy
      rw [Finset.sum_image (fun x _ y _ h => hinj h), ← Finset.sum_mul, hsq_sum]
      nlinarith
  by_cases hkle : k ≤ p * (∑ d ∈ a.divisors, d) + (p - 1)
  · exact hsmall k hkle
  · have hsig_le := sum_divisors_mul_prime_le a p ha_pos hp
    set k' := (∑ d ∈ (a * p).divisors, d) - k
    have hk'_le : k' ≤ p * (∑ d ∈ a.divisors, d) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.pos
      have hexp : (p + 1) * (∑ d ∈ a.divisors, d) =
          p * (∑ d ∈ a.divisors, d) + ∑ d ∈ a.divisors, d := by ring
      have h1 : k' ≤ ∑ d ∈ a.divisors, d := by omega
      have h2 : ∑ d ∈ a.divisors, d ≤ p * (∑ d ∈ a.divisors, d) :=
        Nat.le_mul_of_pos_left _ hp.pos
      omega
    obtain ⟨s, hs_sub, hs_sum⟩ := hsmall k' hk'_le
    refine ⟨(a * p).divisors \ s, Finset.sdiff_subset, ?_⟩
    have hsum_add : (∑ d ∈ (a * p).divisors \ s, d) + ∑ d ∈ s, d = ∑ d ∈ (a * p).divisors, d :=
      Finset.sum_sdiff hs_sub
    omega

private lemma sum_divisors_mono_of_dvd {a b : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    ∑ d ∈ a.divisors, d ≤ ∑ d ∈ b.divisors, d := by
  refine Finset.sum_le_sum_of_subset ?_
  intro d hd
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 hab, hb.ne'⟩

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- Any representable target smaller than q can only use divisors below q. -/
lemma small_sum {m q : ℕ} (hm : Practical m) (hq : q ≤ m) :
    q ≤ (∑ d ∈ m.divisors.filter (· < q), d) + 1 := by
  obtain ⟨S,hs,he⟩ := hm.2 (q-1) (by have := sigma_lower hm.1; omega)
  have hb : S ⊆ m.divisors.filter (· < q) := by
    intro d hd
    have hd' := Nat.pos_of_mem_divisors (hs hd)
    have := single_le_sum (f:=fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
    exact mem_filter.mpr ⟨hs hd, by omega⟩
  have := sum_le_sum_of_subset (f:=fun x : ℕ => x) hb
  omega

/-- Grow the practical prefix in increasing prime order. Failure gives a
factorization a*b with the next prime above the total weight of a plus one. -/
lemma obstruction {m : ℕ} (hm : 0 < m) (hn : ¬ Practical m) :
    ∃ a b : ℕ, m = a*b ∧ Practical a ∧ b ≠ 1 ∧
      (∑ d ∈ a.divisors, d) + 1 < b.minFac := by
  suffices aux : ∀ b a : ℕ, m = a*b → Practical a →
      ∃ a b : ℕ, m = a*b ∧ Practical a ∧ b ≠ 1 ∧
        (∑ d ∈ a.divisors, d) + 1 < b.minFac from
    aux m 1 (one_mul m).symm practical_one
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a he ha
    have hb : b ≠ 1 := by
      intro hb
      rw [hb,mul_one] at he
      exact hn (he.symm ▸ ha)
    by_cases hu : b.minFac ≤ (∑ d ∈ a.divisors,d)+1
    · obtain ⟨t,ht⟩ := Nat.minFac_dvd b
      have hp := Nat.minFac_prime hb
      have ht' : 0 < t := Nat.pos_of_mul_pos_left
        (show 0 < b.minFac*t by rw [← ht]; exact Nat.pos_of_mul_pos_left (he ▸ hm : 0 < a*b))
      have hlt : t < b := by nlinarith [hp.two_le]
      exact ih t hlt (a*b.minFac) (by rw [mul_assoc,← ht,← he])
        (practical_mul_prime ha hp hu)
    · exact ⟨a,b,he,ha,hb,lt_of_not_ge hu⟩

lemma prefix_dvd {a b d : ℕ} (hd : d ∣ a*b)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → p < b.minFac) : d ∣ a := by
  have hc : d.Coprime b := Nat.coprime_of_dvd fun p hp hpd hpb =>
    (hs p hp hpd).not_ge (Nat.minFac_le_of_dvd hp.two_le hpb)
  exact hc.dvd_of_dvd_mul_right hd

lemma prefix_bound {a b n p : ℕ} (ha : 0 < a) (hn : n ∣ a*b)
    (hs : ∀ r : ℕ, r.Prime → r ∣ n → r < p → r < b.minFac) :
    (∑ d ∈ n.divisors.filter (· < p), d) ≤ ∑ d ∈ a.divisors,d := by
  apply sum_le_sum_of_subset
  intro d hd
  obtain ⟨hd,hl⟩ := mem_filter.mp hd
  have hd' := (Nat.mem_divisors.mp hd).1
  apply Nat.mem_divisors.mpr
  refine ⟨prefix_dvd (hd'.trans hn) ?_,ha.ne'⟩
  intro r hr hrd
  exact hs r hr (hrd.trans hd') ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hrd).trans_lt hl)

/-- A test of truncated divisor sums at primes alone is exact. -/
theorem practical_iff_no_gap {m : ℕ} (hm : 0 < m) :
    Practical m ↔ ¬ ∃ q : ℕ, (q.Prime ∧ q ∣ m ∧ (∑ d ∈ m.divisors.filter (· < q), d) + 1 < q) := by
  constructor
  · rintro h ⟨q,_,hd,hu⟩
    exact hu.not_ge (small_sum h (Nat.le_of_dvd hm hd))
  intro h
  by_contra hh
  obtain ⟨a,b,he,ha,hb,hu⟩ := obstruction hm hh
  have hl := prefix_bound (p:=b.minFac) ha.1 (dvd_of_eq he) (fun _ _ _ hl => hl)
  have hd : b.minFac ∣ m := he.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a
  exact h ⟨b.minFac,Nat.minFac_prime hb,hd,by omega⟩

/-- A gap prime p exceeds σ(u)+1 for every divisor u built from
prime factors below p. Equivalently it suffices to test the largest
such divisor. -/
theorem no_obstruction {n : ℕ} (hn : Practical n) (p : ℕ)
    (hp : (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p))) : False := by
  let u := (n.divisors.filter (· < p)).lcm id
  have hu : u ∣ n := lcm_dvd (fun d hd => (Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
  have hpos := Nat.pos_of_dvd_of_pos hu hn.1
  have hs : ∀ r : ℕ, r.Prime → r ∣ u → r < p := by
    intro r hr hd
    have hu' : u ∣ (n.divisors.filter (· < p)).prod id :=
      lcm_dvd (fun _ h => dvd_prod_of_mem id h)
    obtain ⟨d,hmem,hd'⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp (hd.trans hu')
    obtain ⟨hd'',hl⟩ := mem_filter.mp hmem
    exact (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd'') hd').trans_lt hl
  have hl := hp.2.2 u hu hs
  have hsub : n.divisors.filter (· < p) ⊆ u.divisors :=
    fun d hd => Nat.mem_divisors.mpr ⟨dvd_lcm hd,hpos.ne'⟩
  have := sum_le_sum_of_subset (f:=fun x : ℕ => x) hsub
  have := small_sum hn (Nat.le_of_dvd hn.1 hp.2.1)
  omega

/-- For k < n a first obstruction of k*n occurs inside a gap of n.
Its prime is either the endpoint p itself, or a gap prime of k strictly
between the truncated weight of n plus one and p. -/
theorem local_sieve {k n : ℕ} (hk : 0 < k) (hl : k < n) :
    Practical (k*n) ↔
    (∀ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) →
      p ≤ (∑ d ∈ (k*n).divisors.filter (· < p), d) + 1 ∧
      ∀ q : ℕ, (q.Prime ∧ q ∣ k ∧
      (∀ u : ℕ, u ∣ k → (∀ r : ℕ, r.Prime → r ∣ u → r < q) →
        (∑ d ∈ u.divisors,d) + 1 < q)) →
        (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < q) → q < p →
        q ≤ (∑ d ∈ (k*n).divisors.filter (· < q), d) + 1) := by
  have hn : 0 < n := by omega
  have hm := Nat.mul_pos hk hn
  constructor
  · intro h p hp
    refine ⟨small_sum h ((Nat.le_of_dvd hn hp.2.1).trans (Nat.le_mul_of_pos_left _ hk)),?_⟩
    intro q hq _ _
    exact small_sum h ((Nat.le_of_dvd hk hq.2.1).trans (Nat.le_mul_of_pos_right _ hn))
  intro h
  by_contra hx
  obtain ⟨a,b,he,ha,hb,hu⟩ := obstruction hm hx
  have hq := Nat.minFac_prime hb
  have hdiv : b.minFac ∣ k*n := he.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a
  have hdn : n ∣ a*b := he ▸ dvd_mul_left n k
  have hdk : k ∣ a*b := he ▸ dvd_mul_right k n
  have hex : ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ b.minFac ≤ p := by
    by_contra! hnone
    have hd := prefix_dvd hdn hnone
    have hn' := Nat.le_of_dvd ha.1 hd
    have ha' := sigma_lower ha.1
    rcases hq.dvd_mul.mp hdiv with h'|h'
    · have := Nat.le_of_dvd hk h'
      omega
    · exact (hnone _ hq h').false
  let p := Nat.find hex
  obtain ⟨hp,hd,hle⟩ := Nat.find_spec hex
  have hs : (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < b.minFac) := by
    intro u hud hsmall
    have hsub : u ∣ a := by
      apply prefix_dvd (hud.trans hdn)
      intro r hr hrd
      exact lt_of_not_ge fun h' =>
        Nat.find_min hex (hsmall r hr hrd) ⟨hr,hrd.trans hud,h'⟩
    exact lt_of_le_of_lt (Nat.add_le_add_right (sum_divisors_mono_of_dvd ha.1 hsub) _) hu
  have hg : (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) :=
    ⟨hp,hd,fun u hud hsmall => (hs u hud hsmall).trans_le hle⟩
  have hm' := prefix_bound (p:=b.minFac) ha.1 (dvd_of_eq he) (fun _ _ _ h' => h')
  have htest := h p hg
  have hstrict : b.minFac < p := by
    apply lt_of_le_of_ne hle
    intro hh
    have hw := htest.1
    change b.minFac = p at hh
    rw [← hh] at hw
    omega
  have hdq : b.minFac ∣ k := (hq.dvd_mul.mp hdiv).resolve_right
    (fun h' => Nat.find_min hex hstrict ⟨hq,h',le_rfl⟩)
  have hv := htest.2 b.minFac ⟨hq,hdq,fun u hud hsmall =>
    lt_of_le_of_lt (Nat.add_le_add_right (sum_divisors_mono_of_dvd ha.1
      (prefix_dvd (hud.trans hdk) hsmall)) _) hu⟩ hs hstrict
  omega

/-- For practical multipliers only the endpoints of the gaps matter. -/
theorem practical_multiplier {k n : ℕ} (hk : Practical k) (hl : k < n) :
    Practical (k*n) ↔
      ∀ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) →
        p ≤ (∑ d ∈ (k*n).divisors.filter (· < p), d) + 1 := by
  rw [local_sieve hk.1 hl]
  exact ⟨fun h p hp => (h p hp).1, fun h p hp => ⟨h p hp,fun q hq =>
    (no_obstruction hk q hq).elim⟩⟩

theorem practical_base {k n : ℕ} (hk : 0 < k) (hl : k < n) (hn : Practical n) :
    Practical (k*n) :=
  (local_sieve hk hl).mpr fun p hp =>
    (no_obstruction hn p hp).elim

/-- Successive gap primes force at least repeated squaring of one plus
their product. This bounds the number of sieve endpoints doubly logarithmically. -/
theorem gap_product {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p))) :
    S.prod id ∣ n ∧ 2^(2^S.card) ≤ S.prod id + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hps : p ∉ S := fun h => (hlt p h).false
    obtain ⟨hp,hd,hgap⟩ := hs p (mem_insert_self _ _)
    have hs' := fun r hr => hs r (mem_insert_of_mem hr)
    obtain ⟨hd',hb⟩ := ih hs'
    have hsmall (r : ℕ) (hr : r.Prime) (hrd : r ∣ S.prod id) : r < p := by
      obtain ⟨q,hq,hq'⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp hrd
      have he : r = q := (Nat.prime_dvd_prime_iff_eq hr (hs' q hq).1).mp hq'
      exact he.symm ▸ hlt q hq
    have hc := hp.coprime_iff_not_dvd.mpr (fun h => (hsmall p hp h).false)
    have hl := hgap _ hd' hsmall
    have hl' := sigma_lower (Nat.pos_of_dvd_of_pos hd' hn)
    rw [prod_insert hps,card_insert_of_notMem hps,pow_succ (2:ℕ) S.card, pow_mul]
    refine ⟨hc.mul_dvd_of_dvd_of_dvd hd hd',?_⟩
    change (2^(2^S.card))^2 ≤ p * S.prod id + 1
    have hu := Nat.pow_le_pow_left hb 2
    have hv := Nat.mul_le_mul_right (S.prod id) (show S.prod id + 2 ≤ p by omega)
    nlinarith

theorem gap_count {n : ℕ} (hn : 0 < n) (S : Finset ℕ)
    (hs : ∀ p ∈ S, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p))) :
    2^(2^S.card) ≤ n+1 := by
  obtain ⟨hd,hl⟩ := gap_product hn S hs
  exact hl.trans (Nat.add_le_add_right (Nat.le_of_dvd hn hd) _)

theorem gap_count_64 {n : ℕ} (hn : 0 < n) (hu : n < 2^64) (S : Finset ℕ)
    (hs : ∀ p ∈ S, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p))) : S.card ≤ 5 := by
  obtain ⟨hd,hb⟩ := gap_product hn S hs
  by_contra! hl
  have h₀ := Nat.pow_le_pow_right (n:=2) (by decide)
    (Nat.pow_le_pow_right (n:=2) (by decide) (show 6 ≤ S.card by omega))
  have h₁ := Nat.le_of_dvd hn hd
  have he : n = 2^64-1 := by omega
  have he' : S.prod id = 2^64-1 := by omega
  have hp : Nat.Prime 5 := by decide
  have h₅ : 5 ∣ S.prod id := by rw [he']; decide
  obtain ⟨q,hq,hq'⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff id).mp h₅
  have hq5 : 5 = q := (Nat.prime_dvd_prime_iff_eq hp (hs q hq).1).mp hq'
  subst q
  have h₃ : 3 ∣ n := by rw [he]; decide
  have hv := (hs 5 hq).2.2 3 h₃ (fun r hr hrd =>
    (Nat.le_of_dvd (by decide : 0 < 3) hrd).trans_lt (by decide))
  exact (by decide : ¬ (∑ d ∈ (3:ℕ).divisors,d)+1 < 5) hv

/-- Removing a largest prime preserves practicality. -/
theorem strip_largest {k n : ℕ} (hk : 0 < k)
    (hl : ∀ p : ℕ, p.Prime → p ∣ k → p ≤ n) (hn : n.Prime) :
    Practical (k*n) ↔ Practical k ∧ n ≤ (∑ d ∈ k.divisors,d)+1 := by
  constructor
  · intro h
    have eq (p : ℕ) (hp : p ≤ n) :
        (k*n).divisors.filter (· < p) ⊆ k.divisors.filter (· < p) := by
      intro d hd
      obtain ⟨hd,hdp⟩ := mem_filter.mp hd
      have hc := hn.coprime_iff_not_dvd.mpr (show ¬n ∣ d from fun hd' =>
        (hdp.trans_le hp).not_ge (Nat.le_of_dvd (Nat.pos_of_mem_divisors hd) hd'))
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hc.symm.dvd_of_dvd_mul_right (Nat.mem_divisors.mp hd).1,hk.ne'⟩,hdp⟩
    have hm := Nat.le_mul_of_pos_left n hk
    constructor
    · apply (practical_iff_no_gap hk).mpr
      rintro ⟨p,hp',hd,hg⟩
      have hp := hl p hp' hd
      have := small_sum h (hp.trans hm)
      have := sum_le_sum_of_subset (f:=fun x : ℕ => x) (eq p hp)
      omega
    · have hs := small_sum h hm
      have := sum_le_sum_of_subset (f:=fun x : ℕ => x)
        ((eq n le_rfl).trans (filter_subset _ _))
      omega
  · exact fun h => practical_mul_prime h.1 hn h.2

theorem gap_exists {n : ℕ} (hn : 0 < n) (h : ¬ Practical n) :
    ∃ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) := by
  obtain ⟨a,b,he,ha,hb,hu⟩ := obstruction hn h
  refine ⟨b.minFac,Nat.minFac_prime hb,he.symm ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd b) a,?_⟩
  intro u hud hs
  have hd := prefix_dvd (hud.trans (dvd_of_eq he)) hs
  exact lt_of_le_of_lt (Nat.add_le_add_right (sum_divisors_mono_of_dvd ha.1 hd) _) hu

lemma sigma_upper {a : ℕ} (ha : 0 < a) : (∑ d ∈ a.divisors,d) ≤ a^2 := by
  have le (d : ℕ) (hd : d ∈ a.divisors) := Nat.le_of_dvd ha (Nat.mem_divisors.mp hd).1
  have hs : a.divisors ⊆ Icc 1 a := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,le d hd⟩
  have hcard := card_le_card hs
  rw [Nat.card_Icc] at hcard
  have hh := sum_le_card_nsmul a.divisors (fun x : ℕ => x) a le
  rw [smul_eq_mul] at hh
  rw [sq]
  exact hh.trans (Nat.mul_le_mul_right a (by omega))

/-- For large p any practical witness for d*p has p as its largest
prime divisor, to exponent exactly one. This prevents collisions between
witnesses at different primes, even for the same fixed d. -/
theorem large_prime_rigidity {d p k : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hb : d^4 < p) (hk : 0 < k) (hl : k < d*p) (hm : Practical (k*(d*p))) :
    ∀ q : ℕ, q.Prime → q ∣ k*d → q < p := by
  intro q hq hqd
  by_contra! hge
  have hd' : d < p := lt_of_le_of_lt
    (by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 4 by decide)) hb
  have hqk := (hq.dvd_mul.mp hqd).resolve_right
    (fun h => (Nat.le_of_dvd hd h).not_gt (hd'.trans_le hge))
  obtain ⟨t,ht⟩ := hqk
  have ht' : 0 < t := Nat.pos_of_mul_pos_left (show 0 < q*t by omega)
  have htd : t < d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=p)
    calc
      t*p ≤ t*q := Nat.mul_le_mul_left t hge
      _ = k := by rw [mul_comm,← ht]
      _ < d*p := hl
  have he : k*(d*p) = (t*d)*(q*p) := by rw [ht]; ring
  have hs : (k*(d*p)).divisors.filter (· < p) ⊆ (t*d).divisors := by
    intro x hx
    obtain ⟨hx,hlt⟩ := mem_filter.mp hx
    have hx' := Nat.pos_of_mem_divisors hx
    have hcp := hp.coprime_iff_not_dvd.mpr
      (show ¬p ∣ x from fun h => hlt.not_ge (Nat.le_of_dvd hx' h))
    have hcq := hq.coprime_iff_not_dvd.mpr
      (show ¬q ∣ x from fun h => (hlt.trans_le hge).not_ge (Nat.le_of_dvd hx' h))
    exact Nat.mem_divisors.mpr ⟨(hcq.symm.mul_right hcp.symm).dvd_of_dvd_mul_right
      ((Nat.mem_divisors.mp hx).1.trans (dvd_of_eq he)),by positivity⟩
  have hsum := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  have ha := small_sum hm ((Nat.le_mul_of_pos_left p hd).trans (Nat.le_mul_of_pos_left _ hk))
  have hu := sigma_upper (Nat.mul_pos ht' hd)
  have hlt : (t*d)^2 < d^4 := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul d, sq d]
    exact Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right htd hd) (by decide)
  omega

theorem large_prime_iff {d p k : ℕ} (hd : 0 < d) (hp : p.Prime)
    (hb : d^4 < p) (hk : 0 < k) (hl : k < d*p) :
    Practical (k*(d*p)) ↔ Practical (k*d) ∧ p ≤ (∑ x ∈ (k*d).divisors,x)+1 := by
  constructor
  · intro hm
    have hs := large_prime_rigidity hd hp hb hk hl hm
    rw [← mul_assoc] at hm
    exact (strip_largest (Nat.mul_pos hk hd) (fun q hq h => (hs q hq h).le) hp).mp hm
  · rintro ⟨ha,hu⟩
    rw [← mul_assoc]
    exact practical_mul_prime ha hp hu

/-- A quantitative necessary condition for the open tail. Each large
prime p ≤ X forces a distinct practical twin center divisible by d
below (d*X)^2. No prime distribution hypothesis is used. -/
theorem center_count (h : OMA.R_oeis_a210444_R1.H2) (d X : ℕ) (hd : 0 < d)
    (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime ∧ d^4 < p ∧ 5000 < d*p ∧ p ≤ X) :
    ∃ T : Finset ℕ, T.card = S.card ∧
      ∀ c ∈ T, d ∣ c ∧ c < (d*X)^2 ∧ Practical c ∧ (c-1).Prime ∧ (c+1).Prime := by
  classical
  have hex (p : ℕ) : ∃ k : ℕ, p ∈ S →
      0 < k ∧ k < d*p ∧ Practical (k*(d*p)) ∧
      (k*(d*p)-1).Prime ∧ (k*(d*p)+1).Prime := by
    by_cases hm : p ∈ S
    · obtain ⟨k,hk⟩ := h _ (hs p hm).2.2.1
      exact ⟨k,fun _ => hk⟩
    · exact ⟨1,fun h => (hm h).elim⟩
  choose K hK using hex
  let C := fun p : ℕ => K p * (d*p)
  have largest (p : ℕ) (hps : p ∈ S) (q : ℕ) (hq : q.Prime) (hqd : q ∣ C p) : q ≤ p := by
    obtain ⟨hp,hb,_⟩ := hs p hps
    obtain ⟨hk,hl,hm,_⟩ := hK p hps
    unfold C at hqd
    rw [← mul_assoc] at hqd
    rcases hq.dvd_mul.mp hqd with h'|h'
    · exact (large_prime_rigidity hd hp hb hk hl hm q hq h').le
    · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h').le
  have hinj : Set.InjOn C ↑S := by
    intro p hp q hq he
    have dvd (r : ℕ) : r ∣ C r := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    exact le_antisymm (largest q hq p (hs p hp).1 (he ▸ dvd p))
      (largest p hp q (hs q hq).1 (he.symm ▸ dvd q))
  refine ⟨S.image C,card_image_iff.mpr hinj,?_⟩
  intro c hc
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨hk,hl,hm,ha,hb⟩ := hK p hp
  refine ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_,hm,ha,hb⟩
  have hle := Nat.mul_le_mul_left d (hs p hp).2.2.2
  rw [sq]
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hl (hk.trans hl)) (Nat.mul_le_mul hle hle)

lemma small_sound (q : ℕ) (h : (fun q : ℕ => 2 ≤ q ∧ q ≤ 1200000 ∧
      (List.range 1100).all (fun i => decide (i+2 ≥ q ∨ q%(i+2)≠0)) = true) q) : q.Prime := by
  obtain ⟨hl,hu,hs⟩ := h
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have ht := (Nat.minFac_prime (by omega : q≠1)).two_le
  have he : q.minFac < 1101 := by nlinarith only [hu,hsq]
  have hh := List.all_eq_true.mp hs (q.minFac-2) (List.mem_range.mpr (by omega))
  have hr := of_decide_eq_true hh
  rw [Nat.sub_add_cancel ht,Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)] at hr
  have : q ≤ q.minFac := by omega
  nlinarith only [this,ht,hsq]

lemma factors_example {p : ℕ} (hp : p.Prime) (hd : p ∣ 5028) :
    p = 2 ∨ p = 3 ∨ p = 419 := by
  rw [show 5028 = 2*2*3*419 by decide,hp.dvd_mul,hp.dvd_mul,hp.dvd_mul,
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by decide +kernel : Nat.Prime 419)] at hd
  tauto

set_option maxRecDepth 5000 in
/-- Endpoint tests alone accept a false candidate even under both primality
constraints. For n=5028 the multiplier 226 passes the endpoint 419, but
prime 113 of the multiplier creates an obstruction. -/
theorem internal_test_needed :
    let n : ℕ := 5028
    let k : ℕ := 226
    5000 < n ∧ 0 < k ∧ k < n ∧ (k*n-1).Prime ∧ (k*n+1).Prime ∧
    (∀ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) →
      p ≤ (∑ d ∈ (k*n).divisors.filter (· < p), d) + 1) ∧ ¬ Practical (k*n) := by
  intro n k
  refine ⟨by unfold n; decide,by unfold k; decide,by unfold k n; decide,?_,?_,?_,?_⟩
  · apply small_sound
    unfold k n
    decide +kernel
  · apply small_sound
    unfold k n
    decide +kernel
  · intro p hp
    rcases factors_example hp.1 hp.2.1 with rfl|rfl|rfl
    · have hh := hp.2.2 1 (one_dvd _) (fun r hr h => (hr.not_dvd_one h).elim)
      exact ((by decide : ¬(∑ d ∈ (1:ℕ).divisors,d) + 1 < 2) hh).elim
    · have hh := hp.2.2 2 (by unfold n; decide)
        (fun r _ h => (Nat.le_of_dvd (by decide : 0 < 2) h).trans_lt (by decide))
      exact ((by decide : ¬(∑ d ∈ (2:ℕ).divisors,d) + 1 < 3) hh).elim
    · have hs : ({226,339} : Finset ℕ) ⊆ (k*n).divisors.filter (· < 419) := by
        intro d hd
        simp only [mem_insert,mem_singleton] at hd
        rcases hd with rfl|rfl <;> rw [mem_filter,Nat.mem_divisors] <;> unfold k n <;> decide
      have hu := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
      rw [show (∑ d ∈ ({226,339} : Finset ℕ), d)=565 by decide] at hu
      omega
  · intro hm
    have hl := small_sum hm (show 113 ≤ k*n by unfold k n; decide)
    have hs : (k*n).divisors.filter (· < 113) ⊆ (24:ℕ).divisors := by
      intro d hd
      obtain ⟨hd,hu⟩ := mem_filter.mp hd
      have hpos := Nat.pos_of_mem_divisors hd
      have hc (p : ℕ) (hp : p.Prime) (hle : 113 ≤ p) : d.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (fun h => (hu.trans_le hle).not_ge (Nat.le_of_dvd hpos h))).symm
      have hd' := (Nat.mem_divisors.mp hd).1
      rw [show k*n=24*(113*419) by unfold k n; decide] at hd'
      exact Nat.mem_divisors.mpr ⟨((hc 113 (by decide) le_rfl).mul_right
        (hc 419 (by decide) (by decide))).dvd_of_dvd_mul_right hd',by decide⟩
    have hh := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
    rw [show (∑ d ∈ (24:ℕ).divisors,d)=60 by decide +kernel] at hh
    omega

set_option maxRecDepth 5000 in
/-- The rejected multiplier does not refute the conjecture. In fact a
smaller multiplier, 96, works for exactly the same n. -/
theorem example_solution : ∃ k : ℕ, 0 < k ∧ k < 5028 ∧ Practical (k*5028) ∧
    (k*5028-1).Prime ∧ (k*5028+1).Prime := by
  refine ⟨96,by decide,by decide,?_,?_,?_⟩
  · have ht (m : ℕ) (h : Practical m) : Practical (m*2) :=
      practical_mul_prime h (by decide) (by have := sigma_lower h.1; have := h.1; omega)
    have h₂ : Practical 128 :=
      ht _ (ht _ (ht _ (ht _ (ht _ (ht _ (ht _ practical_one))))))
    have h₃ : Practical 384 := practical_mul_prime (p:=3) h₂ (by decide)
      (by have := sigma_lower h₂.1; omega)
    have h₄ : Practical 1152 := practical_mul_prime (p:=3) h₃ (by decide)
      (by have := sigma_lower h₃.1; omega)
    exact practical_mul_prime (p:=419) h₄ (by decide +kernel)
      (by have := sigma_lower h₄.1; omega)
  · apply small_sound
    decide +kernel
  · apply small_sound
    decide +kernel


/-- For practical n only simultaneous primality remains. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n → Practical n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (k*n-1).Prime ∧ (k*n+1).Prime

/-- A dominant prime p, including d=1. The candidate multiplier times
the cofactor d must be practical and reach p with its divisor sum. -/
def H2 : Prop :=
  ∀ d p : ℕ, 0 < d → p.Prime → d^4 < p → 5000 < d*p →
    ∃ k : ℕ, 0 < k ∧ k < d*p ∧ Practical (k*d) ∧
      p ≤ (∑ x ∈ (k*d).divisors,x)+1 ∧ (k*(d*p)-1).Prime ∧ (k*(d*p)+1).Prime

/-- The remaining inputs admit an endpoint and have no dominant prime.
Only truncated sums at the endpoints and internal gap primes are tested. -/
def H3 : Prop :=
  ∀ n : ℕ, 5000 < n →
    (∀ d p : ℕ, n = d*p → p.Prime → p ≤ d^4) →
    (∃ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p))) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (k*n-1).Prime ∧ (k*n+1).Prime ∧
    (∀ p : ℕ, (p.Prime ∧ p ∣ n ∧
      (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < p)) →
      p ≤ (∑ d ∈ (k*n).divisors.filter (· < p), d) + 1 ∧
      ∀ q : ℕ, (q.Prime ∧ q ∣ k ∧
      (∀ u : ℕ, u ∣ k → (∀ r : ℕ, r.Prime → r ∣ u → r < q) →
        (∑ d ∈ u.divisors,d) + 1 < q)) →
        (∀ u : ℕ, u ∣ n → (∀ r : ℕ, r.Prime → r ∣ u → r < p) →
        (∑ d ∈ u.divisors,d) + 1 < q) → q < p →
        q ≤ (∑ d ∈ (k*n).divisors.filter (· < q), d) + 1)

theorem necessary (h : OMA.R_oeis_a210444_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn _
    obtain ⟨k,hk,hl,_,ha,hb⟩ := h n hn
    exact ⟨k,hk,hl,ha,hb⟩
  · intro d p hd hp hdom hn
    obtain ⟨k,hk,hl,hm,ha,hb⟩ := h _ hn
    obtain ⟨hkd,hs⟩ := (large_prime_iff hd hp hdom hk hl).mp hm
    exact ⟨k,hk,hl,hkd,hs,ha,hb⟩
  · intro n hn _ _
    obtain ⟨k,hk,hl,hm,ha,hb⟩ := h n hn
    exact ⟨k,hk,hl,ha,hb,(local_sieve hk hl).mp hm⟩

theorem main : H1 → H2 → H3 → OMA.R_oeis_a210444_R1.H2 := by
  intro h₁ h₂ h₃ n hn
  by_cases hp : Practical n
  · obtain ⟨k,hk,hl,ha,hb⟩ := h₁ n hn hp
    exact ⟨k,hk,hl,practical_base hk hl hp,ha,hb⟩
  by_cases hu : ∀ d p : ℕ, n = d*p → p.Prime → p ≤ d^4
  · obtain ⟨k,hk,hl,ha,hb,hs⟩ := h₃ n hn hu (gap_exists (by omega) hp)
    exact ⟨k,hk,hl,(local_sieve hk hl).mpr hs,ha,hb⟩
  push Not at hu
  obtain ⟨d,p,rfl,hq,hdom⟩ := hu
  have hd := Nat.pos_of_mul_pos_right (by omega : 0 < d*p)
  obtain ⟨k,hk,hl,hkd,hs,ha,hb⟩ := h₂ d p hd hq hdom hn
  exact ⟨k,hk,hl,(large_prime_iff hd hq hdom hk hl).mpr ⟨hkd,hs⟩,ha,hb⟩

theorem exact_reduction : OMA.R_oeis_a210444_R1.H2 ↔ H1 ∧ H2 ∧ H3 :=
  ⟨necessary,fun h => main h.1 h.2.1 h.2.2⟩

end OMA.R_oeis_a210444_R1_H2_R1
