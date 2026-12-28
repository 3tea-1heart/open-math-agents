import OMAStatements.S_oeis_a209312

-- Reduction oeis-a209312.R2 of A209312
-- Source: https://oeis.org/A209312, Sun, arXiv:1211.1588, Conjecture 3.43(ii).
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical multiplication and least-factor lemmas adapted from #386617.
-- Source: https://oeis.org/A209320, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.

/-!
At odd centres n, manufacture one practical base between L and 2L.
Every positive multiplier up to L coprime to n then gives a different
practical shift whose two endpoints survive a prescribed sieve.
At even centres, odd cofactors yield whole progressions of solutions.
-/

namespace OMA.R_oeis_a209312_R2
open OMA.S_oeis_a209312 Finset


private lemma practical_one : (0 < 1 ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (1:ℕ).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (1:ℕ).divisors ∧ ∑ j ∈ s,j=k) := by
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

private lemma practical_mul_prime {a p : ℕ} (ha : (0 < a ∧ ∀ k : ℕ, k ≤ ∑ j ∈ a.divisors,j →
      ∃ s : Finset ℕ, s ⊆ a.divisors ∧ ∑ j ∈ s,j=k)) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : (0 < (a * p) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (a * p).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (a * p).divisors ∧ ∑ j ∈ s,j=k) := by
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

theorem practical_mul {a t : ℕ} (ha : (0 < a ∧ ∀ k : ℕ, k ≤ ∑ j ∈ a.divisors,j →
      ∃ s : Finset ℕ, s ⊆ a.divisors ∧ ∑ j ∈ s,j=k)) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : (0 < (a*t) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (a*t).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (a*t).divisors ∧ ∑ j ∈ s,j=k) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht1 : t=1
    · simpa [ht1] using ha
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd ht1
    obtain ⟨s,hs⟩ := hd
    have h₀ : 0 < s := by
      by_contra! hh
      rw [show s=0 by omega,mul_zero] at hs
      omega
    have hl : s < t := by nlinarith [hp.two_le]
    have hpr := ih s hl h₀ (by omega)
    have hsum := sum_divisors_mono_of_dvd hpr.1 (dvd_mul_right a s)
    have hp' := Nat.le_of_dvd ht (show p ∣ t from ⟨s,hs⟩)
    rw [hs,mul_comm p,← mul_assoc]
    exact practical_mul_prime hpr hp (by omega)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

lemma binary_base (K : ℕ) : (0 < (2^K) ∧ ∀ k : ℕ, k ≤ ∑ j ∈ (2^K).divisors,j →
      ∃ s : Finset ℕ, s ⊆ (2^K).divisors ∧ ∑ j ∈ s,j=k) := by
  induction K with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have := ih.1
    omega

lemma window {L D : ℕ} (hd : 0 < D) (hl : D^2 ≤ L) :
    ∃ i : ℕ, D ≤ 2^i ∧ L ≤ 2^i*D ∧ 2^i*D ≤ 2*L := by
  have hex : ∃ i : ℕ, L ≤ 2^i*D := ⟨L, Nat.lt_two_pow_self.le.trans
    (Nat.le_mul_of_pos_right _ hd)⟩
  let i := Nat.find hex
  have hi : L ≤ 2^i*D := Nat.find_spec hex
  refine ⟨i,Nat.le_of_mul_le_mul_right (by nlinarith) hd,hi,?_⟩
  cases h : i with
  | zero => simp; nlinarith
  | succ j =>
    have hh : ¬ L ≤ 2^j*D := Nat.find_min hex (m:=j) (show j < i by omega)
    rw [pow_succ]
    nlinarith

/-- The missing prime divisors are incorporated in the base. -/
lemma base {n m L : ℕ} (ho : Odd n) (hm : 0 < m) (hl : m^2 ≤ L) :
    ∃ b : ℕ, L ≤ b ∧ b ≤ 2*L ∧ Practical b ∧ b.Coprime n ∧
      ∀ r : ℕ, r.Prime → r ∣ m → ¬r ∣ n → r ∣ b := by
  let S := m.primeFactors.filter fun r => ¬r ∣ n
  let D := ∏ r ∈ S,r
  have hdm : D ∣ m := (prod_dvd_prod_of_subset S _ (fun r => r)
    (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd m)
  have hd := Nat.pos_of_dvd_of_pos hdm hm
  have hS : D.primeFactors = S := Nat.primeFactors_prod fun r hr =>
    (Nat.mem_primeFactors.mp (mem_filter.mp hr).1).1
  have hc : D.Coprime n := by
    apply Nat.coprime_of_dvd
    intro r hr h₁ h₂
    have h := Nat.mem_primeFactors.mpr ⟨hr,h₁,hd.ne'⟩
    rw [hS] at h
    exact (mem_filter.mp h).2 h₂
  obtain ⟨i,hi,hi',hi''⟩ := window hd ((Nat.pow_le_pow_left (Nat.le_of_dvd hm hdm) 2).trans hl)
  refine ⟨2^i*D,hi',hi'',practical_mul (binary_base i) hd
    (by have := sigma_lower (binary_base i).1; omega),
    ((Nat.coprime_two_left.mpr ho).pow_left i).mul_left hc,?_⟩
  intro r hr h₁ h₂
  have h : r ∈ S := mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr,h₁,hm.ne'⟩,h₂⟩
  rw [← hS] at h
  exact (Nat.mem_primeFactors.mp h).2.1.trans (dvd_mul_left _ _)

lemma avoid {n m p : ℕ} (hp : p < n) (hc : p.Coprime n)
    (hd : ∀ r : ℕ, r.Prime → r ∣ m → ¬r ∣ n → r ∣ p) :
    (n-p).Coprime (n*m) ∧ (n+p).Coprime (n*m) := by
  have h (r : ℕ) (hr : r.Prime) (hm : r ∣ n*m) : ¬ r ∣ n-p ∧ ¬ r ∣ n+p := by
    by_cases hn : r ∣ n
    · have hh : ¬r ∣ p := hr.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hn)
      exact ⟨fun h => hh ((Nat.dvd_sub_iff_right hp.le hn).mp h),
        fun h => hh ((Nat.dvd_add_iff_right hn).mpr h)⟩
    have h₀ := hd r hr ((hr.dvd_mul.mp hm).resolve_left hn) hn
    exact ⟨fun h => hn ((Nat.dvd_sub_iff_left hp.le h₀).mp h),
      fun h => hn ((Nat.dvd_add_iff_left h₀).mpr h)⟩
  exact ⟨Nat.coprime_of_dvd fun r hr h₁ h₂ => (h r hr h₂).1 h₁,
    Nat.coprime_of_dvd fun r hr h₁ h₂ => (h r hr h₂).2 h₁⟩


/-- Exact lower bound from the coprime multipliers in [1,L]. -/
theorem rough_count {n m L : ℕ} (ho : Odd n) (hm : 0 < m)
    (hl : m^2 ≤ L) (hu : 2*L^2+2 ≤ n) :
    ((Icc 1 L).filter fun z => z.Coprime n).card ≤ {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      (n-p).Coprime (n*m) ∧ (n+p).Coprime (n*m)}.ncard := by
  let G := {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      (n-p).Coprime (n*m) ∧ (n+p).Coprime (n*m)}
  let S := ((Icc 1 L).filter fun z => z.Coprime n)
  obtain ⟨b,hb,hb',hb₀,hc,h⟩ := base ho hm hl
  have hf : G.Finite := (Set.finite_Iio n).subset fun p hp => by
    have := hp.2.1
    exact show p < n by omega
  have hmap : Set.MapsTo (b*·) (↑S : Set ℕ) G := by
    intro z hz
    obtain ⟨hz',hz₀⟩ := mem_filter.mp hz
    obtain ⟨hlz,huz⟩ := mem_Icc.mp hz'
    have hp : b*z+2 ≤ n := by nlinarith [Nat.mul_le_mul hb' huz]
    have hs := sigma_lower hb₀.1
    refine ⟨practical_mul hb₀ hlz (by omega),hp,
      avoid (p:=b*z) (by omega) (hc.mul_left hz₀) ?_⟩
    exact fun r hr h₁ h₂ => (h r hr h₁ h₂).trans (dvd_mul_right _ _)
  have hi : Set.InjOn (b*·) (↑S : Set ℕ) :=
    fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb₀.1 he
  simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn _ hmap hi hf

/-- Only prime divisors of n can remove prime multipliers. -/
lemma multiplier_count {n L : ℕ} (hn : 0 < n) (hl : 0 < L) :
    Nat.primeCounting L + 1 ≤ ((Icc 1 L).filter fun z => z.Coprime n).card + Nat.log 2 n := by
  let S := L.primesLE \ n.primeFactors
  have h₀ : 1 ∉ S := fun h => Nat.not_prime_one (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  have hs : insert 1 S ⊆ ((Icc 1 L).filter fun z => z.Coprime n) := by
    intro r hr
    rcases mem_insert.mp hr with he|h
    · subst r
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hl⟩,Nat.coprime_one_left _⟩
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp h
    obtain ⟨hu,hp⟩ := Nat.mem_primesLE.mp h₁
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,hu⟩,hp.coprime_iff_not_dvd.mpr fun hd =>
      h₂ (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)⟩
  have hcard := card_le_card hs
  rw [card_insert_of_notMem h₀] at hcard
  have hlost : n.primeFactors.card ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    calc
      _ = ∏ _r ∈ n.primeFactors, (2:ℕ) := by simp
      _ ≤ ∏ r ∈ n.primeFactors,r := prod_le_prod' fun r hr =>
        (Nat.mem_primeFactors.mp hr).1.two_le
      _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have ht : S.card + (L.primesLE ∩ n.primeFactors).card = Nat.primeCounting L := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_sdiff_add_card_inter _ _
  have : (L.primesLE ∩ n.primeFactors).card ≤ n.primeFactors.card := card_le_card inter_subset_right
  omega

theorem logarithmic_sieve {n : ℕ} (ho : Odd n) (hn : 4 ≤ n) :
    let L := Nat.sqrt ((n-2)/2)
    let m := primorial (Nat.log 16 L)
    Nat.primeCounting L + 1 ≤ {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      (n-p).Coprime (n*m) ∧ (n+p).Coprime (n*m)}.ncard + Nat.log 2 n := by
  intro L m
  have hl : 1 ≤ L := Nat.le_sqrt.mpr (by omega)
  have hm : m^2 ≤ L := by
    calc
      _ ≤ (4^Nat.log 16 L)^2 := Nat.pow_le_pow_left (primorial_le_four_pow _) 2
      _ = 16^Nat.log 16 L := by rw [← pow_mul,mul_comm (Nat.log 16 L),pow_mul]; rfl
      _ ≤ L := Nat.pow_log_le_self _ (by omega)
  have hu : 2*L^2+2 ≤ n := by
    have : L*L ≤ (n-2)/2 := Nat.sqrt_le _
    rw [sq]; omega
  exact (multiplier_count (by omega : 0 < n) hl).trans
    (Nat.add_le_add_right (rough_count ho (primorial_pos _) hm hu) _)


lemma finite_shifts (n : ℕ) : {p | P n p}.Finite :=
  (Set.finite_Iio n).subset fun _ h => h.2.1

lemma exists_shift {n : ℕ} : 0 < a n ↔ ∃ p, P n p :=
  Set.ncard_pos (finite_shifts n)

lemma even_window {b t k : ℕ} (hb : Practical b) (ht : k < t)
    (hk : 2*k ≤ ∑ d ∈ b.divisors,d)
    (hu : t+k ≤ ∑ d ∈ (b*2).divisors,d) :
    k+1 ≤ a (b*(2*t+1)) := by
  let f := fun i : ℕ => b*(2*i+1)
  have h₂ : Practical (b*2) := practical_mul hb (by decide) (by
    have := sigma_lower hb.1
    have := hb.1
    omega)
  have hmap : Set.MapsTo f (↑(range (k+1)) : Set ℕ) {p | P (b*(2*t+1)) p} := by
    intro i hi
    have hi' : i < k+1 := mem_range.mp hi
    refine ⟨practical_mul hb (by omega) (by omega),Nat.mul_lt_mul_of_pos_left (by omega) hb.1,
      Or.inr ⟨?_,?_⟩⟩
    · rw [show b*(2*t+1)-f i = b*2*(t-i) by
        unfold f
        rw [← Nat.mul_sub, mul_assoc, show 2*t+1-(2*i+1)=2*(t-i) by omega]]
      exact practical_mul h₂ (by omega) (by omega)
    rw [show b*(2*t+1)+f i = b*2*(t+i+1) by unfold f; ring]
    exact practical_mul h₂ (by omega) (by omega)
  have hi : Set.InjOn f (↑(range (k+1)) : Set ℕ) := by
    intro i _ j _ he
    have : 2*i+1=2*j+1 := Nat.eq_of_mul_eq_mul_left hb.1 he
    omega
  have h := Set.ncard_le_ncard_of_injOn f hmap hi (finite_shifts _)
  rw [Set.ncard_coe_finset,card_range] at h
  exact h


lemma extend {a d v : ℕ} (ha : Practical (a*d)) (hd : 0 < d) (hv : 0 < v)
    (h : d ∣ v) (hu : v ≤ d*((∑ x ∈ (a*d).divisors,x)+1)) :
    Practical (a*v) := by
  obtain ⟨w,rfl⟩ := h
  rw [← mul_assoc]
  exact practical_mul ha (Nat.pos_of_mul_pos_left hv) (Nat.le_of_mul_le_mul_left hu hd)

/-- One practical shift per complete period of the two endpoint congruences. -/
theorem crt_count {b u d e J : ℕ} (hb : Practical b) (hd : 0 < d) (he : 0 < e)
    (hc : d.Coprime e) (ha : Practical (b*d)) (hf : Practical (b*e))
    (hj : d*e*J < u) (hk : d*e*J ≤ (∑ x ∈ b.divisors,x)+1)
    (hl : u ≤ d*((∑ x ∈ (b*d).divisors,x)+1))
    (hr : u+d*e*J ≤ e*((∑ x ∈ (b*e).divisors,x)+1)) :
    J ≤ a (b*u) := by
  let z := Nat.chineseRemainder hc u (e*u-u)
  have hz : z.val < d*e := Nat.chineseRemainder_lt_mul hc _ _ hd.ne' he.ne'
  have hz' : e ∣ u+z.val := by
    have h : u+z.val ≡ u+(e*u-u) [MOD e] := z.property.2.add_left u
    rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_left u he)] at h
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ :
      ∃ r : ℕ, 0 < r ∧ r ≤ d*e ∧ r ≡ u [MOD d] ∧ e ∣ u+r := by
    by_cases h : z.val=0
    · have h₀ := z.property.1
      rw [h] at h₀ hz'
      rw [add_zero] at hz'
      exact ⟨d*e,by positivity,le_rfl,
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)).trans h₀,dvd_add hz' (dvd_mul_left _ _)⟩
    exact ⟨z.val,by omega,hz.le,z.property.1,hz'⟩
  let f := fun i => b*(r+d*e*i)
  have hmap : Set.MapsTo f (↑(range J) : Set ℕ) {p | P (b*u) p} := by
    intro i hi
    let t := r+d*e*i
    have hpos : 0 < t := by unfold t; omega
    have ht : t ≤ d*e*J := by
      have h := Nat.mul_le_mul_left (d*e) (show i+1 ≤ J from mem_range.mp hi)
      rw [mul_add,mul_one] at h
      unfold t
      omega
    have ht' : t < u := by omega
    have hd' : d ∣ u-t := by
      apply (Nat.modEq_iff_dvd' ht'.le).mp
      have h : d*e*i ≡ 0 [MOD d] := Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
      simpa using h₃.add h
    have he' : e ∣ u+t := by
      unfold t
      rw [← add_assoc]
      exact dvd_add h₄ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    refine ⟨practical_mul hb hpos (ht.trans hk),Nat.mul_lt_mul_of_pos_left ht' hb.1,
      Or.inr ⟨?_,?_⟩⟩
    · change Practical (b*u-b*t)
      rw [← Nat.mul_sub]
      exact extend ha hd (by omega) hd' (by omega)
    change Practical (b*u+b*t)
    rw [← mul_add]
    exact extend hf he (by omega) he' (by omega)
  have hi : Set.InjOn f (↑(range J) : Set ℕ) := by
    intro i _ j _ h
    have hh : r+d*e*i=r+d*e*j := Nat.eq_of_mul_eq_mul_left hb.1 h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d*e) (Nat.add_left_cancel hh)
  have h := Set.ncard_le_ncard_of_injOn f hmap hi (finite_shifts _)
  rw [Set.ncard_coe_finset,card_range] at h
  exact h


lemma sigma_scale {m t : ℕ} (hm : 0 < m) (ht : 0 < t) :
    (∑ d ∈ m.divisors, d)*t ≤ ∑ d ∈ (m*t).divisors,d := by
  have hi : Set.InjOn (fun x : ℕ => x*t) ↑m.divisors :=
    fun _ _ _ _ h => Nat.mul_right_cancel ht h
  have hs : m.divisors.image (· * t) ⊆ (m*t).divisors := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hx).1 t,
      by positivity⟩
  have h := sum_le_sum_of_subset (f:=fun x : ℕ => x) hs
  rw [sum_image hi] at h
  rwa [sum_mul]


/-- Taking consecutive moduli gives a cofactor range quadratic in
the sum of divisors. One may take q maximal with q(q+1) ≤ σ(b). -/
theorem quadratic_window {b u q : ℕ} (hb : Practical b) (hu : 1 < u)
    (hq : 0 < q) (hs : q*(q+1) ≤ ∑ d ∈ b.divisors,d)
    (ht : u ≤ q^2*(∑ d ∈ b.divisors,d)) : 0 < a (b*u) := by
  let S := ∑ d ∈ b.divisors,d
  change q*(q+1) ≤ S at hs
  change u ≤ q^2*S at ht
  by_cases h : u ≤ S
  · apply exists_shift.mpr
    refine ⟨b,hb,by simpa using Nat.mul_lt_mul_of_pos_left hu hb.1,Or.inr ⟨?_,?_⟩⟩
    · rw [show b*u-b=b*(u-1) by rw [Nat.mul_sub,mul_one]]
      exact practical_mul hb (by omega) (by change u-1 ≤ S+1; omega)
    rw [← Nat.mul_succ]
    exact practical_mul hb (by omega) (Nat.succ_le_succ h)
  have ha : Practical (b*q) := practical_mul hb hq (by change q ≤ S+1; nlinarith)
  have hf : Practical (b*(q+1)) := practical_mul hb (by omega) (by change q+1 ≤ S+1; nlinarith)
  apply crt_count (J:=1) hb hq (Nat.succ_pos q) (by simp) ha hf
  · rw [mul_one]; exact lt_of_le_of_lt hs (lt_of_not_ge h)
  · rw [mul_one]; exact Nat.le_succ_of_le hs
  · have hc : S*q ≤ ∑ x ∈ (b*q).divisors,x := sigma_scale hb.1 hq
    nlinarith [Nat.mul_le_mul_left q hc]
  have hc : S*(q+1) ≤ ∑ x ∈ (b*(q+1)).divisors,x := sigma_scale hb.1 (Nat.succ_pos q)
  nlinarith [Nat.mul_le_mul_left (q+1) hc]

theorem quadratic_bound {b u : ℕ} (hb : Practical b) (hu : 1 < u)
    (ht : 5*u ≤ (∑ d ∈ b.divisors,d)^2) : 0 < a (b*u) := by
  let S := ∑ d ∈ b.divisors,d
  change 5*u ≤ S^2 at ht
  have hs : 2 ≤ S := by nlinarith
  let F := fun q : ℕ => q*(q+1) ≤ S
  let q := Nat.findGreatest F S
  have hq : 1 ≤ q := Nat.le_findGreatest (by omega : 1 ≤ S) (show F 1 by unfold F; omega)
  have hf : q*(q+1) ≤ S := Nat.findGreatest_spec (by omega : 1 ≤ S) (show F 1 by unfold F; omega)
  have hn : ¬ F (q+1) := Nat.findGreatest_is_greatest (show q < q+1 by omega) (by nlinarith)
  unfold F at hn
  have hv : S ≤ 5*q^2 := by nlinarith [Nat.mul_le_mul_left q hq]
  exact quadratic_window hb hu hq hf (by change u ≤ q^2*S; nlinarith [Nat.mul_le_mul_right S hv])

lemma prime_pair {p : ℕ} (hp : 1 < p) (hc : ¬p.Prime) (hu : p < p.minFac^3) :
    ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  let r := p.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hr' := hr.two_le
  obtain ⟨t,ht⟩ : r ∣ p := Nat.minFac_dvd p
  have hl : 1 < t := by
    by_contra! h
    have h₀ := Nat.pos_of_mul_pos_left (show 0 < r*t by omega)
    rw [show t=1 by omega,mul_one] at ht
    exact hc (ht.symm ▸ hr)
  have ht' : t < r^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=r)
    rw [← ht,← pow_succ']
    exact hu
  have hle : r ≤ t.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show t ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd t).trans (by rw [ht]; exact dvd_mul_left _ _))
  have hpr : t.Prime := by
    by_contra h
    exact ht'.not_ge ((Nat.pow_le_pow_left hle 2).trans (Nat.minFac_sq_le_self (by omega) h))
  exact ⟨r,t,hr,hpr,hle.trans (Nat.minFac_le (by omega)),ht',ht.symm⟩

lemma prime_survives {p : ℕ} (hp : p.Prime) : p < p.minFac^3 := by
  rw [hp.minFac_eq]
  have := hp.two_le
  nlinarith [Nat.pow_le_pow_right hp.pos (by decide : 2 ≤ 3)]

lemma no_product {p : ℕ} (hp : p.Prime) :
    ¬ ∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=p := by
  rintro ⟨r,t,hr,ht,_,_,rfl⟩
  exact (Nat.not_prime_mul hr.ne_one ht.ne_one) hp


lemma practical_parity {v : ℕ} (hv : Practical v) (hl : 1 < v) : 2 ∣ v := by
  obtain ⟨S,hs,he⟩ := hv.2 2 (hl.trans_le (sigma_lower hv.1))
  by_contra h
  have hsub : S ⊆ {1} := by
    intro d hd
    have hd' := (Nat.mem_divisors.mp (hs hd)).1
    have hp := Nat.pos_of_dvd_of_pos hd' hv.1
    have hu : d ≤ ∑ i ∈ S,i := single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hd
    have hne : d ≠ 2 := fun he => h (he ▸ hd')
    exact mem_singleton.mpr (by omega)
  have := sum_le_sum_of_subset (f:=fun i : ℕ => i) hsub
  simp [he] at this

lemma odd_case {n : ℕ} (hn : 2 < n) (ho : Odd n)
    (hx : ¬ (Practical (n-1) ∧ Practical (n+1))) (ha : 0 < a n) :
    ∃ p : ℕ, Practical p ∧ p+2 ≤ n ∧ (n-p).Prime ∧ (n+p).Prime := by
  obtain ⟨p,hp,hl,h|h⟩ := exists_shift.mp ha
  · have := h.1.two_le
    exact ⟨p,hp,by omega,h⟩
  have h₁ := practical_parity h.2 (by omega)
  have h₂ := hp.1
  obtain ⟨k,hk⟩ := ho
  by_cases he : p=1
  · subst p; exact (hx h).elim
  have := practical_parity hp (by omega)
  omega

lemma even_case {n : ℕ} (hn : 2 < n) (he : Even n)
    (hx : ¬ ((n-1).Prime ∧ (n+1).Prime)) (ha : 0 < a n) :
    ∃ p : ℕ, Practical p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p) := by
  obtain ⟨p,hp,hl,h|h⟩ := exists_shift.mp ha
  · by_cases heq : p=1
    · subst p; exact (hx h).elim
    have := hp.1
    have hd := practical_parity hp (by omega)
    obtain ⟨k,hk⟩ := he
    have hh := h.2.eq_two_or_odd
    omega
  exact ⟨p,hp,hl,h⟩


/-- Find a practical triple at the remaining even centres. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ¬ ((n-1).Prime ∧ (n+1).Prime) →
    (∀ b u q : ℕ, n=b*u → Practical b → 1 < u → 0 < q →
      q*(q+1) ≤ (∑ d ∈ b.divisors,d) → q^2*(∑ d ∈ b.divisors,d) < u) →
    (∀ b t : ℕ, n=b*(2*t+1) → Practical b → 0 < t → (∑ d ∈ (b*2).divisors,d) < t) →
    ∃ p : ℕ, Practical p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p)

/-- Improve the starting sieve to trial division through both cube roots.
A prime equal to a sieving prime is retained. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    let L := Nat.sqrt ((n-2)/2)
    let m := primorial (Nat.log 16 L)
    let G := {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      ((n-p).Coprime (n*m) ∨ (n-p).Prime) ∧ ((n+p).Coprime (n*m) ∨ (n+p).Prime)}
    (4 ≤ n → Nat.primeCounting L + 1 ≤ G.ncard + Nat.log 2 n) →
    {p ∈ G | (n-p).minFac^3 ≤ n-p ∨ (n+p).minFac^3 ≤ n+p}.ncard < G.ncard

/-- Bound the union of the two remaining semiprime events. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    let T := {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      n-p < (n-p).minFac^3 ∧ n+p < (n+p).minFac^3}
    T.Nonempty → {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n-p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n+p)}.ncard < T.ncard

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a209312.main := by
  intro h₁ h₂ h₃ n hn
  rcases Nat.even_or_odd n with he|ho
  · by_cases hx : (n-1).Prime ∧ (n+1).Prime
    · exact exists_shift.mpr ⟨1,practical_one,by omega,Or.inl hx⟩
    by_contra h
    apply h
    suffices h' : ∃ p : ℕ, Practical p ∧ p < n ∧ Practical (n-p) ∧ Practical (n+p) by
      obtain ⟨p,hp,hl,ht⟩ := h'
      exact exists_shift.mpr ⟨p,hp,hl,Or.inr ht⟩
    apply h₁ n hn he hx
    · intro b u q hbu hb hu hq hs
      by_contra! ht
      apply h
      rw [hbu]
      exact quadratic_window hb hu hq hs ht
    intro b t hbt hb ht
    by_contra! hu
    apply h
    rw [hbt]
    exact even_window (k:=0) hb ht (by simp) (by simpa)
  by_cases hx : Practical (n-1) ∧ Practical (n+1)
  · exact exists_shift.mpr ⟨1,practical_one,by omega,Or.inr hx⟩
  let L := Nat.sqrt ((n-2)/2)
  let m := primorial (Nat.log 16 L)
  let G := {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      ((n-p).Coprime (n*m) ∨ (n-p).Prime) ∧ ((n+p).Coprime (n*m) ∨ (n+p).Prime)}
  have hf : G.Finite := (Set.finite_Iio n).subset fun p hp => by
    have := hp.2.1
    exact show p < n by omega
  have h₀ : 4 ≤ n → Nat.primeCounting L + 1 ≤ G.ncard + Nat.log 2 n := by
    intro h
    refine (logarithmic_sieve ho h).trans (Nat.add_le_add_right (Set.ncard_le_ncard ?_ hf) _)
    rintro p ⟨hp,hl,h₁',h₂'⟩
    exact ⟨hp,hl,Or.inl h₁',Or.inl h₂'⟩
  have hg : {p ∈ G | (n-p).minFac^3 ≤ n-p ∨ (n+p).minFac^3 ≤ n+p}.ncard < G.ncard := h₂ n hn ho hx h₀
  let T := {p : ℕ | Practical p ∧ p+2 ≤ n ∧
      n-p < (n-p).minFac^3 ∧ n+p < (n+p).minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he : {p ∈ G | (n-p).minFac^3 ≤ n-p ∨ (n+p).minFac^3 ≤ n+p} = G := by
      ext p
      refine ⟨fun h => h.1,fun hp => ⟨hp,?_⟩⟩
      by_contra! hh
      exact h ⟨p,hp.1,hp.2.1,hh⟩
    rw [he] at hg
    exact hg.false
  have ht : {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n-p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n+p)}.ncard < T.ncard := h₃ n hn ho hx hne
  by_contra h
  have he : {p ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n-p) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=n+p)} = T := by
    ext p
    refine ⟨fun h => h.1,fun hp => ⟨hp,?_⟩⟩
    obtain ⟨ha,hb,hc,hd⟩ := hp
    by_cases hpr : (n-p).Prime
    · exact Or.inr (prime_pair (by omega) (fun hq => h (exists_shift.mpr
        ⟨p,ha,by omega,Or.inl ⟨hpr,hq⟩⟩)) hd)
    exact Or.inl (prime_pair (by omega) hpr hc)
  rw [he] at ht
  exact ht.false

theorem equivalence : (∀ n : ℕ, 2 < n → 0 < a n) ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨fun n hn he hx _ _ => even_case hn he hx (h n hn),?_,?_⟩
  · intro n hn ho hx L m G _
    obtain ⟨p,hp,hl,hu,hv⟩ := odd_case hn ho hx (h n hn)
    have hf : G.Finite := (Set.finite_Iio n).subset fun p hp => by
      have := hp.2.1
      exact show p < n by omega
    have hg : p ∈ G := ⟨hp,hl,Or.inr hu,Or.inr hv⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh =>
      (hh hg).2.elim (prime_survives hu).not_ge (prime_survives hv).not_ge⟩
  intro n hn ho hx T _
  obtain ⟨p,hp,hl,hu,hv⟩ := odd_case hn ho hx (h n hn)
  have hf : T.Finite := (Set.finite_Iio n).subset fun p hp => by
    have := hp.2.1
    exact show p < n by omega
  have ht : p ∈ T := ⟨hp,hl,prime_survives hu,prime_survives hv⟩
  apply Set.ncard_lt_ncard _ hf
  exact ⟨fun _ h => h.1,fun hh => (hh ht).2.elim (no_product hu) (no_product hv)⟩

end OMA.R_oeis_a209312_R2
