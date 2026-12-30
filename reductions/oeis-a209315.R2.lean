import OMAStatements.S_oeis_a209315

-- Reduction oeis-a209315.R2 of A209315
-- Source: https://oeis.org/A209315, Sun, arXiv:1211.1588, Conjecture 3.38(ii).
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical base and factor lemmas adapted from @kumagi #386678.
-- Source: https://oeis.org/A209312, Sun, arXiv:1211.1588, Conjecture 3.43(ii).
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical multiplication and least-factor lemmas adapted from #386617.
-- Source: https://oeis.org/A209320, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.

/-!
The two prime candidates are N-q and 2q-N, with N odd.
We construct practical q for which BOTH candidates are coprime to N*m.
A short interval of multipliers yields a uniform lower bound with
main term proportional to the density of integers coprime to N.
-/

namespace OMA.R_oeis_a209315_R2
open OMA.S_oeis_a209315 Finset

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


lemma remove_prime (a b : ℕ) (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    {p : ℕ} (hp : p.Prime) (hn : p ∉ S) :
    ((Ioc a b).filter fun z => ∀ r ∈ insert p S, ¬ r ∣ z).card +
      ((Ioc (a/p) (b/p)).filter fun z => ∀ r ∈ S, ¬ r ∣ z).card =
    ((Ioc a b).filter fun z => ∀ r ∈ S, ¬ r ∣ z).card := by
  let T := ((Ioc a b).filter fun z => ∀ r ∈ S, ¬ r ∣ z)
  have hu : ((Ioc a b).filter fun z => ∀ r ∈ insert p S, ¬ r ∣ z) =
      T.filter (fun z => ¬ p ∣ z) := by
    ext z
    simp only [T,mem_filter,forall_mem_insert]
    tauto
  have hv : ((Ioc (a/p) (b/p)).filter fun z => ∀ r ∈ S, ¬ r ∣ z).card =
      (T.filter fun z => p ∣ z).card := by
    apply card_bij (fun z _ => z*p)
    · intro z hz
      obtain ⟨h,h'⟩ := mem_filter.mp hz
      obtain ⟨hl,hu'⟩ := mem_Ioc.mp h
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
        ⟨(Nat.div_lt_iff_lt_mul hp.pos).mp hl,(Nat.le_div_iff_mul_le hp.pos).mp hu'⟩,?_⟩,
        dvd_mul_left _ _⟩
      intro r hr hd
      obtain hd'|hd' := (hS r hr).dvd_mul.mp hd
      · exact h' r hr hd'
      exact hn (((Nat.prime_dvd_prime_iff_eq (hS r hr) hp).mp hd') ▸ hr)
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hp.pos he
    intro y hy
    obtain ⟨h,hd⟩ := mem_filter.mp hy
    obtain ⟨z,hz⟩ := hd
    rw [mul_comm] at hz
    subst y
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    obtain ⟨hl,hu'⟩ := mem_Ioc.mp h₁
    exact ⟨z,mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp.pos).mpr hl,
      (Nat.le_div_iff_mul_le hp.pos).mpr hu'⟩,
      fun r hr hd' => h₂ r hr (dvd_mul_of_dvd_left hd' _)⟩,rfl⟩
  rw [hu,hv,add_comm]
  exact card_filter_add_card_filter_not _

lemma floor_gap (x p : ℕ) (hp : 0 < p) :
    0 ≤ (x:ℚ)/p - ↑(x/p) ∧ (x:ℚ)/p - ↑(x/p) ≤ 1 := by
  constructor
  · rw [sub_nonneg,le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self x p
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity),add_mul,one_mul,add_comm]
  exact_mod_cast (Nat.lt_div_mul_add (a:=x) hp).le


/-- Inclusion and exclusion in an arbitrary interval. The empty subset
has no rounding error. Every other subset costs at most one. -/
theorem discrepancy (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (a b : ℕ) (hab : a ≤ b) :
    |(((Ioc a b).filter fun z => ∀ r ∈ S, ¬ r ∣ z).card : ℚ) -
      ((b:ℚ)-a) * ∏ r ∈ S, (1-1/(r:ℚ))| ≤ 2^S.card-1 := by
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    simp [Nat.card_Ioc,Nat.cast_sub hab]
  | @insert p S hn ih =>
    have hp := hS p (mem_insert_self _ _)
    have hs : ∀ r ∈ S, Nat.Prime r := fun r hr => hS r (mem_insert_of_mem hr)
    let D := ∏ r ∈ S, (1-1/(r:ℚ))
    have h₀ (r : ℕ) (hr : r ∈ S) : 0 ≤ 1-1/(r:ℚ) := by
      have : 1 ≤ (r:ℚ) := by exact_mod_cast (hs r hr).pos
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) this |>.trans (by norm_num))
    have hd : |D| ≤ 1 := by
      rw [abs_of_nonneg (show 0 ≤ D from prod_nonneg h₀)]
      exact prod_le_one h₀ fun r _ => sub_le_self _ (by positivity)
    have he : |(((b:ℚ)/p-↑(b/p))-((a:ℚ)/p-↑(a/p))) * D| ≤ 1 := by
      rw [abs_mul]
      apply mul_le_one₀ _ (abs_nonneg _) hd
      have hx := floor_gap a p hp.pos
      have hy := floor_gap b p hp.pos
      rw [abs_le]
      constructor <;> linarith
    have h₁ := abs_le.mp (ih hs a b hab)
    have h₂ := abs_le.mp (ih hs (a/p) (b/p) (Nat.div_le_div_right hab))
    have h₃ := abs_le.mp he
    have hc := congrArg (Nat.cast : ℕ → ℚ) (remove_prime a b S hs hp hn)
    rw [Nat.cast_add] at hc
    rw [prod_insert hn,card_insert_of_notMem hn,pow_succ,abs_le]
    unfold D at h₃
    simp only [div_eq_mul_inv,one_mul] at h₁ h₂ h₃ ⊢
    constructor <;> linarith

lemma avoid {N m q : ℕ} (ho : Odd N) (hl : q ≤ N) (hu : N ≤ 2*q)
    (hc : q.Coprime N) (hd : ∀ r : ℕ, r.Prime → r ∣ m → ¬r ∣ N → r ∣ q) :
    (N-q).Coprime (N*m) ∧ (2*q-N).Coprime (N*m) := by
  have h (r : ℕ) (hr : r.Prime) (hm : r ∣ N*m) : ¬ r ∣ N-q ∧ ¬ r ∣ 2*q-N := by
    by_cases hn : r ∣ N
    · have hq := hr.coprime_iff_not_dvd.mp (hc.symm.of_dvd_left hn)
      have h₂ := hr.coprime_iff_not_dvd.mp
        (((Nat.coprime_two_left.mpr ho).mul_left hc).symm.of_dvd_left hn)
      exact ⟨fun h => hq ((Nat.dvd_sub_iff_right hl hn).mp h),
        fun h => h₂ ((Nat.dvd_sub_iff_left hu hn).mp h)⟩
    have h₀ := hd r hr ((hr.dvd_mul.mp hm).resolve_left hn) hn
    exact ⟨fun h => hn ((Nat.dvd_sub_iff_left hl h₀).mp h),
      fun h => hn ((Nat.dvd_sub_iff_right hu (dvd_mul_of_dvd_right h₀ _)).mp h)⟩
  exact ⟨Nat.coprime_of_dvd fun r hr h₁ h₂ => (h r hr h₂).1 h₁,
    Nat.coprime_of_dvd fun r hr h₁ h₂ => (h r hr h₂).2 h₁⟩


lemma interval {N L b z : ℕ} (hb : L ≤ b) (hb' : b ≤ 2*L) (hl : 2 ≤ L)
    (hs : N < L*L) (hz : z ∈ Ioc (N/(2*b)+1) (N/(2*b)+1+(N/(4*L)-2))) :
    0 < z ∧ z ≤ b ∧ b*z+2 ≤ N ∧ N+2 ≤ 2*(b*z) := by
  obtain ⟨ha,hc⟩ := mem_Ioc.mp hz
  have hp : 0 < 2*b := by omega
  have hd : N/(4*L) ≤ N/(2*b) := Nat.div_le_div_left (by omega) hp
  have hz' : z+1 ≤ 2*(N/(2*b)) := by omega
  have hx : b*z+2 ≤ N := by
    nlinarith [Nat.mul_le_mul_left b hz', Nat.div_mul_le_self N (2*b)]
  refine ⟨by omega,?_,hx,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < b by omega)
    nlinarith [Nat.mul_le_mul hb hb]
  nlinarith [Nat.mul_le_mul_left (2*b) (show N/(2*b)+2 ≤ z by omega),
    Nat.lt_div_mul_add (a:=N) hp]

/-- The estimate allows m to grow with the target, even when m has
common prime factors with N. The loss term only involves N. -/
theorem rough_count {N m L : ℕ} (ho : Odd N) (hm : 0 < m)
    (hl : 2 ≤ L) (hs : N < L*L) (hu : m^2 ≤ L) :
    ((N/(4*L)-2 : ℕ) : ℚ) * (∏ r ∈ N.primeFactors, (1-1/(r:ℚ))) ≤
    ({q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      (N-q).Coprime (N*m) ∧ (2*q-N).Coprime (N*m)}.ncard : ℚ) +
      (2^N.primeFactors.card-1) := by
  let G := {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      (N-q).Coprime (N*m) ∧ (2*q-N).Coprime (N*m)}
  obtain ⟨b,hb,hb',hb₀,hc,h⟩ := base ho hm hu
  let A := N/(2*b)+1
  let J := N/(4*L)-2
  let S := ((Ioc A (A+J)).filter fun z => ∀ r ∈ N.primeFactors, ¬ r ∣ z)
  have hf : G.Finite := (Set.finite_Iio N).subset fun q hq => by
    have := hq.2.1
    exact show q < N by omega
  have hmap : Set.MapsTo (b*·) (↑S : Set ℕ) G := by
    intro z hz
    obtain ⟨hi,hz'⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂,h₃,h₄⟩ := interval hb hb' hl hs hi
    have hz₀ : z.Coprime N := by
      apply Nat.coprime_of_dvd
      intro r hr hd hn
      exact hz' r (Nat.mem_primeFactors.mpr ⟨hr,hn,ho.pos.ne'⟩) hd
    refine ⟨practical_mul hb₀ h₁ (h₂.trans (Nat.le_succ_of_le (sigma_lower hb₀.1))),h₃,h₄,
      avoid (q:=b*z) ho (by omega) (by omega) (hc.mul_left hz₀) ?_⟩
    exact fun r hr h₁' h₂' => (h r hr h₁' h₂').trans (dvd_mul_right _ _)
  have hcard : S.card ≤ G.ncard := by
    have hi : Set.InjOn (b*·) (↑S : Set ℕ) :=
      fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hb₀.1 he
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard_of_injOn _ hmap hi hf
  have hd := (abs_le.mp (discrepancy N.primeFactors
    (fun r hr => (Nat.mem_primeFactors.mp hr).1) A (A+J) (by omega))).1
  rw [Nat.cast_add,add_sub_cancel_left] at hd
  change -((2:ℚ)^N.primeFactors.card-1) ≤ (S.card:ℚ) - J * _ at hd
  change (J:ℚ) * _ ≤ (G.ncard:ℚ) + _
  linarith [show (S.card:ℚ) ≤ G.ncard by exact_mod_cast hcard]


/-- The j-th odd prime is at least 2j+1. The squared factors telescope. -/
lemma density (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p ∧ Odd p) :
    1 ≤ (2*(S.card:ℚ)+1) * (∏ p ∈ S, (1-1/(p:ℚ)))^2 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert p S hlt ih =>
    have hn : p ∉ S := fun h => (hlt p h).false
    have hS : ∀ r ∈ S, Nat.Prime r ∧ Odd r := fun r hr => hs r (mem_insert_of_mem hr)
    have hp := (hs p (mem_insert_self _ _)).2
    have hcard : S.card ≤ (Ico 1 (p/2)).card := by
      apply card_le_card_of_injOn (fun r => r/2)
      · intro r hr
        have h := hlt r hr
        obtain ⟨a,ha⟩ := hp
        have := (hS r hr).1.two_le
        obtain ⟨b,hb⟩ := (hS r hr).2
        change r/2 ∈ Ico 1 (p/2)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      intro r hr t ht he
      obtain ⟨a,ha⟩ := (hS r hr).2
      obtain ⟨b,hb⟩ := (hS t ht).2
      change r/2 = t/2 at he
      omega
    rw [Nat.card_Ico] at hcard
    have hl : 2*(S.card:ℚ)+3 ≤ p := by
      have := (hs p (mem_insert_self _ _)).1.two_le
      obtain ⟨a,ha⟩ := hp
      exact_mod_cast (show 2*S.card+3 ≤ p by omega)
    have hq : (0:ℚ) < 2*S.card+3 := by positivity
    have h₁ : 2*(S.card:ℚ)+1 ≤ (2*S.card+3)*(1-1/(p:ℚ))^2 := by
      have h₂ : 0 ≤ 1-1/(2*(S.card:ℚ)+3) := by
        rw [sub_nonneg,div_le_iff₀ hq]; linarith [Nat.cast_nonneg (α:=ℚ) S.card]
      calc
        _ ≤ (2*(S.card:ℚ)+3)*(1-1/(2*S.card+3))^2 := by
          field_simp
          linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₂
          (sub_le_sub_left (one_div_le_one_div_of_le hq hl) _) 2) hq.le
    rw [card_insert_of_notMem hn,Nat.cast_add,Nat.cast_one,prod_insert hn,mul_pow,← mul_assoc,
      show 2*((S.card:ℚ)+1)+1=2*S.card+3 by ring]
    exact (ih hS).trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))

lemma error_bound {N : ℕ} (ho : Odd N) :
    (2^N.primeFactors.card)^4 ≤ 16^5*N := by
  let S := N.primeFactors.filter (· < 16)
  have hs : S ⊆ {3,5,7,11,13} := by
    intro r hr
    obtain ⟨hm,hl⟩ := mem_filter.mp hr
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hm
    have h := ho.of_dvd_nat hd
    have h₂ := hp.two_le
    interval_cases r <;> first | decide | exfalso; first | exact (by decide : ¬Nat.Prime _) hp | exact (by decide : ¬Odd _) h
  have hc : S.card ≤ 5 := (card_le_card hs).trans (by decide)
  calc
    _ = ∏ _r ∈ N.primeFactors, (16:ℕ) := by
      rw [prod_const,← pow_mul,mul_comm N.primeFactors.card,pow_mul]; rfl
    _ ≤ ∏ r ∈ N.primeFactors, (if r < 16 then 16 else 1)*r := by
      apply prod_le_prod'
      intro r hr
      have := (Nat.mem_primeFactors.mp hr).1.two_le
      split <;> omega
    _ = 16^S.card * ∏ r ∈ N.primeFactors,r := by
      rw [prod_mul_distrib,← prod_filter,prod_const]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hc)
      (Nat.le_of_dvd ho.pos (Nat.prod_primeFactors_dvd N))


lemma scale_bound {N : ℕ} (hn : 0 < N) :
    let L := N.sqrt+1
    N ≤ 64*(N/(4*L)-2+3)^2 := by
  intro L
  have hl : 0 < L := by unfold L; omega
  have h₀ : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₁ : L^2 ≤ 4*N := by
    unfold L
    nlinarith [Nat.sqrt_le N]
  let J := N/(4*L)-2
  have h₂ : N ≤ 4*L*(J+3) := by
    have h := Nat.lt_mul_div_succ N (show 0 < 4*L by positivity)
    exact h.le.trans (Nat.mul_le_mul_left _ (by unfold J; omega))
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ ≤ (4*L*(J+3))^2 := by simpa [sq] using Nat.pow_le_pow_left h₂ 2
    _ = 16*L^2*(J+3)^2 := by ring
    _ ≤ 16*(4*N)*(J+3)^2 := by gcongr
    _ = _ := by unfold J; ring

lemma absorb {N k g : ℕ} (hn : 2^104 < N) (hx : (2^k)^4 ≤ 16^5*N)
    (h : N ≤ 64*(2*k+1)*(g+3*2^k)^2) : N ≤ 1024*(2*k+1)*g^2 := by
  let x := 2^k
  have hg : x ≤ g := by
    by_contra! hlt
    have hk : 2*k+1 ≤ 2*x := by unfold x; have := Nat.lt_two_pow_self (n:=k); omega
    have h₁ : N ≤ 2048*x^3 := by
      calc
        _ ≤ 64*(2*x)*(x+3*x)^2 := h.trans (by change 64*(2*k+1)*(g+3*x)^2 ≤ _; gcongr)
        _ = _ := by ring
    have h₂ : N^4 ≤ (2^104)*N^3 := by
      calc
        _ ≤ (2048*x^3)^4 := Nat.pow_le_pow_left h₁ 4
        _ = 2048^4*(x^4)^3 := by ring
        _ ≤ 2048^4*(16^5*N)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
        _ = _ := by ring
    rw [pow_succ] at h₂
    exact hn.not_ge (Nat.le_of_mul_le_mul_right (by rwa [mul_comm (N^3)] at h₂)
      (show 0 < N^3 from pow_pos (by omega : 0 < N) 3))
  calc
    _ ≤ 64*(2*k+1)*(g+3*g)^2 := h.trans (by gcongr)
    _ = _ := by ring


lemma clear_density {J g k : ℕ} {D : ℚ} (hd : 1 ≤ (2*(k:ℚ)+1)*D^2)
    (h : (J:ℚ)*D ≤ g+(2^k-1)) (hp : 0 ≤ D) (hu : D ≤ 1) :
    (J+3)^2 ≤ (2*k+1)*(g+3*2^k)^2 := by
  have hx : (1:ℚ) ≤ 2^k := one_le_pow₀ (by norm_num)
  have h' : ((J:ℚ)+3)*D ≤ g+3*2^k := by linarith
  have h₀ : ((J:ℚ)+3)^2 ≤ (2*(k:ℚ)+1)*(g+3*2^k)^2 := by
    calc
      _ ≤ ((J:ℚ)+3)^2 * ((2*(k:ℚ)+1)*D^2) := le_mul_of_one_le_right (by positivity) hd
      _ = (2*(k:ℚ)+1)*(((J:ℚ)+3)*D)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' 2) (by positivity)
  exact_mod_cast h₀

/-- Uniform quantitative result. The number of survivors is at least
sqrt(N / (1024 (2 ω(N)+1))) for every admissible auxiliary modulus. -/
theorem abundance {N m : ℕ} (ho : Odd N) (hn : 2^104 < N) (hm : 0 < m)
    (hu : m^2 ≤ N.sqrt+1) :
    N ≤ 1024*(2*N.primeFactors.card+1)*{q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      (N-q).Coprime (N*m) ∧ (2*q-N).Coprime (N*m)}.ncard^2 := by
  have hp : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
  have h := rough_count ho hm (by omega) (Nat.lt_succ_sqrt N) hu
  have hs (p : ℕ) (hr : p ∈ N.primeFactors) : p.Prime ∧ Odd p :=
    ⟨(Nat.mem_primeFactors.mp hr).1,ho.of_dvd_nat (Nat.mem_primeFactors.mp hr).2.1⟩
  have h₀ (p : ℕ) (hr : p ∈ N.primeFactors) : 0 ≤ 1-1/(p:ℚ) := by
    have hl : 1 ≤ (p:ℚ) := by exact_mod_cast (hs p hr).1.pos
    rw [sub_nonneg,div_le_iff₀ (by linarith : (0:ℚ)<p),one_mul]
    exact hl
  have hi := clear_density (density _ hs) h (prod_nonneg h₀)
    (prod_le_one h₀ fun r _ => sub_le_self _ (by positivity))
  apply absorb hn (error_bound ho)
  rw [mul_assoc 64]
  exact (scale_bound ho.pos).trans (Nat.mul_le_mul_left 64 hi)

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


lemma positive_iff {n N : ℕ} (he : N+1=2*n) :
    0 < a n ↔ ∃ q : ℕ, Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      (N-q).Prime ∧ (2*q-N).Prime := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite :=
    (Set.finite_Iic (N,N)).subset fun ⟨p,q⟩ h => by
      have : p+q+1=2*n := h.1
      exact Prod.mk_le_mk.mpr ⟨by omega,by omega⟩
  unfold a
  rw [Set.ncard_pos hf]
  constructor
  · rintro ⟨⟨p,q⟩,h⟩
    change P n p q at h
    obtain ⟨h₁,h₂,h₃,h₄⟩ := h
    have := h₃.two_le
    have := h₄.two_le
    exact ⟨q,h₂,by omega,by omega,by rwa [show N-q=p by omega],
      by rwa [show 2*q-N=q-p by omega]⟩
  rintro ⟨q,hq,hl,hu,hp,hr⟩
  refine ⟨(N-q,q),?_⟩
  change P n (N-q) q
  exact ⟨by omega,hq,hp,by rwa [show q-(N-q)=2*q-N by omega]⟩


/-- Extend the initial sieve to both cube roots. Prime values equal
to a sieving prime are retained. -/
def H1 : Prop :=
  ∀ N : ℕ, 15 < N → Odd N →
    let m := primorial (Nat.log 16 (N.sqrt+1))
    let G := {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      ((N-q).Coprime (N*m) ∨ (N-q).Prime) ∧ ((2*q-N).Coprime (N*m) ∨ (2*q-N).Prime)}
    (((N/(4*(N.sqrt+1))-2 : ℕ) : ℚ) * (∏ r ∈ N.primeFactors, (1-1/(r:ℚ))) ≤
      (G.ncard:ℚ) + (2^N.primeFactors.card-1)) →
    (2^104 < N → N ≤ 1024*(2*N.primeFactors.card+1)*G.ncard^2) →
    {q ∈ G | (N-q).minFac^3 ≤ N-q ∨ (2*q-N).minFac^3 ≤ 2*q-N}.ncard < G.ncard

/-- Control the union of the two semiprime events after that sieve. -/
def H2 : Prop :=
  ∀ N : ℕ, 15 < N → Odd N →
    let T := {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      N-q < (N-q).minFac^3 ∧ 2*q-N < (2*q-N).minFac^3}
    T.Nonempty → {q ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=N-q) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=2*q-N)}.ncard < T.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209315.main := by
  intro h₁ h₂ n hn
  let N := 2*n-1
  have he : N+1=2*n := by unfold N; omega
  have hN : 15 < N := by omega
  have ho : Odd N := ⟨n-1,by omega⟩
  apply (positive_iff he).mpr
  let m := primorial (Nat.log 16 (N.sqrt+1))
  let G := {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      ((N-q).Coprime (N*m) ∨ (N-q).Prime) ∧ ((2*q-N).Coprime (N*m) ∨ (2*q-N).Prime)}
  have hf : G.Finite := (Set.finite_Iio N).subset fun q hq => by
    have := hq.2.1
    exact show q < N by omega
  have hm : 0 < m := primorial_pos _
  have hu : m^2 ≤ N.sqrt+1 := by
    calc
      _ ≤ (4^Nat.log 16 (N.sqrt+1))^2 := Nat.pow_le_pow_left (primorial_le_four_pow _) 2
      _ = 16^Nat.log 16 (N.sqrt+1) := by
        rw [← pow_mul,mul_comm (Nat.log 16 (N.sqrt+1)),pow_mul]; rfl
      _ ≤ N.sqrt+1 := Nat.pow_log_le_self _ (by omega)
  have hc : {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      (N-q).Coprime (N*m) ∧ (2*q-N).Coprime (N*m)}.ncard ≤ G.ncard := by
    apply Set.ncard_le_ncard _ hf
    rintro q ⟨a,b,c,d,e⟩
    exact ⟨a,b,c,Or.inl d,Or.inl e⟩
  have h₀ : ((N/(4*(N.sqrt+1))-2 : ℕ) : ℚ) * (∏ r ∈ N.primeFactors, (1-1/(r:ℚ))) ≤
      (G.ncard:ℚ) + (2^N.primeFactors.card-1) := by
    have hs : 1 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    exact (rough_count ho hm (by omega) (Nat.lt_succ_sqrt N) hu).trans
      (add_le_add_left (by exact_mod_cast hc) _)
  have h₄ : 2^104 < N → N ≤ 1024*(2*N.primeFactors.card+1)*G.ncard^2 :=
    fun h => (abundance ho h hm hu).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 2))
  have hg : {q ∈ G | (N-q).minFac^3 ≤ N-q ∨ (2*q-N).minFac^3 ≤ 2*q-N}.ncard < G.ncard := h₁ N hN ho h₀ h₄
  let T := {q : ℕ | Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧
      N-q < (N-q).minFac^3 ∧ 2*q-N < (2*q-N).minFac^3}
  have hne : T.Nonempty := by
    by_contra h
    have he' : {q ∈ G | (N-q).minFac^3 ≤ N-q ∨ (2*q-N).minFac^3 ≤ 2*q-N} = G := by
      ext q
      refine ⟨fun h => h.1,fun hq => ⟨hq,?_⟩⟩
      by_contra! hh
      exact h ⟨q,hq.1,hq.2.1,hq.2.2.1,hh⟩
    rw [he'] at hg
    exact hg.false
  have ht : {q ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=N-q) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=2*q-N)}.ncard < T.ncard := h₂ N hN ho hne
  by_contra h
  have he' : {q ∈ T | (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=N-q) ∨
      (∃ r t : ℕ, r.Prime ∧ t.Prime ∧ r ≤ t ∧ t < r^2 ∧ r*t=2*q-N)} = T := by
    ext q
    refine ⟨fun h => h.1,fun hq => ⟨hq,?_⟩⟩
    obtain ⟨a,b,c,d,e⟩ := hq
    by_cases hpr : (N-q).Prime
    · exact Or.inr (prime_pair (by omega) (fun hq' => h ⟨q,a,b,c,hpr,hq'⟩) e)
    exact Or.inl (prime_pair (by omega) hpr d)
  rw [he'] at ht
  exact ht.false

theorem equivalence : (∀ n : ℕ, 8 < n → 0 < a n) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have hw (N : ℕ) (hn : 15 < N) (ho : Odd N) :
      ∃ q : ℕ, Practical q ∧ q+2 ≤ N ∧ N+2 ≤ 2*q ∧ (N-q).Prime ∧ (2*q-N).Prime := by
    obtain ⟨k,hk⟩ := ho
    exact (positive_iff (n:=k+1) (by omega : N+1=2*(k+1))).mp (h _ (by omega))
  constructor
  · intro N hn ho m G _ _
    obtain ⟨q,a,b,c,d,e⟩ := hw N hn ho
    have hf : G.Finite := (Set.finite_Iio N).subset fun q hq => by
      have := hq.2.1
      exact show q < N by omega
    have hg : q ∈ G := ⟨a,b,c,Or.inr d,Or.inr e⟩
    apply Set.ncard_lt_ncard _ hf
    exact ⟨fun _ h => h.1,fun hh =>
      (hh hg).2.elim (prime_survives d).not_ge (prime_survives e).not_ge⟩
  intro N hn ho T _
  obtain ⟨q,a,b,c,d,e⟩ := hw N hn ho
  have hf : T.Finite := (Set.finite_Iio N).subset fun q hq => by
    have := hq.2.1
    exact show q < N by omega
  have ht : q ∈ T := ⟨a,b,c,prime_survives d,prime_survives e⟩
  apply Set.ncard_lt_ncard _ hf
  exact ⟨fun _ h => h.1,fun hh => (hh ht).2.elim (no_product d) (no_product e)⟩

end OMA.R_oeis_a209315_R2
