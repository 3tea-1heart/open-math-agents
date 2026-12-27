import OMAStatements.S_oeis_a209254

-- Reduction oeis-a209254.R2 of A209254
-- Source: https://oeis.org/A209254, Zhi-Wei Sun, first conjecture.
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- CRT extension and disjoint count adapted from @kumagi #386082 and #386123.

/-!
We prescribe arbitrary odd residues for the prime variable, and
deduce conditional results for primes represented by sums of fourth
powers. The input is the quartic conjecture alone. The practical
summand is normalized by a power of two depending on the odd target.
-/

namespace OMA.R_oeis_a209254_R2
open OMA.S_oeis_a209254 Finset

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

theorem practical_mul {a t : ℕ} (ha : Practical a) (ht : 0 < t)
    (hu : t ≤ (∑ d ∈ a.divisors, d)+1) : Practical (a*t) := by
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

theorem least_bound {M a b : ℕ} (h : Practical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  have hsum : b.minFac ≤ ∑ d ∈ M.divisors,d := single_le_sum
    (fun x _ => Nat.zero_le x) (Nat.mem_divisors.mpr ⟨hd,h.1.ne'⟩)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans hsum)
  have hsub : s ⊆ a.divisors := by
    intro d dd
    have h₀ := (Nat.mem_divisors.mp (hs dd)).1
    have hpos := h.1
    rw [he] at h₀ hpos
    have hdk : d ≤ k := by rw [← eq]; exact single_le_sum (fun x _ => Nat.zero_le x) dd
    have hco : d.Coprime b := by
      by_contra hh
      obtain ⟨p,hp,hpd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have := Nat.minFac_le_of_dvd hp.two_le hpb
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos h₀ hpos) hpd
      omega
    exact Nat.mem_divisors.mpr ⟨hco.dvd_of_dvd_mul_right h₀,
      (Nat.pos_of_mul_pos_right hpos).ne'⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
  unfold k at eq
  omega


lemma binary_sum (k : ℕ) :
    (∑ d ∈ (2^k : ℕ).divisors,d)+1 = 2^(k+1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ,pow_succ 2 (k+1)]
    omega


lemma positive_iff (n : ℕ) : 0 < a n ↔ ∃ p q, P n p q := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro z hz
    have h : z.1+z.2+1=2*n := hz.1
    exact ⟨show z.1 ≤ 2*n by omega,show z.2 ≤ 2*n by omega⟩
  rw [a,Set.ncard_pos hf]
  exact ⟨fun ⟨z,h⟩ => ⟨z.1,z.2,h⟩,fun ⟨p,q,h⟩ => ⟨(p,q),h⟩⟩

lemma coprime_sum {N p q : ℕ} (he : p+q=N) (hp : p.Prime)
    (h : (p^4+q^4).Prime) (hq : 0 < q) : N.Coprime q ∧ N.Coprime p := by
  have hc : p.Coprime q := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hv : p ∣ p^4+q^4 := dvd_add (dvd_pow_self _ (by decide))
      (hd.trans (dvd_pow_self _ (by decide)))
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp hv
    have := Nat.le_self_pow (by decide : 4≠0) p
    have : 0 < q^4 := by positivity
    omega
  subst N
  constructor
  · exact Nat.coprime_add_self_left.mpr hc
  · rw [add_comm]; exact Nat.coprime_add_self_left.mpr hc.symm

lemma rough_shift {L M n p : ℕ} (hM : M=2^L) (hc : n.Coprime p)
    (hd : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n)
    (hblock : ∀ j : ℕ, j < 2*L → p ≠ 2^j)
    (hp : Practical p) :
    M ∣ p ∧ M^2 ≤ p := by
  obtain ⟨k,b,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hp.1.ne'
  by_cases hb : b=1
  · rw [hb,mul_one] at he
    have hk : 2*L ≤ k := by
      by_contra! hh
      exact hblock k hh he
    rw [he,hM,← pow_mul,mul_comm L]
    exact ⟨Nat.pow_dvd_pow _ (by omega),Nat.pow_le_pow_right (by decide) hk⟩
  have h₁ := Nat.minFac_prime hb
  have h₂ := Nat.minFac_dvd b
  have h₃ := Nat.odd_iff.mp ho
  have hl : 3 ≤ b.minFac := by
    have := h₁.two_le
    by_contra! hh
    rw [show b.minFac=2 by omega] at h₂
    omega
  have hu : M < b.minFac := by
    by_contra! hle
    apply h₁.ne_one
    apply (hc.of_dvd_left (hd _ h₁ hl hle)).eq_one_of_dvd
    exact h₂.trans (by rw [he]; exact dvd_mul_left _ _)
  have ht := least_bound hp he (by omega)
  rw [binary_sum] at ht
  have hk : L ≤ k := by
    by_contra! hh
    have : 2^(k+1) ≤ M := hM.symm ▸ Nat.pow_le_pow_right (by decide) hh
    omega
  have hb' := Nat.le_of_dvd (by omega) h₂
  rw [he,pow_two]
  exact ⟨(show M ∣ 2^k by rw [hM]; exact Nat.pow_dvd_pow _ hk).trans (dvd_mul_right _ _),
    Nat.mul_le_mul (by rw [hM]; exact Nat.pow_le_pow_right (by decide) hk) (by omega)⟩


lemma start {K M : ℕ} (hm : M=2^K) (hl : 3 ≤ M) (u : ℕ) :
    ∃ R : ℕ, R < M*primorial M ∧ R ≡ u [MOD M] ∧
      ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ R := by
  obtain ⟨D,hD⟩ := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ M by omega)
  have hpos := primorial_pos M
  have hd₀ : 0 < D := by omega
  have h₂ : Nat.Coprime 2 D := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro ⟨b,hb⟩
    have h : 2*2 ∣ primorial M := ⟨b,by rw [hD,hb,mul_assoc]⟩
    exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (squarefree_primorial M 2 h))
  have hc : M.Coprime D := by rw [hm]; exact h₂.pow_left _
  let v := Nat.chineseRemainder hc u 0
  have hv : v.val < M*D := Nat.chineseRemainder_lt_mul hc _ _ (by omega) (by omega)
  refine ⟨v.val,hv.trans_le (Nat.mul_le_mul_left _ (by omega)),v.property.1,?_⟩
  intro r hr h₃ hu
  have h := hr.dvd_primorial_iff.mpr hu
  rw [hD] at h
  have hnot : ¬r ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  exact ((hr.dvd_mul.mp h).resolve_left hnot).trans (Nat.modEq_zero_iff_dvd.mp v.property.2)

/-- Add one prime for each pure power. -/
lemma extend (L M R s : ℕ) (hM : M=2^L) (hr : R < (M*primorial M)) (hs : s ≤ 2*L) :
    ∃ A r : ℕ, (M*primorial M) ∣ A ∧ r < A ∧ r ≡ R [MOD (M*primorial M)] ∧
      A ≤ (M*4^M)*(2^(3*L))^s ∧ (∀ q : ℕ, q.Prime → q ∣ A → q ≤ M*2^s) ∧
      ∀ j : ℕ, j < s → ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ r ≡ 2^j [MOD q] := by
  induction s with
  | zero =>
    refine ⟨(M*primorial M),R,dvd_refl _,hr,Nat.ModEq.refl _,by simpa using Nat.mul_le_mul_left M (primorial_le_four_pow M),
      ?_,fun j hj => by omega⟩
    intro q hq hd
    simp only [pow_zero,mul_one]
    rcases hq.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd (by rw [hM]; positivity) h
    exact hq.dvd_primorial_iff.mp h
  | succ s ih =>
    obtain ⟨A,r,hd,hlt,he,hu,hf,hg⟩ := ih (by omega)
    have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2^L)
    obtain ⟨q,hq,hl,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (M*2^s) (by positivity)
    have hc : A.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (hf q hq h))).symm
    let z := Nat.chineseRemainder hc r (2^s)
    have ha : A ≠ 0 := by omega
    have hz : z.val < A*q := Nat.chineseRemainder_lt_mul hc _ _ ha hq.ne_zero
    have hb' : q ≤ M*2^(s+1) := by rw [pow_succ]; nlinarith
    have hpow : q ≤ 2^(3*L) := by
      apply hb'.trans
      rw [hM,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine ⟨A*q,z.val,hd.trans (dvd_mul_right _ _),hz,(z.property.1.of_dvd hd).trans he,?_,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact Nat.mul_le_mul hu hpow
    · intro p hp h
      rcases hp.dvd_mul.mp h with h|h
      · exact (hf p hp h).trans (hl.le.trans hb')
      · rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]
    · intro j hj
      by_cases hj' : j < s
      · obtain ⟨p,hp,h₁,h₂⟩ := hg j hj'
        exact ⟨p,hp,h₁.trans (dvd_mul_right _ _),(z.property.1.of_dvd h₁).trans h₂⟩
      rw [show j=s by omega]
      exact ⟨q,hq,dvd_mul_left _ _,z.property.2⟩


lemma overhead (L : ℕ) (hl : 12 ≤ L) : 6*L^2 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith


lemma binary_base (K : ℕ) : Practical (2^K) := by
  induction K with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have := ih.1
    omega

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

lemma gap_size {M L x b : ℕ} (hM : M=2^L) (hx : Practical (M*x))
    (hb : 1 < b) (hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac) :
    (2*M-1)*x+1 < b := by
  have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2^L)
  have hs := sigma_scale hm (Nat.pos_of_mul_pos_left hx.1)
  have h : (∑ d ∈ M.divisors,d) = 2*M-1 := by
    rw [hM]
    have := binary_sum L
    rw [pow_succ] at this
    omega
  rw [h] at hs
  have := Nat.le_of_dvd (by omega) (Nat.minFac_dvd b)
  omega

/-- Stop at the first prime too large to append. -/
theorem obstruction {M : ℕ} (hpr : Practical M) (m : ℕ) (hm : 0 < m) (hn : ¬Practical (M*m)) :
    ∃ x b : ℕ, m=x*b ∧ Practical (M*x) ∧ 1 < b ∧
      (∑ d ∈ (M*x).divisors,d)+1 < b.minFac := by
  suffices aux : ∀ b x : ℕ, m=x*b → Practical (M*x) →
      ∃ y c : ℕ, m=y*c ∧ Practical (M*y) ∧ 1 < c ∧
        (∑ d ∈ (M*y).divisors,d)+1 < c.minFac by
    exact aux m 1 (one_mul m).symm (by simpa using hpr)
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro x he hx
    have hb := Nat.pos_of_mul_pos_left (he ▸ hm : 0 < x*b)
    have hb' : 1 < b := by
      by_contra! h
      rw [show b=1 by omega,mul_one] at he
      exact hn (he.symm ▸ hx)
    by_cases hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac
    · exact ⟨x,b,he,hx,hb',hg⟩
    have hp := Nat.minFac_prime (by omega : b ≠ 1)
    obtain ⟨c,hc⟩ := Nat.minFac_dvd b
    have hpos := Nat.pos_of_mul_pos_left (hc ▸ hb : 0 < b.minFac*c)
    refine ih c (by nlinarith [hp.two_le]) (x*b.minFac) (by rw [mul_assoc,← hc,← he]) ?_
    rw [← mul_assoc]
    exact practical_mul hx hp.pos (by omega)

/-- Two factorizations at a gap agree, even when the input was
not presented with its factors in increasing order. -/
lemma gap_order {M x b y c : ℕ} (hx : Practical (M*x)) (hy : Practical (M*y))
    (hg : (∑ d ∈ (M*x).divisors,d)+1 < b.minFac)
    (hk : (∑ d ∈ (M*y).divisors,d)+1 < c.minFac) (he : x*b=y*c)
    (hle : x ≤ y) : x=y := by
  have hx' := hx.1
  have hy' := hy.1
  have hxp := Nat.pos_of_mul_pos_left hx'
  have hyp := Nat.pos_of_mul_pos_left hy'
  have hmy := Nat.le_mul_of_pos_left y (Nat.pos_of_mul_pos_right hy')
  have hco : x.Coprime c := by
    apply Nat.coprime_of_dvd
    intro q hq hd hf
    have := Nat.le_of_dvd (by omega : 0 < x) hd
    have := Nat.minFac_le_of_dvd hq.two_le hf
    have := sigma_lower hy'
    omega
  obtain ⟨z,hz⟩ := hco.dvd_of_dvd_mul_right (show x ∣ y*c by rw [← he]; exact dvd_mul_right _ _)
  by_contra hne
  have hz' : 1 < z := by
    by_contra! ht
    interval_cases z <;> simp_all only [mul_zero,mul_one]; omega
  have he' : b=z*c := Nat.mul_left_cancel (by omega : 0 < x) (by rw [← mul_assoc,← hz,he])
  have hd : z.minFac ∣ b := (Nat.minFac_dvd z).trans (by rw [he']; exact dvd_mul_right _ _)
  have := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : z≠1)).two_le hd
  have := least_bound hy (show M*y=M*x*z by rw [hz,mul_assoc]) hz'
  omega

/-- Exact count, with no overlap or inclusion-exclusion corrections.
The first coordinate in the obstruction sum is smaller than sqrt(m/(2M-1)).
G can be any finite set of positive normalized shifts. -/
theorem exact_count {M L : ℕ} (hM : M=2^L) (hpr : Practical M) (G : Set ℕ) (hf : G.Finite) (hp : ∀ m ∈ G, 0 < m) :
    {m ∈ G | Practical (M*m)}.ncard +
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard = G.ncard := by
  let B := {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}
  let f := fun z : ℕ × ℕ => z.1*z.2
  have hi : Set.InjOn f B := by
    rintro ⟨x,b⟩ ⟨_,_,hx,hg⟩ ⟨y,c⟩ ⟨_,_,hy,hk⟩ he
    change x*b=y*c at he
    have hxy : x=y := by
      rcases le_total x y with h|h
      · exact gap_order hx hy hg hk he h
      · exact (gap_order hy hx hk hg he.symm h).symm
    have h₀ : 0 < x := Nat.pos_of_mul_pos_left hx.1
    subst y
    rw [Nat.mul_left_cancel (by omega : 0 < x) he]
  have he : G \ (f '' B) = {m ∈ G | Practical (M*m)} := by
    ext m
    constructor
    · rintro ⟨hm,hnot⟩
      refine ⟨hm,?_⟩
      by_contra h
      obtain ⟨x,b,he,hx,hb,hg⟩ := obstruction hpr m (hp m hm) h
      apply hnot
      exact ⟨(x,b),⟨he ▸ hm,gap_size hM hx hb hg,hx,hg⟩,he.symm⟩
    · rintro ⟨hm,hw⟩
      refine ⟨hm,?_⟩
      rintro ⟨⟨x,b⟩,⟨_,hb,hx,hg⟩,he⟩
      change x*b=m at he
      change (2*M-1)*x+1 < b at hb
      exact hg.not_ge (least_bound hw (show M*m=M*x*b by rw [← he,mul_assoc]) (by omega))
  have hsub : f '' B ⊆ G := by rintro _ ⟨z,hz,rfl⟩; exact hz.1
  rw [← he,← hi.ncard_image]
  exact Set.ncard_sdiff_add_ncard_of_subset hsub hf

/-- The strict inequality is a count of quartic prime candidates against a
disjoint sum of counts where the normalized difference has the
form x*b with a rough cofactor b. -/
lemma count_iff {M L : ℕ} (hM : M=2^L) (hpr : Practical M) (G : Set ℕ) (hf : G.Finite) (hp : ∀ m ∈ G, 0 < m) :
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard ↔
    ∃ m ∈ G, Practical (M*m) := by
  have hc := exact_count hM hpr G hf hp
  have hs : {m ∈ G | Practical (M*m)}.Finite := hf.subset (fun _ h => h.1)
  rw [show (∃ m ∈ G, Practical (M*m)) ↔ {m ∈ G | Practical (M*m)}.Nonempty from
    ⟨fun ⟨m,h₁,h₂⟩ => ⟨m,h₁,h₂⟩,fun ⟨m,h₁,h₂⟩ => ⟨m,h₁,h₂⟩⟩,← Set.ncard_pos hs]
  omega



/-- The arithmetic progression of targets is unconditional. All
representations along it must respect the prescribed odd residue. -/
theorem progression (K M u : ℕ) (hk : 12 ≤ K) (hm : M=2^K) (ho : Odd u) :
    ∃ A r : ℕ, M^2 ≤ A ∧ r < A ∧ A ≤ 2^(4*M) ∧
      ∀ t : ℕ, 3 ≤ t →
      let N := r+A*t
      Odd N ∧ N ≡ u [MOD M] ∧
      (∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ M → d ∣ N) ∧
      (∀ j : ℕ, j < 2*K → ¬ (N-2^j).Prime) ∧
      ∀ p q : ℕ, p+q=N → p.Prime → (p^4+q^4).Prime → Practical q →
        M < p ∧ M ∣ q ∧ M^2 ≤ q ∧ p ≡ u [MOD M] ∧ p^4+q^4 ≡ u^4 [MOD M] := by
  have h₀ : 4096 ≤ M := by rw [hm]; exact Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨R,hR,h₁,h₃⟩ := start hm (by omega) u
  obtain ⟨A,r,hd,hr,he,hu,_,hg⟩ := extend K M R (2*K) hm hR le_rfl
  have ha : 0 < A := by omega
  have hb : M^2 ≤ A := by
    rw [pow_two]
    exact (Nat.mul_le_mul_left _ (lt_primorial_self (by omega : 2 < M)).le).trans
      (Nat.le_of_dvd ha hd)
  have hc : A ≤ 2^(4*M) := by
    apply hu.trans
    calc
      _ = 2^(K+2*M+3*K*(2*K)) := by
        rw [pow_add,pow_add 2 K,← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul,hm]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have := overhead K hk
        nlinarith
  refine ⟨A,r,hb,hr,hc,?_⟩
  intro t ht N
  have hl : 3*A ≤ N := by unfold N; nlinarith
  have hnr : N ≡ r [MOD A] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show r ≤ N by unfold N; omega)).mpr
    unfold N
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hcr := (hnr.of_dvd hd).trans he
  have hN : N ≡ u [MOD M] := (hcr.of_dvd (dvd_mul_right _ _)).trans h₁
  have hodd : Odd N := by
    have h : 2 ∣ M := by rw [hm]; exact dvd_pow_self _ (by omega)
    rw [Nat.odd_iff,show N%2=u%2 from hN.of_dvd h]
    exact Nat.odd_iff.mp ho
  have hdiv (d : ℕ) (hp : d.Prime) (hmn : 3 ≤ d) (hmx : d ≤ M) : d ∣ N :=
    (hcr.dvd_iff ((hp.dvd_primorial_iff.mpr hmx).trans (dvd_mul_left _ _))).mpr
      (h₃ d hp hmn hmx)
  have hblock (j : ℕ) (hj : j < 2*K) : ¬(N-2^j).Prime := by
    obtain ⟨d,hp,hda,he'⟩ := hg j hj
    have hx : 2^j ≤ M^2 := by
      rw [hm,← pow_mul,mul_comm K]
      exact Nat.pow_le_pow_right (by decide) hj.le
    have hz : d ∣ N-2^j := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ N)).mp
      ((hnr.of_dvd hda).trans he').symm
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp hz
    have := Nat.le_of_dvd ha hda
    omega
  refine ⟨hodd,hN,hdiv,hblock,?_⟩
  intro p q hs hp hsp hq
  have hx (j : ℕ) (hj : j < 2*K) : q ≠ 2^j := by
    intro hh
    apply hblock j hj
    rwa [show N-2^j=p by omega]
  obtain ⟨hcq,hcp⟩ := coprime_sum hs hp hsp hq.1
  obtain ⟨hdq,hbq⟩ := rough_shift hm hcq hdiv hx hq
  have hp' : p ≡ u [MOD M] := by
    have h := (Nat.modEq_zero_iff_dvd.mpr hdq).add_left p
    rw [add_zero,hs] at h
    exact h.symm.trans hN
  have hp₃ : 3 ≤ p := by
    have := Nat.odd_iff.mp hodd
    have : 2 ∣ q := (show 2 ∣ M by rw [hm]; exact dvd_pow_self _ (by omega)).trans hdq
    have := hp.two_le
    omega
  have hpM : M < p := by
    by_contra! h
    exact hp.ne_one (hcp.symm.eq_one_of_dvd (hdiv _ hp hp₃ h))
  refine ⟨hpM,hdq,hbq,hp',?_⟩
  simpa using (hp'.pow 4).add ((Nat.modEq_zero_iff_dvd.mpr hdq).pow 4)

/-- At each step one of two lifts has the required fourth
power. The increment to the root is four times the old parameter. -/
lemma lift_step (x d : ℕ) (hx : Odd x) :
    (x+4*d)^4 ≡ x^4+16*d [MOD 32*d] := by
  obtain ⟨a,ha⟩ := (show Odd (x^3) from hx.pow)
  have he : (x+4*d)^4 = x^4+16*d + 32*d*(a+3*x^2*d+8*x*d^2+8*d^3) := by
    calc
      _ = x^4 + 16*d*x^3 + 32*d*(3*x^2*d+8*x*d^2+8*d^3) := by ring
      _ = _ := by rw [ha]; ring
  rw [he]
  exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (32*d) _)).add_left
    (x^4+16*d)).trans (by rw [add_zero])

lemma two_lifts {x y d : ℕ} (h : x ≡ y [MOD d]) :
    x ≡ y [MOD 2*d] ∨ x+d ≡ y [MOD 2*d] := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp h
  rcases Int.even_or_odd z with ⟨a,ha⟩|⟨a,ha⟩
  · left
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨a,?_⟩
    push_cast
    rw [hz,ha]
    ring
  · right
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨a,?_⟩
    push_cast
    rw [← sub_sub,hz,ha]
    ring

theorem fourth_root (y K : ℕ) (hy : y%16=1) :
    ∃ x : ℕ, Odd x ∧ x^4 ≡ y [MOD 16*2^K] := by
  induction K with
  | zero =>
    refine ⟨1,by decide,?_⟩
    rw [pow_zero,mul_one,one_pow]
    exact hy.symm
  | succ k ih =>
    obtain ⟨x,hx,he⟩ := ih
    rw [show 16*2^(k+1) = 2*(16*2^k) by ring]
    rcases two_lifts he with h|h
    · exact ⟨x,hx,h⟩
    have hl := lift_step x (2^k) hx
    rw [show 32*2^k=2*(16*2^k) by ring] at hl
    exact ⟨x+4*2^k,Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hx; omega),hl.trans h⟩

lemma odd_version : (∀ n : ℕ, 1 < n → 0 < a n) ↔
    ∀ N : ℕ, 1 < N → Odd N → ∃ p q : ℕ, p+q=N ∧ p.Prime ∧ (p^4+q^4).Prime ∧ Practical q := by
  constructor
  · rintro h N hn ⟨m,hm⟩
    obtain ⟨p,q,he,hq,hp,hs⟩ := (positive_iff (m+1)).mp (h _ (by omega))
    exact ⟨p,q,by omega,hp,hs,hq⟩
  · intro h n hn
    obtain ⟨p,q,he,hp,hs,hq⟩ := h (2*n-1) (by omega) (Nat.odd_iff.mpr (by omega))
    exact (positive_iff n).mpr ⟨p,q,by omega,hq,hp,hs⟩

lemma scale {N : ℕ} (hn : 1 < N) :
    ∃ K M : ℕ, 1 ≤ K ∧ M=2^K ∧
      (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N) ∧
      (∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ N) := by
  classical
  obtain ⟨p,hp,hbig,_⟩ := Nat.exists_prime_lt_and_le_two_mul N (by omega)
  let F := fun j : ℕ => ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ 2^j → r ∣ N
  have h₁ : F 1 := fun r _ hr h => by omega
  let K := Nat.findGreatest F p
  have hK : F K := Nat.findGreatest_spec (by omega : 1 ≤ p) h₁
  have hlt : 2^K < p := by
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < N) (hK p hp (by omega) h)
    omega
  have hx : K < 2^K := Nat.lt_two_pow_self
  have hnot : ¬ F (K+1) := Nat.findGreatest_is_greatest (show K < K+1 by omega) (by omega)
  unfold F at hnot
  push Not at hnot
  obtain ⟨q,hq,ha,hb,hd⟩ := hnot
  rw [pow_succ,mul_comm] at hb
  exact ⟨K,2^K,Nat.le_findGreatest (by omega) h₁,rfl,hK,q,hq,lt_of_not_ge (fun h =>
    hd (hK _ hq ha h)),hb,hd⟩

lemma normalized {N K M p q : ℕ} (hm : M=2^K)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N)
    (hb : ∀ j : ℕ, j < 2*K → ¬ ((N-2^j).Prime ∧ ((N-2^j)^4+(2^j)^4).Prime))
    (he : p+q=N) (hp : p.Prime) (hs : (p^4+q^4).Prime) (hq : Practical q) :
    ∃ m ∈ {m : ℕ | M ≤ m ∧ M*m < N ∧ (N-M*m).Prime ∧
      ((N-M*m)^4+(M*m)^4).Prime}, Practical (M*m) := by
  have hc := (coprime_sum he hp hs hq.1).1
  have hx (j : ℕ) (hj : j < 2*K) : q ≠ 2^j := by
    intro hh
    apply hb j hj
    rw [← hh,show N-q=p by omega]
    exact ⟨hp,hs⟩
  obtain ⟨⟨m,rfl⟩,hu⟩ := rough_shift hm hc hd hx hq
  have hm' : 0 < M := by rw [hm]; positivity
  rw [pow_two] at hu
  have := hp.two_le
  have hr : N-M*m=p := by omega
  exact ⟨m,⟨Nat.le_of_mul_le_mul_left hu hm',by omega,by rwa [hr],by rwa [hr]⟩,hq⟩

/-- A simultaneous prime problem with the practical condition removed. -/
def H1 : Prop :=
  ∀ N K M : ℕ, 1 < N → Odd N → 1 ≤ K → M=2^K →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N) →
    (∀ j : ℕ, j < 2*K → ¬ ((N-2^j).Prime ∧ ((N-2^j)^4+(2^j)^4).Prime)) →
    {m : ℕ | M ≤ m ∧ M*m < N ∧ (N-M*m).Prime ∧
      ((N-M*m)^4+(M*m)^4).Prime}.Nonempty

/-- The remaining count uses only the maximal binary scale and
excludes all cases with an automatic witness in [M,2M]. -/
def H2 : Prop :=
  ∀ N K M : ℕ, 1 < N → Odd N → 1 ≤ K → M=2^K →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N) →
    (∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ N) →
    (∀ j : ℕ, j < 2*K → ¬ ((N-2^j).Prime ∧ ((N-2^j)^4+(2^j)^4).Prime)) →
    let G := {m : ℕ | M ≤ m ∧ M*m < N ∧ (N-M*m).Prime ∧
      ((N-M*m)^4+(M*m)^4).Prime}
    G.Nonempty → (∀ m ∈ G, 2*M < m) →
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard

lemma finite_candidates (N M : ℕ) (hm : 0 < M) : {m : ℕ | M ≤ m ∧ M*m < N ∧ (N-M*m).Prime ∧
      ((N-M*m)^4+(M*m)^4).Prime}.Finite := by
  apply (Set.finite_Iio N).subset
  intro m h
  exact (Nat.le_mul_of_pos_left m hm).trans_lt h.2.1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209254.main := by
  intro h₁ h₂
  apply odd_version.mpr
  intro N hn ho
  obtain ⟨K,M,hk,hm,hd,hmax⟩ := scale hn
  by_cases hb : ∀ j : ℕ, j < 2*K → ¬ ((N-2^j).Prime ∧ ((N-2^j)^4+(2^j)^4).Prime)
  case neg =>
    push Not at hb
    obtain ⟨j,_,hp,hu⟩ := hb
    have := hp.two_le
    exact ⟨N-2^j,2^j,by omega,hp,hu,binary_base j⟩
  let G := {m : ℕ | M ≤ m ∧ M*m < N ∧ (N-M*m).Prime ∧
      ((N-M*m)^4+(M*m)^4).Prime}
  have hpr : Practical M := hm.symm ▸ binary_base K
  have hne : G.Nonempty := h₁ N K M hn ho hk hm hd hb
  have aux : ∃ m ∈ G, Practical (M*m) := by
    by_cases hu : ∀ m ∈ G, 2*M < m
    · exact (count_iff hm hpr G (finite_candidates N M hpr.1)
        (fun _ h => hpr.1.trans_le h.1)).mp (h₂ N K M hn ho hk hm hd hmax hb hne hu)
    push Not at hu
    obtain ⟨m,hg,hsmall⟩ := hu
    refine ⟨m,hg,practical_mul hpr (hpr.1.trans_le hg.1) ?_⟩
    rw [hm,binary_sum,pow_succ,mul_comm]
    rwa [hm] at hsmall
  obtain ⟨m,⟨_,hu,hp,ht⟩,hw⟩ := aux
  exact ⟨N-M*m,M*m,Nat.sub_add_cancel hu.le,hp,ht,hw⟩

theorem equivalence : (∀ n : ℕ, 1 < n → 0 < a n) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  constructor
  · intro N K M hn ho _ hm hd hb
    obtain ⟨p,q,he,hp,ht,hq⟩ := odd_version.mp h N hn ho
    obtain ⟨m,hg,_⟩ := normalized hm hd hb he hp ht hq
    exact ⟨m,hg⟩
  · intro N K M hn ho _ hm hd _ hb G _ _
    obtain ⟨p,q,he,hp,ht,hq⟩ := odd_version.mp h N hn ho
    have hpr : Practical M := hm.symm ▸ binary_base K
    exact (count_iff hm hpr G (finite_candidates N M hpr.1)
      (fun _ h => hpr.1.trans_le h.1)).mpr (normalized hm hd hb he hp ht hq)

/-- A quantitative consequence for every odd residue u. The upper
bound is uniform in u. -/
theorem prescribed (h : ∀ n : ℕ, 1 < n → 0 < a n) (u K : ℕ)
    (hu : Odd u) (hk : 12 ≤ K) :
    ∃ p q : ℕ, p.Prime ∧ (p^4+q^4).Prime ∧ Practical q ∧
      2^K < p ∧ 2^K ∣ q ∧ (2^K)^2 ≤ q ∧ p ≡ u [MOD 2^K] ∧
      p^4+q^4 ≡ u^4 [MOD 2^K] ∧ p+q < 2^(5*2^K) := by
  let M := 2^K
  have h₀ : 4096 ≤ M := Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨A,r,ha,hr,hb,hg⟩ := progression K M u hk rfl hu
  obtain ⟨ho,_,_,_,hf⟩ := hg 3 le_rfl
  have hl : 1 < r+A*3 := by nlinarith
  obtain ⟨p,q,he,hp,hs,hq⟩ := odd_version.mp h _ hl ho
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hf p q he hp hs hq
  refine ⟨p,q,hp,hs,hq,h₁,h₂,h₃,h₄,h₅,?_⟩
  calc
    _ < 4*A := by omega
    _ ≤ 4*2^(4*M) := Nat.mul_le_mul_left _ hb
    _ = 2^(2+4*M) := by rw [pow_add]; rfl
    _ ≤ 2^(5*M) := Nat.pow_le_pow_right (by decide) (by omega)

theorem prescribed_unbounded (h : ∀ n : ℕ, 1 < n → 0 < a n) (u k B : ℕ)
    (hu : Odd u) :
    ∃ p q : ℕ, B < p ∧ B < q ∧ p.Prime ∧ (p^4+q^4).Prime ∧ Practical q ∧
      2^k ∣ q ∧ p ≡ u [MOD 2^k] ∧ p^4+q^4 ≡ u^4 [MOD 2^k] := by
  let K := k+B+12
  obtain ⟨p,q,hp,hs,hq,hl,hd,_,he,hf,_⟩ := prescribed h u K hu (by unfold K; omega)
  have hx : K < 2^K := Nat.lt_two_pow_self
  have hb : B < K := by unfold K; omega
  have hle := Nat.le_of_dvd hq.1 hd
  have hw := Nat.pow_dvd_pow 2 (by unfold K; omega : k ≤ K)
  exact ⟨p,q,by omega,by omega,hp,hs,hq,hw.trans hd,he.of_dvd hw,hf.of_dvd hw⟩

lemma odd_fourth {x : ℕ} (hx : Odd x) : x^4 ≡ 1 [MOD 16] := by
  have h : ∀ j : Fin 16, j.val%2=1 → j.val^4%16=1 := by decide +kernel
  have he : x ≡ x%16 [MOD 16] := by simp [Nat.ModEq]
  have h₁ : (x%16)%2=1 := by
    rw [Nat.mod_mod_of_dvd x (by decide : 2 ∣ 16)]
    exact Nat.odd_iff.mp hx
  exact (he.pow 4).trans (h ⟨x%16,Nat.mod_lt _ (by decide)⟩ h₁)

/-- Conditional classification. The possible progressions of the
quartic prime modulo 16 times any power of two are exactly the
classes congruent to one modulo 16, even with both inputs unbounded
and the practical input divisible by the whole modulus. -/
theorem quartic_classes (h : ∀ n : ℕ, 1 < n → 0 < a n) (y k : ℕ) :
    (∀ B : ℕ, ∃ p q : ℕ, B < p ∧ B < q ∧ p.Prime ∧ Practical q ∧
      16*2^k ∣ q ∧ (p^4+q^4).Prime ∧ p^4+q^4 ≡ y [MOD 16*2^k]) ↔
    y%16=1 := by
  constructor
  · intro hf
    obtain ⟨p,q,hp,_,hpr,_,hd,_,he⟩ := hf 2
    have ho := Nat.odd_iff.mpr (hpr.eq_two_or_odd.resolve_left (by omega))
    have h₁ := he.of_dvd (dvd_mul_right 16 (2^k))
    have h₂ := (Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_right 16 (2^k)).trans hd)).pow 4
    have h₃ : y ≡ 1 [MOD 16] := h₁.symm.trans (by simpa using (odd_fourth ho).add h₂)
    exact h₃
  · intro hy B
    obtain ⟨x,hx,he⟩ := fourth_root y k hy
    obtain ⟨p,q,hp,hq,hpr,hs,hv,hd,_,hf⟩ := prescribed_unbounded h x (4+k) B hx
    rw [show 2^(4+k) = 16*2^k by rw [pow_add]; rfl] at hd hf
    exact ⟨p,q,hp,hq,hpr,hv,hd,hs,hf.trans he⟩

end OMA.R_oeis_a209254_R2
