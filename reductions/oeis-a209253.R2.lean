import OMAStatements.S_oeis_a209253

-- Reduction oeis-a209253.R2 of A209253
-- Source: https://oeis.org/A209253, Zhi-Wei Sun, arXiv:1211.1588, Conjecture 3.43(i).
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- CRT extension adapted from @kumagi #386082.

/-!
The conjecture forces Sophie Germain primes in every progression
minus one modulo a power of two. We obtain a quantitative version
without using density estimates for practical numbers. We separately
control odd factors of the practical summand and pure powers of two.
-/

namespace OMA.R_oeis_a209253_R2
open OMA.S_oeis_a209253 Finset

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

lemma sg_mod {p : ℕ} (hp : p.Prime) (hs : (2*p+1).Prime) :
    p=3 ∨ 3 ∣ p+1 := by
  have h := hp.two_le
  have h₁ : ¬3 ∣ 2*p+1 := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp hd
    omega
  by_cases he : 3 ∣ p
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp he).symm
  have := Nat.mod_lt p (by decide : 0 < 3)
  interval_cases hr : p%3 <;> omega

/-- An odd prime of the cofactor would have to equal the Sophie
Germain prime. But the latter is too large since its successor
is divisible both by three and by the binary part of q. -/
lemma forced {K M N p q : ℕ} (hm : M=2^K) (hn : M ∣ N+1)
    (h₃ : N%3=1) (hd : ∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ N)
    (he : p+q=N) (hp : p.Prime) (hs : (2*p+1).Prime) (hq : Practical q)
    (hb : ∀ j : ℕ, j < K → q ≠ 2^j) : M ∣ q ∧ M ∣ p+1 := by
  obtain ⟨j,b,ho,hj⟩ := Nat.exists_eq_two_pow_mul_odd hq.1.ne'
  have hsg := sg_mod hp hs
  have hq₃ : ¬3 ∣ q := by omega
  have hle : K ≤ j := by
    by_contra! hlt
    have hb' : b ≠ 1 := fun h => hb j hlt (by rwa [h,mul_one] at hj)
    have hq' := Nat.minFac_prime hb'
    have hr : b.minFac ∣ q := (Nat.minFac_dvd b).trans (by rw [hj]; exact dvd_mul_left _ _)
    have hlow : 5 ≤ b.minFac := by
      have := hq'.two_le
      have hx := Nat.minFac_dvd b
      have hy := Nat.odd_iff.mp ho
      by_contra! h
      interval_cases b.minFac
      · omega
      · omega
      · exact (by decide : ¬ Nat.Prime 4) hq'
    have ht := least_bound hq hj (by have := Nat.odd_iff.mp ho; omega)
    rw [binary_sum] at ht
    have hu : b.minFac ≤ M := ht.trans (by rw [hm]; exact Nat.pow_le_pow_right (by decide) hlt)
    have hrp : b.minFac ∣ p := (Nat.dvd_add_iff_left hr).mpr (he.symm ▸ hd _ hq' hlow hu)
    have hEq := (Nat.prime_dvd_prime_iff_eq hq' hp).mp hrp
    have hdiv : 2^j ∣ q := ⟨b,hj⟩
    have hdiv' : 2^j ∣ N+1 := (Nat.pow_dvd_pow 2 hlt.le).trans (hm ▸ hn)
    have hpp : 2^j ∣ p+1 := (Nat.dvd_add_iff_left hdiv).mpr (by
      rw [show p+1+q=N+1 by omega]; exact hdiv')
    have hc := (show Nat.Coprime 3 2 by decide).pow_right j
    have hx := Nat.le_of_dvd (by omega : 0 < p+1) (hc.mul_dvd_of_dvd_of_dvd (by omega) hpp)
    have : 2 ≤ 2^j := by rw [pow_succ] at ht; omega
    rw [pow_succ] at ht
    omega
  have hdiv : M ∣ q := by rw [hm,hj]; exact (Nat.pow_dvd_pow 2 hle).trans (dvd_mul_right _ _)
  exact ⟨hdiv,(Nat.dvd_add_iff_left hdiv).mpr (by rw [show p+1+q=N+1 by omega]; exact hn)⟩

/-- The modulus contains every prime through M. Three is exceptional:
we arrange residue one there, so three cannot divide q. -/
lemma start {K M : ℕ} (hm : M=2^K) (hl : 5 ≤ M) :
    ∃ R : ℕ, R < M*primorial M ∧ M ∣ R+1 ∧ R%3=1 ∧
      ∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ R := by
  have hd : 6 ∣ primorial M :=
    (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
      (Nat.prime_three.dvd_primorial_iff.mpr (by omega))
  obtain ⟨D,hD⟩ := hd
  have hpos := primorial_pos M
  have hd₀ : 0 < D := by omega
  have h₂ : Nat.Coprime 2 D := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro ⟨b,hb⟩
    have h : 2*2 ∣ primorial M := ⟨3*b,by rw [hD,hb]; ring⟩
    exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (squarefree_primorial M 2 h))
  have h₃ : Nat.Coprime 3 D := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    rintro ⟨b,hb⟩
    have h : 3*3 ∣ primorial M := ⟨2*b,by rw [hD,hb]; ring⟩
    exact Nat.prime_three.ne_one (Nat.isUnit_iff.mp (squarefree_primorial M 3 h))
  have hc : M.Coprime (3*D) := by
    rw [hm]
    exact ((show Nat.Coprime 2 3 by decide).mul_right h₂).pow_left _
  let u := Nat.chineseRemainder h₃ 1 0
  let v := Nat.chineseRemainder hc (M-1) u.val
  have hv : v.val < M*(3*D) := Nat.chineseRemainder_lt_mul hc _ _ (by omega) (by positivity)
  have hv₁ := v.property.1.add_right 1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at hv₁
  have hv₂ : v.val ≡ 1 [MOD 3] := (v.property.2.of_dvd (dvd_mul_right _ _)).trans u.property.1
  have hv₃ : v.val ≡ 0 [MOD D] := (v.property.2.of_dvd (dvd_mul_left _ _)).trans u.property.2
  refine ⟨v.val,hv.trans_le (Nat.mul_le_mul_left _ (by omega)),
    (hv₁.dvd_iff (dvd_refl _)).mpr (dvd_refl _),hv₂,?_⟩
  intro r hr h₅ hu
  have h := hr.dvd_primorial_iff.mpr hu
  rw [hD] at h
  have hnot : ¬r ∣ 6 := by
    intro hd
    have := Nat.le_of_dvd (by decide : 0 < 6) hd
    interval_cases r
    · omega
    · exact (by decide : ¬ Nat.Prime 6) hr
  exact ((hr.dvd_mul.mp h).resolve_left hnot).trans (Nat.modEq_zero_iff_dvd.mp hv₃)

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


/-- Every odd target on a full progression forces *all* its
representations into the prescribed Sophie Germain progression.
This implication is unconditional. -/
theorem progression (K M : ℕ) (hk : 12 ≤ K) (hm : M=2^K) :
    ∃ A r : ℕ, M ≤ A ∧ r < A ∧ A ≤ 2^(3*M) ∧
      ∀ t : ℕ, 3 ≤ t →
      let N := r+A*t
      Odd N ∧ N%3=1 ∧ M ∣ N+1 ∧
      (∀ d : ℕ, d.Prime → 5 ≤ d → d ≤ M → d ∣ N) ∧
      (∀ j : ℕ, j < K → ¬ (N-2^j).Prime) ∧
      ∀ p q : ℕ, p+q=N → p.Prime → (2*p+1).Prime → Practical q →
        M ∣ q ∧ 3*M ∣ p+1 ∧ 3*M ≤ p+1 := by
  have h₀ : 4096 ≤ M := by rw [hm]; exact Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨R,hR,h₁,h₂,h₃⟩ := start hm (by omega)
  obtain ⟨A,r,hd,hr,he,hu,_,hg⟩ := extend K M R K hm hR (by omega)
  have ha : 0 < A := by omega
  have hb : M ≤ A := Nat.le_of_dvd ha ((dvd_mul_right _ _).trans hd)
  have hc : A ≤ 2^(3*M) := by
    apply hu.trans
    calc
      _ = 2^(K+2*M+3*K*K) := by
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
  have hN : M ∣ N+1 := ((hcr.add_right 1).dvd_iff (dvd_mul_right _ _)).mpr h₁
  have ho : Odd N := by
    have h : 2 ∣ M := by rw [hm]; exact dvd_pow_self _ (by omega)
    have := h.trans hN
    rw [Nat.odd_iff]
    omega
  have hmod : N%3=1 := Eq.trans (hcr.of_dvd
    ((Nat.prime_three.dvd_primorial_iff.mpr (by omega)).trans (dvd_mul_left _ _))) h₂
  have hdiv (d : ℕ) (hp : d.Prime) (hmn : 5 ≤ d) (hmx : d ≤ M) : d ∣ N :=
    (hcr.dvd_iff ((hp.dvd_primorial_iff.mpr hmx).trans (dvd_mul_left _ _))).mpr
      (h₃ d hp hmn hmx)
  have hblock (j : ℕ) (hj : j < K) : ¬(N-2^j).Prime := by
    obtain ⟨d,hp,hda,he'⟩ := hg j hj
    have hx : 2^j ≤ M := by rw [hm]; exact Nat.pow_le_pow_right (by decide) hj.le
    have hz : d ∣ N-2^j := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ N)).mp
      ((hnr.of_dvd hda).trans he').symm
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp hz
    have := Nat.le_of_dvd ha hda
    omega
  refine ⟨ho,hmod,hN,hdiv,hblock,?_⟩
  intro p q hs hp hsp hq
  have hx (j : ℕ) (hj : j < K) : q ≠ 2^j := by
    intro hh
    apply hblock j hj
    rwa [show N-2^j=p by omega]
  obtain ⟨hq',hp'⟩ := forced hm hN hmod hdiv hs hp hsp hq hx
  have hle := Nat.le_of_dvd (by omega) hp'
  have hc : Nat.Coprime 3 M := by rw [hm]; exact (show Nat.Coprime 3 2 by decide).pow_right _
  have hsg := sg_mod hp hsp
  have hdp := hc.mul_dvd_of_dvd_of_dvd (by omega) hp'
  exact ⟨hq',hdp,Nat.le_of_dvd (by omega) hdp⟩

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

/-- The strict inequality is a count of Sophie Germain candidates against a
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



lemma odd_version : (∀ n : ℕ, 1 < n → 0 < a n) ↔
    ∀ N : ℕ, 1 < N → Odd N → ∃ p q : ℕ, p+q=N ∧ p.Prime ∧ (2*p+1).Prime ∧ Practical q := by
  constructor
  · rintro h N hn ⟨m,hm⟩
    obtain ⟨p,q,he,hp,hs,hq⟩ := (positive_iff (m+1)).mp (h _ (by omega))
    exact ⟨p,q,by omega,hp,hs,hq⟩
  · intro h n hn
    obtain ⟨p,q,he,hp,hs,hq⟩ := h (2*n-1) (by omega) (Nat.odd_iff.mpr (by omega))
    exact (positive_iff n).mpr ⟨p,q,by omega,hp,hs,hq⟩

/-- A finite maximization, always starting with M=2. -/
lemma scale {N : ℕ} (hn : 3 < N) (ho : Odd N) :
    ∃ K M : ℕ, 1 ≤ K ∧ M=2^K ∧ M ∣ N+1 ∧ (K=1 ∨ N%3=1) ∧
      (∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ N) ∧
      ¬ (2*M ∣ N+1 ∧ N%3=1 ∧ (∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ 2*M → r ∣ N)) := by
  classical
  let F := fun k : ℕ => 2^k ∣ N+1 ∧ (k=1 ∨ N%3=1) ∧
    ∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ 2^k → r ∣ N
  have h₁ : F 1 := by
    have := Nat.odd_iff.mp ho
    exact ⟨by norm_num; omega,Or.inl rfl,fun r _ h₃ h₄ => by omega⟩
  let K := Nat.findGreatest F (N+1)
  obtain ⟨hd,hs,hr⟩ := (show F K from Nat.findGreatest_spec (by omega : 1 ≤ N+1) h₁)
  have hk : K < 2^K := Nat.lt_two_pow_self
  have hu := Nat.le_of_dvd (by omega) hd
  have hnot : ¬F (K+1) := Nat.findGreatest_is_greatest (show K < K+1 by omega) (by omega)
  refine ⟨K,2^K,Nat.le_findGreatest (by omega) h₁,rfl,hd,hs,hr,?_⟩
  rintro ⟨ha,hb,hc⟩
  apply hnot
  unfold F
  rw [pow_succ,mul_comm (2^K)]
  exact ⟨ha,Or.inr hb,hc⟩

lemma normalized {N K M p q : ℕ} (hl : 3 < N) (ho : Odd N) (hm : M=2^K)
    (hn : M ∣ N+1) (h₃ : K=1 ∨ N%3=1) (hd : ∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ N)
    (hb : ∀ j : ℕ, j < K → ¬ ((N-2^j).Prime ∧ (2*(N-2^j)+1).Prime))
    (he : p+q=N) (hp : p.Prime) (hs : (2*p+1).Prime) (hq : Practical q) :
    ∃ m ∈ {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧ (2*(N-M*m)+1).Prime}, Practical (M*m) := by
  have h₀ := hq.1
  have hdiv : M ∣ q := by
    rcases h₃ with h|h
    · have := hp.eq_two_or_odd
      have := Nat.odd_iff.mp ho
      by_cases hx : 1 < q
      · have ht := least_bound hq (show q=1*q by simp) hx
        simp at ht
        have := (Nat.minFac_prime (by omega : q≠1)).two_le
        have := Nat.minFac_dvd q
        rw [hm,h,pow_one]
        rw [show q.minFac=2 by omega] at this
        exact this
      omega
    · apply (forced hm hn h hd he hp hs hq ?_).1
      intro j hj hq'
      exact hb j hj (by rw [show N-2^j=p by omega]; exact ⟨hp,hs⟩)
  obtain ⟨m,rfl⟩ := hdiv
  have := hp.two_le
  have hpos := Nat.pos_of_mul_pos_left h₀
  have hr : N-M*m=p := by omega
  exact ⟨m,⟨hpos,by omega,by rwa [hr],by rwa [hr]⟩,hq⟩

/-- Only Sophie Germain primes are requested in this step. The
practical-number condition has disappeared. -/
def H1 : Prop :=
  ∀ N K M : ℕ, 3 < N → Odd N → 2 ≤ K → M=2^K → M ∣ N+1 → N%3=1 →
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ N) →
    (∀ j : ℕ, j < K → ¬ ((N-2^j).Prime ∧ (2*(N-2^j)+1).Prime)) →
    {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧ (2*(N-M*m)+1).Prime}.Nonempty

/-- When the largest scale has candidates but none in the automatic
range, the disjoint obstructions must not exhaust them. -/
def H2 : Prop :=
  ∀ N K M : ℕ, 3 < N → Odd N → 1 ≤ K → M=2^K → M ∣ N+1 → (K=1 ∨ N%3=1) →
    (∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ M → r ∣ N) →
    ¬ (2*M ∣ N+1 ∧ N%3=1 ∧ (∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ 2*M → r ∣ N)) →
    (∀ j : ℕ, j < K → ¬ ((N-2^j).Prime ∧ (2*(N-2^j)+1).Prime)) →
    let G := {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧ (2*(N-M*m)+1).Prime}
    G.Nonempty → (∀ m ∈ G, 2*M < m) →
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard

lemma finite_candidates (N M : ℕ) (hm : 0 < M) : {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧ (2*(N-M*m)+1).Prime}.Finite := by
  apply (Set.finite_Iio N).subset
  intro m h
  exact (Nat.le_mul_of_pos_left m hm).trans_lt h.2.1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209253.main := by
  intro h₁ h₂
  apply odd_version.mpr
  intro N hn ho
  have hodd := Nat.odd_iff.mp ho
  by_cases hl : 3 < N
  case neg =>
    exact ⟨2,1,by omega,Nat.prime_two,by decide,practical_one⟩
  obtain ⟨K,M,hk,hm,hd,hs,hf,hmax⟩ := scale hl ho
  by_cases hb : ∀ j : ℕ, j < K → ¬ ((N-2^j).Prime ∧ (2*(N-2^j)+1).Prime)
  case neg =>
    push Not at hb
    obtain ⟨j,_,hp,hu⟩ := hb
    have := hp.two_le
    exact ⟨N-2^j,2^j,by omega,hp,hu,binary_base j⟩
  let G := {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧ (2*(N-M*m)+1).Prime}
  have hpr : Practical M := hm.symm ▸ binary_base K
  have hne : G.Nonempty := by
    by_cases he : K=1
    · have hM : M=2 := by rw [hm,he]; decide
      let m := (N-3)/2
      have h : M*m=N-3 := by rw [hM]; unfold m; omega
      have h' : N-M*m=3 := by omega
      exact ⟨m,by unfold m; omega,by omega,by rw [h']; decide,by rw [h']; decide⟩
    exact h₁ N K M hl ho (by omega) hm hd (by omega) hf hb
  have aux : ∃ m ∈ G, Practical (M*m) := by
    by_cases hu : ∀ m ∈ G, 2*M < m
    · exact (count_iff hm hpr G (finite_candidates N M hpr.1) (fun _ h => h.1)).mp
        (h₂ N K M hl ho hk hm hd hs hf hmax hb hne hu)
    push Not at hu
    obtain ⟨m,hg,hsmall⟩ := hu
    refine ⟨m,hg,practical_mul hpr hg.1 ?_⟩
    rw [hm,binary_sum,pow_succ,mul_comm]
    rwa [hm] at hsmall
  obtain ⟨m,⟨_,hu,hp,ht⟩,hw⟩ := aux
  exact ⟨N-M*m,M*m,Nat.sub_add_cancel hu.le,hp,ht,hw⟩

theorem equivalence : (∀ n : ℕ, 1 < n → 0 < a n) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  constructor
  · intro N K M hl ho _ hm hd hs hf hb
    obtain ⟨p,q,he,hp,ht,hq⟩ := odd_version.mp h N (by omega) ho
    obtain ⟨m,hg,_⟩ := normalized hl ho hm hd (Or.inr hs) hf hb he hp ht hq
    exact ⟨m,hg⟩
  · intro N K M hl ho _ hm hd hs hf _ hb G _ _
    obtain ⟨p,q,he,hp,ht,hq⟩ := odd_version.mp h N (by omega) ho
    have hpr : Practical M := hm.symm ▸ binary_base K
    exact (count_iff hm hpr G (finite_candidates N M hpr.1) (fun _ h => h.1)).mpr
      (normalized hl ho hm hd hs hf hb he hp ht hq)

/-- A quantitative necessary condition for Sun's conjecture. -/
theorem least_sophie (h : H1) (K : ℕ) (hk : 12 ≤ K) :
    ∃ p : ℕ, p.Prime ∧ (2*p+1).Prime ∧ 3*2^K ∣ p+1 ∧
      3*2^K ≤ p+1 ∧ p < 2^(4*2^K) := by
  let M := 2^K
  have h₀ : 4096 ≤ M := Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨A,r,ha,hr,hu,hg⟩ := progression K M hk rfl
  obtain ⟨ho,h₃,hn,hdiv,hb,_⟩ := hg 3 le_rfl
  let N := r+A*3
  obtain ⟨m,hm⟩ := h N K M (by unfold N; omega) ho (by omega) rfl hn h₃ hdiv
    (fun j hj h => hb j hj h.1)
  let p := N-M*m
  have hp : p.Prime := hm.2.2.1
  have hs : (2*p+1).Prime := hm.2.2.2
  have he : p+M*m=N := Nat.sub_add_cancel hm.2.1.le
  have hd : M ∣ p+1 := (Nat.dvd_add_iff_left (dvd_mul_right M m)).mpr
    (by rw [show p+1+M*m=N+1 by omega]; exact hn)
  have hx := Nat.le_of_dvd (by omega) hd
  have hc : Nat.Coprime 3 M := (show Nat.Coprime 3 2 by decide).pow_right _
  have hmod := sg_mod hp hs
  have hdp := hc.mul_dvd_of_dvd_of_dvd (by omega) hd
  refine ⟨p,hp,hs,hdp,Nat.le_of_dvd (by omega) hdp,?_⟩
  calc
    _ < 4*A := by unfold N at he; omega
    _ ≤ 4*2^(3*M) := Nat.mul_le_mul_left _ hu
    _ = 2^(2+3*M) := by rw [pow_add]; rfl
    _ ≤ 2^(4*M) := Nat.pow_le_pow_right (by decide) (by omega)

theorem unbounded_sophie (h : H1) (k B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (2*p+1).Prime ∧ 3*2^k ∣ p+1 := by
  let K := k+B+12
  obtain ⟨p,hp,hs,hd,hl,_⟩ := least_sophie h K (by unfold K; omega)
  have hx : K < 2^K := Nat.lt_two_pow_self
  have hb : B < K := by unfold K; omega
  exact ⟨p,by omega,hp,hs,(Nat.mul_dvd_mul_left 3
    (Nat.pow_dvd_pow 2 (by unfold K; omega : k ≤ K))).trans hd⟩


theorem consequence (h : ∀ n : ℕ, 1 < n → 0 < a n) (k B : ℕ) :
    ∃ p : ℕ, B < p ∧ p.Prime ∧ (2*p+1).Prime ∧ 3*2^k ∣ p+1 :=
  unbounded_sophie (equivalence.mp h).1 k B

end OMA.R_oeis_a209253_R2
