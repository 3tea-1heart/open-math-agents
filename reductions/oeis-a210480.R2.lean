import OMAStatements.S_oeis_a210480

-- Reduction oeis-a210480.R2 of A210480
-- Source: https://oeis.org/A210480, Zhi-Wei Sun, 2013 conjecture.
-- Credit: @JeremyDevs, statement. @kumagi, this reduction.
-- Practical-number lemmas adapted from @kumagi #385345, #385000, #385246
-- and #386035, building on @science-prince #349793 and @JJYYY-JJY.
-- CRT extension and disjoint count adapted from @kumagi #386082 and #386123.
-- Square obstruction and sandwich application here, adapting #386165 (@kumagi).

/-!
The odd half alone forces primes with two practical neighbours
in every odd dyadic residue class. A prime summand may divide
the target, so excluding all small common divisors would be
unjustified. Instead we rule out the second odd factor of a
short-scale practical summand using divisibility by squares.
-/

namespace OMA.R_oeis_a210480_R2
open OMA.S_oeis_a210480 Finset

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


lemma positive_iff (n : ℕ) : 0 < a n ↔ ∃ p, P n p := by
  have hf : {p : ℕ | P n p}.Finite := (Set.finite_Iio n).subset fun _ h => h.2.1
  exact Set.ncard_pos hf

lemma even_practical {q : ℕ} (h : Practical q) (hl : 1 < q) : 2 ∣ q := by
  have hv := least_bound h (one_mul q).symm hl
  have hq := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
  simp at hv
  rw [← show q.minFac = 2 by omega]
  exact Nat.minFac_dvd _

lemma prime_odd {p : ℕ} (hp : p.Prime) (h : Practical (p+1)) : Odd p := by
  have := hp.two_le
  have := even_practical h (by omega)
  rw [Nat.odd_iff]
  omega

lemma binary_base (K : ℕ) : Practical (2^K) := by
  induction K with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul ih (by decide)
    have := sigma_lower ih.1
    have := ih.1
    omega

lemma odd_witness {N : ℕ} (h : 0 < a N) (ho : Odd N) :
    ∃ p q : ℕ, p+q=N ∧ p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧ Practical q := by
  obtain ⟨p,hp,hl,ha,hb,hq⟩ := (positive_iff N).mp h
  refine ⟨p,N-p,by omega,hp,ha,hb,hq.elim (fun ht => ?_) id⟩
  have := Nat.odd_iff.mp (prime_odd hp hb)
  have := Nat.odd_iff.mp ho
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two ht).mp (by omega)
  rw [← he]
  exact binary_base 1

lemma small_factor {N p q b Y : ℕ} (he : p+q=N) (hp : p.Prime)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ Y → r^2 ∣ N)
    (ho : Odd b) (hb : b ≠ 1) (hu : b.minFac ≤ Y) (hq : b ∣ q) :
    b.minFac = p ∧ p^2 ∣ N := by
  have h := Nat.minFac_prime hb
  have hl : 3 ≤ b.minFac := by
    have := h.two_le
    have := Nat.odd_iff.mp ho
    have hv := Nat.minFac_dvd b
    by_contra! hlt
    rw [show b.minFac=2 by omega] at hv
    omega
  have ht := hd _ h hl hu
  have hm : b.minFac ∣ p+q := he.symm ▸ (dvd_pow_self _ (by decide : 2≠0)).trans ht
  have hx := (Nat.prime_dvd_prime_iff_eq h hp).mp
    ((Nat.dvd_add_iff_left ((Nat.minFac_dvd b).trans hq)).mpr hm)
  exact ⟨hx,hx ▸ ht⟩

theorem force {N K M p q : ℕ} (hm : M=2^K) (hn : M^2+M < N)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M^2 → r^2 ∣ N)
    (hb : ∀ j : ℕ, j < K → q ≠ 2^j)
    (he : p+q=N) (hp : p.Prime) (hq : Practical q) : M ∣ q := by
  obtain ⟨j,b,ho,eq⟩ := Nat.exists_eq_two_pow_mul_odd hq.1.ne'
  by_cases hj : K ≤ j
  · rw [eq,hm]
    exact (Nat.pow_dvd_pow 2 hj).trans (dvd_mul_right _ _)
  have hv : 2^(j+1) ≤ M := hm.symm ▸ Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 1 < b := by
    have := Nat.odd_iff.mp ho
    have := hb j (by omega)
    by_contra! hl
    rw [show b=1 by omega,mul_one] at eq
    contradiction
  have ht := least_bound hq eq hx
  rw [binary_sum] at ht
  obtain ⟨hr,hp2⟩ := small_factor he hp hd ho (by omega)
    (ht.trans (hv.trans (Nat.le_self_pow (by decide : 2 ≠ 0) M)))
    (by rw [eq]; exact dvd_mul_left _ _)
  rw [hr] at ht
  have hpb := Nat.minFac_dvd b
  rw [hr] at hpb
  obtain ⟨c,hc⟩ := hpb
  rw [hc,← mul_assoc] at eq
  rw [pow_succ] at hv
  have hbig : 1 < c := by
    by_contra! h
    have h₀ : q ≤ M^2 := by
      rw [eq,pow_two]
      exact (show 2^j*p*c ≤ 2^j*p by simpa using Nat.mul_le_mul_left (2^j*p) h).trans (Nat.mul_le_mul (by omega) (by omega))
    omega
  have hoc : Odd c := (Nat.odd_mul.mp (hc ▸ ho : Odd (p*c))).2
  have hbound := least_bound hq eq hbig
  have hs := sum_divisors_mul_prime_le (2^j) p (by positivity) hp
  have hσ := binary_sum j
  rw [pow_succ] at hσ
  have hle : c.minFac ≤ M^2 := by
    have hu := Nat.mul_le_mul (show p+1 ≤ M+1 by omega)
      (show (∑ d ∈ (2^j : ℕ).divisors,d) ≤ M-1 by omega)
    have hm' : 1 ≤ M := by omega
    have hz : (M+1)*(M-1)+1=M^2 := by
      rw [Nat.mul_sub, mul_one]
      have : M+1 ≤ (M+1)*M := Nat.le_mul_of_pos_right _ hm'
      have : (M+1)*M=M^2+M := by ring
      omega
    omega
  obtain ⟨hr',_⟩ := small_factor he hp hd hoc (by omega) hle (by rw [eq]; exact dvd_mul_left _ _)
  have hpc := Nat.minFac_dvd c
  rw [hr'] at hpc
  have hq2 : p^2 ∣ q := by
    rw [pow_two,eq,mul_assoc]
    exact (Nat.mul_dvd_mul_left p hpc).trans (dvd_mul_left _ _)
  have hpp : p^2 ∣ p := (Nat.dvd_add_iff_left hq2).mpr (he.symm ▸ hp2)
  have := Nat.le_of_dvd hp.pos hpp
  have := hp.two_le
  exfalso
  nlinarith

lemma start {K M : ℕ} (hm : M=2^K) (hl : 3 ≤ M) (u : ℕ) :
    ∃ R : ℕ, R < M*(primorial M)^2 ∧ R ≡ u [MOD M] ∧
      ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r^2 ∣ R := by
  obtain ⟨D,hD⟩ := Nat.prime_two.dvd_primorial_iff.mpr (show 2 ≤ M by omega)
  have hpos := primorial_pos M
  have hd₀ : 0 < D := by omega
  have h₂ : Nat.Coprime 2 D := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rintro ⟨b,hb⟩
    have h : 2*2 ∣ primorial M := ⟨b,by rw [hD,hb,mul_assoc]⟩
    exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp (squarefree_primorial M 2 h))
  have hc : M.Coprime (D^2) := by rw [hm]; exact (h₂.pow_left _).pow_right _
  let v := Nat.chineseRemainder hc u 0
  have hv : v.val < M*D^2 := Nat.chineseRemainder_lt_mul hc _ _ (by omega) (by positivity)
  refine ⟨v.val,hv.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)),v.property.1,?_⟩
  intro r hr h₃ hu
  have h := hr.dvd_primorial_iff.mpr hu
  rw [hD] at h
  have hnot : ¬r ∣ 2 := fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega
  exact (pow_dvd_pow_of_dvd ((hr.dvd_mul.mp h).resolve_left hnot) 2).trans (Nat.modEq_zero_iff_dvd.mp v.property.2)

/-- Add one prime for each pure power. -/
lemma extend (L M R s : ℕ) (hM : M=2^L) (hr : R < (M*(primorial M)^2)) (hs : s ≤ 2*L) :
    ∃ A r : ℕ, (M*(primorial M)^2) ∣ A ∧ r < A ∧ r ≡ R [MOD (M*(primorial M)^2)] ∧
      A ≤ (M*(4^M)^2)*(2^(3*L))^s ∧ (∀ q : ℕ, q.Prime → q ∣ A → q ≤ M*2^s) ∧
      ∀ j : ℕ, j < s → ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ r ≡ 2^j [MOD q] := by
  induction s with
  | zero =>
    refine ⟨(M*(primorial M)^2),R,dvd_refl _,hr,Nat.ModEq.refl _,by simpa using Nat.mul_le_mul_left M (Nat.pow_le_pow_left (primorial_le_four_pow M) 2),
      ?_,fun j hj => by omega⟩
    intro q hq hd
    simp only [pow_zero,mul_one]
    rcases hq.dvd_mul.mp hd with h|h
    · exact Nat.le_of_dvd (by rw [hM]; positivity) h
    exact hq.dvd_primorial_iff.mp (hq.dvd_of_dvd_pow h)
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
    · rw [pow_succ (2^(3*L)) s,← mul_assoc]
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


/-- A short progression forcing a prescribed residue for every possible
prime summand, even without any constraints on its neighbours. -/
theorem progression (K M u : ℕ) (hk : 12 ≤ K) (hm : M=2^K) (ho : Odd u) :
    ∃ A r : ℕ, M^2 ≤ A ∧ r < A ∧ A ≤ 2^(6*M^2) ∧
      ∀ t : ℕ, 3 ≤ t →
      let N := r+A*t
      Odd N ∧ N ≡ u [MOD M] ∧ M^2+M < N ∧
      (∀ d : ℕ, d.Prime → 3 ≤ d → d ≤ M^2 → d^2 ∣ N) ∧
      (∀ j : ℕ, j < K → ¬ (N-2^j).Prime) ∧
      ∀ p q : ℕ, p+q=N → p.Prime → Practical q → M ∣ q ∧ p ≡ u [MOD M] := by
  have h₀ : 4096 ≤ M := by rw [hm]; exact Nat.pow_le_pow_right (n:=2) (by decide) hk
  let Y := M^2
  let L := K*2
  have hy : Y=2^L := by unfold Y L; rw [hm,pow_mul]
  have hl : 12 ≤ L := by unfold L; omega
  have hy' : M ≤ Y := Nat.le_self_pow (by decide : 2≠0) M
  obtain ⟨R,hR,h₁,h₃⟩ := start hy (by omega) u
  obtain ⟨A,r,hd,hr,he,hu,_,hg⟩ := extend L Y R K hy hR (by unfold L; omega)
  have ha : 0 < A := by omega
  have hb : Y ≤ A := Nat.le_of_dvd ha ((dvd_mul_right _ _).trans hd)
  have hc : A ≤ 2^(6*Y) := by
    apply hu.trans
    calc
      _ = 2^(L+2*Y*2+3*L*K) := by
        rw [pow_add,pow_add 2 L,← pow_mul,show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,hy,mul_assoc 2 (2^L) 2]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have hx := overhead L hl
        rw [← hy] at hx
        have : K ≤ L := by unfold L; omega
        nlinarith
  refine ⟨A,r,hb,hr,hc,?_⟩
  intro t ht N
  have hlt : 3*A ≤ N := by unfold N; nlinarith
  have hbig : Y+M < N := by omega
  have hnr : N ≡ r [MOD A] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show r ≤ N by unfold N; omega)).mpr
    unfold N
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hcr := (hnr.of_dvd hd).trans he
  have hN : N ≡ u [MOD M] :=
    ((hcr.of_dvd (dvd_mul_right _ _)).trans h₁).of_dvd (dvd_pow_self M (by decide : 2 ≠ 0))
  have hodd : Odd N := by
    have h : 2 ∣ M := by rw [hm]; exact dvd_pow_self _ (by omega)
    rw [Nat.odd_iff,show N%2=u%2 from hN.of_dvd h]
    exact Nat.odd_iff.mp ho
  have hdiv (d : ℕ) (hp : d.Prime) (hmn : 3 ≤ d) (hmx : d ≤ Y) : d^2 ∣ N :=
    (hcr.dvd_iff ((pow_dvd_pow_of_dvd (hp.dvd_primorial_iff.mpr hmx) 2).trans (dvd_mul_left _ _))).mpr
      (h₃ d hp hmn hmx)
  have hblock (j : ℕ) (hj : j < K) : ¬(N-2^j).Prime := by
    obtain ⟨d,hp,hda,he'⟩ := hg j hj
    have hx : 2^j ≤ M := hm.symm ▸ Nat.pow_le_pow_right (by decide) hj.le
    have hz : d ∣ N-2^j := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ N)).mp
      ((hnr.of_dvd hda).trans he').symm
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hp h).mp hz
    have := Nat.le_of_dvd ha hda
    omega
  refine ⟨hodd,hN,hbig,hdiv,hblock,?_⟩
  intro p q hs hp hq
  have hx (j : ℕ) (hj : j < K) : q ≠ 2^j := by
    intro hh
    apply hblock j hj
    rwa [show N-2^j=p by omega]
  have hdq := force hm hbig hdiv hx hs hp hq
  have h := (Nat.modEq_zero_iff_dvd.mpr hdq).add_left p
  rw [add_zero,hs] at h
  exact ⟨hdq,h.symm.trans hN⟩


lemma multiple_six {m : ℕ} (hp : Practical m) (hl : 2 < m) (he : m%4=2) :
    3 ∣ m := by
  let b := m/2
  have h : m=2*b := by unfold b; omega
  have ho : b%2=1 := by unfold b; omega
  have hb : 1 < b := by omega
  have ht := least_bound hp h hb
  have hs : (∑ d ∈ Nat.divisors 2,d)+1=4 := binary_sum 1
  rw [hs] at ht
  have hv := Nat.minFac_dvd b
  have h₁ := (Nat.minFac_prime (show b ≠ 1 by omega)).two_le
  have hn : ¬ 2 ∣ b.minFac := fun hh => (show ¬ 2 ∣ b by omega) (hh.trans hv)
  have : b.minFac=3 := by omega
  rw [this] at hv
  exact hv.trans (by rw [h]; exact dvd_mul_left _ _)

lemma sandwich_class {p : ℕ} (hp : p.Prime) (hl : 3 < p)
    (ha : Practical (p-1)) (hb : Practical (p+1)) : p%12=5 ∨ p%12=7 := by
  have := Nat.odd_iff.mp (prime_odd hp hb)
  by_cases h : p%4=1
  · have := multiple_six hb (by omega) (by omega)
    omega
  have := multiple_six ha (by omega) (by omega)
  omega

/-- Conditional on the odd half only. -/
theorem prescribed (h : ∀ N : ℕ, 3 < N → Odd N → 0 < a N) (u K : ℕ)
    (hu : Odd u) (hk : 12 ≤ K) :
    ∃ p q : ℕ, p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧ Practical q ∧
      2^K ∣ q ∧ p ≡ u [MOD 2^K] ∧ p+q < 2^(7*(2^K)^2) := by
  let M := 2^K
  have h₀ : 4096 ≤ M := Nat.pow_le_pow_right (n:=2) (by decide) hk
  obtain ⟨A,r,ha,hr,hb,hg⟩ := progression K M u hk rfl hu
  obtain ⟨ho,_,hl,_,_,hf⟩ := hg 3 le_rfl
  obtain ⟨p,q,he,hp,hs,ht,hq⟩ := odd_witness (h _ (by omega) ho) ho
  obtain ⟨hd,hu'⟩ := hf p q he hp hq
  refine ⟨p,q,hp,hs,ht,hq,hd,hu',?_⟩
  calc
    _ < 4*A := by omega
    _ ≤ 4*2^(6*M^2) := Nat.mul_le_mul_left _ hb
    _ = 2^(2+6*M^2) := by rw [pow_add]; rfl
    _ ≤ 2^(7*M^2) := Nat.pow_le_pow_right (by decide) (by nlinarith)

/-- The mod 12 obstruction and the dyadic constraint are jointly sharp
assuming the odd half of Sun's conjecture. -/
theorem sandwich_classes (h : ∀ N : ℕ, 3 < N → Odd N → 0 < a N) (y k : ℕ) :
    (∀ B : ℕ, ∃ p : ℕ, B < p ∧ p.Prime ∧ Practical (p-1) ∧ Practical (p+1) ∧
      p ≡ y [MOD 12*2^k]) ↔ y%12=5 ∨ y%12=7 := by
  constructor
  · intro hh
    obtain ⟨p,hb,hp,ha,hc,he⟩ := hh 3
    rw [← show p%12=y%12 from he.of_dvd (dvd_mul_right _ _)]
    exact sandwich_class hp hb ha hc
  intro hy B
  let L := k+B+y+12
  have hl : L < 2^L := Nat.lt_two_pow_self
  have hd : 2^(k+2) ∣ 2^L := Nat.pow_dvd_pow _ (by unfold L; omega)
  have h4 : 4 ∣ 2^(k+2) := Nat.pow_dvd_pow 2 (by omega : 2 ≤ k+2)
  have h4' := h4.trans hd
  have hu : Odd (y+2^L) := by rw [Nat.odd_iff]; omega
  obtain ⟨p,_,hp,ha,hc,_,_,he,_⟩ := prescribed h _ (L+1) hu (by unfold L; omega)
  have hsmall : y+2^L < 2^(L+1) := by rw [pow_succ 2 L]; unfold L at *; omega
  have hb : y+2^L ≤ p := by
    have hz := Nat.mod_le p (2^(L+1))
    rw [show p%2^(L+1)=(y+2^L)%2^(L+1) from he,Nat.mod_eq_of_lt hsmall] at hz
    exact hz
  have hb' : B < p ∧ 3 < p := by unfold L at *; omega
  have hx : p ≡ y [MOD 2^(k+2)] := by
    have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add_left y
    rw [add_zero] at hh
    exact (he.of_dvd (hd.trans (Nat.pow_dvd_pow 2 (Nat.le_succ L)))).trans hh
  have hpy : p%4=y%4 := hx.of_dvd h4
  have hv := sandwich_class hp hb'.2 ha hc
  have h₃ : p ≡ y [MOD 3] := by unfold Nat.ModEq; omega
  refine ⟨p,hb'.1,hp,ha,hc,?_⟩
  rw [show 12*2^k=3*2^(k+2) by rw [pow_add]; ring]
  exact (Nat.modEq_and_modEq_iff_modEq_mul (show Nat.Coprime 3 (2^(k+2)) from
    (by decide : Nat.Coprime 3 2).pow_right _)).mp ⟨h₃,hx⟩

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




lemma scale {N : ℕ} (hn : 3 < N) :
    ∃ K M : ℕ, M=2^K ∧ M^2+M < N ∧
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M^2 → r^2 ∣ N) ∧
    (¬ ((2*M)^2+2*M < N ∧ (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ (2*M)^2 → r^2 ∣ N))) := by
  classical
  let F := fun j : ℕ => (2^j)^2+2^j < N ∧
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ (2^j)^2 → r^2 ∣ N)
  have h₀ : F 0 := by
    constructor
    · simp; omega
    · intro r _ hr hu
      norm_num at hu
      omega
  let K := Nat.findGreatest F N
  have hK : F K := Nat.findGreatest_spec (Nat.zero_le _) h₀
  have hx : K < 2^K := Nat.lt_two_pow_self
  have hlt := hK.1
  have hnot : ¬ F (K+1) := Nat.findGreatest_is_greatest (show K < K+1 by omega) (by omega)
  refine ⟨K,2^K,rfl,hK.1,hK.2,?_⟩
  unfold F at hnot
  rwa [pow_succ 2 K,mul_comm (2^K)] at hnot

lemma normalized {N K M : ℕ} (ho : Odd N) (hm : M=2^K) (hn : M^2+M < N)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M^2 → r^2 ∣ N)
    (hb : ∀ j : ℕ, j < K → ¬ P N (N-2^j)) (h : 0 < a N) :
    ∃ m ∈ {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧
      Practical (N-M*m-1) ∧ Practical (N-M*m+1)}, Practical (M*m) := by
  obtain ⟨p,q,he,hp,ha,hc,hq⟩ := odd_witness h ho
  have hx (j : ℕ) (hj : j < K) : q ≠ 2^j := by
    intro hh
    apply hb j hj
    rw [← hh,show N-q=p by omega]
    have := hq.1
    exact ⟨hp,by omega,ha,hc,Or.inr (by rwa [show N-p=q by omega])⟩
  obtain ⟨m,rfl⟩ := force hm hn hd hx he hp hq
  have hpos := Nat.pos_of_mul_pos_left hq.1
  have := hp.two_le
  have hr : N-M*m=p := by omega
  exact ⟨m,⟨hpos,by omega,by rwa [hr],by rwa [hr],by rwa [hr]⟩,hq⟩

/-- Constrained binary Goldbach after the unit and the two possible
uses of 3 have been tested. -/
def H1 : Prop :=
  ∀ N : ℕ, 3 < N → Even N → ¬ P N (N-1) → ¬ P N 3 → ¬ P N (N-3) →
    ∃ p q : ℕ, p+q=N ∧ 3 < p ∧ 3 < q ∧ p.Prime ∧ q.Prime ∧
      (p%12=5 ∨ p%12=7) ∧ Practical (p-1) ∧ Practical (p+1)

/-- Locate a sandwich prime in the forced progression. The complementary
factor has no practicality requirement here. -/
def H2 : Prop :=
  ∀ N K M : ℕ, 3 < N → Odd N → M=2^K → M^2+M < N →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M^2 → r^2 ∣ N) →
    (∀ j : ℕ, j < K → ¬ P N (N-2^j)) →
    {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧
      Practical (N-M*m-1) ∧ Practical (N-M*m+1)}.Nonempty

/-- At the largest admissible scale only, count the disjoint gaps.
Candidates with multiplier at most twice the scale work automatically. -/
def H3 : Prop :=
  ∀ N K M : ℕ, 3 < N → Odd N → M=2^K → M^2+M < N →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M^2 → r^2 ∣ N) →
    (¬ ((2*M)^2+2*M < N ∧ (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ (2*M)^2 → r^2 ∣ N))) →
    (∀ j : ℕ, j < K → ¬ P N (N-2^j)) →
    let G := {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧
      Practical (N-M*m-1) ∧ Practical (N-M*m+1)}
    G.Nonempty → (∀ m ∈ G, 2*M < m) →
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard

lemma finite_candidates (N M : ℕ) (hm : 0 < M) : {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧
      Practical (N-M*m-1) ∧ Practical (N-M*m+1)}.Finite := by
  apply (Set.finite_Iio N).subset
  intro m h
  exact (Nat.le_mul_of_pos_left m hm).trans_lt h.2.1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a210480.main := by
  intro h₁ h₂ h₃ N hn
  apply (positive_iff N).mpr
  rcases Nat.even_or_odd N with he|ho
  · by_cases h : P N (N-1)
    · exact ⟨_,h⟩
    by_cases ha : P N 3
    · exact ⟨_,ha⟩
    by_cases hb : P N (N-3)
    · exact ⟨_,hb⟩
    obtain ⟨p,q,eq,_,hq,hp,hq',_,hu,hv⟩ := h₁ N hn he h ha hb
    exact ⟨p,hp,by omega,hu,hv,Or.inl (by rwa [show N-p=q by omega])⟩
  obtain ⟨K,M,hm,hl,hd,hmax⟩ := scale hn
  by_cases hb : ∀ j : ℕ, j < K → ¬ P N (N-2^j)
  case neg =>
    push Not at hb
    obtain ⟨j,_,hp⟩ := hb
    exact ⟨_,hp⟩
  let G := {m : ℕ | 0 < m ∧ M*m < N ∧ (N-M*m).Prime ∧
      Practical (N-M*m-1) ∧ Practical (N-M*m+1)}
  have hpr : Practical M := hm.symm ▸ binary_base K
  have hne : G.Nonempty := h₂ N K M hn ho hm hl hd hb
  have aux : ∃ m ∈ G, Practical (M*m) := by
    by_cases hu : ∀ m ∈ G, 2*M < m
    · exact (count_iff hm hpr G (finite_candidates N M hpr.1)
        (fun _ h => h.1)).mp (h₃ N K M hn ho hm hl hd hmax hb hne hu)
    push Not at hu
    obtain ⟨m,hg,hsmall⟩ := hu
    refine ⟨m,hg,practical_mul hpr hg.1 ?_⟩
    rw [hm,binary_sum,pow_succ,mul_comm]
    rwa [hm] at hsmall
  obtain ⟨m,⟨_,hu,hp,ht,hv⟩,hw⟩ := aux
  have := hw.1
  exact ⟨N-M*m,hp,by omega,ht,hv,Or.inr (by rwa [Nat.sub_sub_self hu.le])⟩

theorem equivalence : (∀ n : ℕ, 3 < n → 0 < a n) ↔ H1 ∧ H2 ∧ H3 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2.1 h.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro N hn he hu hp₃ hq₃
    obtain ⟨p,hp⟩ := (positive_iff N).mp (h N hn)
    have ⟨hpr,hlt,ha,hb,hq⟩ := hp
    have hon := Nat.even_iff.mp he
    have hop := Nat.odd_iff.mp (prime_odd hpr hb)
    have hne : p ≠ 3 := fun hh => hp₃ (hh ▸ hp)
    have hl : 3 < p := by have := hpr.two_le; omega
    have hne' : N-p ≠ 1 := fun hh => hu ((show p=N-1 by omega) ▸ hp)
    have hne'' : N-p ≠ 3 := fun hh => hq₃ ((show p=N-3 by omega) ▸ hp)
    have hq' : (N-p).Prime := hq.resolve_right (fun h => by
      have := even_practical h (by omega)
      omega)
    exact ⟨p,N-p,by omega,hl,by omega,hpr,hq',sandwich_class hpr hl ha hb,ha,hb⟩
  · intro N K M hn ho hm hl hd hb
    obtain ⟨m,hg,_⟩ := normalized ho hm hl hd hb (h N hn)
    exact ⟨m,hg⟩
  · intro N K M hn ho hm hl hd _ hb G _ _
    have hpr : Practical M := hm.symm ▸ binary_base K
    exact (count_iff hm hpr G (finite_candidates N M hpr.1)
      (fun _ h => h.1)).mpr (normalized ho hm hl hd hb (h N hn))

end OMA.R_oeis_a210480_R2
