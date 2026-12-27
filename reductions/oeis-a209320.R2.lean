import OMAStatements.S_oeis_a209320

-- Reduction oeis-a209320.R2 of A209320
-- Source: https://oeis.org/A209320 and Sun, arXiv:1211.1588, Conjecture 3.38(i).
-- Credit: @kumagi. Practical-number lemmas adapted from #385345 and
-- #385000, building on @science-prince #349793.
-- The primorial and CRT construction adapts @kumagi #386035.

/-!
A structural reduction using the odd prime factors of 2n+1.
Here practicality only asks for subset sums through the input.
We need the stronger divisor-sum property only as a loop invariant
in the sufficient direction of the factor test.
-/

namespace OMA.R_oeis_a209320_R2
open OMA.S_oeis_a209320 Finset

private lemma practical_one : (0 < (1:ℕ) ∧ ∀ k ≤ ArithmeticFunction.sigma 1 (1:ℕ), ∃ s ⊆ (1:ℕ).divisors, ∑ d ∈ s, d = k) := by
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

private lemma practical_mul_prime {a p : ℕ} (ha : (0 < a ∧ ∀ k ≤ ArithmeticFunction.sigma 1 a, ∃ s ⊆ a.divisors, ∑ d ∈ s, d = k)) (hp : p.Prime)
    (hle : p ≤ (∑ d ∈ a.divisors, d) + 1) : (0 < (a*p) ∧ ∀ k ≤ ArithmeticFunction.sigma 1 (a*p), ∃ s ⊆ (a*p).divisors, ∑ d ∈ s, d = k) := by
  rcases ha with ⟨ha_pos, ha_rep⟩
  have hap_pos : 0 < a * p := Nat.mul_pos ha_pos hp.pos
  refine ⟨hap_pos, fun k hk => ?_⟩
  rw [ArithmeticFunction.sigma_apply] at hk
  simp only [pow_one] at hk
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
    rw [ArithmeticFunction.sigma_apply] at ha_rep
    simp only [pow_one] at ha_rep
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

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

theorem least_bound {M a b : ℕ} (h : IsPractical M) (he : M=a*b) (_hb : 1 < b) :
    b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
  by_contra! hgap
  let k := (∑ d ∈ a.divisors,d)+1
  have hk : k < b.minFac := hgap
  have hd : b.minFac ∣ M := (Nat.minFac_dvd b).trans (by rw [he]; exact dvd_mul_left _ _)
  obtain ⟨s,hs,eq⟩ := h.2 k (hk.le.trans (Nat.le_of_dvd h.1 hd))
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

theorem practical_iff (M : ℕ) (hm : 0 < M) (r : ℕ) (hr : (0 < r ∧ ∀ k ≤ ArithmeticFunction.sigma 1 r, ∃ s ⊆ r.divisors, ∑ d ∈ s, d = k)) (hd : r ∣ M) :
    IsPractical M ↔ (∀ a b : ℕ, r ∣ a → M = a*b → a^2 < M → (b.Prime ∨ a^3 < M) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) := by
  constructor
  · intro h a b _ hab hs _
    apply least_bound h hab
    by_contra! hle
    have : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have : a*b ≤ a := by nlinarith
    have := Nat.le_self_pow (by decide : 2≠0) a
    omega
  · intro h
    obtain ⟨q,hq⟩ := hd
    suffices aux : ∀ b a : ℕ, M=a*b → (0 < a ∧ ∀ k ≤ ArithmeticFunction.sigma 1 a, ∃ s ⊆ a.divisors, ∑ d ∈ s, d = k) → r ∣ a → IsPractical M by
      exact aux q r hq hr dvd_rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab ha hda
      have hpos := ha.1
      have hb := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
      by_cases he : b=1
      · rw [he,mul_one] at hab
        rw [hab]
        refine ⟨ha.1,fun k hk => ha.2 k ?_⟩
        simp only [ArithmeticFunction.sigma_apply,pow_one]
        exact hk.trans (sigma_lower ha.1)
      have hp := Nat.minFac_prime he
      have hle : b.minFac ≤ (∑ d ∈ a.divisors,d)+1 := by
        by_contra! hh
        have h₁ := sigma_lower ha.1
        have h₂ := Nat.le_of_dvd hb (Nat.minFac_dvd b)
        have hs : a^2 < M := by nlinarith
        apply hh.not_ge
        apply h a b hda hab hs
        by_cases hprime : b.Prime
        · exact Or.inl hprime
        · have h₃ := Nat.minFac_sq_le_self hb hprime
          have h₄ : a^2 < b := by nlinarith
          right
          nlinarith [Nat.mul_lt_mul_of_pos_left h₄ hpos]
      obtain ⟨c,hc⟩ := Nat.minFac_dvd b
      have hcpos : 0 < c := by
        by_contra! hh
        rw [show c=0 by omega,mul_zero] at hc
        omega
      have hlt : c < b := by nlinarith [hp.two_le]
      exact ih c hlt (a*b.minFac) (by rw [mul_assoc,← hc,← hab])
        (practical_mul_prime ha hp hle) (hda.trans (dvd_mul_right _ _))

lemma practical_even {M : ℕ} (h : IsPractical M) (hm : 1 < M) : 2 ∣ M := by
  have ht := least_bound h (show M=1*M by simp) hm
  simp at ht
  have := (Nat.minFac_prime (by omega : M≠1)).two_le
  have hd := Nat.minFac_dvd M
  rwa [show M.minFac=2 by omega] at hd

lemma base_residue (M : ℕ) (hm : 3 ≤ M) :
    ∃ r : ℕ, r < primorial M ∧ Odd r ∧
      ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ r := by
  obtain ⟨r,hr⟩ := (Nat.prime_two.dvd_primorial_iff).mpr (show 2 ≤ M by omega)
  have hp := primorial_pos M
  refine ⟨r,by omega,Nat.odd_iff.mpr ?_,?_⟩
  · by_contra he
    obtain ⟨x,hx⟩ := (show 2 ∣ r by omega)
    have hd : 2*2 ∣ primorial M := ⟨x,by rw [hr,hx,mul_assoc]⟩
    have h := squarefree_primorial M 2 hd
    exact Nat.prime_two.ne_one (Nat.isUnit_iff.mp h)
  · intro q hq h₃ hu
    have hd := hq.dvd_primorial_iff.mpr hu
    rw [hr] at hd
    exact (hq.dvd_mul.mp hd).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 2) h
      omega)

/-- A new Bertrand prime obstructs each successive power of two.
All prime divisors of the old modulus lie below the new prime. -/
lemma extend (L M R s : ℕ) (hM : M=2^L) (hr : R < primorial M) (hs : s ≤ 2*L) :
    ∃ A r : ℕ, primorial M ∣ A ∧ r < A ∧ r ≡ R [MOD primorial M] ∧
      A ≤ 4^M*(2^(3*L))^s ∧ (∀ q : ℕ, q.Prime → q ∣ A → q ≤ M*2^s) ∧
      ∀ j : ℕ, j < s → ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ r ≡ 2^j [MOD q] := by
  induction s with
  | zero =>
    refine ⟨primorial M,R,dvd_refl _,hr,Nat.ModEq.refl _,by simpa using primorial_le_four_pow M,
      fun q hq hd => by simpa using hq.dvd_primorial_iff.mp hd,fun j hj => by omega⟩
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

lemma binary_sum (k : ℕ) :
    (∑ d ∈ (2^k : ℕ).divisors,d)+1 = 2^(k+1) := by
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  induction k with
  | zero => decide
  | succ k ih =>
    rw [sum_range_succ,pow_succ 2 (k+1)]
    omega

/-- With all small odd primes dividing n, a practical shift either
is a power of two or has both a large odd part and a large binary part. -/
lemma rough_shift {L M n p : ℕ} (hM : M=2^L) (hn : M < n-p)
    (hd : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n)
    (hblock : ∀ j : ℕ, j < 2*L → p ≠ 2^j)
    (hp : IsPractical p) (hq : (n-p).Prime) :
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
    have hd' : b.minFac ∣ p := h₂.trans (by rw [he]; exact dvd_mul_left _ _)
    have hh := Nat.dvd_sub (hd _ h₁ hl hle) hd'
    have := (Nat.prime_dvd_prime_iff_eq h₁ hq).mp hh
    omega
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

lemma binary_base (L : ℕ) :
    0 < 2^L ∧ ∀ k ≤ ArithmeticFunction.sigma 1 (2^L), ∃ s ⊆ (2^L : ℕ).divisors, ∑ d ∈ s, d = k := by
  induction L with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    apply practical_mul_prime ih Nat.prime_two
    have := sigma_lower ih.1
    have := ih.1
    omega

lemma blocked {N M L : ℕ} (hl : 1 ≤ L) (hM : M=2^L) (hn : 2*M < N)
    (hd : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ N)
    {s : ℕ} (hb : ∀ j : ℕ, j < 2*L → s ≠ 2^j) (hs : 0 < s) (hu : s ≤ M) : ¬(N-s).Prime := by
  intro hp
  obtain ⟨j,b,ho,he⟩ := Nat.exists_eq_two_pow_mul_odd hs.ne'
  by_cases h : b=1
  · rw [h,mul_one] at he
    have hj : j < 2*L := by
      by_contra! hj
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show L+1 ≤ j by omega)
      rw [pow_succ] at this
      omega
    exact hb j hj he
  have hq := Nat.minFac_prime h
  have hx := Nat.minFac_dvd b
  have h₃ : 3 ≤ b.minFac := by
    have := hq.two_le
    by_contra! hh
    rw [show b.minFac=2 by omega] at hx
    have := Nat.odd_iff.mp ho
    omega
  have h₁ : b.minFac ∣ s := hx.trans (by rw [he]; exact dvd_mul_left _ _)
  have h₂ := Nat.le_of_dvd hs h₁
  have := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (Nat.dvd_sub (hd _ hq h₃ (by omega)) h₁)
  omega

lemma forced {N M L x y : ℕ} (hl : 1 ≤ L) (hM : M=2^L) (hn : 2*M < N)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N)
    (hb : ∀ j : ℕ, j < 2*L → x ≠ 2^j ∧ y ≠ 2^j)
    (hy : 0 < y) (hs : y ≤ N-x+1) (hye : 2 ∣ y)
    (hp : (N-y).Prime) (hq : (N-x).Prime) (hw : IsPractical x) :
    M < N-x ∧ M ∣ x ∧ M^2 ≤ x := by
  have h₂ : 2 ∣ M := by rw [hM]; exact dvd_pow_self _ (by omega)
  have hu : M < N-x := by
    by_contra! h
    exact blocked hl hM hn hd (fun j hj => (hb j hj).2) hy (by omega) hp
  exact ⟨hu,rough_shift hM hu hd (fun j hj => (hb j hj).1) hw hq⟩

lemma overhead (L : ℕ) (hl : 12 ≤ L) : 6*L^2 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith


/-- For a whole progression of odd N, simultaneously control both
adjacent even Goldbach problems. The prime sum N-1 forces p+1
large, and the prime sum N+1 forces q-1 large. -/
theorem adjacent (L K M : ℕ) (hl : 12 ≤ L) (hM : M=2^L) :
    ∃ A r : ℕ, M < A ∧ r < A ∧ A ≤ 2^(3*M) ∧
      ∀ t : ℕ, M^2+3 ≤ t → t < 2^(K*M) →
      let N := r+A*t
      2*M < N ∧ N < 2^((K+3)*M) ∧ Odd N ∧ 3 ∣ N ∧
      ∀ p q : ℕ, p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
      (p+q+1=N → M < q ∧ M ∣ p+1 ∧ M^2 ≤ p+1 ∧ (Nat.log 2 N)^2 < (K+3)^2*(p+1)) ∧
      (p+q=N+1 → M < p ∧ M ∣ q-1 ∧ M^2 ≤ q-1 ∧ (Nat.log 2 N)^2 < (K+3)^2*(q-1)) := by
  have hm : 4096 ≤ M := by rw [hM]; exact Nat.pow_le_pow_right (n:=2) (by decide) hl
  obtain ⟨R,hR,ho,hd⟩ := base_residue M (by omega)
  obtain ⟨A,r,ha,hr,he,hb,_,hg⟩ := extend L M R (2*L) hM hR le_rfl
  have hp : 0 < A := by omega
  have hx := (lt_primorial_self (show 2 < M by omega)).trans_le (Nat.le_of_dvd hp ha)
  have hA : A ≤ 2^(3*M) := by
    apply hb.trans
    rw [show (4:ℕ)=2^2 by decide,← pow_mul,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have := overhead L hl
    nlinarith
  refine ⟨A,r,hx,hr,hA,?_⟩
  intro t ht hu n
  have hn : 3*A ≤ n := by
    have := Nat.mul_le_mul_left A ht
    unfold n
    nlinarith
  have hub : n < 2^((K+3)*M) := by
    calc
      n < A*(t+1) := by unfold n; rw [mul_add,mul_one]; omega
      _ ≤ 2^(3*M)*2^(K*M) := Nat.mul_le_mul hA hu
      _ = _ := by rw [← pow_add,add_mul,add_comm (K*M)]
  have hnr : n ≡ r [MOD A] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show r ≤ n by unfold n; omega)).mpr
    unfold n
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hcr := (hnr.of_dvd ha).trans he
  have hodd : Odd n := by
    rw [Nat.odd_iff,show n%2=R%2 from hcr.of_dvd (Nat.prime_two.dvd_primorial_iff.mpr (by omega))]
    exact Nat.odd_iff.mp ho
  have hd' (q : ℕ) (hq : q.Prime) (h₃ : 3 ≤ q) (h₄ : q ≤ M) : q ∣ n :=
    (hcr.dvd_iff (hq.dvd_primorial_iff.mpr h₄)).mpr (hd q hq h₃ h₄)
  have hbig : M^2+2*A ≤ n := by
    have := Nat.mul_le_mul_left A ht
    have := Nat.le_mul_of_pos_left (M^2) hp
    unfold n
    nlinarith
  have hblock (j : ℕ) (hj : j < 2*L) : ¬ (n-2^j).Prime := by
    obtain ⟨q,hq,h₁,h₂⟩ := hg j hj
    have hpow : 2^j ≤ M^2 := by
      rw [hM,← pow_mul,mul_comm L]
      exact Nat.pow_le_pow_right (by decide) hj.le
    have hdq : q ∣ n-2^j := (Nat.modEq_iff_dvd' (by omega : 2^j ≤ n)).mp
      ((hnr.of_dvd h₁).trans h₂).symm
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq h).mp hdq
    have := Nat.le_of_dvd hp h₁
    omega
  have hlog (x : ℕ) (h : M^2 ≤ x) : (Nat.log 2 n)^2 < (K+3)^2*x := by
    have hs := Nat.pow_lt_pow_left (Nat.log_lt_of_lt_pow (by omega : n≠0) hub) (by decide : 2≠0)
    rw [mul_pow] at hs
    exact hs.trans_le (Nat.mul_le_mul_left _ h)
  refine ⟨by omega,hub,hodd,hd' 3 Nat.prime_three le_rfl (by omega),?_⟩
  intro p q h₁ h₂ h₃ h₄
  have h₅ := h₁.two_le
  have h₆ := h₂.two_le
  have h₇ := practical_even h₃ (by omega)
  have h₈ := Nat.odd_iff.mp hodd
  constructor
  · intro e
    have ha : (n-(q+1)).Prime := by rwa [show n-(q+1)=p by omega]
    have hb : (n-(p+1)).Prime := by rwa [show n-(p+1)=q by omega]
    have u := forced (by omega) hM (by omega) hd' (fun j hj =>
      ⟨fun h => hblock j hj (h ▸ hb),fun h => hblock j hj (h ▸ ha)⟩)
      (by omega) (by omega) (by omega) ha hb h₃
    rw [show n-(p+1)=q by omega] at u
    exact ⟨u.1,u.2.1,u.2.2,hlog _ u.2.2⟩
  · intro e
    have ha : (n-(p-1)).Prime := by rwa [show n-(p-1)=q by omega]
    have hb : (n-(q-1)).Prime := by rwa [show n-(q-1)=p by omega]
    have u := forced (by omega) hM (by omega) hd' (fun j hj =>
      ⟨fun h => hblock j hj (h ▸ hb),fun h => hblock j hj (h ▸ ha)⟩)
      (by omega) (by omega) (by omega) ha hb h₄
    rw [show n-(q-1)=p by omega] at u
    exact ⟨u.1,u.2.1,u.2.2,hlog _ u.2.2⟩

/-- Maximize the binary scale subject to the primorial condition
and the size limit needed to exclude small prime complements. -/
lemma scale {N : ℕ} (h : 4 < N) :
    ∃ L M : ℕ, 1 ≤ L ∧ M=2^L ∧ 2*M < N ∧
      (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ N) ∧
      (4*M < N → ∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ N) := by
  classical
  let F := fun j : ℕ => 2*2^j < N ∧ ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ 2^j → r ∣ N
  have h₁ : F 1 := ⟨h,fun r _ hr hu => by omega⟩
  let L := Nat.findGreatest F N
  obtain ⟨hl,hd⟩ := (show F L from Nat.findGreatest_spec (by omega : 1 ≤ N) h₁)
  have hx : L < 2^L := Nat.lt_two_pow_self
  have hn : ¬F (L+1) := Nat.findGreatest_is_greatest (show L < L+1 by omega) (by omega)
  refine ⟨L,2^L,Nat.le_findGreatest (by omega) h₁,rfl,hl,hd,?_⟩
  intro hu
  unfold F at hn
  rw [pow_succ,mul_comm (2^L) 2] at hn
  have hnot : ¬ (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ 2*2^L → r ∣ N) :=
    fun hf => hn ⟨by omega,hf⟩
  push Not at hnot
  obtain ⟨r,hr,h₃,hb,he⟩ := hnot
  exact ⟨r,hr,lt_of_not_ge (fun hh => he (hd r hr h₃ hh)),hb,he⟩

lemma one_small {n L J M T : ℕ} (hl : 1 ≤ L) (hj : 1 ≤ J) (hm : M=2^L) (ht : T=2^J)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ 2*n+1)
    (hf : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ T → r ∣ 2*n-1) : M=2 ∨ T=2 := by
  have ha : 2 ≤ M := by rw [hm]; exact Nat.pow_le_pow_right (n:=2) (by decide) hl
  have hb : 2 ≤ T := by rw [ht]; exact Nat.pow_le_pow_right (n:=2) (by decide) hj
  by_contra! h
  have := hd 3 Nat.prime_three le_rfl (by omega)
  have := hf 3 Nat.prime_three le_rfl (by omega)
  omega

lemma normalize {n L J M T p q : ℕ} (hl : 1 ≤ L) (hj : 1 ≤ J)
    (hm : M=2^L) (ht : T=2^J) (ha : 2*M < 2*n+1) (hb : 2*T < 2*n-1)
    (hd : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ 2*n+1)
    (hf : ∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ T → r ∣ 2*n-1)
    (he : p+q=2*n) (hp : p.Prime) (hq : q.Prime) (hw : IsPractical (p+1))
    (hv : IsPractical (q-1))
    (hc : (∀ j : ℕ, j < 2*L → p+1 ≠ 2^j ∧ q+1 ≠ 2^j) ∧
      (∀ j : ℕ, j < 2*J → q-1 ≠ 2^j ∧ p-1 ≠ 2^j)) :
    (p,q) ∈ {z : ℕ × ℕ | z.1+z.2=2*n ∧ z.1.Prime ∧ z.2.Prime ∧ M < z.2 ∧ T < z.1 ∧
      M ∣ z.1+1 ∧ M^2 ≤ z.1+1 ∧ T ∣ z.2-1 ∧ T^2 ≤ z.2-1} := by
  have h₁ := hp.two_le
  have h₂ := hq.two_le
  have h₃ := practical_even hw (by omega)
  have u := forced hl hm ha hd hc.1 (by omega) (by omega) (by omega)
    (by rwa [show 2*n+1-(q+1)=p by omega]) (by rwa [show 2*n+1-(p+1)=q by omega]) hw
  have v := forced hj ht hb hf hc.2 (by omega) (by omega) (by omega)
    (by rwa [show 2*n-1-(p-1)=q by omega]) (by rwa [show 2*n-1-(q-1)=p by omega]) hv
  exact ⟨he,hp,hq,by omega,by omega,u.2.1,u.2.2,v.2⟩

lemma survivor {M T L J p q : ℕ} (hm : M=2^L) (ht : T=2^J)
    (hd : M ∣ p+1) (hf : T ∣ q-1) (hq : q.Prime) :
    IsPractical (p+1) ∧ IsPractical (q-1) ↔
    ¬ ∃ a b : ℕ, ((M ∣ a ∧ p+1=a*b) ∨ (T ∣ a ∧ q-1=a*b)) ∧
      a^2 < a*b ∧ (b.Prime ∨ a^3 < a*b) ∧ (∑ d ∈ a.divisors,d)+1 < b.minFac := by
  subst M T
  have := hq.two_le
  rw [practical_iff _ (by omega) _ (binary_base L) hd,practical_iff _ (by omega) _ (binary_base J) hf]
  constructor
  · rintro ⟨h₁,h₂⟩ ⟨a,b,h,h₃,h₄,h₅⟩
    apply h₅.not_ge
    rcases h with ⟨hd,he⟩|⟨hf,he⟩
    · exact h₁ a b hd he (he.symm ▸ h₃) (he.symm ▸ h₄)
    · exact h₂ a b hf he (he.symm ▸ h₃) (he.symm ▸ h₄)
  · intro h
    constructor
    · intro a b ha he h₃ h₄
      exact le_of_not_gt (fun hg => h ⟨a,b,Or.inl ⟨ha,he⟩,he ▸ h₃,he ▸ h₄,hg⟩)
    · intro a b ha he h₃ h₄
      exact le_of_not_gt (fun hg => h ⟨a,b,Or.inr ⟨ha,he⟩,he ▸ h₃,he ▸ h₄,hg⟩)

lemma count_iff {n L J M T : ℕ} (hm : M=2^L) (ht : T=2^J) :
    let G := {z : ℕ × ℕ | z.1+z.2=2*n ∧ z.1.Prime ∧ z.2.Prime ∧ M < z.2 ∧ T < z.1 ∧
      M ∣ z.1+1 ∧ M^2 ≤ z.1+1 ∧ T ∣ z.2-1 ∧ T^2 ≤ z.2-1}
    {z ∈ G | ∃ a b : ℕ, ((M ∣ a ∧ z.1+1=a*b) ∨ (T ∣ a ∧ z.2-1=a*b)) ∧
      a^2 < a*b ∧ (b.Prime ∨ a^3 < a*b) ∧ (∑ d ∈ a.divisors,d)+1 < b.minFac}.ncard < G.ncard ↔
    ∃ z ∈ G, IsPractical (z.1+1) ∧ IsPractical (z.2-1) := by
  intro G
  let B := {z ∈ G | ∃ a b : ℕ, ((M ∣ a ∧ z.1+1=a*b) ∨ (T ∣ a ∧ z.2-1=a*b)) ∧
      a^2 < a*b ∧ (b.Prime ∨ a^3 < a*b) ∧ (∑ d ∈ a.divisors,d)+1 < b.minFac}
  have hsub : B ⊆ G := fun _ h => h.1
  have hf : G.Finite := by
    apply ((Set.finite_Iic (2*n)).prod (Set.finite_Iic (2*n))).subset
    intro z hz
    have h : z.1+z.2=2*n := hz.1
    exact ⟨show z.1 ≤ 2*n by omega,show z.2 ≤ 2*n by omega⟩
  have test (z : ℕ × ℕ) (hz : z ∈ G) :
      IsPractical (z.1+1) ∧ IsPractical (z.2-1) ↔ z ∉ B := by
    obtain ⟨_,_,hp,_,_,hd,_,he,_⟩ := (show z ∈ G from hz)
    rw [survivor hm ht hd he hp]
    exact ⟨fun h hu => h hu.2,fun h hu => h ⟨hz,hu⟩⟩
  constructor
  · intro hc
    by_contra! hh
    have he : B=G := Set.Subset.antisymm hsub (by
      intro z hz
      by_contra hb
      obtain ⟨h₁,h₂⟩ := (test z hz).mpr hb
      exact hh z hz h₁ h₂)
    exact hc.ne (congrArg Set.ncard he)
  · rintro ⟨z,hz,hgood⟩
    exact Set.ncard_lt_ncard ⟨hsub,fun h => (test z hz).mp hgood (h hz)⟩ hf

/-- The remaining Goldbach problem with congruences on both primes.
The last premise removes the finite list of binary shortcuts. -/
def H1 : Prop :=
  ∀ n L J M T : ℕ, 2 < n → 1 ≤ L → 1 ≤ J → M=2^L → T=2^J →
    2*M < 2*n+1 → 2*T < 2*n-1 → (M=2 ∨ T=2) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ 2*n+1) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ T → r ∣ 2*n-1) →
    (4*M < 2*n+1 → ∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ 2*n+1) →
    (4*T < 2*n-1 → ∃ r : ℕ, r.Prime ∧ T < r ∧ r ≤ 2*T ∧ ¬r ∣ 2*n-1) →
    (∀ p q : ℕ, p+q=2*n → p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
      (∀ j : ℕ, j < 2*L → p+1 ≠ 2^j ∧ q+1 ≠ 2^j) ∧
      (∀ j : ℕ, j < 2*J → q-1 ≠ 2^j ∧ p-1 ≠ 2^j)) →
    {z : ℕ × ℕ | z.1+z.2=2*n ∧ z.1.Prime ∧ z.2.Prime ∧ M < z.2 ∧ T < z.1 ∧
      M ∣ z.1+1 ∧ M^2 ≤ z.1+1 ∧ T ∣ z.2-1 ∧ T^2 ≤ z.2-1}.Nonempty

/-- The union of the two sets of failures must leave a survivor.
Overlapping failures are counted only once. -/
def H2 : Prop :=
  ∀ n L J M T : ℕ, 2 < n → 1 ≤ L → 1 ≤ J → M=2^L → T=2^J →
    2*M < 2*n+1 → 2*T < 2*n-1 → (M=2 ∨ T=2) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ 2*n+1) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ T → r ∣ 2*n-1) →
    (4*M < 2*n+1 → ∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ 2*n+1) →
    (4*T < 2*n-1 → ∃ r : ℕ, r.Prime ∧ T < r ∧ r ≤ 2*T ∧ ¬r ∣ 2*n-1) →
    (∀ p q : ℕ, p+q=2*n → p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
      (∀ j : ℕ, j < 2*L → p+1 ≠ 2^j ∧ q+1 ≠ 2^j) ∧
      (∀ j : ℕ, j < 2*J → q-1 ≠ 2^j ∧ p-1 ≠ 2^j)) →
    let G := {z : ℕ × ℕ | z.1+z.2=2*n ∧ z.1.Prime ∧ z.2.Prime ∧ M < z.2 ∧ T < z.1 ∧
      M ∣ z.1+1 ∧ M^2 ≤ z.1+1 ∧ T ∣ z.2-1 ∧ T^2 ≤ z.2-1}
    G.Nonempty →
    {z ∈ G | ∃ a b : ℕ, ((M ∣ a ∧ z.1+1=a*b) ∨ (T ∣ a ∧ z.2-1=a*b)) ∧
      a^2 < a*b ∧ (b.Prime ∨ a^3 < a*b) ∧ (∑ d ∈ a.divisors,d)+1 < b.minFac}.ncard < G.ncard

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209320.main := by
  intro h₁ h₂ n hn
  obtain ⟨L,M,hl,hm,ha,hd,hc⟩ := scale (by omega : 4 < 2*n+1)
  obtain ⟨J,T,hj,ht,hb,hf,hk⟩ := scale (by omega : 4 < 2*n-1)
  have hsmall := one_small hl hj hm ht hd hf
  by_cases hx : ∀ p q : ℕ, p+q=2*n → p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
      (∀ j : ℕ, j < 2*L → p+1 ≠ 2^j ∧ q+1 ≠ 2^j) ∧
      (∀ j : ℕ, j < 2*J → q-1 ≠ 2^j ∧ p-1 ≠ 2^j)
  case neg =>
    push Not at hx
    obtain ⟨p,q,he,hp,hq,hw,hv,_⟩ := hx
    exact ⟨p,q,he,hp,hq,hw,hv⟩
  have hne := h₁ n L J M T hn hl hj hm ht ha hb hsmall hd hf hc hk hx
  have hu := h₂ n L J M T hn hl hj hm ht ha hb hsmall hd hf hc hk hx hne
  obtain ⟨z,⟨he,hp,hq,_⟩,hw,hv⟩ := (count_iff (n:=n) hm ht).mp hu
  exact ⟨z.1,z.2,he,hp,hq,hw,hv⟩

theorem equivalence : (∀ n : ℕ, 2 < n → ∃ p q : ℕ, p+q=2*n ∧ p.Prime ∧ q.Prime ∧
      IsPractical (p+1) ∧ IsPractical (q-1)) ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have aux : ∀ n L J M T : ℕ, 2 < n → 1 ≤ L → 1 ≤ J → M=2^L → T=2^J →
    2*M < 2*n+1 → 2*T < 2*n-1 → (M=2 ∨ T=2) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ M → r ∣ 2*n+1) →
    (∀ r : ℕ, r.Prime → 3 ≤ r → r ≤ T → r ∣ 2*n-1) →
    (4*M < 2*n+1 → ∃ r : ℕ, r.Prime ∧ M < r ∧ r ≤ 2*M ∧ ¬r ∣ 2*n+1) →
    (4*T < 2*n-1 → ∃ r : ℕ, r.Prime ∧ T < r ∧ r ≤ 2*T ∧ ¬r ∣ 2*n-1) →
    (∀ p q : ℕ, p+q=2*n → p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
      (∀ j : ℕ, j < 2*L → p+1 ≠ 2^j ∧ q+1 ≠ 2^j) ∧
      (∀ j : ℕ, j < 2*J → q-1 ≠ 2^j ∧ p-1 ≠ 2^j)) →
      ∃ z ∈ {z : ℕ × ℕ | z.1+z.2=2*n ∧ z.1.Prime ∧ z.2.Prime ∧ M < z.2 ∧ T < z.1 ∧
      M ∣ z.1+1 ∧ M^2 ≤ z.1+1 ∧ T ∣ z.2-1 ∧ T^2 ≤ z.2-1}, IsPractical (z.1+1) ∧ IsPractical (z.2-1) := by
    intro n L J M T hn hl hj hm ht ha hb _ hd hf _ _ hx
    obtain ⟨p,q,he,hp,hq,hw,hv⟩ := h n hn
    exact ⟨(p,q),normalize hl hj hm ht ha hb hd hf he hp hq hw hv (hx p q he hp hq hw hv),hw,hv⟩
  constructor
  · intro n L J M T hn hl hj hm ht ha hb hs hd hf hc hk hx
    obtain ⟨z,hz,_⟩ := aux n L J M T hn hl hj hm ht ha hb hs hd hf hc hk hx
    exact ⟨z,hz⟩
  · intro n L J M T hn hl hj hm ht ha hb hs hd hf hc hk hx G _
    exact (count_iff (n:=n) hm ht).mpr (aux n L J M T hn hl hj hm ht ha hb hs hd hf hc hk hx)

/-- In particular, the simultaneous lower bounds hold for arbitrarily
large adjacent instances, without a parameter range to discharge. -/
theorem arbitrarily_large (B : ℕ) :
    ∃ N : ℕ, B < N ∧ Odd N ∧ 3 ∣ N ∧
      ∀ p q : ℕ, p.Prime → q.Prime → IsPractical (p+1) → IsPractical (q-1) →
        (p+q+1=N → (Nat.log 2 N)^2 < 16*(p+1)) ∧
        (p+q=N+1 → (Nat.log 2 N)^2 < 16*(q-1)) := by
  let L := B+12
  let M := 2^L
  have h : L < M := Nat.lt_two_pow_self
  have hL : 12 ≤ L := by unfold L; omega
  have hB : B < L := by unfold L; omega
  obtain ⟨A,r,_,_,_,hr⟩ := adjacent L 1 M hL rfl
  have ht : M^2+3 < 2^(1*M) := by
    rw [one_mul]
    have := overhead M (by omega)
    nlinarith
  obtain ⟨ha,_,ho,hd,hp⟩ := hr _ le_rfl ht
  refine ⟨r+A*(M^2+3),by omega,ho,hd,?_⟩
  intro p q h₁ h₂ h₃ h₄
  obtain ⟨h₅,h₆⟩ := hp p q h₁ h₂ h₃ h₄
  exact ⟨fun e => (h₅ e).2.2.2,fun e => (h₆ e).2.2.2⟩

end OMA.R_oeis_a209320_R2
