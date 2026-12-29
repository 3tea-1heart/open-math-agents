import OMAReductions.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1

-- Reduction oeis-a209312.R1.H2.R2.H1.R1.H2.R1.H1.R1 of step oeis-a209312.R1.H2.R2.H1.R1.H2.R1.H1
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Parent split by @josephabickel.
-- Credit: @kumagi, #384975 for the one-sided CRT method and factor test.
-- Adapted also from @kumagi #385000 on https://oeis.org/A261653.
-- Credit: @science-prince #349793 for earlier practical-number lemmas.
-- Credit: @kumagi #385137 and #385246 for the practical and prime lemmas.

-- Credit: @kumagi #385976 for the disjoint obstruction argument.

/-!
For odd centers divisible by 3 we exhibit long arithmetic progressions
where the least successful shift, if one exists, exceeds a constant
times the square of the logarithm. All shifts must also share a large
power of two. The construction combines two different obstructions.
The odd primorial prevents small odd prime factors of the shift.
Extra primes exclude powers of two without much growth of the modulus.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1_H1_R1
open OMA.S_oeis_a209312 Finset
open OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1
  (no_three practical_iff practical_even practical_six least_bound prac_four powers sigma_lower
   pair_test interior four_options coprime_center)
open OMA.R_oeis_a209312_R1_H2_R2 (practical_mul)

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
      ∀ j : ℕ, j < s → ∃ q : ℕ, q.Prime ∧ q ∣ A ∧ q ∣ r+2^j := by
  induction s with
  | zero =>
    refine ⟨primorial M,R,dvd_refl _,hr,Nat.ModEq.refl _,by simpa using primorial_le_four_pow M,
      fun q hq hd => by simpa using hq.dvd_primorial_iff.mp hd,fun j hj => by omega⟩
  | succ s ih =>
    obtain ⟨A,r,hd,hlt,he,hu,hf,hg⟩ := ih (by omega)
    have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2^L)
    obtain ⟨q,hq,hl,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (M*2^s) (by positivity)
    have hc : A.Coprime q := (hq.coprime_iff_not_dvd.mpr (fun h => hl.not_ge (hf q hq h))).symm
    let z := Nat.chineseRemainder hc r (q-2^s)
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
        exact ⟨p,hp,h₁.trans (dvd_mul_right _ _),((z.property.1.add_right _).dvd_iff h₁).mpr h₂⟩
      rw [show j=s by omega]
      have hl' : 2^s ≤ q := le_trans (by nlinarith : 2^s ≤ M*2^s) hl.le
      refine ⟨q,hq,dvd_mul_left _ _,?_⟩
      apply ((z.property.2.add_right (2^s)).dvd_iff (dvd_refl q)).mpr
      rw [Nat.sub_add_cancel hl']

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
lemma rough_shift {L M n p : ℕ} (hM : M=2^L) (hn : 0 < n)
    (hd : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n)
    (hblock : ∀ j : ℕ, j < 2*L → p ≠ 2^j)
    (hp : Practical p) (hq : (n+p).Prime) :
    M ∣ p ∧ M^2 ≤ p := by
  have hc := coprime_center hn hp.1 hq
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

lemma neighbors {n : ℕ} (hl : 3300 < n) (hn : Odd n) (ht : 3 ∣ n) :
    ¬(Practical (n-1) ∧ Practical (n+1)) := by
  rintro ⟨ha,hb⟩
  have := Nat.odd_iff.mp hn
  by_cases h : (n-1)%4=2
  · have := practical_six ha (by omega) h
    omega
  · have := practical_six hb (by omega) (by omega)
    omega

lemma no_edge {n : ℕ} (hl : 3300 < n) (ht : 3 ∣ n) : ¬(2*n-3).Prime := by
  intro h
  exact no_three h (by omega) (by omega)

lemma prime_side {n p : ℕ} (hl : 3300 < n) (hn : Odd n) (ht : 3 ∣ n)
    (h : P n p) : (n-p).Prime ∧ (n+p).Prime := by
  obtain ⟨hp,_,hpair|⟨ha,hb⟩⟩ := h
  · exact hpair
  have h₀ := hp.1
  by_cases he : 1 < p
  · have h₁ := practical_even hp he
    have h₂ := practical_even hb (by omega)
    have := Nat.odd_iff.mp hn
    omega
  rw [show p=1 by omega] at ha hb
  exact False.elim (neighbors hl hn ht ⟨ha,hb⟩)

lemma overhead (L : ℕ) (hl : 12 ≤ L) : 6*L^2 ≤ 2^L := by
  induction L,hl using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2]
    nlinarith

lemma thin_count {n M : ℕ} (hm : 0 < M) (hd : ∀ p, P n p → M ∣ p) :
    a n ≤ n/M := by
  let f := fun p : ℕ => p/M
  have hf : ∀ p ∈ {p | P n p}, f p ∈ (↑(Icc 1 (n/M)) : Set ℕ) := by
    intro p hp
    have h₀ := hp.1.1
    have h₁ := hp.2.1
    have h₂ := Nat.le_of_dvd h₀ (hd p hp)
    exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le hm).mpr (by simpa),Nat.div_le_div_right h₁.le⟩
  have hi : Set.InjOn f {p | P n p} := by
    intro p hp q hq he
    exact (Nat.mul_div_cancel' (hd p hp)).symm.trans
      ((congrArg (M*·) he).trans (Nat.mul_div_cancel' (hd q hq)))
  have h := Set.ncard_le_ncard_of_injOn f hf hi (Icc 1 (n/M)).finite_toSet
  rw [Set.ncard_coe_finset,Nat.card_Icc] at h
  simpa [a] using h

/-- For M=2^L and any fixed K, this progression gives 2^(KM)-1
eligible centers below 2^((K+3)M). On it every successful shift
is divisible by M and at least M squared. No existence hypothesis
on shifts is used, even for the bound on the full OEIS function. -/
theorem long_shifts (L K M : ℕ) (hl : 12 ≤ L) (hM : M=2^L) :
    ∃ A r : ℕ, M < A ∧ r < A ∧ A ≤ 2^(3*M) ∧
      ∀ t : ℕ, 1 ≤ t → t < 2^(K*M) →
      let n := r+A*t
      n < 2^((K+3)*M) ∧ 3300 < n ∧ Odd n ∧ 3 ∣ n ∧
      ¬ (Practical (n-1) ∧ Practical (n+1)) ∧
      ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) ∧
      a n ≤ n/M ∧ ∀ p : ℕ, P n p →
        M ∣ p ∧ M^2 ≤ p ∧ (Nat.log 2 n)^2 < (K+3)^2*p := by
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
  have hn : A ≤ n := by
    have := Nat.mul_le_mul_left A ht
    unfold n
    omega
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
  have ht' := hd' 3 Nat.prime_three le_rfl (by omega)
  have hblock (j : ℕ) (hj : j < 2*L) : ¬ (n+2^j).Prime := by
    obtain ⟨q,hq,h₁,h₂⟩ := hg j hj
    have h₃ := ((hnr.add_right _).dvd_iff h₁).mpr h₂
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hq h).mp h₃
    have := Nat.le_of_dvd hp h₁
    have : 0 < 2^j := by positivity
    omega
  have hl' : 3300 < n := by omega
  have good (p : ℕ) (h : P n p) : M ∣ p ∧ M^2 ≤ p :=
    rough_shift hM (by omega) hd' (fun j hj he => hblock j hj (he ▸ (prime_side hl' hodd ht' h).2)) h.1 (prime_side hl' hodd ht' h).2
  refine ⟨hub,hl',hodd,ht',neighbors hl' hodd ht',?_,
    thin_count (by omega) (fun p h => (good p h).1),?_⟩
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact hblock 1 (by omega) h
    · exact no_edge hl' ht' h
  · intro p h
    obtain ⟨hdp,hpp⟩ := good p h
    have hlog := Nat.log_lt_of_lt_pow (by omega : n ≠ 0) hub
    refine ⟨hdp,hpp,?_⟩
    have hsq := Nat.pow_lt_pow_left hlog (by decide : 2≠0)
    rw [mul_pow] at hsq
    exact hsq.trans_le (Nat.mul_le_mul_left _ hpp)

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

/-- The strict inequality is a count of Goldbach pairs against a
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


/-- Select the last complete dyadic interval of odd prime factors. -/
lemma maximal_scale {n : ℕ} (hl : 3300 < n) (ht : 3 ∣ n) :
    ∃ L : ℕ, 2 ≤ L ∧
      (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 2^L → q ∣ n) ∧
      (∃ q : ℕ, q.Prime ∧ 2^L < q ∧ q ≤ 2*2^L ∧ ¬q ∣ n) := by
  classical
  obtain ⟨p,hp,hbig,_⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  let F := fun j : ℕ => ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ 2^j → q ∣ n
  have h₂ : F 2 := by
    intro q hq ha hb
    interval_cases q
    · exact ht
    · exact False.elim ((by decide : ¬ Nat.Prime 4) hq)
  let L := Nat.findGreatest F p
  have hL : F L := Nat.findGreatest_spec (by omega : 2 ≤ p) h₂
  have hlt : 2^L < p := by
    by_contra! h
    have := Nat.le_of_dvd (by omega : 0 < n) (hL p hp (by omega) h)
    omega
  have hx : L < 2^L := Nat.lt_two_pow_self
  have hnot : ¬ F (L+1) := Nat.findGreatest_is_greatest (show L < L+1 by omega) (by omega)
  unfold F at hnot
  push Not at hnot
  obtain ⟨q,hq,ha,hb,hd⟩ := hnot
  rw [pow_succ,mul_comm] at hb
  exact ⟨L,Nat.le_findGreatest (by omega) h₂,hL,q,hq,lt_of_not_ge (fun h =>
    hd (hL _ hq ha h)),hb,hd⟩

lemma practical_base {L M : ℕ} (hM : M=2^L) : Practical M := by
  have h := powers OMA.R_oeis_a209312_R1_H2_R2.practical_one (q:=2) (by decide) (by decide) L
  simpa [hM] using h

lemma finite_pairs (n M : ℕ) (hm : 0 < M) :
    {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}.Finite := by
  apply (Set.finite_Iio n).subset
  intro m h
  have hu : M*m+3 < n := h.2.1
  have := Nat.le_mul_of_pos_left m hm
  exact show m < n by omega

/-- With the dyadic shortcuts removed, shifts can be divided by the
whole selected power of two, and the quotient is at least M. -/
lemma normalized {n M L p : ℕ} (hl : 3300 < n) (hM : M=2^L)
    (ht : 3 ∣ n) (hd : ∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n)
    (hb : ∀ j : ℕ, j < 2*L → ¬ ((n-2^j).Prime ∧ (n+2^j).Prime))
    (hp : Practical p) (hpair : (n-p).Prime ∧ (n+p).Prime) :
    ∃ m ∈ {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}, Practical (M*m) := by
  have hblock (j : ℕ) (hj : j < 2*L) : p ≠ 2^j := fun he => hb j hj (he ▸ hpair)
  obtain ⟨hdp,hs⟩ := rough_shift hM (by omega) hd hblock hp hpair.2
  have h₁ := hpair.1.two_le
  have h₂ : n-p≠3 := by
    intro he
    have := hpair.2
    rw [show n+p=2*n-3 by omega] at this
    exact no_edge hl ht this
  have h₃ : n-p≠2 := by
    intro he
    have he' : 2 ∣ p := practical_even hp (by omega)
    have hu := hpair.2.eq_two_or_odd
    omega
  obtain ⟨m,rfl⟩ := hdp
  rw [pow_two] at hs
  have hm : 0 < M := hM.symm ▸ (by positivity : 0 < 2^L)
  exact ⟨m,⟨Nat.le_of_mul_le_mul_left hs hm,by omega,hpair⟩,hp⟩

theorem full_branch : OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.H1 ↔
    ∀ n : ℕ, 3300 < n → Odd n → 3 ∣ n → ∃ p : ℕ, P n p := by
  constructor
  · intro h n hl hn ht
    by_cases he : (n-2).Prime ∧ (n+2).Prime
    · exact ⟨2,OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.prac_two,by omega,Or.inl he⟩
    have hb : ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) :=
      fun h => h.elim he (fun u => no_edge hl ht u.2)
    obtain ⟨p,hp,hu,hc,hw,hg,hs⟩ := h n hl hn (neighbors hl hn ht) hb ht
    have hd : 4 ∣ p := by omega
    have h₁ := Nat.even_iff.mpr (by omega : p%2=0)
    have h₂ := fun h => Nat.prime_three.ne_one ((hc.of_dvd_left ht).eq_one_of_dvd h)
    exact ⟨p,(practical_iff p (by omega) 4 prac_four hd).mpr hg,
      by omega,Or.inl ((pair_test hn h₁ hu hc (Or.inl ⟨ht,h₂⟩)).mpr hs)⟩
  · intro h n hl hn _ hb ht
    obtain ⟨p,hp⟩ := h n hl hn ht
    have hpair := prime_side hl hn ht hp
    have h₁ := hp.1.1
    have he : 1 < p := by
      by_contra! hh
      have := hpair.2.eq_two_or_odd
      have := Nat.odd_iff.mp hn
      omega
    obtain ⟨q,hq,hu,hc,hg,he',ht',hs⟩ := interior hl hn hb
      ⟨p,hp.1,Nat.even_iff.mpr (by have := practical_even hp.1 he; omega),hp.2.1,hpair⟩
    have hw := four_options hg he' hq (by tauto)
    exact ⟨q,hq,hu,hc,hw,(practical_iff q (by omega) 4 prac_four (by omega)).mp hg,hs⟩

/-- A Goldbach representation in the selected progression,
without any practical-number condition. -/
def H1 : Prop :=
  ∀ n L M : ℕ, 3300 < n → Odd n → 3 ∣ n → 2 ≤ L → M=2^L →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n) →
    (∃ q : ℕ, q.Prime ∧ M < q ∧ q ≤ 2*M ∧ ¬q ∣ n) →
    (∀ j : ℕ, j < 2*L → ¬ ((n-2^j).Prime ∧ (n+2^j).Prime)) →
    {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}.Nonempty

/-- Compare Goldbach pairs to the disjoint obstructions. The
initial interval [M,2M] for m is already handled unconditionally. -/
def H2 : Prop :=
  ∀ n L M : ℕ, 3300 < n → Odd n → 3 ∣ n → 2 ≤ L → M=2^L →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n) →
    (∃ q : ℕ, q.Prime ∧ M < q ∧ q ≤ 2*M ∧ ¬q ∣ n) →
    (∀ j : ℕ, j < 2*L → ¬ ((n-2^j).Prime ∧ (n+2^j).Prime)) →
    let G := {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}
    G.Nonempty → (∀ m ∈ G, 2*M < m) →
    {z : ℕ × ℕ | z.1*z.2 ∈ G ∧ (2*M-1)*z.1+1 < z.2 ∧ Practical (M*z.1) ∧
      (∑ d ∈ (M*z.1).divisors,d)+1 < z.2.minFac}.ncard < G.ncard

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro h₁ h₂
  apply full_branch.mpr
  intro n hl hn ht
  obtain ⟨L,hL,hd,hq⟩ := maximal_scale hl ht
  let M := 2^L
  have hm : 0 < M := by unfold M; positivity
  by_cases hb : ∀ j : ℕ, j < 2*L → ¬ ((n-2^j).Prime ∧ (n+2^j).Prime)
  · let G := {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}
    have hne : G.Nonempty := h₁ n L M hl hn ht hL rfl hd hq hb
    have hp : Practical M := practical_base (L:=L) rfl
    have aux : ∃ m ∈ G, Practical (M*m) := by
      by_cases hu : ∀ m ∈ G, 2*M < m
      · exact (count_iff (L:=L) rfl hp G (finite_pairs n M hm)
          (fun _ h => hm.trans_le h.1)).mp (h₂ n L M hl hn ht hL rfl hd hq hb hne hu)
      push Not at hu
      obtain ⟨m,hg,hsmall⟩ := hu
      refine ⟨m,hg,practical_mul hp (hm.trans_le hg.1) ?_⟩
      unfold M at *
      rw [binary_sum,pow_succ,mul_comm]
      exact hsmall
    obtain ⟨m,⟨_,hu,he⟩,hw⟩ := aux
    exact ⟨M*m,hw,by omega,Or.inl he⟩
  · push Not at hb
    obtain ⟨j,_,ha,hb⟩ := hb
    have := ha.two_le
    exact ⟨2^j,practical_base rfl,by omega,Or.inl ⟨ha,hb⟩⟩

theorem exact_reduction : OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1.H1 ↔ H1 ∧ H2 := by
  refine ⟨fun h => ?_,fun h => main h.1 h.2⟩
  have aux : ∀ n L M : ℕ, 3300 < n → Odd n → 3 ∣ n → 2 ≤ L → M=2^L →
    (∀ q : ℕ, q.Prime → 3 ≤ q → q ≤ M → q ∣ n) →
    (∃ q : ℕ, q.Prime ∧ M < q ∧ q ≤ 2*M ∧ ¬q ∣ n) →
    (∀ j : ℕ, j < 2*L → ¬ ((n-2^j).Prime ∧ (n+2^j).Prime)) →
      ∃ m ∈ {m : ℕ | M ≤ m ∧ M*m+3 < n ∧ (n-M*m).Prime ∧ (n+M*m).Prime}, Practical (M*m) := by
    intro n L M hl hn ht _ hM hd _ hb
    obtain ⟨p,hp⟩ := full_branch.mp h n hl hn ht
    exact normalized hl hM ht hd hb hp.1 (prime_side hl hn ht hp)
  constructor
  · intro n L M hl hn ht hL hM hd hq hb
    obtain ⟨m,hg,_⟩ := aux n L M hl hn ht hL hM hd hq hb
    exact ⟨m,hg⟩
  · intro n L M hl hn ht hL hM hd hq hb G _ _
    have hm := (practical_base hM).1
    exact (count_iff hM (practical_base hM) G (finite_pairs n M hm)
      (fun _ h => hm.trans_le h.1)).mpr (aux n L M hl hn ht hL hM hd hq hb)

end OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1_H1_R1
