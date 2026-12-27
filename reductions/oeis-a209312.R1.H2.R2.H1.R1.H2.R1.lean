import OMAReductions.R_oeis_a209312_R1_H2_R2_H1_R1

-- Reduction oeis-a209312.R1.H2.R2.H1.R1.H2.R1 of step oeis-a209312.R1.H2.R2.H1.R1.H2
-- Source: https://oeis.org/A209312 (Zhi-Wei Sun)
-- Credit: @JeremyDevs, statement. @JJYYY-JJY, practical multiplication
-- in the ancestor oeis-a209312.R1.H2.R2. Parent split by @josephabickel.
-- Credit: @kumagi, #384975 for the one-sided CRT method and factor test.
-- Adapted also from @kumagi #385000 on https://oeis.org/A261653.
-- Credit: @science-prince #349793 for earlier practical-number lemmas.

-- Common practical-number lemmas adapted from @kumagi #385137.

/-!
A209312, odd centers. Primes congruent to 1 or -1 modulo 60 give
midpoints with an automatic obstruction to practical neighbors.
Within a short interval, a dyadic congruence ensures a practical
half-difference. Pairing with a fixed minimum for each congruence
class gives at most two preimages per midpoint.

The argument uses divergence of the prime part of the von Mangoldt
series in a progression. It is independent of both residual hypotheses.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1
open OMA.S_oeis_a209312 Finset
open OMA.R_oeis_a209312_R1_H2_R2 (practical_one practical_mul)

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- A large least prime of the right factor forces a gap in divisor sums. -/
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

/-- Only the indicated small divisors need to be tested. Sufficiency
follows by transferring a least prime factor at each induction step. -/
theorem practical_iff (M : ℕ) (hm : 0 < M) (r : ℕ) (hr : Practical r) (hd : r ∣ M) :
    Practical M ↔ (∀ a b : ℕ, r ∣ a → M = a*b → a^2 < M → (b.Prime ∨ a^3 < M) →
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
    suffices aux : ∀ b a : ℕ, M=a*b → Practical a → r ∣ a → Practical M by
      exact aux q r hq hr dvd_rfl
    intro b
    induction b using Nat.strong_induction_on with
    | h b ih =>
      intro a hab ha hda
      have hpos := ha.1
      have hb := Nat.pos_of_mul_pos_left (hab ▸ hm : 0 < a*b)
      by_cases he : b=1
      · simpa [hab,he] using ha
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
        (practical_mul ha hp.pos hle) (hda.trans (dvd_mul_right _ _))

lemma practical_even {M : ℕ} (h : Practical M) (hm : 1 < M) : 2 ∣ M := by
  have ht := least_bound h (show M=1*M by simp) hm
  simp at ht
  have := (Nat.minFac_prime (by omega : M≠1)).two_le
  have hd := Nat.minFac_dvd M
  rwa [show M.minFac=2 by omega] at hd

lemma practical_six {M : ℕ} (h : Practical M) (hm : 2 < M) (he : M%4=2) :
    3 ∣ M := by
  obtain ⟨b,hb⟩ := practical_even h (by omega)
  have ht := least_bound h hb (by omega)
  have hx : (∑ d ∈ (2:ℕ).divisors,d)=3 := by decide +kernel
  have := (Nat.minFac_prime (by omega : b≠1)).two_le
  have hd := Nat.minFac_dvd b
  have hu : b.minFac ≤ 4 := by omega
  have heq : b.minFac=3 := by interval_cases b.minFac <;> omega
  rw [heq] at hd
  omega


lemma prac_two : Practical 2 := by
  simpa using practical_mul practical_one (u:=2) (by decide) (by decide +kernel)

lemma prac_four : Practical 4 :=
  practical_mul (m:=2) (u:=2) prac_two (by decide) (by decide +kernel)

lemma prac_six : Practical 6 :=
  practical_mul (m:=2) (u:=3) prac_two (by decide) (by decide +kernel)

lemma powers {m q : ℕ} (hm : Practical m) (hq : 0 < q) (hu : q ≤ m+1) (j : ℕ) :
    Practical (m*q^j) := by
  induction j with
  | zero => simpa
  | succ j ih =>
    rw [pow_succ,← mul_assoc]
    have hm' := hm.1
    have h₀ : 0 < q^j := by positivity
    have := Nat.le_mul_of_pos_right m h₀
    have := sigma_lower ih.1
    exact practical_mul ih hq (by omega)

lemma short_multiple {m n : ℕ} (hm : Practical m) (hd : m ∣ n)
    (hp : 0 < n) (hs : n ≤ m*((∑ d ∈ m.divisors,d)+1)) : Practical n := by
  obtain ⟨q,rfl⟩ := hd
  exact practical_mul hm (Nat.pos_of_mul_pos_left hp)
    (Nat.le_of_mul_le_mul_left hs hm.1)


open ArithmeticFunction ArithmeticFunction.vonMangoldt


/-- The factor (k+1)^3 accounts for one logarithm from the weights
and two more from a convergent majorant. -/
lemma compare_weight (k N C : ℕ) (h : (k+1)^3*N ≤ C*16^k) :
    (N : ℝ) * (((k:ℝ)+1)*Real.log 16 / 16^k) ≤
      C*Real.log 16 * (1/((k:ℝ)+1)^2) := by
  have h' : ((k:ℝ)+1)^3*N ≤ C*16^k := by exact_mod_cast h
  field_simp
  simpa only [mul_comm] using h'

theorem many_primes (a : ZMod 60) (ha : IsUnit a) (C : ℕ) :
    ∃ (k : ℕ) (T : Finset ℕ), C*16^k < (k+1)^3*T.card ∧
      ∀ q ∈ T, 16^k ≤ q ∧ q < 16^(k+1) ∧ q.Prime ∧ q%60=a.val := by
  by_contra! h
  let w := fun n : ℕ => (if n.Prime then residueClass a n else 0) / (n:ℝ)
  have hw (n : ℕ) : 0 ≤ w n := by
    unfold w
    exact div_nonneg (by split; exact residueClass_nonneg _ _; exact le_rfl) (by positivity)
  let f := fun k : ℕ => (C:ℝ)*Real.log 16 * (1/((k:ℝ)+1)^2)
  have hf : Summable f := by
    have hu := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    have hs := (summable_nat_add_iff 1).mpr hu
    simpa [f] using hs.mul_left ((C:ℝ)*Real.log 16)
  apply not_summable_residueClass_prime_div ha
  change Summable w
  apply summable_of_sum_le (c:=∑' k, f k) hw
  intro S
  let U := S.filter (fun n => w n ≠ 0)
  have he : ∑ n ∈ U,w n = ∑ n ∈ S,w n := by
    apply sum_subset (filter_subset _ _)
    intro n hn hnu
    by_contra h'
    exact hnu (mem_filter.mpr ⟨hn,h'⟩)
  rw [← he,← sum_fiberwise_of_maps_to
    (show ∀ n ∈ U, Nat.log 16 n ∈ U.image (Nat.log 16) from
      fun n hn => mem_image_of_mem _ hn) w]
  refine le_trans (sum_le_sum ?_) (hf.sum_le_tsum _ (fun k _ => ?_))
  · intro k hk
    let T := U.filter (fun n => Nat.log 16 n=k)
    have ht (n : ℕ) (hn : n ∈ T) :
        16^k ≤ n ∧ n < 16^(k+1) ∧ n.Prime ∧ n%60=a.val := by
      obtain ⟨hu,heq⟩ := mem_filter.mp hn
      have hw' := (mem_filter.mp hu).2
      have hmem : n ∈ Function.support w := hw'
      unfold w at hmem
      rw [support_residueClass_prime_div] at hmem
      obtain ⟨hp,hm⟩ := hmem
      have hl := (Nat.log_eq_iff (Or.inr ⟨(by decide : 1 < 16),hp.ne_zero⟩)).mp heq
      exact ⟨hl.1,hl.2,hp,by rw [← ZMod.val_natCast,hm]⟩
    have hcard : (k+1)^3*T.card ≤ C*16^k := by
      by_contra! hc
      obtain ⟨q,hq,he'⟩ := h k T hc
      obtain ⟨h₁,h₂,h₃,h₄⟩ := ht q hq
      exact he' h₁ h₂ h₃ h₄
    apply le_trans _ (compare_weight _ _ _ hcard)
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro n hn
    obtain ⟨hl,hu,hp,_⟩ := ht n hn
    unfold w
    rw [if_pos hp]
    apply div_le_div₀ (by positivity) ?_ (by positivity) (by exact_mod_cast hl)
    refine (residueClass_le _ _).trans (vonMangoldt_le_log.trans ?_)
    have hs : (n:ℝ) ≤ 16^(k+1) := by exact_mod_cast hu.le
    have hh := Real.log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < n) hs
    simpa [Real.log_pow] using hh
  · unfold f
    positivity


lemma halve {l q m : ℕ} (hl : l ≤ q) (he : l ≡ q [MOD 2*m]) :
    m ∣ (q-l)/2 ∧ l+(q-l)/2=(q+l)/2 ∧ (q+l)/2+(q-l)/2=q := by
  have hd := (Nat.modEq_iff_dvd' hl).mp he
  have ht := (show 2 ∣ 2*m from dvd_mul_right _ _).trans hd
  exact ⟨(Nat.dvd_div_iff_mul_dvd ht).mpr hd,by omega,by omega⟩

lemma restore {m q r : ℕ} (he : q%m=r%m) (ht : q/m%2=r/m%2) :
    q%(2*m)=r%(2*m) := by
  have hq := Nat.mod_add_div (q%(2*m)) m
  have hr := Nat.mod_add_div (r%(2*m)) m
  rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self,he,ht] at hq
  rw [Nat.mod_mul_left_mod,Nat.mod_mul_left_div_self] at hr
  exact hq.symm.trans hr

/-- In each class mod 2m discard only the minimum. The midpoint
determines the class mod m. One extra bit therefore determines
the minimum and hence the original endpoint. -/
theorem pair_count (T : Finset ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ S : Finset ℕ, T.card ≤ 2*m+2*S.card ∧ ∀ n ∈ S,
      ∃ l ∈ T, ∃ q ∈ T, l < q ∧ l ≡ q [MOD 2*m] ∧ n=(q+l)/2 := by
  have sel (q : ℕ) (hq : q ∈ T) :
      ∃ l ∈ T, l%(2*m)=q%(2*m) ∧ ∀ r ∈ T, r%(2*m)=q%(2*m) → l ≤ r := by
    let V := T.filter (fun r => r%(2*m)=q%(2*m))
    have hv : V.Nonempty := ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (V.min'_mem hv)
    exact ⟨_,h₁,h₂,fun r hr he => V.min'_le r (mem_filter.mpr ⟨hr,he⟩)⟩
  choose! L hL using sel
  have same {q r : ℕ} (hq : q ∈ T) (hr : r ∈ T) (he : q%(2*m)=r%(2*m)) :
      L q=L r := by
    obtain ⟨ha,hb,hc⟩ := hL q hq
    obtain ⟨hd,he',hf⟩ := hL r hr
    exact le_antisymm (hc _ hd (he'.trans he.symm)) (hf _ ha (hb.trans he))
  let U := T.filter (fun q => L q < q)
  let F := fun q => (q+L q)/2
  let S := U.image F
  have h₀ (q : ℕ) (hq : q ∈ T \ U) : L q=q := by
    obtain ⟨ht,hu⟩ := mem_sdiff.mp hq
    exact le_antisymm ((hL q ht).2.2 q ht rfl)
      (le_of_not_gt (fun h => hu (mem_filter.mpr ⟨ht,h⟩)))
  have h₁ : (T \ U).card ≤ 2*m := by
    rw [← card_range (2*m)]
    apply card_le_card_of_injOn (fun q => q%(2*m))
    · exact fun q _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
    intro q hq r hr he
    exact (h₀ q hq).symm.trans ((same (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1 he).trans (h₀ r hr))
  have h₂ : U.card ≤ 2*S.card := by
    rw [← card_range 2,← card_product]
    apply card_le_card_of_injOn (fun q => (q/m%2,F q))
    · exact fun q hq => mem_product.mpr
        ⟨mem_range.mpr (Nat.mod_lt _ (by decide)),mem_image_of_mem _ hq⟩
    intro q hq r hr he
    obtain ⟨hq',hq''⟩ := mem_filter.mp hq
    obtain ⟨hr',hr''⟩ := mem_filter.mp hr
    obtain ⟨hb,hf⟩ := Prod.mk.inj he
    have rel (a : ℕ) (ha : a ∈ T) (hl : L a < a) : F a ≡ a [MOD m] := by
      obtain ⟨hd,_,he'⟩ := halve hl.le (show L a ≡ a [MOD 2*m] from (hL a ha).2.1)
      have hh := (Nat.modEq_zero_iff_dvd.mpr hd).add_left ((a+L a)/2)
      rw [he',add_zero] at hh
      exact hh.symm
    have eq := rel q hq' hq''
    rw [hf] at eq
    have hsame := same hq' hr' (restore (eq.symm.trans (rel r hr' hr'')) hb)
    have hdq := halve hq''.le (show L q ≡ q [MOD 2*m] from (hL q hq').2.1)
    have hdr := halve hr''.le (show L r ≡ r [MOD 2*m] from (hL r hr').2.1)
    unfold F at hf
    omega
  refine ⟨S,?_,?_⟩
  · have := card_sdiff_add_card_eq_card (show U ⊆ T from filter_subset _ _)
    omega
  intro n hn
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hn
  obtain ⟨ht,hl⟩ := mem_filter.mp hq
  exact ⟨L q,(hL q ht).1,q,ht,hl,(hL q ht).2.1,rfl⟩


lemma no_three {a : ℕ} (hp : a.Prime) (h : 3 < a) : ¬3 ∣ a := by
  intro hd
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd
  omega

/-- In both progressions the neighbor exception and the offsets
2 and n-3 are excluded. -/
lemma automatic {n : ℕ} (hl : 3300 < n) (hr : n%60=1 ∨ n%60=59) :
    Odd n ∧ ¬ (Practical (n-1) ∧ Practical (n+1)) ∧
    ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) := by
  refine ⟨Nat.odd_iff.mpr (by omega),?_,?_⟩
  · rintro ⟨ha,hb⟩
    rcases hr with h|h
    · have := practical_six hb (by omega) (by omega)
      omega
    · have := practical_six ha (by omega) (by omega)
      omega
  · rintro (⟨ha,hb⟩|⟨ha,hb⟩)
    · have := no_three ha (by omega)
      have := no_three hb (by omega)
      omega
    · rcases hr with h|h
      · have := practical_six ha (by omega) (by omega)
        omega
      · have hd : 5 ∣ 2*n-3 := ⟨24*(n/60)+23,by omega⟩
        have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hb).mp hd
        omega

lemma center_data {k l q r : ℕ} (hl : 16^k ≤ l) (hq : q < 16^(k+1))
    (ht : l < q) (hm : l ≡ q [MOD 2*(4*4^k)]) (ha : l%60=r) (hb : q%60=r) :
    let n := (q+l)/2
    let p := (q-l)/2
    16^k ≤ n ∧ n < 16^(k+1) ∧ n%60=r ∧ Practical p ∧ 60 ∣ p ∧
      p < n ∧ n-p=l ∧ n+p=q := by
  obtain ⟨hd,he,hf⟩ := halve ht.le hm
  have h₄ := (show 4 ∣ 4*4^k from dvd_mul_right _ _).trans hd
  have h₆₀ : 60 ∣ q-l := (Nat.modEq_iff_dvd' ht.le).mp (ha.trans hb.symm)
  have hp : 60 ∣ (q-l)/2 :=
    (show Nat.Coprime 4 15 by decide).mul_dvd_of_dvd_of_dvd h₄ (by omega)
  have hp' := Nat.modEq_zero_iff_dvd.mpr hp
  have hr := hp'.add_left l
  rw [he,add_zero] at hr
  have ha' := powers prac_four (q:=4) (by decide) (by decide) k
  have hm' : 0 < 16^k := by positivity
  refine ⟨by omega,by omega,Eq.trans hr ha,?_,hp,by omega,by omega,hf⟩
  apply short_multiple ha' hd (by omega)
  have hsum := sigma_lower ha'.1
  have hpow : 16^(k+1)=4*4^k*(4*4^k) := by
    rw [pow_succ,show (16:ℕ)=4*4 by decide,mul_pow]
    ring
  exact le_trans (by omega : (q-l)/2 ≤ 4*4^k*(4*4^k))
    (Nat.mul_le_mul_left _ (by omega))

lemma overhead (k : ℕ) : (k+1)^3 ≤ 2*4^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ 4]
    by_cases he : k=0
    · subst k; decide
    have hk : k+1+1 ≤ 3*(k+1)/2 := by omega
    have := Nat.pow_le_pow_left (show 2*(k+1+1) ≤ 3*(k+1) by omega) 3
    nlinarith


lemma abundant_scale (K C : ℕ) (r : ℕ) (hr : r=1 ∨ r=59) :
    ∃ (k : ℕ) (T : Finset ℕ), K < k ∧ 3300 < 16^k ∧
      (2*C+16)*16^k < (k+1)^3*T.card ∧
      ∀ q ∈ T, 16^k ≤ q ∧ q < 16^(k+1) ∧ q.Prime ∧ q%60=r := by
  have hz : ∃ z : ZMod 60, IsUnit z ∧ z.val=r := by
    rcases hr with rfl|rfl
    · exact ⟨1,isUnit_one,by decide +kernel⟩
    · exact ⟨-1,isUnit_one.neg,by decide +kernel⟩
  obtain ⟨z,hu,hz⟩ := hz
  obtain ⟨k,T,hc,ht⟩ := many_primes z hu (2*C+16+16*(K+4)^3)
  have hk : K+3 < k := by
    by_contra! he
    have hsize : T.card ≤ 16^(k+1) := by
      rw [← card_range (16^(k+1))]
      exact card_le_card (fun q hq => mem_range.mpr (ht q hq).2.1)
    have hm := Nat.mul_le_mul (Nat.pow_le_pow_left (show k+1 ≤ K+4 by omega) 3) hsize
    rw [pow_succ 16] at hm
    apply hc.not_ge
    apply hm.trans
    rw [add_mul]
    exact le_add_left (le_of_eq (by ring))
  refine ⟨k,T,by omega,?_,?_,by rwa [← hz]⟩
  · exact lt_of_lt_of_le (by decide : 3300 < 16^3) (Nat.pow_le_pow_right (by decide) (by omega))
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hc

/-- Quantitative partial result. In each of the two progressions,
arbitrarily far out, a shell contains more than C * 16^k / (k+1)^3
distinct successful centers, for any prescribed constant C. These
even satisfy the extra exclusions in the new pointwise problem. -/
theorem abundant (K C r : ℕ) (hr : r=1 ∨ r=59) :
    ∃ (k : ℕ) (S : Finset ℕ), K < k ∧ C*16^k < (k+1)^3*S.card ∧
      S ⊆ Ico (16^k) (16^(k+1)) ∧ ∀ n ∈ S, n%60=r ∧ 0 < a n ∧
      3300 < n ∧ Odd n ∧ ¬ (Practical (n-1) ∧ Practical (n+1)) ∧
      ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) ∧
      ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime := by
  obtain ⟨k,T,hk,hl,hc,ht⟩ := abundant_scale K C r hr
  obtain ⟨S,hcount,hs⟩ := pair_count T (4*4^k) (by positivity)
  have bound : (k+1)^3*(2*(4*4^k)) ≤ 16*16^k := by
    apply le_trans (Nat.mul_le_mul_right _ (overhead k))
    rw [show (16:ℕ)=4*4 by decide,mul_pow]
    exact le_of_eq (by ring)
  have hcard := Nat.mul_le_mul_left ((k+1)^3) hcount
  refine ⟨k,S,hk,by nlinarith,?_,?_⟩
  · intro n hn
    obtain ⟨l,h₁,q,h₂,hlt,_,rfl⟩ := hs n hn
    have := (ht l h₁).1
    have := (ht q h₂).2.1
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro n hn
    obtain ⟨l,h₁,q,h₂,hlt,hm,heq⟩ := hs n hn
    obtain ⟨ha,_,hp,h₃⟩ := ht l h₁
    obtain ⟨_,hb,hq,h₄⟩ := ht q h₂
    have hd := center_data ha hb hlt hm h₃ h₄
    dsimp only at hd
    rw [← heq] at hd
    obtain ⟨hn',_,hnr,hw,hdiv,hsmall,hsub,hadd⟩ := hd
    have hu := automatic (by omega : 3300 < n) (by omega)
    rw [← hsub] at hp
    rw [← hadd] at hq
    have hpos : 0 < a n := by
      have hfin : {p : ℕ | P n p}.Finite :=
        (Set.finite_lt_nat n).subset (fun _ h => h.2.1)
      exact (Set.ncard_pos hfin).mpr ⟨_,hw,hsmall,Or.inl ⟨hp,hq⟩⟩
    exact ⟨hnr,hpos,by omega,hu.1,hu.2.1,hu.2.2,_,hw,Nat.even_iff.mpr (by omega),
      hsmall,hp,hq⟩


lemma prime_test {M : ℕ} (hl : 3 < M) (ho : M%2=1) (ht : ¬3 ∣ M) :
    M.Prime ↔ ∀ q : ℕ, q.Prime → 5 ≤ q → q^2 ≤ M → ¬ q ∣ M := by
  constructor
  · intro hp q hq h₁ h₂ hd
    have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp hd
    nlinarith
  · intro hs
    by_contra hnp
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < M) hnp
    have hp := Nat.minFac_prime (by omega : M≠1)
    have hd := Nat.minFac_dvd M
    apply hs M.minFac hp _ hsq hd
    by_contra! he
    have := hp.two_le
    interval_cases M.minFac
    · omega
    · omega
    · exact (by decide : ¬ Nat.Prime 4) hp

lemma coprime_center {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (hq : (n+p).Prime) :
    Nat.Coprime n p := by
  apply Nat.coprime_self_add_right.mp
  exact (hq.coprime_iff_not_dvd.mpr (fun hd =>
    (show n < n+p by omega).not_ge (Nat.le_of_dvd hn hd))).symm

/-- Only test primes away from the center and the shift. -/
theorem pair_test {n p : ℕ} (hn : Odd n) (he : Even p) (hp : p+3 < n)
    (hc : Nat.Coprime n p) (ht : (3 ∣ n ∧ ¬3 ∣ p) ∨ (¬3 ∣ n ∧ 3 ∣ p)) :
    (n-p).Prime ∧ (n+p).Prime ↔
    (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ n → ¬ q ∣ p → q^2 ≤ n+p →
        ¬ q ∣ n+p ∧ (q^2 ≤ n-p → ¬ q ∣ n-p)) := by
  rw [Nat.odd_iff] at hn
  rw [Nat.even_iff] at he
  rw [prime_test (by omega : 3 < n-p) (by omega) (by omega),
      prime_test (by omega : 3 < n+p) (by omega) (by omega)]
  have avoid (q : ℕ) (hq : q.Prime) (hd : q ∣ n-p ∨ q ∣ n+p) :
      ¬q ∣ n ∧ ¬q ∣ p := by
    have hnot : ¬ (q ∣ n ∧ q ∣ p) := by
      rintro ⟨h₁,h₂⟩
      exact hq.ne_one ((hc.of_dvd_left h₁).eq_one_of_dvd h₂)
    rcases hd with hd|hd
    · constructor
      · intro hh
        exact hnot ⟨hh,by simpa [Nat.sub_sub_self (by omega : p ≤ n)] using Nat.dvd_sub hh hd⟩
      · intro hh
        exact hnot ⟨by simpa [Nat.sub_add_cancel (by omega : p ≤ n)] using dvd_add hd hh,hh⟩
    · constructor
      · intro hh
        exact hnot ⟨hh,by simpa using Nat.dvd_sub hd hh⟩
      · intro hh
        exact hnot ⟨by simpa using Nat.dvd_sub hd hh,hh⟩
  constructor
  · rintro ⟨hl,hu⟩ q hq h₅ _ _ hsq
    exact ⟨hu q hq h₅ hsq,hl q hq h₅⟩
  · intro hs
    constructor
    · intro q hq h₅ hsq hd
      obtain ⟨ha,hb⟩ := avoid q hq (Or.inl hd)
      exact (hs q hq h₅ ha hb (by omega)).2 hsq hd
    · intro q hq h₅ hsq hd
      obtain ⟨ha,hb⟩ := avoid q hq (Or.inr hd)
      exact (hs q hq h₅ ha hb hsq).1 hd

/-- When the center is divisible by 3 the shift avoids 3. At
2-adic valuation two, its first odd prime must be 5 or 7. -/
lemma four_options {p : ℕ} (hp : Practical p) (he : Even p) (hl : 2 < p)
    (ht : ¬3 ∣ p) : (p=4 ∨ 8 ∣ p ∨ 20 ∣ p ∨ 28 ∣ p) := by
  rw [Nat.even_iff] at he
  have hd : 4 ∣ p := by
    by_contra hh
    exact ht (practical_six hp hl (by omega))
  by_cases h : p=4
  · exact Or.inl h
  obtain ⟨b,hb⟩ := hd
  have h₁ := least_bound hp hb (by omega)
  rw [show (∑ d ∈ (4:ℕ).divisors,d)=7 by decide +kernel] at h₁
  have h₂ := Nat.minFac_prime (by omega : b≠1)
  have h₃ := Nat.minFac_dvd b
  have := h₂.two_le
  have : b.minFac ≤ 8 := by omega
  interval_cases b.minFac
  · omega
  · omega
  · exact False.elim ((by decide : ¬ Nat.Prime 4) h₂)
  · omega
  · exact False.elim ((by decide : ¬ Nat.Prime 6) h₂)
  · omega
  · exact False.elim ((by decide : ¬ Nat.Prime 8) h₂)


lemma from_edges {n : ℕ} (hl : 3300 < n) (hn : Odd n)
    (h : ((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) :
    (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime) := by
  rw [Nat.odd_iff] at hn
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact ⟨2,prac_two,by decide,by omega,ha,hb⟩
  · refine ⟨n-3,ha,Nat.even_iff.mpr (by omega),by omega,?_,?_⟩
    · rw [show n-(n-3)=3 by omega]; exact Nat.prime_three
    · rwa [show n+(n-3)=2*n-3 by omega]

lemma interior {n : ℕ} (hl : 3300 < n) (hn : Odd n)
    (hb : ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)))
    (h : (∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ (n-p).Prime ∧ (n+p).Prime)) :
    ∃ p : ℕ, 2 < p ∧ p+3 < n ∧ Nat.Coprime n p ∧ Practical p ∧ Even p ∧
      ((3 ∣ n ∧ ¬3 ∣ p) ∨ (¬3 ∣ n ∧ 3 ∣ p)) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ n → ¬ q ∣ p → q^2 ≤ n+p →
        ¬ q ∣ n+p ∧ (q^2 ≤ n-p → ¬ q ∣ n-p)) := by
  obtain ⟨p,hp,he,hu,ha,hc⟩ := h
  have hp₀ := hp.1
  have ho := Nat.odd_iff.mp hn
  have he' := Nat.even_iff.mp he
  have hp₂ : 2 < p := by
    by_contra! hh
    rw [show p=2 by omega] at ha hc
    exact hb (Or.inl ⟨ha,hc⟩)
  have hs : p+3 < n := by
    by_contra! hh
    have := ha.two_le
    rw [show p=n-3 by omega] at hp
    rw [show n+p=2*n-3 by omega] at hc
    exact hb (Or.inr ⟨hp,hc⟩)
  have hcop := coprime_center (by omega : 0 < n) hp₀ hc
  have ht : (3 ∣ n ∧ ¬3 ∣ p) ∨ (¬3 ∣ n ∧ 3 ∣ p) := by
    have h₁ := no_three ha (by omega)
    have h₂ := no_three hc (by omega)
    have hx := Nat.mod_lt n (by decide : 0 < 3)
    have hy := Nat.mod_lt p (by decide : 0 < 3)
    interval_cases hn' : n%3 <;> interval_cases hp' : p%3 <;> omega
  exact ⟨p,hp₂,hs,hcop,hp,he,ht,(pair_test hn he hs hcop ht).mp ⟨ha,hc⟩⟩

def H1 : Prop :=
  ∀ n : ℕ, 3300 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) → 3 ∣ n →
    ∃ p : ℕ, 2 < p ∧ p+3 < n ∧ Nat.Coprime n p ∧ (p=4 ∨ 8 ∣ p ∨ 20 ∣ p ∨ 28 ∣ p) ∧
      (∀ a b : ℕ, 4 ∣ a → p = a*b → a^2 < p → (b.Prime ∨ a^3 < p) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ n → ¬ q ∣ p → q^2 ≤ n+p →
        ¬ q ∣ n+p ∧ (q^2 ≤ n-p → ¬ q ∣ n-p))

def H2 : Prop :=
  ∀ n : ℕ, 3300 < n → Odd n → ¬ (Practical (n-1) ∧ Practical (n+1)) →
    ¬ (((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)) → ¬3 ∣ n →
    ∃ p : ℕ, 2 < p ∧ p+3 < n ∧ Nat.Coprime n p ∧ 6 ∣ p ∧
      (∀ a b : ℕ, 6 ∣ a → p = a*b → a^2 < p → (b.Prime ∨ a^3 < p) →
          b.minFac ≤ (∑ d ∈ a.divisors, d)+1) ∧
      (∀ q : ℕ, q.Prime → 5 ≤ q → ¬ q ∣ n → ¬ q ∣ p → q^2 ≤ n+p →
        ¬ q ∣ n+p ∧ (q^2 ≤ n-p → ¬ q ∣ n-p))

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2_H1_R1.H2 := by
  intro h₁ h₂ n hl hn hnp
  by_cases hb : ((n-2).Prime ∧ (n+2).Prime) ∨ (Practical (n-3) ∧ (2*n-3).Prime)
  · exact from_edges hl hn hb
  by_cases ht : 3 ∣ n
  · obtain ⟨p,hp,hu,hc,hd,hg,hs⟩ := h₁ n hl hn hnp hb ht
    have he := Nat.even_iff.mpr (by omega : p%2=0)
    have hnot := fun h => Nat.prime_three.ne_one ((hc.of_dvd_left ht).eq_one_of_dvd h)
    exact ⟨p,(practical_iff p (by omega) 4 prac_four (by omega)).mpr hg,he,
      by omega,(pair_test hn he hu hc (Or.inl ⟨ht,hnot⟩)).mpr hs⟩
  · obtain ⟨p,hp,hu,hc,hd,hg,hs⟩ := h₂ n hl hn hnp hb ht
    have he := Nat.even_iff.mpr (by omega : p%2=0)
    exact ⟨p,(practical_iff p (by omega) 6 prac_six hd).mpr hg,he,
      by omega,(pair_test hn he hu hc (Or.inr ⟨ht,by omega⟩)).mpr hs⟩

theorem converse (h : OMA.R_oeis_a209312_R1_H2_R2_H1_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro n hl hn hnp hb ht
    obtain ⟨p,hp,hu,hc,hw,he,ht',hs⟩ := interior hl hn hb (h n hl hn hnp)
    have hd := four_options hw he hp (by tauto)
    exact ⟨p,hp,hu,hc,hd,(practical_iff p (by omega) 4 prac_four (by omega)).mp hw,hs⟩
  · intro n hl hn hnp hb ht
    obtain ⟨p,hp,hu,hc,hw,he,ht',hs⟩ := interior hl hn hb (h n hl hn hnp)
    have hd : 6 ∣ p := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp he)) (by tauto)
    exact ⟨p,hp,hu,hc,hd,(practical_iff p (by omega) 6 prac_six hd).mp hw,hs⟩

end OMA.R_oeis_a209312_R1_H2_R2_H1_R1_H2_R1
