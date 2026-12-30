import OMAReductions.R_oeis_a210531_R1_H2_R1

-- Reduction oeis-a210531.R1.H2.R1.H2.R1 of step oeis-a210531.R1.H2.R1.H2
-- Source: https://oeis.org/A210531 (Sun, first conjecture)
-- Credit: @kumagi
-- Statement by @JeremyDevs, parent reductions by @goldjoshua81-dev and @science-prince.
-- The split_test proof is adapted from @kumagi in PR #384681.
-- The counting method builds on @kumagi in PR #384554.

namespace OMA.R_oeis_a210531_R1_H2_R1_H2_R1
open Finset

lemma sigma_lower {a : ℕ} (ha : 0 < a) : a ≤ ∑ d ∈ a.divisors, d :=
  single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self a ha.ne')

/-- An exact form of the Stewart test with no ordered prime powers. -/
theorem split_test (M : ℕ) (hm : 0 < M) :
    (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1) ↔
    (∀ a b : ℕ, M = a*b → 1 < b → b.minFac ≤ (∑ d ∈ a.divisors, d) + 1) := by
  have split (p : ℕ) : M =
      (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q) *
      (∏ q ∈ M.primeFactors.filter (fun q => ¬ q < p), q ^ M.factorization q) := by
    rw [prod_filter_mul_prod_filter_not]
    exact Nat.prod_primeFactors_pow_factorization hm.ne'
  constructor
  · intro hs a b hab hb
    have ha : 0 < a := Nat.pos_of_mul_pos_right (hab ▸ hm : 0 < a*b)
    have hp := Nat.minFac_prime (show b ≠ 1 by omega)
    have hmem : b.minFac ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (Nat.minFac_dvd _).trans (hab ▸ dvd_mul_left _ _), hm.ne'⟩
    apply le_trans (hs _ hmem)
    apply Nat.add_le_add_right
    apply sum_le_sum_of_subset
    apply Nat.divisors_subset_of_dvd ha.ne'
    have hco : (∏ q ∈ M.primeFactors.filter (· < b.minFac),
        q ^ M.factorization q).Coprime b := by
      apply Nat.Coprime.prod_left
      intro q hq
      obtain ⟨hq, hlt⟩ := mem_filter.mp hq
      have hpr := Nat.prime_of_mem_primeFactors hq
      exact ((hpr.coprime_iff_not_dvd).mpr fun h => hlt.not_ge
        (Nat.minFac_le_of_dvd hpr.two_le h)).pow_left _
    apply hco.dvd_of_dvd_mul_right
    rw [← hab]
    exact ⟨_, split b.minFac⟩
  · intro h p hp
    let a := ∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q
    let b := ∏ q ∈ M.primeFactors.filter (fun q => ¬ q < p), q ^ M.factorization q
    have eq : M = a*b := split p
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpB : p ∣ b := by
      have hd := Nat.dvd_of_mem_primeFactors hp
      rw [eq] at hd
      rcases pp.dvd_mul.mp hd with hpa|hpb
      · obtain ⟨q,hq,hdiv⟩ := (pp.prime.dvd_finsetProd_iff _).mp hpa
        obtain ⟨hq, hlt⟩ := mem_filter.mp hq
        have := Nat.le_of_dvd (Nat.prime_of_mem_primeFactors hq).pos (pp.dvd_of_dvd_pow hdiv)
        omega
      · exact hpb
    have hb : 1 < b := pp.two_le.trans (Nat.le_of_dvd
      (Nat.pos_of_mul_pos_left (eq ▸ hm : 0 < a*b)) hpB)
    have hpmin := Nat.minFac_prime (show b ≠ 1 by omega)
    obtain ⟨q,hq,hd⟩ := (hpmin.prime.dvd_finsetProd_iff _).mp (show b.minFac ∣ b from Nat.minFac_dvd b)
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    have he := (Nat.prime_dvd_prime_iff_eq hpmin (Nat.prime_of_mem_primeFactors hq)).mp
      (hpmin.dvd_of_dvd_pow hd)
    exact le_trans (show p ≤ b.minFac by omega) (h a b eq hb)

set_option maxHeartbeats 3600000 in
/-- A bounded cover for the starting interval. The kernel checks only
small gcds, not the prime-factor or divisor sets of the shifted numbers. -/
lemma cover : ∀ i : Fin 30, ∀ j : Fin 100, ∃ z : Fin 20,
    let u := 100*i.val + j.val + 1 + z.val^3
    u ≤ 15 * (u.gcd 900900)^2 := by
  decide +kernel

/-- Move the power of two to the left side of every possible gap.
The residual input u need not be odd. -/
theorem dyadic_test (u e : ℕ) (hu : 0 < u) :
    (∀ p ∈ (2^e*u).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (2^e*u).primeFactors.filter (· < p), q ^ (2^e*u).factorization q).divisors, d) + 1) ↔
    (∀ a b : ℕ, u = a*b → 1 < b → b.minFac ≤ (∑ d ∈ (2^e*a).divisors, d) + 1) := by
  rw [split_test _ (by positivity)]
  constructor
  · intro hs a b h hb
    exact hs _ b (by rw [h,mul_assoc]) hb
  · intro hs a b h hb
    by_contra! hg
    have ha : 0 < a := Nat.pos_of_mul_pos_right
      (show 0 < a*b by rw [← h]; positivity)
    have hco : (2^e).Coprime b := by
      apply Nat.Coprime.pow_left
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro h2
      have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h2
      have := sigma_lower ha
      omega
    obtain ⟨v,rfl⟩ := hco.dvd_of_dvd_mul_right (show 2^e ∣ a*b from ⟨u,h.symm⟩)
    rw [mul_assoc] at h
    exact hg.not_ge (hs v b (Nat.mul_left_cancel (by positivity) h) hb)

/-- Scaling by powers of two preserves the criterion. -/
theorem scale (M e : ℕ) (hm : 0 < M) (hs : (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1)) :
    (∀ p ∈ (2^e*M).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (2^e*M).primeFactors.filter (· < p), q ^ (2^e*M).factorization q).divisors, d) + 1) := by
  apply (dyadic_test M e hm).mpr
  intro a b h hb
  have ha : 0 < a := Nat.pos_of_mul_pos_right (h ▸ hm : 0 < a*b)
  apply le_trans ((split_test M hm).mp hs a b h hb)
  apply Nat.add_le_add_right
  apply sum_le_sum_of_subset
  exact Nat.divisors_subset_of_dvd (by positivity) (dvd_mul_left _ _)

/-- Scaling the input by eight scales the witness by two. -/
lemma lift_eight (m : ℕ) (hm : 0 < m)
    (h : ∃ k : ℕ, k < m ∧ (∀ p ∈ (m+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (m+k^3).primeFactors.filter (· < p), q ^ (m+k^3).factorization q).divisors, d) + 1)) :
    ∃ k : ℕ, k < 8*m ∧ (∀ p ∈ (8*m+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (8*m+k^3).primeFactors.filter (· < p), q ^ (8*m+k^3).factorization q).divisors, d) + 1) := by
  obtain ⟨k,hk,hs⟩ := h
  refine ⟨2*k,by omega,?_⟩
  rw [show 8*m + (2*k)^3 = 2^3*(m+k^3) by ring]
  exact scale _ _ (by omega) hs

lemma sigma_eight {a : ℕ} (ha : 0 < a) : 15*a ≤ ∑ d ∈ (8*a).divisors, d := by
  have hs : ({a,2*a,4*a,8*a} : Finset ℕ) ⊆ (8*a).divisors := by
    intro i hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by positivity⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨4,by ring⟩
    · exact ⟨2,by ring⟩
    · exact dvd_refl _
  apply le_trans _ (sum_le_sum_of_subset (f := fun x : ℕ => x) hs)
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega),
    sum_insert (by simp; omega), sum_singleton]
  omega

theorem gcd_test (u : ℕ) (hu : 0 < u) (h : u ≤ 15*(u.gcd 900900)^2) :
    (∀ p ∈ (8*u).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (8*u).primeFactors.filter (· < p), q ^ (8*u).factorization q).divisors, d) + 1) := by
  apply (dyadic_test u 3 hu).mpr
  intro a b eq hb
  by_contra! hg
  have ha : 0 < a := Nat.pos_of_mul_pos_right (eq ▸ hu : 0 < a*b)
  change (∑ d ∈ (8*a).divisors, d)+1 < b.minFac at hg
  have h₁ := sigma_eight ha
  have h₂ := Nat.le_of_dvd (by omega : 0 < b) (Nat.minFac_dvd b)
  have hc : (u.gcd 900900).Coprime b := by
    by_contra hco
    obtain ⟨p,hp,hgcd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hco
    have hp' := Nat.minFac_le_of_dvd hp.two_le hpb
    have hdiv := hgcd.trans (Nat.gcd_dvd_right _ _)
    rw [show 900900 = 2*2*3*3*5*5*7*11*13 by decide] at hdiv
    simp only [hp.dvd_mul] at hdiv
    rcases hdiv with (((((((h|h)|h)|h)|h)|h)|h)|h)|h <;>
      have := Nat.le_of_dvd (by decide) h <;> omega
  have h₃ := Nat.le_of_dvd ha (hc.dvd_of_dvd_mul_right (show u.gcd 900900 ∣ a*b by
    rw [← eq]; exact Nat.gcd_dvd_left _ _))
  nlinarith [Nat.pow_le_pow_left h₃ 2,Nat.mul_lt_mul_of_pos_left
    (show 15*a < b by omega) ha]

theorem starting_range (m : ℕ) (hl : 375 < m) (hu : m ≤ 3000) :
    ∃ k : ℕ, k < 8*m ∧ (∀ p ∈ (8*m+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (8*m+k^3).primeFactors.filter (· < p), q ^ (8*m+k^3).factorization q).divisors, d) + 1) := by
  obtain ⟨z,hz⟩ := cover ⟨(m-1)/100,by omega⟩ ⟨(m-1)%100,by omega⟩
  dsimp only at hz
  rw [show 100*((m-1)/100)+(m-1)%100+1 = m by omega] at hz
  refine ⟨2*z.val, by omega, ?_⟩
  rw [show 8*m + (2*z.val)^3 = 8*(m+z.val^3) by ring]
  exact gcd_test _ (by omega) hz

lemma sigma_mul_two (e a : ℕ) (ho : Odd a) :
    (∑ d ∈ (2^e*a).divisors, d) = (2^(e+1)-1)*(∑ d ∈ a.divisors, d) := by
  have h := (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    ((Nat.coprime_two_left.mpr ho).pow_left e)
  simp only [ArithmeticFunction.sigma_apply,pow_one] at h
  rw [h,Nat.sum_divisors_prime_pow Nat.prime_two,Nat.geomSum_eq (by decide : 2 ≤ 2)]
  simp

/-- An exact obstruction on just the small divisors of the odd part.
The omitted part of the divisor set passes automatically. -/
theorem small_divisors (u e L : ℕ) (ho : Odd u) (hL : L = 2^(e+1)-1) :
    (∀ p ∈ (2^e*u).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (2^e*u).primeFactors.filter (· < p), q ^ (2^e*u).factorization q).divisors, d) + 1) ↔
    (u.divisors.filter fun a => L*a^2 < u).sup
        (fun a => ((u/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < L := by
  have hu : 0 < u := by rw [Nat.odd_iff] at ho; omega
  have hl : 0 < L := by
    rw [hL,pow_succ]
    have : 0 < (2:ℕ)^e := by positivity
    omega
  have subodd {a : ℕ} (hd : a ∣ u) : Odd a := by
    have := Nat.odd_iff.mp ho
    rw [Nat.odd_iff]
    by_contra h
    have := dvd_trans (show 2 ∣ a by omega) hd
    omega
  rw [dyadic_test u e hu, Finset.sup_lt_iff (show (⊥ : ℕ) < L from hl)]
  constructor
  · intro hs a ha
    obtain ⟨hd,ht⟩ := mem_filter.mp ha
    have hd' := (Nat.mem_divisors.mp hd).1
    have ha' := Nat.pos_of_dvd_of_pos hd' hu
    have hb : 1 < u/a := by
      change 2 ≤ u/a
      rw [Nat.le_div_iff_mul_le ha']
      by_cases haa : a=1
      · subst a; simp at ht; omega
      · nlinarith [Nat.mul_le_mul_right (a^2) hl, Nat.mul_le_mul_right a (by omega : 2 ≤ a)]
    have hao : Odd a := subodd hd'
    have hh := hs a _ (Nat.mul_div_cancel' hd').symm hb
    rw [sigma_mul_two _ _ hao, ← hL] at hh
    have hp := lt_of_lt_of_le ha' (sigma_lower ha')
    rw [Nat.div_lt_iff_lt_mul hp]
    have : 0 < L*(∑ d ∈ a.divisors, d) := by positivity
    omega
  · intro hs a b he hb
    have hd : a ∣ u := ⟨b,he⟩
    have ha := Nat.pos_of_dvd_of_pos hd hu
    have hsum := sigma_lower ha
    rw [sigma_mul_two _ _ (subodd hd), ← hL]
    by_cases hcut : L*a^2 < u
    · have hh := hs a (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hu.ne'⟩,hcut⟩)
      have hp : 0 < ∑ d ∈ a.divisors, d := by omega
      rw [he,Nat.mul_div_cancel_left _ ha,Nat.div_lt_iff_lt_mul hp] at hh
      omega
    · have hmin := Nat.le_of_dvd (by omega : 0 < b) (Nat.minFac_dvd b)
      have hh : b ≤ L*a := by
        apply Nat.le_of_mul_le_mul_left _ ha
        nlinarith
      exact hmin.trans (le_trans (hh.trans (Nat.mul_le_mul_left L hsum)) (Nat.le_succ _))

lemma begins_even (M : ℕ) (hm : 1 < M) (hw : (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1)) : 2 ∣ M := by
  have h := (split_test M (by omega)).mp hw 1 M (by simp) hm
  have := (Nat.minFac_prime (by omega : M ≠ 1)).two_le
  have hd := Nat.minFac_dvd M
  simp at h
  rwa [show M.minFac = 2 by omega] at hd

lemma witness_parity (n k : ℕ) (hn : 3000 < n) (hw : (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1)) :
    n%2=k%2 := by
  have h := begins_even _ (by omega) hw
  have h₂ : k^3%2 = k%2 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt k (by decide : 0 < 2)
    interval_cases k%2 <;> decide
  omega

theorem odd_equiv (n : ℕ) (hn : 3000 < n) (ho : Odd n) :
    (∃ k : ℕ, k < n ∧ (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1)) ↔
    (∃ j e u : ℕ, 2*j+1 < n ∧ Odd u ∧ n+(2*j+1)^3 = 2^e*u ∧
      (u.divisors.filter fun a => (2^(e+1)-1)*a^2 < u).sup
        (fun a => ((u/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < (2^(e+1)-1)) := by
  constructor
  · rintro ⟨k,hk,hw⟩
    have hp := witness_parity n k hn hw
    rw [Nat.odd_iff] at ho
    obtain ⟨j,rfl⟩ := Nat.odd_iff.mpr (show k%2=1 by omega)
    obtain ⟨e,u,hu,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show n+(2*j+1)^3 ≠ 0 by omega)
    rw [eq] at hw
    exact ⟨j,e,u,hk,hu,eq,(small_divisors u e _ hu rfl).mp hw⟩
  · rintro ⟨j,e,u,hj,hu,eq,hs⟩
    refine ⟨2*j+1,hj,?_⟩
    rw [eq]
    exact (small_divisors u e _ hu rfl).mpr hs

/-- At exact valuation two, the first odd prime has only three choices. -/
lemma first_factor (u : ℕ) (hu : 7 < u) (ho : Odd u) :
    (u.divisors.filter fun a => 7*a^2 < u).sup
      (fun a => ((u/a).minFac-2) / (∑ d ∈ a.divisors, d)) < 7 ↔
    (3 ∣ u ∨ 5 ∣ u ∨ 7 ∣ u) ∧
    (u.divisors.filter fun a => 1 < a ∧ 7*a^2 < u).sup
      (fun a => ((u/a).minFac-2) / (∑ d ∈ a.divisors, d)) < 7 := by
  simp only [Finset.sup_lt_iff (by decide : (⊥ : ℕ) < 7),mem_filter]
  constructor
  · intro hs
    have h := hs 1 ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩,by simpa⟩
    simp at h
    have hp := Nat.minFac_prime (by omega : u ≠ 1)
    have hd := Nat.minFac_dvd u
    have hsmall : ∀ i : Fin 9, i.val.Prime →
        i.val=2 ∨ i.val=3 ∨ i.val=5 ∨ i.val=7 := by decide +kernel
    have hcases : u.minFac=2 ∨ u.minFac=3 ∨ u.minFac=5 ∨ u.minFac=7 :=
      hsmall ⟨u.minFac,by omega⟩ hp
    refine ⟨?_,fun a ha => hs a ⟨ha.1,ha.2.2⟩⟩
    rw [Nat.odd_iff] at ho
    rcases hcases with he|he|he|he <;> rw [he] at hd <;> omega
  · rintro ⟨hl,hs⟩ a ⟨ha,ht⟩
    by_cases he : 1 < a
    · exact hs a ⟨ha,he,ht⟩
    have ha' := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 (show 0 < u by omega)
    have : a=1 := by omega
    subst a
    have hm : u.minFac ≤ 7 := by
      rcases hl with h|h|h <;> exact le_trans (Nat.minFac_le_of_dvd (by decide) h) (by decide)
    simp
    omega

theorem four_equiv (m : ℕ) (hn : 3000 < 4*m) (ho : Odd m) :
    (∃ k : ℕ, k < 4*m ∧ (∀ p ∈ (4*m+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (4*m+k^3).primeFactors.filter (· < p), q ^ (4*m+k^3).factorization q).divisors, d) + 1)) ↔
    (∃ j : ℕ, j < 2*m ∧ (3 ∣ m+2*j^3 ∨ 5 ∣ m+2*j^3 ∨ 7 ∣ m+2*j^3) ∧
      ((m+2*j^3).divisors.filter fun a => 1 < a ∧ 7*a^2 < (m+2*j^3)).sup
        (fun a => (((m+2*j^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 7) := by
  have ht (j : ℕ) := (small_divisors (m+2*j^3) 2 7
    (ho.add_even (even_two_mul _)) (by decide)).trans
      (first_factor _ (by omega) (ho.add_even (even_two_mul _)))
  have he (j : ℕ) : 4*m+(2*j)^3 = 2^2*(m+2*j^3) := by ring
  constructor
  · rintro ⟨k,hk,hw⟩
    have hp := witness_parity _ _ hn hw
    obtain ⟨j,rfl⟩ := (show 2 ∣ k by omega)
    rw [he] at hw
    exact ⟨j,by omega,(ht j).mp hw⟩
  · rintro ⟨j,hj,hs⟩
    refine ⟨2*j,by omega,?_⟩
    rw [he]
    exact (ht j).mpr hs

theorem sixteen_equiv (m : ℕ) (hn : 3000 < 16*m) (ho : Odd m) :
    (∃ k : ℕ, k < 16*m ∧ (∀ p ∈ (16*m+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (16*m+k^3).primeFactors.filter (· < p), q ^ (16*m+k^3).factorization q).divisors, d) + 1)) ↔
    ((∃ j : ℕ, 2*j+1 < 8*m ∧ ((2*m+(2*j+1)^3).divisors.filter fun a => 15*a^2 < (2*m+(2*j+1)^3)).sup
        (fun a => (((2*m+(2*j+1)^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 15) ∨
     (∃ j : ℕ, j < 4*m ∧ ((m+4*j^3).divisors.filter fun a => 31*a^2 < (m+4*j^3)).sup
        (fun a => (((m+4*j^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 31)) := by
  have ht (j : ℕ) := small_divisors (2*m+(2*j+1)^3) 3 15
    ((even_two_mul _).add_odd ((show Odd (2*j+1) from ⟨_,rfl⟩).pow)) (by decide)
  have hu (j : ℕ) := small_divisors (m+4*j^3) 4 31
    (ho.add_even (by rw [show 4*j^3=2*(2*j^3) by ring]; exact even_two_mul _)) (by decide)
  have he (j : ℕ) : 16*m+(2*(2*j+1))^3 = 2^3*(2*m+(2*j+1)^3) := by ring
  have hf (j : ℕ) : 16*m+(2*(2*j))^3 = 2^4*(m+4*j^3) := by ring
  constructor
  · rintro ⟨k,hk,hw⟩
    have hp := witness_parity _ _ hn hw
    obtain ⟨t,rfl⟩ := (show 2 ∣ k by omega)
    by_cases h : 2 ∣ t
    · obtain ⟨j,rfl⟩ := h
      rw [hf] at hw
      exact Or.inr ⟨j,by omega,(hu j).mp hw⟩
    · obtain ⟨j,rfl⟩ := Nat.odd_iff.mpr (show t%2=1 by omega)
      rw [he] at hw
      exact Or.inl ⟨j,by omega,(ht j).mp hw⟩
  · rintro (⟨j,hj,hs⟩|⟨j,hj,hs⟩)
    · refine ⟨2*(2*j+1),by omega,?_⟩
      rw [he]; exact (ht j).mpr hs
    · refine ⟨2*(2*j),by omega,?_⟩
      rw [hf]; exact (hu j).mpr hs

lemma sigma_four {a : ℕ} (ha : 0 < a) : 7*a ≤ ∑ d ∈ (4*a).divisors, d := by
  have hs : ({a,2*a,4*a} : Finset ℕ) ⊆ (4*a).divisors := by
    intro i hi
    apply Nat.mem_divisors.mpr
    refine ⟨?_,by positivity⟩
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact dvd_mul_left _ _
    · exact ⟨2,by ring⟩
    · exact dvd_refl _
  apply le_trans _ (sum_le_sum_of_subset (f := fun x : ℕ => x) hs)
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton]
  omega

theorem short_factor (M D : ℕ) (hm : 0 < M) (hd : 4*D ∣ M)
    (hs : ∀ p : ℕ, p.Prime → p ∣ D → p ≤ 7) (hu : M ≤ 28*D^2) :
    (∀ p ∈ M.primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ M.primeFactors.filter (· < p), q ^ M.factorization q).divisors, d) + 1) := by
  obtain ⟨t,rfl⟩ := hd
  rw [mul_assoc] at hm hu ⊢
  apply (dyadic_test (D*t) 2 (by omega)).mpr
  intro a b he hb
  by_contra! hg
  have ha : 0 < a := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
  change (∑ d ∈ (4*a).divisors, d)+1 < b.minFac at hg
  have h₁ := sigma_four ha
  have h₂ := Nat.le_of_dvd (by omega : 0 < b) (Nat.minFac_dvd b)
  have hc : D.Coprime b := by
    by_contra hco
    obtain ⟨p,hp,hd,hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hco
    have := Nat.minFac_le_of_dvd hp.two_le hpb
    have := hs p hp hd
    omega
  have h₃ := Nat.le_of_dvd ha (hc.dvd_of_dvd_mul_right (show D ∣ a*b from ⟨t,he.symm⟩))
  nlinarith [Nat.pow_le_pow_left h₃ 2,Nat.mul_lt_mul_of_pos_left
    (show 7*a < b by omega) ha]

/-- Only the three indicated classes outside the short-factor cover remain. -/
def H1 : Prop := ∀ n : ℕ, 3000 < n → Odd n →
    (∀ k D : ℕ, k < n → 4*D ∣ n+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 7) → 28*D^2 < n+k^3) →
    (∃ j e u : ℕ, 2*j+1 < n ∧ Odd u ∧ n+(2*j+1)^3 = 2^e*u ∧
      (u.divisors.filter fun a => (2^(e+1)-1)*a^2 < u).sup
        (fun a => ((u/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < (2^(e+1)-1))

def H2 : Prop := ∀ m : ℕ, 3000 < 4*m → Odd m →
    (∀ k D : ℕ, k < 4*m → 4*D ∣ 4*m+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 7) → 28*D^2 < 4*m+k^3) →
    (∃ j : ℕ, j < 2*m ∧ (3 ∣ m+2*j^3 ∨ 5 ∣ m+2*j^3 ∨ 7 ∣ m+2*j^3) ∧
      ((m+2*j^3).divisors.filter fun a => 1 < a ∧ 7*a^2 < (m+2*j^3)).sup
        (fun a => (((m+2*j^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 7)

def H3 : Prop := ∀ m : ℕ, 24000 < 16*m → Odd m →
    (∀ k D : ℕ, k < 16*m → 4*D ∣ 16*m+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 7) → 28*D^2 < 16*m+k^3) →
    ((∃ j : ℕ, 2*j+1 < 8*m ∧ ((2*m+(2*j+1)^3).divisors.filter fun a => 15*a^2 < (2*m+(2*j+1)^3)).sup
        (fun a => (((2*m+(2*j+1)^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 15) ∨
     (∃ j : ℕ, j < 4*m ∧ ((m+4*j^3).divisors.filter fun a => 31*a^2 < (m+4*j^3)).sup
        (fun a => (((m+4*j^3)/a).minFac - 2) / (∑ d ∈ a.divisors, d)) < 31))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a210531_R1_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn he
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : (∀ k D : ℕ, k < n → 4*D ∣ n+k^3 →
      (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 7) → 28*D^2 < n+k^3)
    · by_cases ho : Odd n
      · exact (odd_equiv n hn ho).mpr (h₁ n hn ho hs)
      rw [Nat.odd_iff] at ho
      obtain ⟨a,rfl⟩ := (show 4 ∣ n by omega)
      by_cases ha : Odd a
      · exact (four_equiv a hn ha).mpr (h₂ a hn ha hs)
      rw [Nat.odd_iff] at ha
      obtain ⟨m,rfl⟩ := (show 2 ∣ a by omega)
      rw [show 4*(2*m) = 8*m by ring] at hn he hs ⊢
      by_cases hm : 3000 < m
      · by_cases hr : m%4=2
        · obtain ⟨v,rfl⟩ := (show 2 ∣ m by omega)
          rw [show 8*(2*v)=16*v by ring] at hn hs ⊢
          have hv : Odd v := Nat.odd_iff.mpr (by omega)
          exact (sixteen_equiv v hn hv).mpr (h₃ v (by omega) hv hs)
        · exact lift_eight m (by omega) (ih m (by omega) hm hr)
      · exact starting_range m (by omega) (by omega)
    · push Not at hs
      obtain ⟨k,D,hk,hd,hp,hu⟩ := hs
      exact ⟨k,hk,short_factor _ D (by omega) hd hp hu⟩

theorem converse (h : OMA.R_oeis_a210531_R1_H2_R1.H2) : H1 ∧ H2 ∧ H3 := by
  refine ⟨?_,?_,?_⟩
  · intro n hn ho _
    have := Nat.odd_iff.mp ho
    exact (odd_equiv n hn ho).mp (h n hn (by omega))
  · intro m hn ho _
    exact (four_equiv m hn ho).mp (h (4*m) hn (by omega))
  · intro m hn ho _
    exact (sixteen_equiv m (by omega) ho).mp (h (16*m) (by omega) (by omega))

lemma cube_separation {x y D c s : ℕ} (hD : D=3^s) (hc : c=1 ∨ c=4)
    (hx : 3*(12*x+c)<D) (hy : 3*(12*y+c)<D)
    (he : (12*x+c)^3 ≡ (12*y+c)^3 [MOD D]) : x=y := by
  suffices aux : ∀ i j : ℕ, i ≤ j → 3*(12*j+c)<D →
      (12*i+c)^3 ≡ (12*j+c)^3 [MOD D] → i=j by
    rcases le_total x y with h|h
    · exact aux _ _ h hy he
    · exact (aux _ _ h hx he.symm).symm
  intro i j hij hj h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hij
  let T := (12*i+c)^2 + 12*((12*i+c)*u) + 48*u^2
  have ht : T%3 = 1 := by
    have hs : (12*i+c)^2%3 = 1 := by
      rw [Nat.pow_mod,show (12*i+c)%3=1 by omega]
    unfold T
    omega
  have hco : D.Coprime T := by
    rw [hD]
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ T)).pow_left s
  have eq : (12*(i+u)+c)^3 = (12*i+c)^3 + 36*u*T := by unfold T; ring
  rw [eq] at h
  have hd := (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mp h
  rw [Nat.add_sub_cancel_left] at hd
  have hdu := hco.dvd_of_dvd_mul_right hd
  by_cases hu : u=0
  · omega
  · have := Nat.le_of_dvd (show 0 < 36*u by omega) hdu
    omega

lemma band {x y B c t D : ℕ} (ht : 3 ≤ t) (hD : D=81*t^3) (hc : c=1 ∨ c=4)
    (hB : B=1 ∨ B=4) (hx : x<t^2) (hy : y<D) :
    let k := 12*x+c
    let n := 4*B*D*(D+2*y)-k^3
    3*k < D ∧ n+k^3 = 4*B*D*(D+2*y) ∧ 3*D^2 ≤ n ∧ n ≤ 48*D^2 ∧ k^3 ≤ n := by
  intro k n
  have hk : k ≤ 12*t^2 := by unfold k; omega
  have hd : 3*k < D := by
    have h₁ : t^2 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h₂ : 0 < t^2 := by positivity
    omega
  have hk₃ : k^3 ≤ D^2 := by
    rw [hD]
    calc
      _ ≤ (12*t^2)^3 := Nat.pow_le_pow_left hk _
      _ = 1728*t^6 := by ring
      _ ≤ 6561*t^6 := by omega
      _ = _ := by ring
  have hlo : 4*D^2 ≤ 4*B*D*(D+2*y) := by rcases hB with rfl|rfl <;> nlinarith
  have hhi : 4*B*D*(D+2*y) ≤ 48*D^2 := by rcases hB with rfl|rfl <;> nlinarith
  unfold n
  omega

/-- All three core classes contain large disjoint families of good inputs.
Take (B,c) = (1,1), (1,4), (4,4) respectively. -/
theorem many_inputs (r B c : ℕ) (hr : 1 ≤ r) (hB : B=1 ∨ B=4) (hc : c=1 ∨ c=4) :
    let t := 3^r
    let D := 81*t^3
    ∃ U : Finset ℕ, U.card = 81*t^5 ∧ ∀ n ∈ U,
      24000 < n ∧ 3*D^2 ≤ n ∧ n ≤ 48*D^2 ∧
      (c=1 → Odd n) ∧ (c=4 → n%(8*B) = 4*B) ∧
      ∃ k : ℕ, k < n ∧ k^3 ≤ n ∧ (∀ p ∈ (n+k^3).primeFactors, p ≤
      (∑ d ∈ (∏ q ∈ (n+k^3).primeFactors.filter (· < p), q ^ (n+k^3).factorization q).divisors, d) + 1) := by
  intro t D
  have ht : 3 ≤ t := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hr
  have hD : D=3^(4+r*3) := by rw [pow_add,pow_mul]; rfl
  have hd : 2187 ≤ D := by
    have hh := Nat.pow_le_pow_left ht 3
    unfold D
    omega
  let R := range (t^2) ×ˢ range D
  let F := fun p : ℕ × ℕ => 4*B*D*(D+2*p.2)-(12*p.1+c)^3
  refine ⟨R.image F, ?_, ?_⟩
  · have inj : Set.InjOn F ↑R := by
      rintro ⟨i,j⟩ hij ⟨x,y⟩ hxy he
      simp only [mem_coe,R,mem_product,mem_range] at hij hxy
      dsimp only [F] at he
      obtain ⟨hi,ei,_⟩ := band ht (show D=81*t^3 from rfl) hc hB hij.1 hij.2
      obtain ⟨hx,ex,_⟩ := band ht (show D=81*t^3 from rfl) hc hB hxy.1 hxy.2
      rw [he] at ei
      have hm : (12*i+c)^3 ≡ (12*x+c)^3 [MOD D] := by
        apply Nat.ModEq.add_left_cancel' (4*B*D*(D+2*y)-(12*x+c)^3)
        rw [ei,ex]
        have e₁ : D ∣ 4*B*D*(D+2*j) := dvd_mul_of_dvd_left (dvd_mul_left D _) _
        have e₂ : D ∣ 4*B*D*(D+2*y) := dvd_mul_of_dvd_left (dvd_mul_left D _) _
        exact (Nat.mod_eq_zero_of_dvd e₁).trans (Nat.mod_eq_zero_of_dvd e₂).symm
      have heq := cube_separation hD hc hi hx hm
      subst x
      have hbp : 0 < B := by omega
      have := Nat.mul_left_cancel (show 0 < 4*B*D by positivity) (ei.symm.trans ex)
      exact Prod.ext rfl (by dsimp; omega)
    rw [card_image_iff.mpr inj]
    simp only [R,card_product,card_range,D]
    ring
  intro n hn
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hn
  simp only [R,mem_product,mem_range] at hij
  dsimp only [F]
  obtain ⟨hi,ei,hl,hu,hkc⟩ := band ht (show D=81*t^3 from rfl) hc hB hij.1 hij.2
  have hbig : 24000 < D^2 := by nlinarith
  have hodd : Odd D := hD.symm ▸ (show Odd (3^(4+r*3)) from Odd.pow (by decide : Odd 3))
  obtain ⟨z,hz⟩ := hodd.mul (hodd.add_even (even_two_mul j))
  have eh : 4*B*D*(D+2*j) = 4*B*(2*z+1) := by rw [mul_assoc (4*B),hz]
  refine ⟨by omega,hl,hu,?_,?_,12*i+c,?_,hkc,?_⟩
  · intro hc'
    have hk : (12*i+c)^3%2 = 1 := by
      rw [Nat.pow_mod,show (12*i+c)%2=1 by omega]
    rw [Nat.odd_iff]
    rcases hB with rfl|rfl <;> omega
  · intro hc'
    have hk : 64 ∣ (12*i+c)^3 := pow_dvd_pow_of_dvd (by omega : 4 ∣ 12*i+c) 3
    rcases hB with rfl|rfl <;> omega
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    omega
  · rw [ei]
    have hbp : 0 < B := by omega
    apply short_factor _ (B*D) (by positivity)
    · exact ⟨D+2*j,by ring⟩
    · intro p hp hpD
      rcases hp.dvd_mul.mp hpD with h|h
      · have := Nat.le_of_dvd hbp h
        omega
      · rw [hD] at h
        have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
        omega
    · rcases hB with rfl|rfl <;> nlinarith [hij.2]

end OMA.R_oeis_a210531_R1_H2_R1_H2_R1
