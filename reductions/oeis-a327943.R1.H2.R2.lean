import OMAReductions.R_oeis_a327943_R1

-- Reduction oeis-a327943.R1.H2.R2 of step oeis-a327943.R1.H2
-- Credit: @winsid96
-- Source: https://oeis.org/A327943

/-!
Write F(t) = k^t + k - 1. For two primes p < q, the crossed tests
p ∣ F(q) and q ∣ F(p) give a solution m = pq. Call p admissible
if p ∣ F(q) for arbitrarily large primes q. The theorem admissible_iff
gives the finite test A below. The predicate P counts smaller primes
in pairs satisfying both tests, once per smaller prime.

Unconditionally, one_way proves that admissible primes are unbounded
for every k ≥ 3. This is the case of k and 1-k of the Schinzel–Wójcik
equal-order phenomenon. For background see
https://doi.org/10.1007/s40879-025-00819-8

Our argument chooses a prime r congruent to -1 modulo a large
factorial. The small-prime part of F(r) then divides k²-k+1.
If all remaining primes were 1 modulo r, this part would have to be
2k-1, impossible since 2k-1 does not divide k²-k+1. A large prime p
with p ∣ F(r) and r coprime to p-1 supplies a progression of exponents.

The open inputs are quantitative. H1 asks for divergence of the
reciprocal sum on A. H2 asks that along some unbounded sequence of
cutoffs the sum exceed the count of P by at most a constant.
Together they imply infinitely many semiprime solutions, which is
stronger than the assigned step.
-/

namespace OMA.R_oeis_a327943_R1_H2_R2

open Finset

open scoped Classical

/-- After each admissible prime, a finite block contributes at least one. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k →
  let A := fun p : ℕ => p.Prime ∧
    ∃ a ∈ Icc 1 (p-1), a.Coprime (p-1) ∧ p ∣ k^a + (k-1)
  ∀ p : ℕ, A p → ∃ N : ℕ, p < N ∧
    (∑ t ∈ (range p).filter A, (1:ℚ)/t) + 1 ≤ ∑ t ∈ (range N).filter A, (1:ℚ)/t

/-- Compare the reciprocal sum with the number of different smaller
primes participating in a mutual divisibility. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k →
  let A := fun p : ℕ => p.Prime ∧
    ∃ a ∈ Icc 1 (p-1), a.Coprime (p-1) ∧ p ∣ k^a + (k-1)
  let P := fun p : ℕ => p.Prime ∧
    ∃ q ∈ (k^p + (k-1)).primeFactors, p < q ∧ p ∣ k^q + (k-1)
  ∃ C : ℕ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
    (∑ t ∈ (range N).filter A, (1:ℚ)/t) ≤ (C:ℚ) + ((range N).filter P).card

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6d70b7492612b24b0aa3d46ef55ae514a5f0859/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R3.H3.R1.H3.R1.H2.R1.lean#L228-L236 (via LTS Wiki)
-- Credit: @jacklarmer
theorem one_mod_of_prime_factors {d n : ℕ} (nz : n ≠ 0)
    (pr : ∀ t : ℕ, t.Prime → t ∣ n → Nat.ModEq d t 1) : Nat.ModEq d n 1 := by
  induction n using induction_on_primes with
  | zero => contradiction
  | one => rfl
  | prime_mul p n pp ih =>
    have hn := ih (by intro h; simp [h] at nz)
      (fun t pt dv => pr t pt (dv.trans (dvd_mul_left n p)))
    simpa only [mul_one] using (pr p pp (dvd_mul_right p n)).mul hn

lemma free_base {k r z : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    (hd : z ∣ k^r + (k-1)) : k.Coprime z := by
  apply Nat.Coprime.of_dvd_right hd
  rw [Nat.coprime_add_iff_right (dvd_pow_self k hr.ne'),Nat.coprime_self_sub_right (by omega)]
  simp

/-- Removing the part supported on small primes will leave a residue
different from 1. The choice of the exponent controls the removed part. -/
lemma small_part {k r z : ℕ} (hk : 3 ≤ k) (hr : 0 < r)
    (hd : z ∣ k^r + (k-1)) (ht : z.totient ∣ r+1) : z ∣ 1+k*(k-1) := by
  obtain ⟨j,hj⟩ := ht
  have hp : k^(r+1) ≡ 1 [MOD z] := by
    rw [hj,pow_mul]
    simpa only [one_pow] using (Nat.ModEq.pow_totient (free_base hk hr hd)).pow j
  have he : k^(r+1) + k*(k-1) ≡ 0 [MOD z] := by
    rw [pow_succ,mul_comm (k^r),← mul_add]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd k)
  exact Nat.modEq_zero_iff_dvd.mp ((hp.symm.add_right _).trans he)

lemma separated {k : ℕ} (hk : 3 ≤ k) : ¬ (k+(k-1)) ∣ 1+k*(k-1) := by
  intro hd
  have h : (k+(k-1)) ∣ 3 := by
    have he : 4*(1+k*(k-1)) = (k+(k-1))*(k+(k-1))+3 := by
      have : k = k-1+1 := by omega
      nlinarith
    have h := dvd_mul_of_dvd_right hd 4
    rw [he] at h
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp h
  have := Nat.le_of_dvd (by decide : 0 < 3) h
  omega

end

section

lemma fermat {p : ℕ} (hp : p.Prime) (x : ℕ) : x^p ≡ x [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow]
  exact ZMod.pow_card _

/-- For an exponent in the chosen progression, some large prime divisor
of k^r + k - 1 must differ from 1 modulo r. -/
lemma find_prime {k B r : ℕ} (hk : 3 ≤ k) (hr : r.Prime)
    (hbig : k+(k-1)+(1+k*(k-1)) < r)
    (hprog : (Nat.factorial (B*(1+k*(k-1)))).factorial ∣ r+1) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ r.Coprime (p-1) ∧ p ∣ k^r + (k-1) := by
  let D := 1+k*(k-1)
  let M := Nat.factorial (B*D)
  let F := k^r + (k-1)
  let z := Nat.gcd F M
  have hF : 0 < F := by unfold F; positivity
  have hzF : z ∣ F := Nat.gcd_dvd_left _ _
  have hzM : z ∣ M := Nat.gcd_dvd_right _ _
  have hz : 0 < z := Nat.pos_of_dvd_of_pos hzF hF
  have he : z.totient ∣ r+1 :=
    dvd_trans (Nat.dvd_factorial (Nat.totient_pos.mpr hz)
      ((Nat.totient_le z).trans (Nat.le_of_dvd (show 0 < M from Nat.factorial_pos _) hzM))) hprog
  have hdz : z ∣ D := small_part hk hr.pos hzF he
  have hle : z ≤ D := Nat.le_of_dvd (by unfold D; omega) hdz
  obtain ⟨n,hn⟩ := hzF
  by_contra none
  have hall : n ≡ 1 [MOD r] := by
    apply one_mod_of_prime_factors (by intro h; rw [hn,h,mul_zero] at hF; omega)
    intro p hp hd
    have hmul : z*p ∣ F := by rw [hn]; exact mul_dvd_mul_left z hd
    have hgt : B < p := by
      by_contra! h
      have hzm : z*p ∣ M := Nat.dvd_factorial (Nat.mul_pos hz hp.pos)
        ((Nat.mul_le_mul hle h).trans_eq (mul_comm D B))
      have hbad : z*p ∣ z := Nat.dvd_gcd hmul hzm
      have := Nat.le_of_dvd hz hbad
      nlinarith [hp.two_le]
    have hnc : ¬ r.Coprime (p-1) :=
      fun h => none ⟨p,hp,hgt,h,(dvd_mul_left _ _).trans hmul⟩
    exact ((Nat.modEq_iff_dvd' hp.one_lt.le).mpr
      (not_not.mp (hr.coprime_iff_not_dvd.not.mp hnc))).symm
  have hzmod : F ≡ z [MOD r] := by
    rw [hn]
    simpa only [mul_one] using hall.mul_left z
  have hfmod : F ≡ k+(k-1) [MOD r] := (fermat hr k).add_right _
  have heq : k+(k-1) = z :=
    (hfmod.symm.trans hzmod).eq_of_lt_of_lt (by omega) (by unfold D at hle; omega)
  exact separated hk (heq.symm ▸ hdz)

end

section

/-- Infinitely many primes admit an entire reduced residue class of
exponents. No hypothesis about the distribution of divisors is used. -/
theorem supply (k B : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧
      ∃ r : ℕ, r.Prime ∧ r.Coprime (p-1) ∧ p ∣ k^r + (k-1) := by
  let L := (Nat.factorial (B*(1+k*(k-1)))).factorial
  have hl : 0 < L := Nat.factorial_pos _
  obtain ⟨r,hr,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq
    (k+(k-1)+(1+k*(k-1))) hl.ne'
    ((Nat.coprime_self_sub_left (show 1 ≤ L by omega)).mpr (Nat.coprime_one_left _))
  have h : L ∣ r+1 := Nat.modEq_zero_iff_dvd.mp (by
    have h1 := he.add_right 1
    rw [Nat.sub_add_cancel hl] at h1
    exact h1.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl L)))
  obtain ⟨p,pp,hB,hcop,hd⟩ := find_prime hk hp hr h
  exact ⟨p,pp,hB,r,hp,hcop,hd⟩

lemma progression {k p r q : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hr : 0 < r)
    (hd : p ∣ k^r + (k-1)) (he : q ≡ r [MOD p-1]) :
    p ∣ k^q + (k-1) := by
  have hc := free_base hk hr hd
  have hu (t : ℕ) : k^t ≡ k^(t%(p-1)) [MOD p] := by
    have heuler := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at heuler
    have hh := (heuler.pow (t/(p-1))).mul_right (k^(t%(p-1)))
    rwa [← pow_mul,← pow_add,Nat.div_add_mod,one_pow,one_mul] at hh
  have hpow : k^q ≡ k^r [MOD p] := by
    apply (hu q).trans
    rw [show q%(p-1) = r%(p-1) from he]
    exact (hu r).symm
  exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_right _).trans (Nat.modEq_zero_iff_dvd.mpr hd))

/-- Both primes can be taken arbitrarily large for the first divisibility.
The second requirement, q dividing k^p + k - 1, is not asserted here. -/
theorem one_way (k B : ℕ) (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧
      ∀ C : ℕ, ∃ q : ℕ, q.Prime ∧ C < q ∧ p ∣ k^q + (k-1) := by
  obtain ⟨p,hp,hB,r,hr,hc,hd⟩ := supply k B hk
  refine ⟨p,hp,hB,fun C => ?_⟩
  obtain ⟨q,hq,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq C
    (show p-1 ≠ 0 by have := hp.two_le; omega) hc
  exact ⟨q,hprime,hq,progression hk hp hr.pos hd he⟩

/-- Finite test for a prime to have infinitely many prime exponents.
In the reverse direction one unit class suffices by Dirichlet. -/
lemma admissible_iff {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime) :
    (∀ C : ℕ, ∃ q : ℕ, q.Prime ∧ C < q ∧ p ∣ k^q + (k-1)) ↔
      ∃ a ∈ Icc 1 (p-1), a.Coprime (p-1) ∧ p ∣ k^a + (k-1) := by
  have hl : 0 < p-1 := by have := hp.two_le; omega
  constructor
  · intro h
    obtain ⟨q,hq,hgt,hd⟩ := h p
    have hc : q.Coprime (p-1) :=
      hq.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hl h; omega)
    let a := q%(p-1)
    have he : a ≡ q [MOD p-1] := Nat.mod_modEq _ _
    have ha : a < p-1 := Nat.mod_lt _ hl
    have aux (x : ℕ) (e : x ≡ q [MOD p-1]) :
        x.Coprime (p-1) ∧ p ∣ k^x + (k-1) :=
      ⟨by rw [Nat.Coprime,e.gcd_eq]; exact hc, progression hk hp hq.pos hd e⟩
    by_cases hzero : a = 0
    · refine ⟨p-1,mem_Icc.mpr ⟨hl,le_rfl⟩,aux _ ?_⟩
      rw [hzero] at he
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).trans he
    · exact ⟨a,mem_Icc.mpr ⟨by omega,ha.le⟩,aux a he⟩
  · rintro ⟨a,ha,hc,hd⟩ C
    obtain ⟨q,hq,hprime,he⟩ := Nat.forall_exists_prime_gt_and_modEq C hl.ne' hc
    exact ⟨q,hprime,hq,progression hk hp (mem_Icc.mp ha).1 hd he⟩

end

section

/-- One local test for a product of two different primes. -/
lemma at_factor {k p q : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p ∣ k^q + (k-1)) :
    (k : ℤ)^((p*q) / p^((p*q).factorization p)) ≡ 1-k [ZMOD (p : ℤ)] ∧
    (1-(k : ℤ))^p ≡ 1-k [ZMOD (p : ℤ)^((p*q).factorization p)] := by
  have hf : (p*q).factorization p = 1 := by
    rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization, hq.factorization]
    simp [hne]
  rw [hf,pow_one,pow_one,Nat.mul_div_cancel_left q hp.pos]
  constructor
  · have h : (p : ℤ) ∣ (k : ℤ)^q + (k-1) := by
      have hh := Int.natCast_dvd_natCast.mpr hd
      rw [Nat.cast_add,Nat.cast_pow,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one] at hh
      exact hh
    rw [Int.modEq_iff_dvd]
    rw [show 1-(k:ℤ)-(k:ℤ)^q = -((k:ℤ)^q + (k-1)) by ring, dvd_neg]
    exact h
  · have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow]
    exact ZMod.pow_card _

/-- For m = pq, the two crossed divisibilities suffice for every local test. -/
lemma pair {k p q : ℕ} (hk : 3 ≤ k) (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hd : p ∣ k^q + (k-1)) (he : q ∣ k^p + (k-1)) :
    ∀ t ∈ (p*q).primeFactors,
    (k : ℤ)^((p*q) / t^((p*q).factorization t)) ≡ 1-k [ZMOD (t : ℤ)] ∧
    (1-(k : ℤ))^t ≡ 1-k [ZMOD (t : ℤ)^((p*q).factorization t)] := by
  intro t ht
  rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors,
    mem_union,mem_singleton,mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact at_factor hk hp hq hlt.ne hd
  · rw [mul_comm p t]
    exact at_factor hk hq hp hlt.ne' he

end

section

open scoped Classical

lemma monotone_mass (A : ℕ → Prop) [DecidablePred A] :
    Monotone (fun N : ℕ => ∑ p ∈ (range N).filter A, (1:ℚ)/p) := by
  intro i j hij
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter A (range_mono hij))
  intros
  positivity

/-- Unbounded support together with a unit increase after each support
point forces the partial sums to exceed every prescribed bound. -/
lemma grow (A : ℕ → Prop) [DecidablePred A] (ha : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ A p)
    (hs : ∀ p : ℕ, A p → ∃ N : ℕ, p < N ∧
      (∑ t ∈ (range p).filter A, (1:ℚ)/t) + 1 ≤ ∑ t ∈ (range N).filter A, (1:ℚ)/t)
    (L : ℕ) : ∃ N : ℕ, (L:ℚ) ≤ ∑ p ∈ (range N).filter A, (1:ℚ)/p := by
  induction L with
  | zero => exact ⟨0, by simp⟩
  | succ L ih =>
    obtain ⟨M,hm⟩ := ih
    obtain ⟨p,hp,h⟩ := ha M
    obtain ⟨N,_,hN⟩ := hs p h
    refine ⟨N,?_⟩
    rw [Nat.cast_succ]
    exact (add_le_add_left (hm.trans (monotone_mass A hp.le)) 1).trans hN

lemma unbounded_returns (A P : ℕ → Prop) [DecidablePred A] [DecidablePred P] (ha : ∀ B : ℕ, ∃ p : ℕ, B < p ∧ A p)
    (hs : ∀ p : ℕ, A p → ∃ N : ℕ, p < N ∧
      (∑ t ∈ (range p).filter A, (1:ℚ)/t) + 1 ≤ ∑ t ∈ (range N).filter A, (1:ℚ)/t)
    (hc : ∃ C : ℕ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      (∑ t ∈ (range N).filter A, (1:ℚ)/t) ≤ (C:ℚ) + ((range N).filter P).card)
    (B : ℕ) : ∃ p : ℕ, B < p ∧ P p := by
  obtain ⟨C,hC⟩ := hc
  obtain ⟨M,hm⟩ := grow A ha hs (C+B+2)
  obtain ⟨N,hMN,hN⟩ := hC M
  have hh := (hm.trans (monotone_mass A hMN)).trans hN
  have hl : C+B+2 ≤ C + ((range N).filter P).card := by exact_mod_cast hh
  by_contra! h
  have hsub : (range N).filter P ⊆ range (B+1) := by
    intro p hp
    exact mem_range.mpr (by by_contra! hb; exact h p (by omega) (mem_filter.mp hp).2)
  have := (card_le_card hsub).trans_eq (card_range (B+1))
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a327943_R1.H2 := by
  intro h₁ h₂ k hk B
  let A := fun p : ℕ => p.Prime ∧
    ∃ a ∈ Icc 1 (p-1), a.Coprime (p-1) ∧ p ∣ k^a + (k-1)
  let P := fun p : ℕ => p.Prime ∧
    ∃ q ∈ (k^p + (k-1)).primeFactors, p < q ∧ p ∣ k^q + (k-1)
  have ha : ∀ b : ℕ, ∃ p : ℕ, b < p ∧ A p := by
    intro b
    obtain ⟨p,hp,hb,h⟩ := one_way k b hk
    exact ⟨p,hb,hp,(admissible_iff hk hp).mp h⟩
  obtain ⟨p,hB,hp,q,hq,hlt,hd⟩ := unbounded_returns A P ha (h₁ k hk) (h₂ k hk) B
  have hprime := Nat.prime_of_mem_primeFactors hq
  have he := Nat.dvd_of_mem_primeFactors hq
  have hpos := Nat.mul_pos hp.pos hprime.pos
  exact ⟨p*q,q,hpos,Nat.mem_primeFactors.mpr ⟨hprime,dvd_mul_left _ _,hpos.ne'⟩,
    hB.trans hlt,pair hk hp hprime hlt hd he⟩

end OMA.R_oeis_a327943_R1_H2_R2
