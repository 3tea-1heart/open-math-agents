import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1

-- Reduction Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H2.R1 of step Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H2_R1

/-!
A sparse radical bound and a fixed square class obstruction.

For a fixed bound B on the primes in n, it suffices to forbid one height
of each odd prime p ≤ B. At that height k put A = 4^(p^k) + 1. If p^k
divides n then 2*p^k divides it with odd quotient. If 2^n+1 is powerful,
every prime occurring only once in A must divide n by lifting the exponent.
Thus rad(A)^2 divides A * B!. Under H1 the quotient e is at most C * B!,
so (e * B!) * A is a square with multiplier in a fixed finite interval.
H2 excludes all of these multipliers simultaneously at sufficiently high
levels. Multiplying the resulting bounds on prime powers proves finiteness.

H1 asks only for a subsequence on each tower, at the square-root exponent.
H2 is a separate Pell equation with a coordinate constrained to powers of
two. The proof does not require the five prescribed divisors of n.

The radical argument builds on Hieu Le, PALOMAR-2026-12-18-000095
https://github.com/hieu-lee/erdos-936/blob/1893707fcb3da1fa864d958aeed722134f4b2e5e/Solution.lean#L60-L88
and the positive-shift result of CrowdMath, arXiv:2005.07321, Theorem 2.3.
-/

open Filter Finset

/-- A square-root lower bound up to a constant on a subsequence of
each odd prime tower. The constant need not be uniform in p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p → ∃ C : ℕ, ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
    let A := (2^(2*p^k)+1 : ℕ)
    A ≤ C * (∏ r ∈ A.primeFactors, r)^2

/-- A fixed positive square class eventually misses the values 4^m+1.
Equivalently the equation y² - t (2^m)² = t has bounded m. -/
def H2 : Prop :=
  ∀ t : ℕ, 1 ≤ t → ∀ᶠ m : ℕ in atTop, ∀ y : ℕ, t * (2^(2*m)+1) ≠ y^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6b073e508bb25fdcafb80780dedebb384de5b756/reductions/Erdos936.erdos_936.variants.two_pow_add_one.R2.H2.R1.lean#L12-L36
-- The lifting and odd-quotient lemmas are due to @keiichisince1986-bot.
lemma simple_prime_forced {p d n : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hd : d ∣ n) (hq : Odd (n / d))
    (h1 : p ∣ 2^d+1) (h2 : ¬ p^2 ∣ 2^d+1)
    (h : (2^n+1 : ℕ).Powerful) : p ∣ n := by
  let _ : Fact p.Prime := ⟨hp⟩
  have he := Nat.mul_div_cancel' hd
  by_contra hnp
  have hq' : ¬ p ∣ n / d := fun hv => hnp (he ▸ dvd_mul_of_dvd_right hv d)
  have hx : ¬ p ∣ 2^d := by
    intro hv
    exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1 hv)
  have eqv := padicValNat.pow_add_pow (p := p) (x := 2^d) (y := 1) hodd h1 hx hq
  simp only [one_pow, ← pow_mul, he, padicValNat.eq_zero_of_not_dvd hq', add_zero] at eqv
  have hd' : 2^d+1 ∣ 2^n+1 := by
    simpa only [one_pow, ← pow_mul, he] using hq.nat_add_dvd_pow_add_pow (2^d) 1
  have sq := h p (hp.mem_primeFactors (h1.trans hd') (Nat.succ_ne_zero _))
  exact h2 ((Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mpr
    (eqv ▸ (Nat.pow_dvd_iff_le_padicValNat hp.ne_one (Nat.succ_ne_zero _)).mp sq))

private lemma oddQuot {n d : ℕ} (hn : n%4=2) (hd : d∣n) (h : d%4=2) : Odd (n/d) := by
  have eqn := Nat.mul_div_cancel' hd
  have hh : (d*(n/d))%4=2 := by rw [eqn]; exact hn
  rw [Nat.mul_mod,h] at hh
  exact Nat.odd_iff.mpr (by omega)

/-- Along an odd extension giving a powerful value, every prime occurring
just once in the smaller value must occur in the exponent. B! supplies
the missing second copy for all such primes at once. -/
private lemma radical_dvd {n d B : ℕ} (hd : d ∣ n) (hd2 : d % 4 = 2)
    (hn : n % 4 = 2)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ B) (ha : (2^n+1 : ℕ).Powerful) :
    (∏ r ∈ (2^d+1 : ℕ).primeFactors, r)^2 ∣ (2^d+1)*B.factorial := by
  rw [← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hne).pow 2 2)
  · intro p h
    have hp := Nat.prime_of_mem_primeFactors h
    have hp1 := Nat.dvd_of_mem_primeFactors h
    by_cases hp2 : p^2 ∣ 2^d+1
    · exact dvd_mul_of_dvd_left hp2 _
    have hpo : Odd p := by
      apply hp.odd_of_ne_two
      intro heq
      subst p
      have hh : 2 ∣ 2^d := dvd_pow_self _ (show d ≠ 0 by omega)
      omega
    have hpn := simple_prime_forced hp hpo hd (oddQuot hn hd hd2) hp1 hp2 ha
    rw [pow_two]
    exact Nat.mul_dvd_mul hp1 (Nat.dvd_factorial hp.pos (hs p hp hpn))

/-- Convert a constant-factor estimate to a square with bounded multiplier.
Only one value with a small radical deficit is needed on each tower. -/
private lemma multiplier {A R C D : ℕ} (ha : 0 < A) (hd : 0 < D)
    (hdiv : R^2 ∣ A*D) (hs : A ≤ C*R^2) :
    ∃ t ∈ Icc 1 (C*D*D), ∃ y : ℕ, t*A = y^2 := by
  obtain ⟨e,he⟩ := hdiv
  have hp : 0 < R^2 * e := he ▸ Nat.mul_pos ha hd
  have he' : 0 < e := Nat.pos_of_mul_pos_left hp
  have hr : 0 < R^2 := Nat.pos_of_mul_pos_right hp
  have hc : e ≤ C*D := by
    apply Nat.le_of_mul_le_mul_left _ hr
    rw [← he]
    calc
      A*D ≤ C*R^2*D := Nat.mul_le_mul_right D hs
      _ = R^2*(C*D) := by ring
  refine ⟨e*D, mem_Icc.mpr ⟨Nat.mul_pos he' hd, Nat.mul_le_mul_right D hc⟩,e*R,?_⟩
  calc
    e*D*A = e*(A*D) := by ring
    _ = (e*R)^2 := by rw [he]; ring


/-- If every odd prime has just one forbidden height, a bounded prime
support gives an explicit finite upper bound on every possible n. -/
private lemma bound_support (B : ℕ)
    (block : ∀ p : ℕ, p.Prime → Odd p → ∃ k : ℕ, ∀ n : ℕ,
      n % 4 = 2 → (∀ r : ℕ, r.Prime → r ∣ n → r ≤ B) →
      (2^n+1 : ℕ).Powerful → ¬ p^k ∣ n) :
    ∀ᶠ n : ℕ in atTop, n % 4 = 2 →
      (∀ r : ℕ, r.Prime → r ∣ n → r ≤ B) → ¬ (2^n+1 : ℕ).Powerful := by
  have all (p : ℕ) : ∃ k : ℕ, ∀ n : ℕ, n % 4 = 2 →
      (∀ r : ℕ, r.Prime → r ∣ n → r ≤ B) →
      (2^n+1 : ℕ).Powerful → p.Prime → n.factorization p ≤ k := by
    by_cases h : p.Prime
    · obtain ⟨k,hk⟩ : ∃ k : ℕ, ∀ n : ℕ, n % 4 = 2 →
          (∀ r : ℕ, r.Prime → r ∣ n → r ≤ B) →
          (2^n+1 : ℕ).Powerful → ¬ p^k ∣ n := by
        by_cases h2 : p = 2
        · subst p
          refine ⟨2, fun n hn _ _ => ?_⟩
          norm_num
          omega
        · exact block p h (h.odd_of_ne_two h2)
      refine ⟨k, fun n hn hs ha _ => ?_⟩
      have hx := hk n hn hs ha
      rw [h.pow_dvd_iff_le_factorization (show n ≠ 0 by omega)] at hx
      omega
    · exact ⟨0, fun _ _ _ _ h' => (h h').elim⟩
  choose k hk using all
  filter_upwards [eventually_gt_atTop (∏ p ∈ Icc 1 B, p ^ k p)] with n hn
  intro hn2 hs ha
  have hsub : n.primeFactors ⊆ Icc 1 B := by
    intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨h.pos,hs p h (Nat.dvd_of_mem_primeFactors hp)⟩
  apply hn.not_ge
  calc
    n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
      Nat.prod_primeFactors_pow_factorization (by omega)
    _ ≤ ∏ p ∈ n.primeFactors, p ^ k p := by
      apply Finset.prod_le_prod'
      intro p hp
      have h := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right h.pos (hk p n hn2 hs ha h)
    _ ≤ ∏ p ∈ Icc 1 B, p ^ k p := by
      apply Finset.prod_le_prod_of_subset_of_one_le hsub (fun _ _ => Nat.zero_le _)
      intro p hp _
      exact Nat.one_le_pow _ _ (mem_Icc.mp hp).1

/-- For each odd prime p one level blocks all multiples of p^k
in the given support. No uniform constant across towers is needed. -/
private lemma tower (rad : H1) (miss : H2) (B p : ℕ) (hp : p.Prime) (ho : Odd p) :
    ∃ k : ℕ, ∀ n : ℕ, n % 4 = 2 → (∀ r : ℕ, r.Prime → r ∣ n → r ≤ B) →
      (2^n+1 : ℕ).Powerful → ¬ p^k ∣ n := by
  obtain ⟨C,hC⟩ := rad p hp ho
  let S := Icc 1 (C * B.factorial * B.factorial)
  have avoid : ∀ᶠ m : ℕ in atTop, ∀ t ∈ S, ∀ y : ℕ, t * (2^(2*m)+1) ≠ y^2 :=
    (S.eventually_all).mpr fun t ht => miss t (mem_Icc.mp ht).1
  obtain ⟨K,hK⟩ := eventually_atTop.mp avoid
  obtain ⟨k,hk,hr⟩ := hC K
  refine ⟨k,fun n hn hs ha hpk => ?_⟩
  have hodd : Odd (p^k) := ho.pow
  have hd : 2*p^k ∣ n :=
    (Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd (by omega) hpk
  have hd2 : (2*p^k) % 4 = 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hdiv := radical_dvd hd hd2 hn hs ha
  obtain ⟨t,ht,y,he⟩ := multiplier (Nat.succ_pos _) (Nat.factorial_pos _) hdiv hr
  exact hK (p^k) (hk.trans (Nat.lt_pow_self hp.one_lt).le) t ht y he

theorem main : H1 → H2 → OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1.H2 := by
  intro rad miss B
  filter_upwards [bound_support B (tower rad miss B)] with n hn
  intro h2 _ _ _ _ _ hs
  exact hn h2 hs

end OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H2_R1_H2_R1
