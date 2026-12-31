import OMAReductions.R_oeis_a241927_R3

-- Reduction oeis-a241927.R3.H2.R1 of step oeis-a241927.R3.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a241927_R3_H2_R1

open OMA.S_oeis_a241927
open Finset

/-!
A sieve for sums of two Fermi-Dirac primes outside the exceptional classes.

The finite certificate covers all even n below 64004096. For larger n take
k^19 ≤ n < (k+1)^19 and z = floor(sqrt(n/k)) + 1. Begin with a and n-a
in [2,n-2]. Sift out multiples of each prime up to z. For the early stages
a Chinese remainder estimate guarantees survivors. For the other stages the
first hypothesis bounds the proportion lost on one side by a third.

Above z a survivor that is neither a prime nor a prime square is a product
p*q with z < p < q. The second hypothesis concerns one such p at a time.
For X = k*z a multinomial coefficient gives 9 * sum floor(X/p) ≤ X
over primes z < p ≤ X. Thus at most four ninths of the survivors are lost
on each side. Reflection leaves at least one ninth, hence at least one pair.

Both hypotheses are estimates for finite sets. For each fixed p the first
is needed only up to an explicit bound on n. In the second, z < p and
k^9 ≤ z imply n < k*p^2, so again only finitely many n arise for that p.
-/

/-- At a prime up to the cutoff, outside the range of the
unconditional discrepancy estimate, at most one third of the candidates
left by smaller primes lie in the zero residue. -/
def H1 : Prop :=
  ∀ n k : ℕ, Even n → 64004096 ≤ n →
    n%2730 ∉ [16,226,256,436,562,646,802,856,1036,1066,
      1276,1348,1426,1486,1654,1696,1816,1894,1906,2116,2200,2206,2326,2440,2536,2596] →
    k^19 ≤ n → n < (k+1)^19 →
    let z := (n/k).sqrt + 1
    ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z →
      n ≤ 2*p*(3^((p+1).primesBelow.erase 2).card+2) →
      let R := (Icc 2 (n-2)).filter fun a => p ≤ a.minFac ∧ p ≤ (n-a).minFac
      3 * (R.filter fun a => p ∣ a).card ≤ R.card

/-- For a fixed prime p above the cutoff, bound a count of primes q > p
on the short interval ending at (n-z-1)/p. Only q for which n-pq
has no prime divisor up to z are counted. -/
def H2 : Prop :=
  ∀ n k : ℕ, Even n → 64004096 ≤ n →
    n%2730 ∉ [16,226,256,436,562,646,802,856,1036,1066,
      1276,1348,1426,1486,1654,1696,1816,1894,1906,2116,2200,2206,2326,2440,2536,2596] →
    k^19 ≤ n → n < (k+1)^19 →
    let z := (n/k).sqrt + 1
    let R := (Icc 2 (n-2)).filter fun a => z < a.minFac ∧ z < (n-a).minFac
    ∀ p : ℕ, p.Prime → z < p → p*(p+2)+z < n →
      (k*z) * ((Ioc p ((n-z-1)/p)).filter fun q =>
        q.Prime ∧ z < (n-p*q).minFac).card ≤ 4 * (k*z/p) * R.card

/- Bound the sum of floor(kz/p) by comparing the prime factors of a multinomial coefficient with the total number of words of length kz. -/
lemma multinomial_bound (k z : ℕ) :
    ∃ M : ℕ, 0 < M ∧ z.factorial ^ k * M = (k*z).factorial ∧ M ≤ k^(k*z) := by
  let f : ℕ → ℕ := fun i => if i < k then z else 0
  have he (i : ℕ) (hi : i ∈ range k) : f i = z := if_pos (mem_range.mp hi)
  have hs : ∑ i ∈ range k, f i = k*z := by
    rw [sum_congr rfl he]
    simp
  have hp : ∏ i ∈ range k, (f i).factorial = z.factorial ^ k := by
    rw [prod_congr (s₂ := range k) (g := fun _ => z.factorial) rfl
      (fun i hi => congrArg Nat.factorial (he i hi))]
    simp
  refine ⟨Nat.multinomial (range k) f,Nat.multinomial_pos _ _,?_,?_⟩
  · simpa only [hp,hs] using Nat.multinomial_spec (range k) f
  have hm : f ∈ (range k).piAntidiag (k*z) := by
    refine mem_piAntidiag.mpr ⟨hs,?_⟩
    intro i h
    exact mem_range.mpr (by by_contra hn; simp [f,hn] at h)
  have hm' : Nat.multinomial (range k) f ≤
      ∑ g ∈ (range k).piAntidiag (k*z), Nat.multinomial (range k) g :=
    single_le_sum (f := fun g => Nat.multinomial (range k) g)
      (fun _ _ => Nat.zero_le _) hm
  exact hm'.trans_eq (by
    simpa using (sum_pow_eq_sum_piAntidiag (range k) (fun _ => (1:ℕ)) (k*z)).symm :
    (∑ g ∈ (range k).piAntidiag (k*z), Nat.multinomial (range k) g) = k ^ (k*z))

lemma factorial_share {k z M p : ℕ} (hm : 0 < M)
    (h : z.factorial ^ k * M = (k*z).factorial) (hp : p.Prime) (hz : z < p) :
    k*z / p ≤ M.factorization p := by
  apply (hp.pow_dvd_iff_le_factorization hm.ne').mp
  have hc := ((hp.coprime_factorial_of_lt hz).pow_right k).pow_left (k*z/p)
  apply hc.dvd_of_dvd_mul_left
  rw [h]
  apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_pos _).ne').mpr
  rw [Nat.factorization_factorial hp (b := Nat.log p (k*z) + 2) (by omega)]
  have hi : 1 ∈ Ico 1 (Nat.log p (k*z) + 2) := mem_Ico.mpr ⟨le_rfl,by omega⟩
  simpa only [pow_one] using single_le_sum (f := fun i => k*z / p^i)
    (fun _ _ => Nat.zero_le _) hi

lemma harmonic_budget {k z : ℕ} (hk : 1 < k) (hz : k^9 ≤ z) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ z < p ∧ p ≤ k*z) :
    9 * ∑ p ∈ S, (k*z)/p ≤ k*z := by
  obtain ⟨M,hm,hM,hu⟩ := multinomial_bound k z
  have hval (p : ℕ) (hp : p ∈ S) : k*z/p ≤ M.factorization p :=
    factorial_share hm hM (hS p hp).1 (hS p hp).2.1
  have hsub : S ⊆ M.primeFactors := by
    intro p hp
    obtain ⟨pr,_,hle⟩ := hS p hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_iff_one_le_factorization hm.ne').mpr
      ((Nat.le_div_iff_mul_le pr.pos).mpr (by simpa using hle) |>.trans (hval p hp)),hm.ne'⟩
  apply (Nat.pow_le_pow_iff_right hk).mp
  calc
    k^(9 * ∑ p ∈ S, (k*z)/p) = ∏ p ∈ S, (k^9)^(k*z/p) := by
      rw [pow_mul, prod_pow_eq_pow_sum]
    _ ≤ ∏ p ∈ S, p^M.factorization p := by
      refine prod_le_prod' fun p hp => ?_
      exact (Nat.pow_le_pow_left (hz.trans (hS p hp).2.1.le) _).trans
        (Nat.pow_le_pow_right (hS p hp).1.pos (hval p hp))
    _ ≤ ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
      refine prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => ?_
      exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    _ = M := (Nat.prod_primeFactors_pow_factorization hm.ne').symm
    _ ≤ k^(k*z) := hu

/- The relative bound leaves at least one ninth of the candidates after both reflections. Equality at a prime square is allowed. -/
lemma relative_bound {k z : ℕ} (hk : 1 < k) (hz : k^9 ≤ z)
    (R : Finset ℕ) (D : ℕ → Finset ℕ) (B : Finset ℕ)
    (hc : ∀ a ∈ B, ∃ p : ℕ, p.Prime ∧ z < p ∧ p ≤ k*z ∧ a ∈ D p)
    (hd : ∀ p : ℕ, p.Prime → z < p → p ≤ k*z →
      (k*z) * (D p).card ≤ 4 * (k*z/p) * R.card) :
    9 * B.card ≤ 4 * R.card := by
  let S := (Ioc z (k*z)).filter Nat.Prime
  have hs (p : ℕ) (h : p ∈ S) : p.Prime ∧ z < p ∧ p ≤ k*z :=
    ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have cover : B ⊆ S.biUnion D := by
    intro a ha
    obtain ⟨p,hp,l,u,h⟩ := hc a ha
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u⟩,hp⟩,h⟩
  have hsize : B.card ≤ ∑ p ∈ S, (D p).card :=
    (card_le_card cover).trans card_biUnion_le
  have pos : 0 < k*z := Nat.mul_pos (by omega) (lt_of_lt_of_le (by positivity) hz)
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    k*z * (9*B.card) = 9 * (k*z*B.card) := by ring
    _ ≤ 9 * ∑ p ∈ S, k*z * (D p).card := by
      rw [← Finset.mul_sum]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ ≤ 9 * ∑ p ∈ S, 4*(k*z/p)*R.card := by
      refine Nat.mul_le_mul_left _ (sum_le_sum ?_)
      intro p hp
      exact hd p (hs p hp).1 (hs p hp).2.1 (hs p hp).2.2
    _ = (9 * ∑ p ∈ S, k*z/p) * (4*R.card) := by
      rw [← sum_mul, ← Finset.mul_sum]
      ring
    _ ≤ k*z * (4*R.card) := Nat.mul_le_mul_right _ (harmonic_budget hk hz S hs)

lemma good_of_square_bound {a : ℕ} (ha : 2 ≤ a) (hb : ¬ a.minFac^2 < a) :
    IsFermiDiracPrime a := by
  by_cases h : a.Prime
  · exact ⟨a,0,h,by simp⟩
  have hsq : a.minFac^2 ≤ a := Nat.minFac_sq_le_self (by omega) h
  exact ⟨a.minFac,1,Nat.minFac_prime (by omega),show a = a.minFac^2 by omega⟩

lemma surviving_pairs {n : ℕ} (R : Finset ℕ)
    (hs : ∀ a ∈ R, 2 ≤ a ∧ a+2 ≤ n ∧ n-a ∈ R)
    (hb : 9 * (R.filter (fun a => a.minFac^2 < a)).card ≤ 4*R.card) :
    R.card ≤ 9 * (R.filter (fun a => ¬ a.minFac^2 < a ∧
      ¬ (n-a).minFac^2 < n-a)).card := by
  let B := R.filter (fun a => a.minFac^2 < a)
  let G := R.filter (fun a => ¬ a.minFac^2 < a ∧ ¬ (n-a).minFac^2 < n-a)
  have cover : R ⊆ (B ∪ B.image (n - ·)) ∪ G := by
    intro a ha
    obtain ⟨_,hu,hr⟩ := hs a ha
    by_cases h : a.minFac^2 < a
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ha,h⟩))
    by_cases h' : (n-a).minFac^2 < n-a
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
        ⟨n-a,mem_filter.mpr ⟨hr,h'⟩,Nat.sub_sub_self (by omega)⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨ha,h,h'⟩)
  have h₁ := (card_le_card cover).trans (card_union_le _ _)
  have h₂ := card_union_le B (B.image (n - ·))
  have h₃ : (B.image (n - ·)).card ≤ B.card := card_image_le
  change 9*B.card ≤ 4*R.card at hb
  change R.card ≤ 9*G.card
  omega

lemma choose_scale {n : ℕ} (hn : 64004096 ≤ n) :
    ∃ k : ℕ, 1 < k ∧ k^19 ≤ n ∧ n < (k+1)^19 := by
  have h : ∃ k : ℕ, n < (k+1)^19 :=
    ⟨n,lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by decide) _)⟩
  let k := Nat.find h
  have hi : n < (k+1)^19 := Nat.find_spec h
  have hk : 1 < k := by
    by_contra! hle
    have h₂ := Nat.pow_le_pow_left (show k+1 ≤ 2 by omega) 19
    norm_num at h₂
    omega
  refine ⟨k,hk,?_,hi⟩
  have hm : ¬ n < (k-1+1)^19 := Nat.find_min h (m := k-1) (show k-1 < k by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hm
  exact le_of_not_gt hm

lemma scale_bounds {k n : ℕ} (hk : 1 < k) (hn : k^19 ≤ n) :
    let z := (n/k).sqrt + 1
    k^9 ≤ z ∧ n ≤ (k*z)^2 := by
  intro z
  have hk0 : 0 < k := by omega
  have hlo : k^9 ≤ (n/k).sqrt := by
    rw [Nat.le_sqrt',Nat.le_div_iff_mul_le hk0]
    rw [show (k^9)^2 * k = k^19 by ring]
    exact hn
  have hhi : n < z^2 * k := (Nat.div_lt_iff_lt_mul hk0).mp (Nat.lt_succ_sqrt' (n/k))
  refine ⟨Nat.le.step hlo, hhi.le.trans ?_⟩
  rw [mul_pow, mul_comm (k^2)]
  exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)

lemma from_sieve {n k z : ℕ} (hk : 1 < k) (hz : k^9 ≤ z) (hn : n ≤ (k*z)^2)
    (R : Finset ℕ) (hr : ∀ a ∈ R, 2 ≤ a ∧ a+2 ≤ n ∧ z < a.minFac ∧ n-a ∈ R)
    (hex : R.Nonempty)
    (hd : ∀ p : ℕ, p.Prime → z < p → p ≤ k*z →
      (k*z) * (R.filter fun a => p ∣ a ∧ p^2 < a).card ≤ 4 * (k*z/p) * R.card) :
    ∃ a b : ℕ, IsFermiDiracPrime a ∧ IsFermiDiracPrime b ∧ n = a+b := by
  have hbad : 9 * (R.filter fun a => a.minFac^2 < a).card ≤ 4*R.card := by
    refine relative_bound hk hz R (fun p => R.filter fun a => p ∣ a ∧ p^2 < a) _ ?_ hd
    intro a ha
    obtain ⟨har,hlt⟩ := mem_filter.mp ha
    obtain ⟨h₂,hle,hlarge,_⟩ := hr a har
    have hmin : a.minFac ≤ k*z :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        (show a.minFac^2 ≤ (k*z)^2 by omega)
    exact ⟨a.minFac,Nat.minFac_prime (by omega),hlarge,hmin,
      mem_filter.mpr ⟨har,Nat.minFac_dvd _,hlt⟩⟩
  have hsize := surviving_pairs R (fun a ha => by
    obtain ⟨h,l,_,r⟩ := hr a ha
    exact ⟨h,l,r⟩) hbad
  have h0 := card_pos.mpr hex
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (R.filter (fun a => ¬ a.minFac^2 < a ∧
      ¬ (n-a).minFac^2 < n-a)).card by omega)
  obtain ⟨har,h₁,h₂⟩ := mem_filter.mp ha
  obtain ⟨hl,hu,_,_⟩ := hr a har
  exact ⟨a,n-a,good_of_square_bound hl h₁,good_of_square_bound (by omega) h₂,by omega⟩

/- Each prime removes at most two residue classes. The progression count controls the initial stages by induction with the Chinese remainder theorem. Later stages use the first hypothesis. -/
lemma least_criterion {p a : ℕ} (ha : 2 ≤ a) :
    p ≤ a.minFac ↔ ∀ r ∈ p.primesBelow, ¬ r ∣ a := by
  constructor
  · intro h r hr hd
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hr
    have := Nat.minFac_le_of_dvd hpr.two_le hd
    omega
  · intro h
    by_contra! hl
    exact h a.minFac (Nat.mem_primesBelow.mpr ⟨hl,Nat.minFac_prime (by omega)⟩)
      (Nat.minFac_dvd _)

lemma progression_count (N m r : ℕ) (hm : 0 < m) :
    |(((range N).filter fun a => a ≡ r [MOD m]).card : ℚ) - (N:ℚ)/m| ≤ 1 := by
  let A := (range N).filter fun a => a ≡ r [MOD m]
  have hl : N/m ≤ A.card := by
    rw [← card_range (N/m)]
    apply card_le_card_of_injOn (fun i => r%m + m*i)
    · intro i hi
      have hi' := mem_range.mp hi
      have ht : m*(i+1) ≤ N :=
        (Nat.mul_le_mul_left m hi').trans (Nat.mul_div_le N m)
      rw [mul_add,mul_one] at ht
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
      · have := Nat.mod_lt r hm
        change r%m + m*i < N
        omega
      · change (r%m + m*i)%m = r%m
        simp
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel h)
  have hu : A.card ≤ N/m + 1 := by
    rw [← card_range (N/m+1)]
    apply card_le_card_of_injOn (fun i => i/m)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj e
      have ei : i%m = r%m := (mem_filter.mp hi).2
      have ej : j%m = r%m := (mem_filter.mp hj).2
      change i/m = j/m at e
      have h := Nat.mod_add_div i m
      rw [e,ei,← ej,Nat.mod_add_div] at h
      exact h.symm
  have h₁ : N ≤ (A.card+1)*m := (Nat.lt_div_mul_add (a:=N) hm).le.trans
      (by rw [add_mul,one_mul]; gcongr)
  have h₂ : A.card*m ≤ N+m :=
    (Nat.mul_le_mul_right m hu).trans
      (by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)
  have hm' : 0 < (m:ℚ) := by exact_mod_cast hm
  change |(A.card:ℚ) - (N:ℚ)/m| ≤ 1
  rw [abs_le]
  constructor
  · rw [le_sub_comm,div_le_iff₀ hm', sub_neg_eq_add]
    exact_mod_cast h₁
  · rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hm',sub_mul,one_mul,sub_le_iff_le_add]
    exact_mod_cast h₂

lemma congruence_pair {m p : ℕ} (hc : m.Coprime p) (a r u : ℕ) :
    (a ≡ r [MOD m] ∧ a ≡ u [MOD p]) ↔
      a ≡ (Nat.chineseRemainder hc r u).val [MOD m*p] := by
  constructor
  · exact fun h => Nat.chineseRemainder_modEq_unique hc h.1 h.2
  · intro h
    obtain ⟨l,t⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr h
    exact ⟨l.trans (Nat.chineseRemainder hc r u).property.1,
      t.trans (Nat.chineseRemainder hc r u).property.2⟩

lemma sieve_split {m p : ℕ} (hc : m.Coprime p) (A : Finset ℕ) (r u : ℕ)
    (hu : ¬p ∣ u) :
    let B := A.filter fun a => ¬a ≡ 0 [MOD p] ∧ ¬a ≡ u [MOD p]
    ((A.filter fun a => a ≡ r [MOD m]).card : ℚ) =
      ((B.filter fun a => a ≡ r [MOD m]).card : ℚ) +
      ((A.filter fun a => a ≡ (Nat.chineseRemainder hc r 0).val [MOD m*p]).card : ℚ) +
      ((A.filter fun a => a ≡ (Nat.chineseRemainder hc r u).val [MOD m*p]).card : ℚ) := by
  intro B
  let D := A.filter fun a => a ≡ r [MOD m]
  let V := D.filter fun a => ¬a ≡ 0 [MOD p]
  have first (t : ℕ) : (D.filter fun a => a ≡ t [MOD p]) =
      A.filter (fun a => a ≡ (Nat.chineseRemainder hc r t).val [MOD m*p]) := by
    unfold D
    rw [filter_filter]
    exact filter_congr fun a _ => congruence_pair hc a r t
  have other : (V.filter fun a => a ≡ u [MOD p]) = D.filter fun a => a ≡ u [MOD p] := by
    unfold V
    rw [filter_filter]
    refine filter_congr fun a _ => ⟨And.right,fun h => ⟨?_,h⟩⟩
    exact fun h₀ => hu (Nat.modEq_zero_iff_dvd.mp (h.symm.trans h₀))
  have kept : (B.filter fun a => a ≡ r [MOD m]) = V.filter fun a => ¬a ≡ u [MOD p] := by
    unfold B V D
    simp only [filter_filter]
    apply filter_congr
    intro a _
    tauto
  have h₁ := card_filter_add_card_filter_not (s:=D) (fun a => a ≡ 0 [MOD p])
  have h₂ := card_filter_add_card_filter_not (s:=V) (fun a => a ≡ u [MOD p])
  rw [other] at h₂
  rw [kept,← first,← first]
  change (D.card:ℚ) = _
  change (D.filter fun a => a ≡ 0 [MOD p]).card + V.card = D.card at h₁
  exact_mod_cast (by omega :
    D.card = (V.filter fun a => ¬a ≡ u [MOD p]).card +
      (D.filter fun a => a ≡ 0 [MOD p]).card +
      (D.filter fun a => a ≡ u [MOD p]).card)

lemma sieve_discrepancy (N : ℕ) (u : ℕ → ℕ) (S : Finset ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ ¬p ∣ u p) (m r : ℕ) (hm : 0 < m)
    (hco : ∀ p ∈ S, m.Coprime p) :
    let A := (range N).filter fun a => ∀ p ∈ S, ¬a ≡ 0 [MOD p] ∧ ¬a ≡ u p [MOD p]
    |((A.filter fun a => a ≡ r [MOD m]).card : ℚ) -
      (N:ℚ)/m * (∏ p ∈ S, (1-2/(p:ℚ)))| ≤ 3^S.card := by
  induction S using Finset.induction_on generalizing m r with
  | empty => simpa using progression_count N m r hm
  | @insert p S hp ih =>
    have pr := (hs p (mem_insert_self _ _)).1
    have hu := (hs p (mem_insert_self _ _)).2
    have hmp := hco p (mem_insert_self _ _)
    have old (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have cop (q) (hq : q ∈ S) := hco q (mem_insert_of_mem hq)
    have cop' (q) (hq : q ∈ S) : (m*p).Coprime q := by
      exact (cop q hq).mul_left ((Nat.coprime_primes pr (old q hq).1).mpr (by
        intro e
        exact hp (e.symm ▸ hq)))
    let A := (range N).filter fun a => ∀ q ∈ S, ¬a ≡ 0 [MOD q] ∧ ¬a ≡ u q [MOD q]
    let B := A.filter fun a => ¬a ≡ 0 [MOD p] ∧ ¬a ≡ u p [MOD p]
    have ins : ((range N).filter fun a => ∀ q ∈ insert p S,
        ¬a ≡ 0 [MOD q] ∧ ¬a ≡ u q [MOD q]) = B := by
      unfold B A
      rw [filter_filter]
      apply filter_congr
      intro a _
      simp only [Finset.forall_mem_insert]
      exact and_comm
    dsimp only
    rw [ins,card_insert_of_notMem hp,prod_insert hp,pow_succ]
    have h₀ := abs_le.mp (ih old m r hm cop)
    have bound (a : ℕ) := abs_le.mp (ih old (m*p) (Nat.chineseRemainder hmp r a).val
      (Nat.mul_pos hm pr.pos) cop')
    let T : ℚ := ∏ q ∈ S, (1-2/(q:ℚ))
    have center : (N:ℚ)/m * ((1-2/(p:ℚ))*T) =
        (N:ℚ)/m*T - 2*((N:ℚ)/↑(m*p)*T) := by
      rw [Nat.cast_mul,div_mul_eq_div_div]
      ring
    rw [center]
    have h₁ := bound 0
    have h₂ := bound (u p)
    have h₃ := sieve_split hmp A r (u p) hu
    change ((A.filter fun a => a ≡ r [MOD m]).card:ℚ) = _ at h₃
    rw [abs_le]
    constructor <;> linarith only [h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2,h₃]

lemma odd_density (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime ∧ 3 ≤ p)
    (z : ℕ) (hz : 1 ≤ z) (hle : ∀ p ∈ S, p ≤ z) :
    (1:ℚ) ≤ (z:ℚ) * ∏ p ∈ S, (1-2/(p:ℚ)) := by
  induction S using Finset.induction_on_max generalizing z with
  | empty => simpa using (show (1:ℚ) ≤ z by exact_mod_cast hz)
  | insert p S hx ih =>
    have hp : p ∉ S := fun hp => lt_irrefl _ (hx p hp)
    obtain ⟨pr,h3⟩ := h p (mem_insert_self _ _)
    have hodd : p % 2 = 1 := pr.eq_two_or_odd.resolve_left (by omega)
    have old (q : ℕ) (hq : q ∈ S) := h q (mem_insert_of_mem hq)
    have small (q : ℕ) (hq : q ∈ S) : q ≤ p-2 := by
      obtain ⟨qr,ql⟩ := old q hq
      have := qr.eq_two_or_odd
      have := hx q hq
      omega
    let D := ∏ q ∈ S, (1-2/(q:ℚ))
    have lower : 1 ≤ ((p-2:ℕ):ℚ)*D := ih old (p-2) (by omega) small
    have hn : (p:ℚ) ≠ 0 := by exact_mod_cast pr.ne_zero
    have he : ((p-2:ℕ):ℚ)*D = (p:ℚ)*((1-2/(p:ℚ))*D) := by
      rw [Nat.cast_sub (by omega : 2 ≤ p),Nat.cast_ofNat]
      field_simp
    rw [he] at lower
    have pos : 0 ≤ (1-2/(p:ℚ))*D := by
      by_contra! hn'
      have ht := mul_nonpos_of_nonneg_of_nonpos (by positivity : (0:ℚ) ≤ p) hn'.le
      linarith
    rw [prod_insert hp]
    exact lower.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hle p (mem_insert_self _ _)) pos)

lemma many_odd {n z : ℕ} (hz : 1 ≤ z) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (hle : ∀ p ∈ S, p ≤ z)
    (u : ℕ → ℕ) (hu : ∀ p ∈ S, ¬p ∣ u p)
    (hb : 2*z*(3^S.card+2) < n) :
    let A := (range (n+1)).filter fun a => ∀ p ∈ S, ¬a ≡ 0 [MOD p] ∧ ¬a ≡ u p [MOD p]
    2 < (A.filter fun a => a ≡ 1 [MOD 2]).card := by
  intro A
  have cop (p : ℕ) (h : p ∈ S) : Nat.Coprime 2 p :=
    (Nat.coprime_primes Nat.prime_two (hp p h).1).mpr (by have := (hp p h).2; omega)
  have h := (abs_le.mp (sieve_discrepancy (n+1) u S
    (fun p h => ⟨(hp p h).1,hu p h⟩) 2 1 (by decide) cop)).1
  let D := ∏ p ∈ S, (1-2/(p:ℚ))
  have hl : 1 ≤ (z:ℚ)*D := odd_density S hp z hz hle
  have hz' : (0:ℚ) < z := by exact_mod_cast hz
  have hn' : (0:ℚ) < (n:ℚ)+1 := by positivity
  have hbn : 2*(z:ℚ)*(3^S.card+2) < n := by exact_mod_cast hb
  have hbig : (3:ℚ)^S.card+2 < ((n:ℚ)+1)/2 * D := by
    apply lt_of_mul_lt_mul_left _ hz'.le
    have key := mul_le_mul_of_nonneg_left hl hn'.le
    linarith only [key,hbn]
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] at h
  change -(3:ℚ)^S.card ≤ ((A.filter fun a => a ≡ 1 [MOD 2]).card:ℚ) -
      ((n:ℚ)+1)/2 * D at h
  exact_mod_cast (show (2:ℚ) < ((A.filter fun a => a ≡ 1 [MOD 2]).card:ℚ) by
    linarith only [h,hbig])

lemma period_free {n z : ℕ} (he : Even n) (hz : 1 ≤ z)
    (hl : 2*z*(3^((z+1).primesBelow.erase 2).card+2) < n) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a+b=n ∧ z < a.minFac ∧ z < b.minFac := by
  let S := (z+1).primesBelow.erase 2
  let u : ℕ → ℕ := fun p => if p ∣ n then 1 else n
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 3 ≤ p ∧ p ≤ z := by
    obtain ⟨hne,hpp⟩ := mem_erase.mp hp
    obtain ⟨hlt,hpr⟩ := Nat.mem_primesBelow.mp hpp
    have := hpr.two_le
    exact ⟨hpr,by omega,by omega⟩
  have hu (p : ℕ) (hp : p ∈ S) : ¬p ∣ u p := by
    dsimp only [u]
    split
    · exact (hS p hp).1.not_dvd_one
    · assumption
  let A := (range (n+1)).filter fun a => ∀ p ∈ S, ¬a ≡ 0 [MOD p] ∧ ¬a ≡ u p [MOD p]
  let V := A.filter fun a => a ≡ 1 [MOD 2]
  have hv : 2 < V.card := many_odd hz S (fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩)
    (fun p hp => (hS p hp).2.2) u hu hl
  have hsub : ¬ V ⊆ ({1,n-1} : Finset ℕ) := by
    intro h
    have t := (card_le_card h).trans (card_insert_le _ _)
    rw [card_singleton] at t
    omega
  obtain ⟨a,ha,ha'⟩ := not_subset.mp hsub
  have ends : a ≠ 1 ∧ a ≠ n-1 := by simpa using ha'
  obtain ⟨hA,hodd⟩ := mem_filter.mp ha
  obtain ⟨hi,hpass⟩ := mem_filter.mp hA
  have hn := Nat.even_iff.mp he
  have hi' := mem_range.mp hi
  change a%2=1%2 at hodd
  have h₁ : 2 ≤ a := by omega
  have h₂ : 2 ≤ n-a := by omega
  refine ⟨a,n-a,h₁,h₂,by omega,?_,?_⟩
  · apply (least_criterion (p:=z+1) h₁).mpr
    intro p hp
    by_cases ht : p=2
    · subst p; omega
    exact fun hd => (hpass p (mem_erase.mpr ⟨ht,hp⟩)).1 (Nat.modEq_zero_iff_dvd.mpr hd)
  · apply (least_criterion (p:=z+1) h₂).mpr
    intro p hp hd
    by_cases ht : p=2
    · subst p; omega
    have ht' := hpass p (mem_erase.mpr ⟨ht,hp⟩)
    have hc : a ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega : a ≤ n)).mpr hd
    by_cases dp : p ∣ n
    · exact ht'.1 (hc.trans (Nat.modEq_zero_iff_dvd.mpr dp))
    · exact ht'.2 (by simpa [u,dp] using hc)
lemma pass_next {p a : ℕ} (h : p ≤ a.minFac) (ha : ¬p ∣ a) :
    p < a.minFac := by
  exact lt_of_le_of_ne h (fun he => ha (he.symm ▸ Nat.minFac_dvd a))

lemma short_interval {n p : ℕ}
    (old : ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a+b=n ∧ p ≤ a.minFac ∧ p ≤ b.minFac)
    (h : let R := (Icc 2 (n-2)).filter fun a => p ≤ a.minFac ∧ p ≤ (n-a).minFac
         3 * (R.filter fun a => p ∣ a).card ≤ R.card) :
    ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a+b=n ∧ p < a.minFac ∧ p < b.minFac := by
  let R := (Icc 2 (n-2)).filter fun a => p ≤ a.minFac ∧ p ≤ (n-a).minFac
  let D := R.filter fun a => p ∣ a
  change 3*D.card ≤ R.card at h
  have he : R.Nonempty := by
    obtain ⟨a,b,h₁,h₂,h₃,h₄,h₅⟩ := old
    exact ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,by omega⟩,h₄,by rwa [show n-a=b by omega]⟩⟩
  by_contra hno
  have cover : R ⊆ D ∪ D.image (n - ·) := by
    intro a ha
    obtain ⟨had,hl,hr⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp had
    have han : n-(n-a)=a := by omega
    by_cases hd : p ∣ a
    · exact mem_union_left _ (mem_filter.mpr ⟨ha,hd⟩)
    by_cases hd' : p ∣ n-a
    · have hr' : n-a ∈ R := mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hr,by rwa [han]⟩
      exact mem_union_right _ (mem_image.mpr ⟨n-a,mem_filter.mpr ⟨hr',hd'⟩,han⟩)
    exact (hno ⟨a,n-a,lo,by omega,by omega,pass_next hl hd,pass_next hr hd'⟩).elim
  have h₁ := (card_le_card cover).trans (card_union_le _ _)
  have h₂ : (D.image (n - ·)).card ≤ D.card := card_image_le
  have h₃ := card_pos.mpr he
  omega

lemma sifted_nonempty {n z : ℕ} (he : Even n) (hn : 6 ≤ n) (hz : 2 ≤ z)
    (localBound : ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ z →
      n ≤ 2*p*(3^((p+1).primesBelow.erase 2).card+2) →
      let R := (Icc 2 (n-2)).filter fun a => p ≤ a.minFac ∧ p ≤ (n-a).minFac
      3 * (R.filter fun a => p ∣ a).card ≤ R.card) :
    ((Icc 2 (n-2)).filter fun a => z < a.minFac ∧ z < (n-a).minFac).Nonempty := by
  have base : 3 ≤ (n-3).minFac := by
    have h₁ := (Nat.minFac_prime (by omega : n-3 ≠ 1)).two_le
    have h₂ := Nat.minFac_dvd (n-3)
    have h₃ := Nat.even_iff.mp he
    by_contra! hf
    rw [show (n-3).minFac=2 by omega] at h₂
    omega
  have go : ∀ p : ℕ, 3 ≤ p → p ≤ z+1 →
      ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ a+b=n ∧ p ≤ a.minFac ∧ p ≤ b.minFac := by
    intro p h3
    induction p, h3 using Nat.le_induction with
    | base =>
      intro _
      exact ⟨3,n-3,by decide,by omega,by omega,by rw [Nat.prime_three.minFac_eq],base⟩
    | succ p h3 ih =>
      intro hi
      have old := ih (by omega)
      by_cases hp : p.Prime
      · by_cases hroom : 2*p*(3^((p+1).primesBelow.erase 2).card+2) < n
        · exact period_free he (by omega) hroom
        · exact short_interval old (localBound p hp h3 (by omega) (by omega))
      · obtain ⟨a,b,h₁,h₂,h₃,ha,hb⟩ := old
        have ea : p ≠ a.minFac := fun e => hp (e.symm ▸ Nat.minFac_prime (by omega : a ≠ 1))
        have eb : p ≠ b.minFac := fun e => hp (e.symm ▸ Nat.minFac_prime (by omega : b ≠ 1))
        exact ⟨a,b,h₁,h₂,h₃,by omega,by omega⟩
  obtain ⟨a,b,ha,hb,e,hl,hr⟩ := go (z+1) (by omega) le_rfl
  exact ⟨a,mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hl,by rw [show n-a=b by omega]; exact hr⟩⟩

/- Since n ≤ kz² and k ≤ z, dividing an exceptional candidate by p > z leaves a prime. Its partner is at least z+1. -/
lemma late_factor {z k n a p : ℕ}
    (hz : 2 ≤ z) (hk : k ≤ z) (hn : n ≤ k*z^2) (hp : z < p)
    (hu : a+2 ≤ n)
    (hl : z < a.minFac) (hr : z < (n-a).minFac)
    (hd : p ∣ a) (hs : p^2 < a) :
    ∃ q : ℕ, p < q ∧ q ≤ (n-z-1)/p ∧ q.Prime ∧ z < (n-p*q).minFac ∧ p*q=a := by
  obtain ⟨q,hq⟩ := hd
  have hp0 : 0 < p := by omega
  have hqp : p < q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=p)
    rwa [← hq,← sq]
  have hm := Nat.minFac_le_of_dvd (show 2 ≤ n-a by omega) (dvd_refl (n-a))
  have hqlo : z < q.minFac :=
    lt_of_lt_of_le hl (Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : q ≠ 1)).two_le
      ((Nat.minFac_dvd _).trans (by rw [hq]; exact dvd_mul_left q p)))
  have hqhi : q ≤ z^2 := by
    apply Nat.le_of_mul_le_mul_left _ hp0
    rw [← hq]
    exact le_trans (by omega : a ≤ n) (hn.trans (Nat.mul_le_mul_right _ (by omega)))
  have prime : q.Prime := by
    by_contra h
    have hi := Nat.minFac_sq_le_self (by omega : 0 < q) h
    have := Nat.pow_lt_pow_left hqlo (by decide : 2 ≠ 0)
    omega
  refine ⟨q,hqp,(Nat.le_div_iff_mul_le hp0).mpr ?_,prime,by rwa [← hq],hq.symm⟩
  rw [mul_comm,← hq]
  omega

lemma late_count {z k n p : ℕ}
    (hz : 2 ≤ z) (hk : k ≤ z) (hn : n ≤ k*z^2) (hp : z < p)
    (R : Finset ℕ)
    (hr : ∀ a ∈ R, a+2 ≤ n ∧ z < a.minFac ∧ z < (n-a).minFac) :
    (R.filter fun a => p ∣ a ∧ p^2 < a).card ≤
      ((Ioc p ((n-z-1)/p)).filter fun q => q.Prime ∧ z < (n-p*q).minFac).card := by
  let Q := (Ioc p ((n-z-1)/p)).filter fun q => q.Prime ∧ z < (n-p*q).minFac
  have sub : (R.filter fun a => p ∣ a ∧ p^2 < a) ⊆ Q.image (p * ·) := by
    intro a ha
    obtain ⟨har,hd,hs⟩ := mem_filter.mp ha
    obtain ⟨hu,hl,hb⟩ := hr a har
    obtain ⟨q,hpq,hqn,pr,hq,e⟩ := late_factor hz hk hn hp hu hl hb hd hs
    exact mem_image.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpq,hqn⟩,pr,hq⟩,e⟩
  exact (card_le_card sub).trans card_image_le

lemma late_load {z k n p : ℕ} (hz : 2 ≤ z) (hk : k ≤ z) (hn : n ≤ k*z^2)
    (pr : p.Prime) (hp : z < p)
    (R : Finset ℕ)
    (hr : ∀ a ∈ R, a+2 ≤ n ∧ z < a.minFac ∧ z < (n-a).minFac)
    (hd : p*(p+2)+z < n →
      (k*z) * ((Ioc p ((n-z-1)/p)).filter fun q =>
        q.Prime ∧ z < (n-p*q).minFac).card ≤ 4*(k*z/p)*R.card) :
    (k*z) * (R.filter fun a => p ∣ a ∧ p^2 < a).card ≤ 4*(k*z/p)*R.card := by
  apply (Nat.mul_le_mul_left _ (late_count hz hk hn hp R hr)).trans
  by_cases h : p*(p+2)+z < n
  · exact hd h
  have hnone : ((Ioc p ((n-z-1)/p)).filter fun q =>
      q.Prime ∧ z < (n-p*q).minFac) = ∅ := by
    apply filter_false_of_mem
    intro q hq hg
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hq
    have u := (Nat.le_div_iff_mul_le pr.pos).mp hu
    have gap : p+2 ≤ q := by
      have ha := pr.eq_two_or_odd
      have hb := hg.1.eq_two_or_odd
      omega
    have lo := Nat.mul_le_mul_right p gap
    rw [mul_comm (p+2)] at lo
    have h0 := Nat.mul_pos pr.pos (show 0 < p+2 by omega)
    omega
  rw [hnone,card_empty,mul_zero]
  exact Nat.zero_le _

namespace Window

/- The kernel certificate below adapts FDTable from the first root reduction.
We use 64 windows and test potential first summands below 1094. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a241927.R1.lean#L14-L232 (via LTS Wiki)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem certify :
  let marks : ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (fun _ => 1)
      (fun l v d => v d ||| (v d <<< (2^l*d)))
  let width (d : ℕ) : ℕ :=
    if d < 4 then 19 else
    if d < 8 then 18 else
    if d < 16 then 17 else
    if d < 32 then 16 else
    if d < 64 then 15 else
    if d < 128 then 14 else
    if d < 256 then 13 else
    if d < 512 then 12 else
    if d < 1024 then 11 else
    if d < 2048 then 10 else
    9

  let first (z d : ℕ) :=
    if z=0 then 2*d else (d-1) - (z-1)%d

  let strike (z d : ℕ) : ℕ :=
    if d^2 < z+1004096 ∧ (d ≤ 101 ∨ d.gcd (Nat.factorial 101) = 1) then
      marks (width d) d <<< first z d
    else 0

  let composite (z : ℕ) : ℕ → ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ → ℕ) (strike z)
      (fun r v i => v i ||| v (i+2^r))

  let primes (z r : ℕ) :=
    let bad := (if z=0 then 3 else 0) ||| composite z r 2
    (2^1004096-1) ^^^ (bad % 2^1004096)

  let sums (p v : ℕ) : ℕ → ℕ :=
    Nat.rec (motive:=fun _ => ℕ) 0 (fun i w => w ||| (if p.testBit i then v <<< i else 0))

  let odds := marks 19 2 <<< 1
  let start (b : ℕ) := if b=0 then 4 else 4096
  let tableVal (b : ℕ) :=
    let z := 1000000*b
    ((2^(start b)-1) ||| odds ||| sums (primes 0 7) (primes z 13) 1094) % 2^1004096

  ∀ b : ℕ, tableVal b = 2^1004096-1 → b < 64 →
    ∀ i : ℕ, i%2=0 → (if b=0 then 4 else 4096) ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
  intro marks width first strike composite primes sums odds start tableVal
  have marks_next (l d : ℕ) : marks (l+1) d = marks l d ||| (marks l d <<< (2^l*d)) := rfl
  have composite_next (z r i : ℕ) :
      composite z (r+1) i = composite z r i ||| composite z r (i+2^r) := rfl
  have sums_next (p v m : ℕ) :
      sums p v (m+1) = sums p v m ||| (if p.testBit m then v <<< m else 0) := rfl

  have marked (l d j : ℕ) (hj : j < 2^l) : (marks l d).testBit (j*d) := by
    induction l generalizing j with
    | zero =>
      have : j=0 := by omega
      subst j
      simp [marks]
    | succ l ih =>
      simp only [marks_next,Nat.testBit_or,Bool.or_eq_true]
      by_cases h : j < 2^l
      · exact Or.inl (ih j h)
      right
      rw [pow_succ] at hj
      have aa := ih (j-2^l) (by omega)
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨Nat.mul_le_mul_right d (by omega),by simpa only [Nat.sub_mul] using aa⟩

  have multiples (l d j : ℕ) (h : (marks l d).testBit j) : d ∣ j := by
    induction l generalizing j with
    | zero =>
      change (2^0 : ℕ).testBit j = true at h
      rw [Nat.testBit_two_pow] at h
      simp at h
      subst j
      exact dvd_zero _
    | succ l ih =>
      rw [marks_next,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · exact ih j h
      simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
      have t := Nat.dvd_add (ih _ h.2) (dvd_mul_left d (2^l))
      rwa [Nat.sub_add_cancel h.1] at t

  have hits (z r i d n : ℕ) (lo : i ≤ d) (hi : d < i+2^r)
      (hit : (strike z d).testBit n) : (composite z r i).testBit n := by
    induction r generalizing i with
    | zero =>
      have : d=i := by omega
      subst d
      exact hit
    | succ r ih =>
      rw [composite_next,Nat.testBit_or,Bool.or_eq_true,pow_succ] at *
      by_cases h : d < i+2^r
      · exact Or.inl (ih i lo h)
      · exact Or.inr (ih (i+2^r) (by omega) (by omega))

  have size (d : ℕ) (lo : 2 ≤ d) : 1004096 ≤ 2^(width d)*d := by
    unfold width
    split_ifs <;> norm_num <;> omega

  have residue (z d n : ℕ) (hd : 2 ≤ d) (dvd : d ∣ z+n) (hh : d < z+n) :
      ∃ j, n = first z d + j*d := by
    obtain ⟨k,hk⟩ := dvd
    by_cases e : z=0
    · subst z
      have h : 2 ≤ k := by
        by_contra! a
        have f := Nat.mul_le_mul_left d (show k ≤ 1 by omega)
        omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      refine ⟨j,?_⟩
      simp only [first,if_true]
      rw [mul_add,mul_comm d 2,mul_comm d j] at hk
      omega
    have h : (z-1)/d+1 ≤ k := by
      have := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr
        (show z-1 < k*d by rw [mul_comm k,← hk];omega)
      omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨j,?_⟩
    unfold first
    rw [if_neg e]
    rw [mul_add,mul_add,mul_one,mul_comm d j] at hk
    have t := Nat.mod_add_div (z-1) d
    have u := Nat.mod_lt (z-1) (by omega : 0<d)
    omega

  have coprime_fact {d m : ℕ} (hp : d.Prime) (hm : m < d) :
      d.gcd m.factorial = 1 := by
    apply hp.coprime_iff_not_dvd.mpr
    induction m with
    | zero => simpa using hp.ne_one
    | succ m ih =>
      rw [Nat.factorial_succ]
      intro hd
      rcases hp.dvd_mul.mp hd with hd|hd
      · have := Nat.le_of_dvd (by omega) hd
        omega
      · exact ih (by omega) hd

  have survives (z r i : ℕ) (hi : i < 1004096)
      (hz : z=0 ∨ 2 ≤ z) (range' : z+i < (2^r+2)^2)
      (ok : (primes z r).testBit i) : (z+i).Prime := by
    have no : ¬ ((if z=0 then 3 else 0) ||| composite z r 2).testBit i := by
      intro h
      have conflict (w a j : ℕ) (hj : j < w) (ha : a.testBit j)
          (valid : ((2^w-1) ^^^ (a % 2^w)).testBit j) : False := by
        rw [Nat.testBit_xor, Nat.testBit_mod_two_pow] at valid
        simp [hj,ha] at valid
      exact conflict 1004096 _ i hi h ok
    rw [Nat.testBit_or,Bool.or_eq_true,not_or] at no
    have hl : 2 ≤ z+i := by
      rcases hz with h|h
      · rw [if_pos h] at no
        by_contra! hu
        have t : i=0 ∨ i=1 := by omega
        rcases t with rfl|rfl <;> exact no.1 (by decide)
      · omega
    by_contra hn
    let d := (z+i).minFac
    have hp : d.Prime := Nat.minFac_prime (by omega)
    have hd := hp.two_le
    have sq : d^2 ≤ z+i := Nat.minFac_sq_le_self (by omega) hn
    have hd' : d < 2+2^r := by
      generalize 2^r=t at range' ⊢
      nlinarith only [sq,range']
    have sm : d < z+i := by nlinarith only [hd,sq]
    obtain ⟨j,hj⟩ := residue z d i hd (Nat.minFac_dvd _) sm
    have fj : j < 2^(width d) := by
      by_contra! hh
      have a := (size d hd).trans (Nat.mul_le_mul_right d hh)
      omega
    have pass : d^2 < z+1004096 ∧ (d ≤ 101 ∨ d.gcd (Nat.factorial 101) = 1) := by
      refine ⟨by omega,?_⟩
      by_cases h : d ≤ 101
      · exact .inl h
      · exact .inr (coprime_fact hp (by omega))
    apply no.2
    apply hits z r 2 d i hd hd'
    unfold strike
    rw [if_pos pass, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by omega,by rw [show i - first z d = j*d by omega];exact marked _ _ _ fj⟩

  have sum_decode (p v m i : ℕ) (h : (sums p v m).testBit i) :
      ∃ j k, j < m ∧ p.testBit j ∧ v.testBit k ∧ j+k=i := by
    induction m with
    | zero => simp [sums] at h
    | succ m ih =>
      rw [sums_next,Nat.testBit_or,Bool.or_eq_true] at h
      rcases h with h|h
      · obtain ⟨j,k,a,b,c,d⟩ := ih h
        exact ⟨j,k,by omega,b,c,d⟩
      by_cases hp : p.testBit m = true
      · simp only [if_pos hp,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
        exact ⟨m,i-m,by omega,hp,h.2,by omega⟩
      · simp [hp] at h

  have recover (b i : ℕ) (ev : i%2=0) (lo : start b ≤ i)
      (hi : i < 1004096) (hb : b < 64) (h : tableVal b = 2^1004096-1) :
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
    have odd' : odds.testBit i = false := by
      by_contra! h
      have h' : odds.testBit i = true := by simpa using h
      simp only [odds,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h'
      have two := multiples 19 2 (i-1) h'.2
      omega
    have hh := congrArg (fun k : ℕ => k.testBit i) h
    have hs : (sums (primes 0 7) (primes (1000000*b) 13) 1094).testBit i := by
      have extract (w m o v : ℕ) (hw : i < w) (hm : m ≤ i) (ho : o.testBit i = false)
          (hit : (((2^m-1) ||| o ||| v) % 2^w).testBit i = (2^w-1).testBit i) :
          v.testBit i := by
        simpa [Nat.testBit_or,Nat.testBit_mod_two_pow,ho,hw,show ¬ i < m by omega] using hit
      exact extract 1004096 (start b) odds _ hi lo odd' hh
    obtain ⟨j,k,hj,hp,hq,he⟩ := sum_decode (primes 0 7) (primes (1000000*b) 13) 1094 i hs
    have h1 := survives 0 7 j (by omega) (.inl rfl) (by omega) hp
    have h2 := survives (1000000*b) 13 k (by omega) (by omega) (by omega) hq
    exact ⟨j,1000000*b+k,by simpa using h1,h2,by omega⟩

  intro b h hb i ev lo hi
  exact recover b i ev lo hi hb h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a241927.R1.lean#L234-L238 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a241927.R1.lean#L282-L294 (via LTS Wiki)
set_option maxHeartbeats 99000000 in
set_option maxRecDepth 16384 in
theorem pages (b : ℕ) (h : b < 64) :
    ∀ i : ℕ, i%2=0 → (if b=0 then 4 else 4096) ≤ i → i < 1004096 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 1000000*b+i = p+q := by
  interval_cases b
  · exact certify 0 (by decide +kernel) (by decide)
  · exact certify 1 (by decide +kernel) (by decide)
  · exact certify 2 (by decide +kernel) (by decide)
  · exact certify 3 (by decide +kernel) (by decide)
  · exact certify 4 (by decide +kernel) (by decide)
  · exact certify 5 (by decide +kernel) (by decide)
  · exact certify 6 (by decide +kernel) (by decide)
  · exact certify 7 (by decide +kernel) (by decide)
  · exact certify 8 (by decide +kernel) (by decide)
  · exact certify 9 (by decide +kernel) (by decide)
  · exact certify 10 (by decide +kernel) (by decide)
  · exact certify 11 (by decide +kernel) (by decide)
  · exact certify 12 (by decide +kernel) (by decide)
  · exact certify 13 (by decide +kernel) (by decide)
  · exact certify 14 (by decide +kernel) (by decide)
  · exact certify 15 (by decide +kernel) (by decide)
  · exact certify 16 (by decide +kernel) (by decide)
  · exact certify 17 (by decide +kernel) (by decide)
  · exact certify 18 (by decide +kernel) (by decide)
  · exact certify 19 (by decide +kernel) (by decide)
  · exact certify 20 (by decide +kernel) (by decide)
  · exact certify 21 (by decide +kernel) (by decide)
  · exact certify 22 (by decide +kernel) (by decide)
  · exact certify 23 (by decide +kernel) (by decide)
  · exact certify 24 (by decide +kernel) (by decide)
  · exact certify 25 (by decide +kernel) (by decide)
  · exact certify 26 (by decide +kernel) (by decide)
  · exact certify 27 (by decide +kernel) (by decide)
  · exact certify 28 (by decide +kernel) (by decide)
  · exact certify 29 (by decide +kernel) (by decide)
  · exact certify 30 (by decide +kernel) (by decide)
  · exact certify 31 (by decide +kernel) (by decide)
  · exact certify 32 (by decide +kernel) (by decide)
  · exact certify 33 (by decide +kernel) (by decide)
  · exact certify 34 (by decide +kernel) (by decide)
  · exact certify 35 (by decide +kernel) (by decide)
  · exact certify 36 (by decide +kernel) (by decide)
  · exact certify 37 (by decide +kernel) (by decide)
  · exact certify 38 (by decide +kernel) (by decide)
  · exact certify 39 (by decide +kernel) (by decide)
  · exact certify 40 (by decide +kernel) (by decide)
  · exact certify 41 (by decide +kernel) (by decide)
  · exact certify 42 (by decide +kernel) (by decide)
  · exact certify 43 (by decide +kernel) (by decide)
  · exact certify 44 (by decide +kernel) (by decide)
  · exact certify 45 (by decide +kernel) (by decide)
  · exact certify 46 (by decide +kernel) (by decide)
  · exact certify 47 (by decide +kernel) (by decide)
  · exact certify 48 (by decide +kernel) (by decide)
  · exact certify 49 (by decide +kernel) (by decide)
  · exact certify 50 (by decide +kernel) (by decide)
  · exact certify 51 (by decide +kernel) (by decide)
  · exact certify 52 (by decide +kernel) (by decide)
  · exact certify 53 (by decide +kernel) (by decide)
  · exact certify 54 (by decide +kernel) (by decide)
  · exact certify 55 (by decide +kernel) (by decide)
  · exact certify 56 (by decide +kernel) (by decide)
  · exact certify 57 (by decide +kernel) (by decide)
  · exact certify 58 (by decide +kernel) (by decide)
  · exact certify 59 (by decide +kernel) (by decide)
  · exact certify 60 (by decide +kernel) (by decide)
  · exact certify 61 (by decide +kernel) (by decide)
  · exact certify 62 (by decide +kernel) (by decide)
  · exact certify 63 (by decide +kernel) (by decide)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58aa3183f0ab27a990588ea2e27ab422d16dd66b/reductions/oeis-a241927.R1.lean#L296-L308 (via LTS Wiki)
theorem through (n : ℕ)
    (he : Even n) (lo : 4 ≤ n) (hi : n < 64004096) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p+q := by
  obtain ⟨m,hm⟩ := he
  let b := (n-4096)/1000000
  let i := n-1000000*b
  have hb : b < 64 := by dsimp [b];omega
  have eq : n=1000000*b+i := by dsimp [i,b];omega
  have lower : (if b=0 then 4 else 4096) ≤ i := by
    split <;> dsimp [i,b] at * <;> omega
  have top : i < 1004096 := by dsimp [i,b];omega
  rw [eq]
  exact pages b hb i (by omega) lower top

end Window

theorem main : H1 → H2 → OMA.R_oeis_a241927_R3.H2 := by
  intro localBound multipleBound n he hn outside
  by_cases small : n < 64004096
  · obtain ⟨p,q,hp,hq,h⟩ := Window.through n he hn small
    exact ⟨p,q,⟨p,0,hp,by simp⟩,⟨q,0,hq,by simp⟩,h⟩
  have large : 64004096 ≤ n := le_of_not_gt small
  obtain ⟨k,hk,hlo,hhi⟩ := choose_scale large
  let z := (n/k).sqrt + 1
  obtain ⟨hz,hs⟩ := scale_bounds hk hlo
  have hz2 : 2 ≤ z := le_trans hk ((Nat.le_self_pow (by decide : 9 ≠ 0) k).trans hz)
  let R := (Icc 2 (n-2)).filter fun a => z < a.minFac ∧ z < (n-a).minFac
  have hex : R.Nonempty :=
    sifted_nonempty he (by omega) hz2 (localBound n k he large outside hlo hhi)
  have hspec (a : ℕ) (ha : a ∈ R) :
      2 ≤ a ∧ a+2 ≤ n ∧ z < a.minFac ∧ z < (n-a).minFac := by
    obtain ⟨had,hl,hr⟩ := mem_filter.mp ha
    obtain ⟨lo,hi⟩ := mem_Icc.mp had
    exact ⟨lo,by omega,hl,hr⟩
  refine from_sieve hk hz hs R ?_ hex ?_
  · intro a ha
    obtain ⟨lo,hi,hl,hr⟩ := hspec a ha
    exact ⟨lo,hi,hl,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hr,by rwa [Nat.sub_sub_self (by omega : a ≤ n)]⟩⟩
  · intro p hp hl _
    have hnz : n ≤ k*z^2 := by
      rw [mul_comm k]
      exact ((Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mp (Nat.lt_succ_sqrt' (n/k))).le
    exact late_load hz2 ((Nat.le_self_pow (by decide : 9 ≠ 0) k).trans hz) hnz hp hl
      R (fun a ha => (hspec a ha).2) (multipleBound n k he large outside hlo hhi p hp hl)

end OMA.R_oeis_a241927_R3_H2_R1
