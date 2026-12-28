import OMAReductions.R_oeis_a342100_R2

-- Step oeis-a342100.R2.H4
-- Credit: @YaYaYaYaDenia
/-
An explicit margin for the abundant-number density from 10^12 onwards.

R1 already settled the record conjecture. Here we specialize its
prime-valuation tree to a different lower cutoff, retaining only the
unbounded branch. Re-evaluating its nine leaves with L = 10^12 and H = 0
gives an upper numerator of 249198700703 with denominator 10^12.
We keep the numerical bound through the conversion to rationals, then
separate it from the density at 7254 by more than 0.0003188.

The declarations below reuse the sieve, moment estimates, tree verifier,
unbounded tree code and first two prefix scans of vavo's proof in #297771.
The tree costs are recomputed and checked by the kernel for this cut.
The definitions of rho and IsAbundant come from the imported statement.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d934a16f02b2b3b383a2f7cf30911973b048cdb/proofs/oeis-a342100.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/297771
-- Credit: @vavo
-- Prefix and tail bounds from https://github.com/lefttosolve2/open-math-agents/pull/295265
-- Adapted from https://github.com/lefttosolve2/open-math-agents/pull/276157
-- Credit: @MMexicann

namespace OMA.A342100

def Rough (p m : ℕ) : Prop := ∀ q ∈ m.primeFactors, p ≤ q

instance roughDec (p : ℕ) : DecidablePred (Rough p) := by
  intro m
  unfold Rough
  infer_instance

def eligible (p : ℕ) (δ : ℚ) (m : ℕ) : Prop :=
  Rough p m ∧ δ ≤ ∑ q ∈ m.primeFactors, (1:ℚ)/q

instance eligibleDec (p : ℕ) (δ : ℚ) : DecidablePred (eligible p δ) := by
  intro m
  unfold eligible
  infer_instance

/-- Removing one prime factor costs at most its reciprocal. If the
factor occurs more than once, it is still counted after division. -/
theorem eligible_div {p q m : ℕ} {δ : ℚ} (hp : 2 ≤ p)
    (hel : eligible p δ m) (hq : q ∈ m.primeFactors) :
    1 ≤ m / q ∧ eligible p (δ - 1/(p:ℚ)) (m / q) := by
  obtain ⟨pq, hdiv, hm⟩ := Nat.mem_primeFactors.mp hq
  have heq : q * (m / q) = m := Nat.mul_div_cancel' hdiv
  have hn : m / q ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at heq
    exact hm heq.symm
  have he : m.primeFactors.erase q ⊆ (m / q).primeFactors := by
    intro r hr
    obtain ⟨hne,hr⟩ := Finset.mem_erase.mp hr
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hr
    refine Nat.mem_primeFactors.mpr ⟨pr, ?_, hn⟩
    rw [← heq] at hd
    exact (pr.dvd_mul.mp hd).resolve_left (fun h => hne ((Nat.prime_dvd_prime_iff_eq pr pq).mp h))
  have hnon := Nat.primeFactors_mono (show m / q ∣ m from ⟨q,by rw [mul_comm, heq]⟩) hm
  refine ⟨Nat.one_le_iff_ne_zero.mpr hn, fun r hr => hel.1 r (hnon hr), ?_⟩
  have hsum : (∑ r ∈ m.primeFactors.erase q, (1:ℚ)/r) ≤
      ∑ r ∈ (m/q).primeFactors, (1:ℚ)/r :=
    Finset.sum_le_sum_of_subset_of_nonneg he (fun r _ _ => by positivity)
  have hc : (1:ℚ)/q ≤ 1/(p:ℚ) :=
    one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hel.1 q hq)
  have hh := hel.2
  rw [← Finset.add_sum_erase _ _ hq] at hh
  linarith

private theorem threshold_shift {k p : ℕ} {δ : ℚ}
    (hδ : ∀ j < k + 1, (j:ℚ)/p < δ) :
    ∀ j < k, (j:ℚ)/p < δ - 1/(p:ℚ) := by
  intro j hj
  have h := hδ (j+1) (by omega)
  rw [Nat.cast_add, Nat.cast_one, add_div] at h
  exact lt_sub_iff_add_lt.mpr h

theorem vanish (p m k : ℕ) (δ : ℚ) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (hel : eligible p δ m) (hδ : ∀ j < k, (j:ℚ)/p < δ) : p^k ≤ m := by
  induction k generalizing m δ with
  | zero => simpa using hm
  | succ k ih =>
    have hpos : 0 < δ := by simpa using hδ 0 (by omega)
    have hne : m.primeFactors.Nonempty := by
      by_contra hb
      have hh := hel.2
      rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.sum_empty] at hh
      exact (not_le_of_gt hpos) hh
    obtain ⟨q,hq⟩ := hne
    obtain ⟨hmq, he⟩ := eligible_div hp hel hq
    rw [pow_succ]
    exact (Nat.mul_le_mul (ih (m/q) _ hmq he (threshold_shift hδ))
      (hel.1 q hq)).trans (Nat.div_mul_le_self m q)


private def counted (p x : ℕ) (δ : ℚ) : Finset ℕ :=
  (Finset.Icc 1 x).filter (eligible p δ)

private theorem div_inject (p x q : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).filter (fun m => q ∈ m.primeFactors)).card ≤
      (counted p (x / q) (δ - 1/(p:ℚ))).card := by
  apply Finset.card_le_card_of_injOn (fun m => m/q)
  · intro m hm
    obtain ⟨hc,hq⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hc
    obtain ⟨hmq,he'⟩ := eligible_div hp he hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hmq,Nat.div_le_div_right (Finset.mem_Icc.mp hx).2⟩,he'⟩
  · intro m hm n hn h
    have a := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hm).2).2.1
    have b := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hn).2).2.1
    change m/q = n/q at h
    exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (q * ·) h).trans (Nat.mul_div_cancel' b))

private theorem first_moment (p x : ℕ) (δ : ℚ) (hp : 2 ≤ p) :
    ((counted p x δ).card:ℚ) * δ ≤
      ∑ q ∈ (Finset.Icc p x).filter Nat.Prime,
        ((counted p (x / q) (δ - 1/(p:ℚ))).card:ℚ) * (1/(q:ℚ)) := by
  let S := (Finset.Icc p x).filter Nat.Prime
  let T := counted p x δ
  calc
    (T.card:ℚ) * δ = ∑ _ ∈ T, δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ m ∈ T, ∑ q ∈ S, if q ∈ m.primeFactors then (1:ℚ) / q else 0 := by
      refine Finset.sum_le_sum ?_
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      rw [← Finset.sum_filter]
      refine he.2.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
      intro q hq
      obtain ⟨pq,hqm,_⟩ := Nat.mem_primeFactors.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨he.1 q hq,(Nat.le_of_dvd hm1 hqm).trans hmx⟩,pq⟩,hq⟩
    _ ≤ _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum ?_
      intro q _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast div_inject p x q δ hp) (by positivity)


private theorem moment_core (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hbase : ∀ y : ℕ, ((counted p y (δ - (k:ℚ)/p)).card:ℚ) ≤ y*r) :
    ((counted p x δ).card:ℚ) * ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  induction k generalizing x δ with
  | zero => simpa using hbase x
  | succ k ih =>
    have hM0 : 0 ≤ M := le_trans
      (Finset.sum_nonneg (fun _ _ => by positivity)) hM
    let W := ∏ j ∈ Finset.range k, (δ - 1/(p:ℚ) - (j:ℚ)/p)
    have hW : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
      (sub_pos.mpr (threshold_shift hδ j (Finset.mem_range.mp hj))).le)
    have hprod : (∏ j ∈ Finset.range (k+1), (δ - (j:ℚ)/p)) = δ * W := by
      rw [Finset.prod_range_succ', mul_comm δ]
      simp only [Nat.cast_zero,zero_div,sub_zero]
      refine congrArg (· * δ) (Finset.prod_congr rfl ?_)
      intro j _
      rw [Nat.cast_add,Nat.cast_one,add_div]
      ring
    let S := (Finset.Icc p x).filter Nat.Prime
    rw [hprod, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right (first_moment p x δ hp) hW) ?_
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ q ∈ S, (x:ℚ)*M^k*r * (1/(q:ℚ)^2) := by
        refine Finset.sum_le_sum ?_
        intro q hq
        have hq0 : 0 < (q:ℚ) := by exact_mod_cast (Finset.mem_filter.mp hq).2.pos
        have hm : (∑ t ∈ (Finset.Icc p (x / q)).filter Nat.Prime, (1:ℚ)/t^2) ≤ M := by
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hM
          intro t ht
          obtain ⟨hb,htp⟩ := Finset.mem_filter.mp ht
          obtain ⟨ht1,ht2⟩ := Finset.mem_Icc.mp hb
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨ht1,ht2.trans (Nat.div_le_self x q)⟩,htp⟩
        have hi := ih (x / q) (δ - 1/(p:ℚ)) hm (threshold_shift hδ) (by
          intro y
          rw [show δ - 1/(p:ℚ) - (k:ℚ)/p = δ - ((k+1:ℕ):ℚ)/p by
            rw [Nat.cast_add, Nat.cast_one, add_div]
            ring]
          exact hbase y)
        have hquot : ((x/q:ℕ):ℚ) ≤ (x:ℚ)/q :=
          (le_div_iff₀ hq0).mpr (by exact_mod_cast Nat.div_mul_le_self x q)
        rw [mul_right_comm _ _ W]
        apply le_trans (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 1/(q:ℚ)))
        apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hquot (pow_nonneg hM0 k)) hr) (by positivity : 0 ≤ 1/(q:ℚ)))
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← Finset.mul_sum, pow_succ]
        exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ (x:ℚ)*M^k*r)).trans (le_of_eq (by ring))

theorem moment (p x k : ℕ) (δ M : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j < k, (j:ℚ)/p < δ) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k := by
  rw [← mul_one ((x:ℚ)*M^k)]
  refine moment_core p x k δ M 1 hp hM hδ zero_le_one ?_
  intro y
  rw [mul_one]
  have h := Finset.card_filter_le (s := Finset.Icc 1 y) (eligible p (δ - (k:ℚ)/p))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact_mod_cast h

theorem moment_rough (p x k : ℕ) (δ M r : ℚ) (hp : 2 ≤ p)
    (hM : (∑ q ∈ (Finset.Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ M)
    (hδ : ∀ j ≤ k, (j:ℚ)/p < δ) (hr : 0 ≤ r)
    (hrough : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*r) :
    (((Finset.Icc 1 x).filter (eligible p δ)).card:ℚ) *
      ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p) ≤ x*M^k*r := by
  refine moment_core p x k δ M r hp hM (fun j hj => hδ j hj.le) hr ?_
  intro y
  by_cases hy : p ≤ y
  · refine le_trans ?_ (hrough y hy)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,he.1⟩
  · have hzero : counted p y (δ - (k:ℚ)/p) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hx,he⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1,hmy⟩ := Finset.mem_Icc.mp hx
      have h := vanish p m 1 _ hp hm1 he (by
        intro j hj
        have : j = 0 := by omega
        simpa [this] using sub_pos.mpr (hδ k le_rfl))
      rw [pow_one] at h
      exact hy (h.trans hmy)
    rw [hzero,Finset.card_empty,Nat.cast_zero]
    positivity

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def Count (p a b x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*m ≤ a*(σ 1 m))).card

def PowCount (p a b i x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))).card

theorem count_eq (p a b x : ℕ) : Count p a b x = PowCount p a b 0 x := by
  simp [Count, PowCount]

theorem count_rec (p a b i x q : ℕ) (hp : p.Prime) (_hq : p < q)
    (hgap : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) :
    PowCount p a b i x ≤ Count q (a*(σ 1 (p^i))) (b*p^i) x + PowCount p a b (i+1) (x/p) := by
  let S := (Finset.Icc 1 x).filter (fun m => Rough p m ∧ b*p^i*m ≤ a*(σ 1 (p^i*m)))
  change S.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := S) (p := fun m => p ∣ m), add_comm]
  apply Nat.add_le_add
  · apply Finset.card_le_card
    intro m hm
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_filter.mpr ⟨hx,?_,?_⟩
    · intro t ht
      obtain ⟨pt,hd,_⟩ := Nat.mem_primeFactors.mp ht
      have hne : p ≠ t := fun h => hn (h.symm ▸ hd)
      exact le_of_not_gt (fun h => hgap t (lt_of_le_of_ne (hr t ht) hne) h pt)
    · rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
          ← mul_assoc] at hσ
      exact hσ
  · apply Finset.card_le_card_of_injOn (fun m => m / p)
    · intro m hm
      obtain ⟨hs,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hs
      obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hx
      have he : p * (m / p) = m := Nat.mul_div_cancel' hd
      have hpos : 1 ≤ m / p := Nat.div_pos (Nat.le_of_dvd hm1 hd) hp.pos
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpos,Nat.div_le_div_right hmx⟩, ?_, ?_⟩
      · intro t ht
        exact hr t (Nat.primeFactors_mono (show m/p ∣ m from ⟨p,by rw [mul_comm, he]⟩)
          (by omega) ht)
      · rw [pow_succ, ← mul_assoc b, mul_assoc (b * p^i), he, mul_assoc (p^i), he]
        exact hσ
    · intro m hm n hn h
      have a := (Finset.mem_filter.mp hm).2
      have b := (Finset.mem_filter.mp hn).2
      change m / p = n / p at h
      exact (Nat.mul_div_cancel' a).symm.trans ((congrArg (p * ·) h).trans (Nat.mul_div_cancel' b))

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => p * geom p i + 1

private theorem geom_eq (p i : ℕ) : geom p i = ∑ j ∈ Finset.range (i+1), p^j := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, ih, Finset.sum_range_succ' (fun j => p^j) (i+1), Finset.mul_sum]
    simp only [pow_succ', pow_zero]

theorem sigma_pow (p i : ℕ) (hp : p.Prime) : σ 1 (p^i) = geom p i := by
  rw [geom_eq, sigma_one_apply_prime_pow hp]

private theorem sigma_limit {p m : ℕ} (i : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    σ 1 (p^i*m) * (p-1) ≤ p^i*p*σ 1 m := by
  obtain ⟨e,n,hn,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have he : p^e ≤ σ 1 (p^e) := by
    rw [sigma_pow p e hp, geom_eq]
    exact Finset.single_le_sum (f := fun j => p^j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_self e))
  rw [← mul_assoc, ← pow_add,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_pow_of_not_dvd hn).symm,
      mul_right_comm, ← mul_assoc, sigma_pow p (i+e) hp, geom_eq,
      geom_sum_mul_of_one_le hp.pos, pow_succ, pow_add, mul_right_comm (p^i)]
  exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ he))

theorem count_lim (p a b i x : ℕ) (hp : p.Prime) :
    PowCount p a b i x ≤ Count p (a*p) (b*(p-1)) x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hr,hσ⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨hx,hr,?_⟩
  have hm0 : m ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hx).1
  apply le_of_mul_le_mul_left _ (pow_pos hp.pos i)
  calc
    p^i*(b*(p-1)*m) = b*p^i*m*(p-1) := by ring
    _ ≤ a*σ 1 (p^i*m)*(p-1) := Nat.mul_le_mul_right _ hσ
    _ = a*(σ 1 (p^i*m)*(p-1)) := by rw [mul_assoc]
    _ ≤ a*(p^i*p*σ 1 m) := Nat.mul_le_mul_left _ (sigma_limit i hp hm0)
    _ = p^i*(a*p*σ 1 m) := by ring

end OMA.A342100

namespace OMA.A342100

open Finset

/-- An integer upper sum. Beyond 256 the factorial gives a single gcd test. -/
private def pCost (n : ℕ) : ℕ :=
  if (if n ≤ 256 then n == Nat.minFac n else Nat.gcd n (Nat.factorial 256) == 1) then
    1000000000000000 / (n*n) + 1
  else 0

private def pScan : ℕ → ℕ → ℕ
  | 0, n => pCost n
  | k+1, n => pScan k n + pScan k (n + 2^k)

set_option maxHeartbeats 6000000 in
private theorem pScan_check : pScan 16 2 ≤ 452246200000000 := by decide +kernel

private theorem pScan_eq (k n : ℕ) :
    pScan k n = ∑ q ∈ Ico n (n + 2^k), pCost q := by
  induction k generalizing n with
  | zero => simp [pScan]
  | succ k ih =>
    rw [pScan, ih, ih, sum_Ico_consecutive pCost (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ]
    congr 2
    omega

private theorem prime_cost {q : ℕ} (h : q.Prime) :
    (1:ℚ) / q^2 ≤ (pCost q : ℚ) / 1000000000000000 := by
  have he : pCost q = 1000000000000000 / (q*q) + 1 := by
    by_cases hq : q ≤ 256
    · simp [pCost, hq, h.minFac_eq]
    · have h' : Nat.gcd q (Nat.factorial 256) = 1 :=
        h.coprime_factorial_of_lt (by omega)
      simp [pCost, hq, h']
  have ht := Nat.div_add_mod 1000000000000000 (q*q)
  have hl := Nat.mod_lt 1000000000000000 (Nat.mul_pos h.pos h.pos)
  have hs : 1000000000000000 ≤ pCost q * q^2 := by
    rw [he, pow_two, add_mul, one_mul, mul_comm (_ / _)]
    omega
  have hp : (0 : ℚ) < q := by exact_mod_cast h.pos
  apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
  rw [one_mul]
  exact_mod_cast hs

private theorem prime_segment :
    (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) ≤ 4522462/10000000 := by
  have H := pScan_check
  rw [pScan_eq] at H
  change (∑ q ∈ Ico 2 65538, pCost q) ≤ 452246200000000 at H
  calc
    _ ≤ ∑ q ∈ (Ico 2 65538).filter Nat.Prime, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum fun _ h => prime_cost (mem_filter.mp h).2
    _ ≤ ∑ q ∈ Ico 2 65538, (pCost q : ℚ)/1000000000000000 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = ((∑ q ∈ Ico 2 65538, pCost q : ℕ) : ℚ) / 1000000000000000 := by
      simp only [Nat.cast_sum, div_eq_mul_inv, sum_mul]
    _ ≤ (452246200000000:ℚ) / 1000000000000000 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact_mod_cast H
    _ = _ := by norm_num

/-- At most 48 reduced residue classes modulo 210 can occur. -/
private theorem prime_window (a : ℕ) (ha : 210 < a) :
    ((Ico a (a+210)).filter Nat.Prime).card ≤ 48 := by
  have hcard : ((range 210).filter (fun j => j.Coprime 210)).card = 48 := by
    decide +kernel
  rw [← hcard]
  apply card_le_card_of_injOn (fun q => q % 210)
  · intro q hq
    have H := mem_filter.mp hq
    have hl := (mem_Ico.mp H.1).1
    have hc : q.Coprime 210 :=
      H.2.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 210) h
        omega)
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (q % 210) 210 = 1
    rw [← Nat.gcd_rec]
    exact hc.symm
  · intro m hm n hn he
    have H := mem_Ico.mp (mem_filter.mp hm).1
    have G := mem_Ico.mp (mem_filter.mp hn).1
    change m % 210 = n % 210 at he
    omega

private theorem prime_window_bound (a : ℕ) (ha : 210 < a) :
    (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) + 48/210/(a:ℚ) ≤
      48/210/((a:ℚ)-210) := by
  have ha' : (210:ℚ) < a := by exact_mod_cast ha
  have hp : (0:ℚ) < a := by linarith
  have hsub : (0:ℚ) < (a:ℚ)-210 := by linarith
  have hi : (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) ≤ 48 * (1/(a:ℚ)^2) := by
    calc
      _ ≤ ∑ _q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/(a:ℚ)^2 := by
        apply sum_le_sum
        intro q hq
        have hle : (a:ℚ) ≤ q := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hq).1).1
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hle 2)
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast prime_window a ha
  refine (add_le_add_left hi _).trans ?_
  field_simp
  nlinarith

private theorem prime_windows (k : ℕ) :
    (∑ q ∈ (Ico 2 (65538+210*k)).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/(((65538+210*k : ℕ):ℚ)-210) ≤ 45225/100000 := by
  induction k with
  | zero =>
    change (∑ q ∈ (Ico 2 65538).filter Nat.Prime, (1:ℚ)/q^2) +
      48/210/((65538:ℚ)-210) ≤ 45225/100000
    exact (add_le_add_left prime_segment _).trans (by norm_num)
  | succ k ih =>
    let a := 65538+210*k
    rw [Nat.mul_succ, ← add_assoc]
    have hsplit : (∑ q ∈ (Ico 2 (a+210)).filter Nat.Prime, (1:ℚ)/q^2) =
        (∑ q ∈ (Ico 2 a).filter Nat.Prime, (1:ℚ)/q^2) +
        (∑ q ∈ (Ico a (a+210)).filter Nat.Prime, (1:ℚ)/q^2) := by
      simp only [sum_filter]
      exact (sum_Ico_consecutive _ (by unfold a; omega) (by omega)).symm
    rw [hsplit, Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right, add_assoc]
    exact (add_le_add_right (prime_window_bound a (by unfold a; omega)) _).trans ih

theorem sqsum (x : ℕ) :
    (∑ q ∈ (Icc 2 x).filter Nat.Prime, (1:ℚ)/q^2) ≤ 45225/100000 := by
  have hsub : (Icc 2 x).filter Nat.Prime ⊆ (Ico 2 (65538 + 210*x)).filter Nat.Prime := by
    intro q hq
    simp only [mem_filter, mem_Icc, mem_Ico] at hq ⊢
    exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
  have hpos : (210:ℚ) < ((65538+210*x : ℕ):ℚ) := by
    exact_mod_cast (show 210 < 65538+210*x by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  exact (le_add_of_nonneg_right (by have := sub_pos.mpr hpos; positivity)).trans (prime_windows x)

end OMA.A342100

namespace OMA.A342100

open Finset

/-- At each index p the 10-bit field contains the least prime above p, up to 997. -/
private def primeBits : ℕ := 0x3e5f97e5f97e5f97dff7fdff7fdff7fdff7fd7f5fd7f5fd7f5fd1f47d1f47d1f47cbf2fcbf2fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fb9ee7b9ee7b9ee7b3ecfb3ecfb3ecfadeb7adeb7a9ea7a9ea7a9ea7a9ea7a1e87a1e87a1e87a1e87a1e8797e5f97e5f97e5f97e5f8fe3f8fe3f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f8be2f77ddf77ddf73dcf71dc771dc76ddb76ddb76ddb76ddb76ddb76ddb76ddb75fd7f5fd7f5bd6f59d6759d6755d5755d5755d5755d5755d5755d5755d5747d1f47d1f47d1f47d1f47d1f3dcf73bcef3bcef37cdf35cd735cd735cd735cd735cd72bcaf29ca729ca729ca729ca729ca729ca71dc771dc771dc771dc771dc7713c4f13c4f13c4f13c4f13c4f13c4f13c4f05c1705c1701c0701c0701c0701c06f9be6f9be6f5bd6f5bd6f5bd6efbbeefbbeefbbeefbbee7b9ee7b9ee3b8ee3b8ee3b8eddb76ddb76ddb76d7b5ed7b5ed7b5ed7b5ecfb3ecfb3ecfb3ecfb3ecfb3ec5b16c5b16c5b16c5b16bdaf6bdaf6bdaf6bdaf6bdaf6b3aceb3aceb3aceb3aceabaaeabaaeabaaea5a96a5a96a1a86a1a86a1a86a1a86a1a86a1a8695a5693a4e93a4e93a4e8da368da368da3687a1e87a1e83a0e81a0681a0681a0681a0681a06779de779de779de779de779de779de6b9ae699a6699a66599665996659965f97e5f97e5f97e599665795e5795e5795e5194651946519464b92e4b92e4b92e4b92e4b92e4190641906419063b8ee398e6398e6398e6338ce338ce338ce2d8b62d8b62d8b62d8b62d8b62388e2388e2388e1d8761d8761d8761d8761d8761d8761d8761d8761d8760b82e098260982609826098260982609825fd7f5fd7f5fd7f5f77ddf77ddf37cdf37cdf37cdf37cdeb7adeb7ade779de779de779de779ddf77ddf77ddf77ddf77ddf77ddf77dd374dd374dcf73dcd735cd735c9725c9725c9725c9725c1705c1705c1705bb6edbb6edb76ddb76ddb76ddb16c5af6bdaf6bdaf6bdaf6bdaf6bda5695a368da368da368da368da368d9966599665996659966591645916458d6358d6358d6358d6358561585615856157f5fd7f5fd7b5ed7b5ed7b5ed755d5755d5755d56f5bd6f5bd6f5bd6f5bd6759d6759d6759d61585615855d5755b56d5b56d5b56d5b56d5b56d5154551545515454b52d4b52d4b52d4b52d4b52d4b52d4b52d3d4f53d4f5394e5374dd374dd334cd334cd334cd334cd334cd334cd334cd25495254952549525495254951b46d19465194651545515455154550f43d0d4350d4350d4350741d0741d0741d014050140501404fb3ecfb3ecfb3ecfb3ecfb3ecf13c4ef3bcef3bcef3bce93a4e93a4e5394e338ce338cdf37cdf37cdf37cdf37cdf37cdf37cd334cd334cd334cd334cd334cd334cc731cc5314c5314c1304bf2fcbf2fcbf2fcbf2fcbf2fcb52d4b32ccb32ccb32ccad2b4ad2b4ad2b4a729ca729ca328ca328ca328c9d2749d2749d2749725c95254952549525495254952548b22c8922489224892248320c8320c7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc7f1fc711c4711c46d1b46b1ac6b1ac6719c6519465194611846118461184611845916459164591645314c5314c4f13c4f13c4f13c491244711c4711c4310c4310c4310c3d0f43b0ec3b0ec3b0ec350d4350d4350d42f0bc2f0bc2b0ac290a4290a42509425094250941f07c1d0741d0741d0741705c1705c1304c11044110440d0340b02c0b02c0701c050140300000

/-- The 49-bit field at p stores an upper bound on the reciprocal-square sum
over primes at least p, scaled by 10^15 and rounded outwards at each step. -/
private def tailBits : ℕ := 0x3ccdd880c8001e66ec4064000f33762032000799bb10190003ccdd880c8001e66ec4064000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f51ceb9d08007a8e75ce84003d473ae742001ea39d73a1000f70a649a38007b85324d1c003dc299268e001ee14c9347000f70a649a38007b85324d1c003e3f7c7f72001f1fbe3fb9000f8fdf1fdc8007c7ef8fee4003e3f7c7f72001f1fbe3fb9000faf7b0b8a0007d7bd85c50003ebdec2e28001f5ef61714000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003f3d6831da001f9eb418ed000fcf5a0c768007e7ad063b4003fc0aa20be001fe055105f000ff02a882f8007f8154417c003fc0aa20be001fe055105f00101165cccc800808b2e6664004045973332002022cb999900101165cccc800808b2e66640040cc379b8a0020661bcdc50010330de6e280081986f3714004153fee5800020a9ff72c0001054ffb96000082a7fdcb00004153fee5800020a9ff72c0001054ffb96000082a7fdcb000041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00107787da9f80083bc3ed4fc0041de1f6a7e0020ef0fb53f00109ad16a9b80084d68b54dc00426b45aa6e002135a2d53700109ad16a9b80084d68b54dc00426b45aa6e002135a2d5370010beba554100085f5d2aa080042fae9550400217d74aa820010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f0010e2f483378008717a419bc00438bd20cde0021c5e9066f001108d5a24d8008846ad126c004423568936002211ab449b00112f0ecf808008978767c04004555d1dc4c0022aae8ee260011557477130008aaba3b8980045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb1200117c33fd890008be19fec480045f0cff6240022f867fb120011a437f6f78008d21bfb7bc004690dfdbde0023486fedef0011cc9b909d8008e64dc84ec0047d4bdec760023ea5ef63b0011f52f7b1d8008fa97bd8ec00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab00121e250cd580090f12866ac00487894335600243c4a19ab0012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc004921ede5e6002490f6f2f30012487b79798009243dbcbcc0049cf63d4dc0024e7b1ea6e00129f6c338c80094fb619c64004a7db0ce3200253ed867190012cb6c24af800965b61257c004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc0012f7a307fe00097bd183ff0004bde8c1ff80025ef460ffc001324f2c62f800992796317c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004d49efc4160026a4f7e20b0013527bf1058009a93df882c004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d200138166c8690009c0b364348004e059b21a4002702cd90d20013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004ec6132d860027630996c30013b184cb618009d8c265b0c004f8d9424be0027c6ca125f0013e365092f8009f1b28497c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c00505729cf2e00282b94e797001415ca73cb800a0ae539e5c005125022f800028928117c0001449408be0000a24a045f000051f508ee1c0028fa84770e00147d423b87000a3ea11dc380051f508ee1c0028fa84770e0014b21980f9800a590cc07cc0052c86603e60029643301f30014b21980f9800a590cc07cc0052c86603e60029643301f30014e815a4d8000a740ad26c00053a05693600029d02b49b000151ea7cc4b800a8f53e625c00547a9f312e002a3d4f989700151ea7cc4b800a8f53e625c0055587e60ec002aac3f30760015561f983b000aab0fcc1d80055587e60ec002aac3f307600158e82be36000ac7415f1b000563a0af8d8002b1d057c6c00158e82be36000ac7415f1b000563a0af8d8002b1d057c6c0015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed4005720a39f6a002b9051cfb50015c828e7da800ae41473ed400580dc94100002c06e4a080001603725040000b01b92820000580dc94100002c06e4a080001603725040000b01b92820000590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b05001640181d82800b200c0ec1400590060760a002c80303b0500167e828a68800b3f41453440059fa0a29a2002cfd0514d100167e828a68800b3f41453440059fa0a29a2002cfd0514d10016be657843000b5f32bc218005af995e10c002d7ccaf0860016be657843000b5f32bc218005bfdae50c0002dfed728600016ff6b9430000b7fb5ca180005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005d04e09912002e82704c89001741382644800ba09c13224005e15b77fe4002f0adbbff20017ca0dc018000be506e00c0005f28370060002f941b80300017ca0dc018000be506e00c000603fc7cbc800301fe3e5e400180ff1f2f2000c07f8f979000603fc7cbc800301fe3e5e4001857238915800c2b91c48ac00615c8e24560030ae47122b00189f38958c800c4f9c4ac6400639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40018e7c0f6d2000c73e07b69000639f03db480031cf81eda40019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef00032653517780019329a8bbc000c994d45de00064ca6a2ef000326535177800198062440b000cc0312205800673aad211000339d5690880019ceab4844000ce755a4220006877eacb9a00343bf565cd001a1dfab2e6800d0efd59734006877eacb9a00343bf565cd001a6edd7c12000d376ebe0900069bb75f0480034ddbaf824001a6edd7c12000d376ebe090006b057f1fa6003582bf8fd3001b146f5cef800d8a37ae77c006c51bd73be003628deb9df001b146f5cef800d8a37ae77c006da4bda7a60036d25ed3d3001b692f69e9800db497b4f4c006da4bda7a60036d25ed3d3001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4006efeb50c5200377f5a8629001bbfad4314800ddfd6a18a4007064c4f888003832627c44001c19313e22000e0c989f110007064c4f888003832627c44001c749959b7800e3a4cacdbc00734298fd1e0039a14c7e8f001cd0a63f47800e68531fa3c00734298fd1e0039a14c7e8f001d2eac1776800e97560bbb40074bab05dda003a5d582eed001d2eac1776800e97560bbb400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001d8ebb4a1a800ec75da50d400763aed286a003b1d769435001df255d5f2800ef92aeaf940077c95757ca003be4ababe5001df255d5f2800ef92aeaf94007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001e58291af6000f2c148d7b0007960a46bd8003cb05235ec001ec51d8eb3000f628ec7598007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007ccba243a2003e65d121d1001f32e890e8800f997448744007e97c1e9b0003f4be0f4d8001fa5f07a6c000fd2f83d360007e97c1e9b0003f4be0f4d800201bbb1d7880100ddd8ebc400806eec75e2004037763af10020936b2178801049b590bc400824dac85e2004126d642f10020936b2178801049b590bc400824dac85e2004126d642f100210f09bba900108784ddd4800843c26eea400421e13775200218cb255158010c6592a8ac008632c9545600431964aa2b00218cb255158010c6592a8ac008632c9545600431964aa2b00220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc2600220e966e130011074b3709800883a59b84c00441d2cdc260022973d5edd80114b9eaf6ec008a5cf57b7600452e7abdbb00232243610a00119121b0850008eb9fb752c00475cfdba960023ae7edd4b0011d73f6ea580090f4c6265a00487a63132d00243d31899680121e98c4cb40090f4c6265a00487a63132d00243d31899680121e98c4cb40093441646480049a20b23240024d105919200126882c8c900093441646480049a20b2324002568e1a9948012b470d4ca40095a386a652004ad1c35329002603856e94001301c2b74a000980e15ba50004c070add28002603856e94001301c2b74a0009a89e7b190004d44f3d8c8002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009d0ba3ca5e004e85d1e52f002742e8f2978013a174794bc009fac390c16004fd61c860b002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a2533df64a0051299efb25002894cf7d9280144a67bec9400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a51bdefb9200528def7dc9002946f7bee48014a37bdf72400a80137bc6e0054009bde37002a004def1b80150026f78dc00aaf594223a00557aca111d002abd65088e80155eb28447400aaf594223a00557aca111d002abd65088e80155eb28447400ae095e9330005704af4998002b8257a4cc0015c12bd266000ae095e9330005704af4998002c4d8252b0801626c12958400b136094ac200589b04a561002d1cfca57c80168e7e52be400b473f295f2005a39f94af9002d1cfca57c80168e7e52be400b7ccc5f0c4005be662f862002df3317c310016f998be18800b7ccc5f0c4005be662f862002ed07602c98017683b0164c00bb41d80b26005da0ec0593002ed07602c98017683b0164c00bb41d80b26005da0ec0593002fb7b336610017dbd99b30800bedeccd984005f6f666cc2002fb7b336610017dbd99b30800c29b778af400614dbbc57a0030a6dde2bd0018536ef15e800c66e30507600633718283b0032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ca4c39a0260065261cd0130032930e6809801949873404c00ce65e39b52006732f1cda900339978e6d48019ccbc736a400ce65e39b52006732f1cda90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d2a5f3c792006952f9e3c90034a97cf1e4801a54be78f2400d7483e835c006ba41f41ae0035d20fa0d7001ae907d06b800dc090ce872006e0486743900383663a969001c1b31d4b4800e0d98ea5a400706cc752d20039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000e5ca6403d00072e53201e80039729900f4001cb94c807a000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003acdbeeec4001d66df7762000eb36fbbb1000759b7ddd88003c41dc62cd801e20ee3166c00f6ed2accb0007b76956658003dbb4ab32c001edda55996000fcfececb02007e7f676581003f3fb3b2c0801f9fd9d960400fcfececb02007e7f6765810040d5805ff380206ac02ff9c0109c56e30a40084e2b718520042715b8c29002138adc61480109c56e30a40084e2b718520044203853648022101c29b24011080e14d9200884070a6c90044203853648022101c29b2401178dbdd13a008bc6dee89d0045e36f744e8022f1b7ba27401178dbdd13a008bc6dee89d0047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c4011ef1ec2162008f78f610b10047bc7b08588023de3d842c40126f6637a7a00937b31bd3d004bc7565cda0025e3ab2e6d0012f1d59736800978eacb9b4004bc7565cda0025e3ab2e6d00137b12d5700009bd896ab80004dec4b55c00026f625aae0001409262888400a049314442005266f4d7bd8029337a6bdec01499bd35ef600a4cde9af7b0054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c8088840054be404442002a5f20222100152f901110800a97c80888400575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c00575ba6771e002badd33b8f0015d6e99dc7800aeb74cee3c005a4c37140b002d261b8a0580175308d6e2c00ba9846b716005d4c235b8b002ea611adc580181b0e3445200c0d871a22900639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8018e7498c0e400c73a4c607200639d2630390031ce93181c8019cab5a529200ce55ad2949006accf813aa0035667c09d5001ab33e04ea800d599f02754006accf813aa0035667c09d5001bac2f21ed800dd61790f6c006eb0bc87b60037585e43db001bac2f21ed800dd61790f6c0072dd57633700396eabb19b801cb755d8cdc00e5baaec66e00773f09624d003b9f84b126801dcfc25893400ee7e12c49a00773f09624d003b9f84b126801efe06b62e200f7f035b171007bf81ad8b8803dfc0d6c5c401efe06b62e200f7f035b1710081132abce9804089955e74c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b630086518dadb1804328c6d6d8c02194636b6c6010ca31b5b63008c58096fe280462c04b7f14024a2f8a4766012517c523b300928be291d9804945f148ecc024a2f8a4766012517c523b30099548412a6804caa4209534026552104a9a0132a908254d00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b40282310deb5a01411886f5ad00a08c437ad680504621bd6b402a6a8e3edbc01535471f6de00a9aa38fb6f0054d51c7db7802cdda7f6c780166ed3fb63c00bda1acb8bb805ed0d65c5dc02f686b2e2ee017b4359717700c89ad4543c00644d6a2a1e00350115b718801a808adb8c400d40456dc62006a022b6e31003818f10e1a001c0c78870d000e063c43868007031e21c34003818f10e1a001c0c78870d000e063c43868007031e21c34003bc58d7fc3001de2c6bfe1800ef1635ff0c00778b1aff86003bc58d7fc3001de2c6bfe1800fffc48e368807ffe2471b4403fff1238da201fff891c6d10112a3885c57808951c42e2bc044a8e21715e02254710b8af0112a3885c57808951c42e2bc04a1f00c48b80250f806245c013f93ff892d809fc9ffc496c04fe4ffe24b6027f27ff125b015982f70f8c80acc17b87c6405660bdc3e3202b305ee1f19015982f70f8c80acc17b87c6405e330c1964002f19860cb20019a3d9d575000cd1eceaba800668f6755d4003347b3aaea0019a3d9d575000cd1eceaba80070ebccbb84a03875e65dc2501c3af32ee1280e1d79977094070ebccbb84a03875e65dc2501f8628471fb80fc314238fdc07e18a11c7ee03f0c508e3f702375897e1e3011bac4bf0f1809f2661266f404f93309337a027c998499bd013e4cc24cde80b468bb650b205a345db285902d1a2ed942c8168d176ca1640b468bb650b205a345db2859034ac6b5bd8781a5635adec3c0f54cdea007607aa66f5003b03d5337a801d81ea99bd400ec0f54cdea007607aa66f5003b04b1449266960258a249334b012c512499a5809628924cd2c05f3bf7b462482f9dfbda31241e1a46d13ce20f0d23689e71078691b44f3883c348da279c428ddab3a97c4146ed59d4be20df986fe038f86fcc37f01c7c37e61bf80e3e1bf30dfc071f174159a7391c8ba0acd39c8e4a5c7da31e47252e3ed18f2395bf8ffb3f20066d46a2661000000000000000000000000000

def pn (p : ℕ) : ℕ := (primeBits >>> (10*p)) % 1024

def mb (p : ℕ) : ℕ :=
  if p ≤ 997 then (tailBits >>> (49*p)) % 562949953421312 else 452250000000000

private def tableRow (p : ℕ) : Prop :=
  pn p = (if 2 ≤ p+1 ∧ Nat.minFac (p+1) = p+1 then p+1 else pn (p+1)) ∧
  mb p ≤ mb (p+1) + (if 2 ≤ p ∧ Nat.minFac p = p then 1000000000000000/(p*p) else 0)

private instance tableRowDec (p : ℕ) : Decidable (tableRow p) := by
  unfold tableRow
  infer_instance

private def scanRows : ℕ → ℕ → Bool
  | 0, p => if p < 997 then decide (tableRow p) else true
  | i+1, p => scanRows i p && scanRows i (p+2^i)

set_option maxHeartbeats 2200000 in
private theorem table_checked : scanRows 10 2 = true := by decide +kernel

private theorem scanRows_spec (i n p : ℕ) (hl : n ≤ p) (hu : p < n + 2^i)
    (hp : p < 997) (hs : scanRows i n = true) : tableRow p := by
  induction i generalizing n with
  | zero =>
    have : n = p := by rw [pow_zero] at hu; omega
    simpa [scanRows,this,hp] using hs
  | succ i ih =>
    rw [scanRows, Bool.and_eq_true] at hs
    rw [pow_succ] at hu
    by_cases h : p < n + 2^i
    · exact ih n hl h hs.1
    · exact ih (n+2^i) (by omega) (by omega) hs.2

private theorem table_spec (p : ℕ) (hp : 2 ≤ p) (hp' : p < 997) : tableRow p :=
  scanRows_spec 10 2 p hp (by norm_num; omega) hp' table_checked

private theorem pn_aux (k p : ℕ) (h : p+k = 996) (hp : 2 ≤ p) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) := by
  induction k generalizing p with
  | zero =>
    have hp' : p = 996 := by omega
    rw [hp', show pn 996 = 997 by decide +kernel]
    exact ⟨by rw [Nat.prime_def_minFac]; decide +kernel, by decide, fun r hr hr' => by omega⟩
  | succ k ih =>
    have ht := (table_spec p hp (by omega)).1
    simp only [← Nat.prime_def_minFac] at ht
    rw [ht]
    split
    · exact ⟨by assumption, by omega, fun r hr hr' => by omega⟩
    · rename_i hn
      obtain ⟨h1,h2,h3⟩ := ih (p+1) (by omega) (by omega)
      refine ⟨h1, by omega, ?_⟩
      intro r hl hu
      rcases eq_or_lt_of_le (show p+1 ≤ r by omega) with he|hlt
      · exact he ▸ hn
      · exact h3 r hlt hu

theorem pn_spec (p : ℕ) (hp : p.Prime) (hp' : p < 997) :
    (pn p).Prime ∧ p < pn p ∧ (∀ r : ℕ, p < r → r < pn p → ¬ r.Prime) :=
  pn_aux (996-p) p (by omega) hp.two_le


private theorem mb_step (p : ℕ) (hp : 2 ≤ p) (hlim : p < 997) :
    (mb p:ℚ)/1000000000000000 ≤
      (if p.Prime then (1:ℚ)/p^2 else 0) + (mb (p+1):ℚ)/1000000000000000 := by
  have ht := (table_spec p hp hlim).2
  simp only [← Nat.prime_def_minFac] at ht
  by_cases hh : p.Prime
  · rw [if_pos hh] at ht ⊢
    have hc : (mb p:ℚ) ≤ (mb (p+1):ℚ) + ((1000000000000000/(p*p):ℕ):ℚ) := by
      exact_mod_cast ht
    have hp0 : 0 < (p:ℚ) := by exact_mod_cast hh.pos
    have hd : ((1000000000000000/(p*p):ℕ):ℚ) / 1000000000000000 ≤ (1:ℚ)/p^2 := by
      apply (div_le_div_iff₀ (by norm_num) (by positivity)).mpr
      rw [one_mul, pow_two]
      exact_mod_cast Nat.div_mul_le_self 1000000000000000 (p*p)
    linarith only [hc,hd]
  · rw [if_neg hh, add_zero] at ht
    rw [if_neg hh, zero_add]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht) (by norm_num)

theorem mb_spec (p x : ℕ) (hp : 2 ≤ p) :
    (∑ q ∈ (Icc p x).filter Nat.Prime, (1:ℚ)/q^2) ≤ (mb p:ℚ)/1000000000000000 := by
  induction p, hp using Nat.le_induction with
  | base =>
    rw [show mb 2 = 452250000000000 by decide +kernel]
    exact (sqsum x).trans (by norm_num)
  | succ p hp ih =>
    by_cases hlim : p < 997
    · by_cases hx : p ≤ x
      · have heq : Icc p x = insert p (Icc (p+1) x) := by
          ext q
          simp only [mem_insert, mem_Icc]
          omega
        rw [sum_filter, heq, sum_insert (by simp)] at ih
        rw [sum_filter]
        exact le_of_add_le_add_left (ih.trans (mb_step p hp hlim))
      · rw [Icc_eq_empty_of_lt (by omega : x < p+1), filter_empty, sum_empty]
        positivity
    · rw [mb, if_neg (by omega : ¬ p + 1 ≤ 997)]
      have hs : (Icc (p+1) x).filter Nat.Prime ⊆ (Icc 2 x).filter Nat.Prime := by
        intro q hq
        obtain ⟨hb,hq⟩ := mem_filter.mp hq
        obtain ⟨hl,hu⟩ := mem_Icc.mp hb
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu⟩,hq⟩
      exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
        ((sqsum x).trans (by norm_num))

end OMA.A342100

namespace OMA.A342100

def smallFac (n : ℕ) : ℕ :=
  (1580822044995798475846850134235838459226384614150721706168042333813802353943127968426968132352287446209135691043470954536570045549463107354377935228511755336215246168272162083412312867677749658891514430173125493618570418584145640119215884026305410759727593640526813888640 >>> (7*n)) % 128

set_option maxHeartbeats 600000 in
private theorem smallFac_check : ∀ i : Fin 128, smallFac (i.val+1) = Nat.minFac (i.val+1) := by
  decide +kernel

theorem smallFac_spec (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 128) : smallFac n = n.minFac := by
  have h := smallFac_check ⟨n-1, by omega⟩
  change smallFac (n-1+1) = Nat.minFac (n-1+1) at h
  rwa [Nat.sub_add_cancel hn] at h

end OMA.A342100

namespace OMA.A342100

private theorem rough_succ_iff {p m : ℕ} (hm : 1 ≤ m) (hp : p.Prime) :
    Rough (p+1) m ↔ Rough p m ∧ ¬ p ∣ m := by
  constructor
  · intro h
    exact ⟨fun q hq => Nat.le_of_succ_le (h q hq), fun hd =>
      (Nat.lt_irrefl p) (h p (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩))⟩
  · rintro ⟨h,hn⟩ q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hn (Nat.mem_primeFactors.mp hq).2.1
    omega

private theorem rough_composite {p : ℕ} (hp : ¬ p.Prime) :
    Rough (p+1) = Rough p := by
  funext m
  apply propext
  constructor
  · exact fun h q hq => Nat.le_of_succ_le (h q hq)
  · intro h q hq
    have hc := h q hq
    have he : p ≠ q := by
      rintro rfl
      exact hp (Nat.mem_primeFactors.mp hq).1
    omega

theorem roughsplit (p x : ℕ) (hp : p.Prime) :
    ((Finset.Icc 1 x).filter (Rough p)).card =
    ((Finset.Icc 1 x).filter (Rough (p+1))).card +
    ((Finset.Icc 1 (x/p)).filter (Rough p)).card := by
  let s := (Finset.Icc 1 x).filter (Rough p)
  have he : s.filter (fun m => ¬ p ∣ m) = (Finset.Icc 1 x).filter (Rough (p+1)) := by
    ext m
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    by_cases hm : 1 ≤ m
    · rw [rough_succ_iff hm hp, and_assoc]
    · simp [hm]
  have hc : ((Finset.Icc 1 (x/p)).filter (Rough p)).card =
      (s.filter (fun m => p ∣ m)).card := by
    apply Finset.card_bij (fun m _ => m*p)
    · intro m hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hm hp.pos,(Nat.le_div_iff_mul_le hp.pos).mp hx⟩,?_⟩,dvd_mul_left _ _⟩
      intro q hq
      rw [Nat.primeFactors_mul (by omega) hp.ne_zero, hp.primeFactors] at hq
      rcases Finset.mem_union.mp hq with hq|hq
      · exact hr q hq
      · exact le_of_eq (Finset.mem_singleton.mp hq).symm
    · intro m _ n _ heq
      exact Nat.eq_of_mul_eq_mul_right hp.pos heq
    · intro m hm
      obtain ⟨hm,hd⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm,hx⟩ := Finset.mem_Icc.mp hm
      have h := Nat.div_mul_cancel hd
      have hn : m / p ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at h
        omega
      refine ⟨m/p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr hn,Nat.div_le_div_right hx⟩,?_⟩,h⟩
      exact fun q hq => hr q (Nat.primeFactors_mono ⟨p,h.symm⟩ (by omega) hq)
  rw [← he, hc, add_comm, Finset.card_filter_add_card_filter_not]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem proper_factor (m d : ℕ) (hd : d ∈ m.divisors) (hne : d ≠ m) :
    ∃ q ∈ m.primeFactors, d*q ∣ m := by
  obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hd
  obtain ⟨t,ht⟩ := hd
  have ht1 : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hne ht.symm
  obtain ⟨q,hq,hqt⟩ := Nat.exists_prime_and_dvd ht1
  have h : d*q ∣ m := ht.symm ▸ Nat.mul_dvd_mul_left d hqt
  exact ⟨q,Nat.mem_primeFactors.mpr ⟨hq,dvd_trans (dvd_mul_left _ _) h,hm⟩,h⟩

private theorem proper_bound (m q : ℕ) (hq : q ∈ m.primeFactors) :
    (∑ d ∈ m.divisors.filter (fun d => d*q ∣ m), (d:ℚ)) ≤
      ((σ 1 m:ℕ):ℚ) * (1/q) := by
  have hp := (Nat.mem_primeFactors.mp hq).1.pos
  have hp' : (0:ℚ) < q := by exact_mod_cast hp
  rw [← mul_div_assoc, mul_one, le_div_iff₀ hp', Finset.sum_mul, sigma_one_apply,
    Nat.cast_sum]
  let D := m.divisors.filter (fun d => d*q ∣ m)
  have sub : D.image (fun d => d*q) ⊆ m.divisors := by
    intro z hz
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr
      ⟨(Finset.mem_filter.mp hd).2,(Nat.mem_primeFactors.mp hq).2.2⟩
  have inj : Set.InjOn (fun d : ℕ => d*q) (D : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hp h
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun z : ℕ => (z : ℚ))
    sub (fun _ _ _ => Nat.cast_nonneg _)
  rw [Finset.sum_image inj] at le
  simpa only [D, Nat.cast_mul] using le


theorem eligible_of_abundant (p m : ℕ) (h : ℚ) (hm : 1 ≤ m) (hr : Rough p m)
    (_hh : 0 ≤ h) (ha : 2*m ≤ h*(σ 1 m : ℕ)) : eligible p (1-h/2) m := by
  refine ⟨hr,?_⟩
  have hn : m ≠ 0 := by omega
  have hs : (0:ℚ) < (σ 1 m:ℕ) := by exact_mod_cast sigma_pos 1 m hn
  have hu : ((σ 1 m:ℕ):ℚ) - m ≤
      ((σ 1 m:ℕ):ℚ) * (∑ q ∈ m.primeFactors, (1:ℚ)/q) := by
    calc
      _ = ∑ d ∈ m.divisors.erase m, (d:ℚ) := by
        rw [sigma_one_apply,Nat.cast_sum,← Finset.add_sum_erase _ _
          (Nat.mem_divisors.mpr ⟨dvd_refl m,hn⟩)]
        ring
      _ ≤ ∑ d ∈ m.divisors.erase m,
          ∑ q ∈ m.primeFactors, if d*q ∣ m then (d:ℚ) else 0 := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hne,hd⟩ := Finset.mem_erase.mp hd
        obtain ⟨q,hq,hqd⟩ := proper_factor m d hd hne
        have hle := Finset.single_le_sum
          (f:=fun r => if d*r ∣ m then (d:ℚ) else 0)
          (fun r _ => by split <;> positivity) hq
        simpa [hqd] using hle
      _ ≤ _ := by
        rw [Finset.sum_comm,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro q hq
        rw [← Finset.sum_filter]
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
          (fun _ _ _ => by positivity)) (proper_bound m q hq)
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith

end OMA.A342100

namespace OMA.A342100

/-- The dyadic table has 33 columns and one row per sieve stage. Each
entry is a 30-bit integer giving a rational bound scaled by 10^9. -/
private def dUp : ℕ := 0x6bd108e1af5beac6bdf0ff1afa7b646bf923b1b03fd006c328771b1aa9886cc05571b4a1acc6d8c2fb1b7c6da06e7ca0d1bcae70c700d3651c4f8ce072435de1cf464707935f05204e5b2888832c124acaf9c9e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b49e7e82d279fa0b4ee6b28077359403b9aca001b28f2dc6ca943d1b2c32f06cbabe91b320df06cdca901b3eda846d2e0771b5fe0206de51f11b91c19c6ea8b451bcc18606fda4111c2d53b071e63671cbacd7473dfd911e510a3c814787e2224432892c029a27a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b03427a2c0d09e8b0343b9aca01dcd6500ee6b28006d7f6591b611ed46d8b8a21b653bc46da189a1b6d14106dd0bcc1b7fe48c6e4b8d61bab34e06f0c2f81bdafc1c6fefa451c258a74716bed11ca5824c739adcf1d23ca3879618162055a344889fd5424b39e489e9860927a618249e9860927a618249e9860927a618249e9860927a61824ee6b28077359403b9aca001b9e1fc86e7d2bd1ba0edf06e8c8221ba60e0c6ea94791bb0cebc6eee04d1bcd041c6f907461bfb3d18704a8b71c327210716c8a11c8f1710735ed791d18dfbc75577221e64c1488169934222ca5d892e0b3027aa627c9ea989f27aa627c9ea989f27aa627c9ea989f27aa627c9ea989f3b9aca01dcd6500ee6b28006f7d37b1be05f686f878771be3edb46f9a9451bea81a06fc191b1bfa188870288771c1ff6d470d96471c4d2f5871af5941c938d047317dda1d0c9c387536eb21d8aa10c79d77aa205f827488c6c7424bd15689ebc12027af04809ebc12027af04809ebc12027af04809ebc12027af0480ee6b28077359403b9aca001c2259ec708d4b11c24b58c709a6d21c29200470b277b1c31ee3870eab721c494750717748e1c73733c7226dd01ca730747337a301cfec19c750d8be1d847610770515b1e8baa7081934852236ef709308bc327b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b27b3d62c9ecf58b3b9aca01dcd6500ee6b280071a2d431c6995e871ab6561c6c98f471bbb4f1c7213b871db5c51c7ea84c722f57c1c9f09f872cf88d1cc98e5873973851d0b7e2074ead7b1d7d3fec76f91d71dfaff6c7a9b5fa206a8e9c88f265224c7b37c9ee43f427b90fd09ee43f427b90fd09ee43f427b90fd09ee43f427b90fd0ee6b28077359403b9aca001cb1322c72c7f0c1cb3214c72d2ee31cb6e20872e6e821cbdf95c73139f71cd0b54c738a2ea1cf69728742ea1a1d26a878752d2c21d78d98476e50641dfa3d2878db7621ec72eb481c21a422427e289335c8e27be82409efa09027be82409efa09027be82409efa09027be82409efa0903b9aca01dcd6500ee6b280073f5ee71cfe2f8873fcdb51d00abd0740a9781d0536dc7423e591d0f0d84746602e1d29eafc74f48541d51914c75ad1211d8ece8876ea88f1df8d1f478e70601e7649c47bb6b32207700a0892391724d3b0b09f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713c9f11c4f27c4713cee6b28077359403b9aca001d5198d47548da71d531f807551b761d563a9475622671d5bd32c75843961d6a208075e3f7d1d8b4bf4767c30d1db754bc7766b451e039e7078fd8c91e80466c7af2d881f1ce50881fad7e22508404936c94027cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b727cb8edc9f2e3b73b9aca01dcd6500ee6b280076b3acb1dad735076b8f811daf652876c41071db317cc76d7c3d1dba5ba877083cd1dcf432877826031df39be478297e31e2b7038794d7221e8c89c87b358231f09b7387d54b2b20879678896535024e3bfb89f4f32227d3cc889f4f32227d3cc889f4f32227d3cc889f4f32227d3cc88ee6b28077359403b9aca001e0e1f2c783a4b41e0f407878410391e11b220784e4711e1607ec7866c911e20144878ae24d1e3bd86479385931e6341687a0be781ea8c70c7b7cedc1f2005707d710a41f963b9c824596d2263040893b516627dcf0989f73c2627dcf0989f73c2627dcf0989f73c2627dcf0989f73c263b9aca01dcd6500ee6b280079e33811e792df479e6fd11e7a98b079ef6a21e7d8ac879feb0a1e82a5947a1ef9a1e914f907a820e21eb1eb447b157141ee3a0607c1c87e1f3aa4987ded8631fb784987f8c44d209ce80089b9af524f8786c9f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b9749f9ee5d27e7b974ee6b28077359403b9aca001ee816987ba192f1ee8dc307ba64241eeaa35c7bb0a261eee0a747bc1bbd1ef45b747befece1f0a0c007c6a5e21f2c42107d241d01f6a2cb87e6aa191fdb5804805d81b2038a8e082a4527227a7d3094114d227f327549fcc9d527f327549fcc9d527f327549fcc9d527f327549fcc9d53b9aca01dcd6500ee6b28007d7f52e1f6012987d81c951f6102dc7d879571f633ea07d93ded1f66e3707da6f1f1f6f4d2c7df0a591f8bcb947e6e5201fb6c4047f55a5b2002b01c810d487207f3f48826973e20b6c52c8a204362511ad24a00036628000d98a00036628000d98a00036628000d98a00036628000d98ee6b28077359403b9aca001fe59c807f973c31fe61ee47f9a6141fe757a07fa1ffe1fea0a987faf2d51fee39e47fcb1ef1ffd9480802f8e3201aabc080cf25c2050af9881ecd0120b849fc83d06d1210f012884a572522a5ef4894876c7280fbc64a03ef19280fbc64a03ef19280fbc64a03ef19280fbc64a03ef193b9aca01dcd6500ee6b280081c94e120727c0c81caf5d207321e481cf0442074bb3481d85f12077adf481e7131207d73a0821958b20934698828415820b7ff4c834c5c520fac15c84d0b29216fe158862a38521a477308b511e825332d9ca0822d628208b58a0822d628208b58a0822d628208b58a0822d628208b58ee6b28077359403b9aca002111ffd484487c6211252b8844a8c821132360844fbe021151b34845a11721184ea0846ce1021223d5884b69e0213a3ee8853b5cd2167ec988631aad21c1c23887f56652217cba488c4fda23192bc8952301528358b58a0d62d628358b58a0d62d628358b58a0d62d628358b58a0d62d63b9aca01dcd6500ee6b28008727f3021ca13a48728e9721ca7800872b6c221cb7a2c8731c7421cdab14873cc8f21d1763c875adea21e069c487aedf721fda0e88851ca822355d98899876022a196a88aef31522d4c7508de9b0925645590a141eaf28507abca1c102c287040b0a1c102c287040b0a1c102c287040b0ee6b28077359403b9aca002297e5188a5fd39229810548a60f5e229886a08a63f342299bf248a6b1dd229c14548a7768322a195488aa599c22b36a708b0991b22d6bcc88bceffd231f7bc48d6b5712374cd208e352df23fa1b2c9615ae82870db24a1c36c92947ecb4a51fb2d2947ecb4a51fb2d2947ecb4a51fb2d3b9aca01dcd6500ee6b28008dd50a023754cac8dd57bf23757e9c8dd6c9f237606c08dda54523776db48de21d92379f29c8df219623825f188e2d14523972b648ea3ae423c1d64c8fa13e72423896c90f501a24553e089259a8125a9e454a2525472894951ca87e62e2a1f98b8a87e62e2a1f98b8a87e62e2a1f98b8ee6b28077359403b9aca002471621c91c59e9247172a091c61c52471a97c91c78cd24723cac91cb9362473cc1891d3a7b2476c1b491e9ae424827ea0922c10b2499e4a892b918c24ceec8c94281402523794c94ebc61255c8f2c975b8b828c0bfb8a302fee2af744bcac8624b2b21892cac8624b2b21892cac8624b3b9aca01dcd6500ee6b280096a167c25a85d8896a192625a8725096a229e25a8b3dc96a3d3925a96bd896a87fc25ab079c96b22e425af6ff096d60fd25bd0cc497225d325d9aa6c97d37d72628f5bc990891e2659119499e664026df4e2ca4ab473292ad1ccaf3bc302c543ec4b150fb12c543ec4b150fb12c543ec4ee6b28077359403b9aca002700a43c9c0299c2700aaac9c02cc92700c3089c037cc27010cb09c057262701e1989c0a58c2703ca189c17e3e270a71c09c43b1d2719c1d49c9e42d273d39e89da74ce2782b9309e6453227b87928a066b6129d53da4a754f692ca69cc0b61bd162e6af368b9abcda2e6af368b9abcda3b9aca01dcd6500ee6b2800a319eec28c67cd4a319fbe28c68350a31a30028c69c74a31ae3628c6e890a31cf8728c7bcdca3226a128ca128ca33468d28d240dca3639cd28e33238a3cb0132915ef98a4ba22629444a38a589eab29c14730abd5e532af5794cb5f92312eb9a9f0c21c570308715c0c21c570308715c0ee6b28077359403b9aca002b0a6548ac299702b0a66a4ac29a222b0a6c2cac29ce52b0a8264ac2a7022b0ac95cac2c57b2b0b9fb8ac31efa2b0e506cac476f52b170cb8ac792b42b285158ad008222b586738adb610e2b8a6b70af9a95e2cab5bd8b2ad6f62e55f4c8c01b68132a33814ca8ce0532a33814ca8ce053b9aca01dcd6500ee6b2800b6ec2d02dbb0b68b6ec2ee2dbb0c68b6ec3702dbb1070b6ec5762dbb20a4b6ecd8e2dbb5cccb6ee8502dbc1e8cb6f42792dbec9d0b70a34b2dc8a46cb73c9ce2dda4154b7c8be02e069b78b8888282e7b9688bbdf3bf2ef7cefcbcc82db31bdf418d2fd69b34bf5a6cd2fd69b34bf5a6cee6b28077359403b9aca00318aa164c62a85d318aa194c62a87a318aa280c62a8ed318aa620c62aabd318ab4a0c62b1fc318aee98c62cbac318bbbfcc632f18318ed78cc64c2f93198035cc67f65031ad1318c702f3d31d4f87cc8828513296e3d4ca5b8f53296e3d4ce120133785aaa4df334ba37ccd2e8df334ba3b9aca01dcd6500ee6b2800d9fb92a367ee4acd9fb92e367ee4dcd9fb946367ee598d9fb9a5367ee890d9fbb22367ef470d9fc111367f23ecd9fd8d1367fe1f0da037ce3682d9d8da1b3c1368c2b54da480cb36a4d58cdad1da636e205dcdd1e79937479e64dea5cfc384f56a4eb270ef3cfda508faf78873ebde21cfaf788777359403b9aca003f940ab8fe502ae3f940abcfe502b43f940aecfe502ca3f940b9cfe503223f940e64fe504853f941978fe50a0f3f9445ccfe5203b3f94f71cfe578e33f97bc60fe6db803f9ed808fea67373fb7446cff6a23f402076d50081db5406ffcfd04b77af426521d5107a76e4b4a42892d290a24b4a4289dcd6500ee6b28013de43574f790d5d3de43574f790d653de435c4f790d893de436c4f790e0d3de43b04f7910253de44bc4f7918853de48ed4f793a113de59b04f79c02d3de9cbe4f7bd89d3dfa8f74f843a613e3d9d94fa5c1713f49d624fd275894058a0850aafe25476177f53c4c8e15f5a8bd5bb30f6598b7b2577359403b9aca0077359405dcd650177359405dcd650277359411dcd65087735943ddcd651e773594f1dcd6578773597bddcd66dd7735a2e9dcd6c747735cf9ddcd82ce7736826ddcddc3677394db1dcf41d777447ab5dd4d85a77712ecdddc4bb377ac52d9e088981790b1451eb4969c7e38bad611d1ae48f0d18027bc86abee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dLow : ℕ := 0x6bb568d1aeb94706ba40e61ae5ca8c6b874e31adc8d106b550dd1acb91b86af903a1aae3fe86a662841a77962c68ec6d219e87974659633018b14584609d6a317d6a8205e66d53171be5485ac8c04160b91cc543d9f6150f67d8543d9f601c0c9b4070326d01c0c9b4070326d01c0c9b4070326d01c0c9b4070326d1b22d8fc6c851381b1ee3dc6c6f6a21b1825d06c4cc951b0c53bc6c0cdbd1af665a86b9b70b1ad4c8b06adafbf1a7dd38068c0ad819b3018863fae931874cf54609073a17e72a145da568416ffa4d859641a51583e28c560f8a31583e28c075601301d5804c075601301d5804c075601301d5804c075601301d5804c6d691e91b58d9d46d5aa751b53d08c6d413061b4b9af86d144131b3c5f3c6cc090b1b211e206c3e1701af3ea146afc0491a75050067f3f2f194ea6586312ed8187408f460dc58817b9461c5d3e43916a8f2a0574f3a615d3ce98574f3a603ab009c07919fb01e467ec07919fb01e467ec07919fb01e467ec07919fb1b991b7c6e5f5561b95d9ac6e4cd321b8fe5546e2df111b854dc86df449b1b717be06d8c25d1b51fb406ce31521b084ccc6b09c3d1a502cb866a20be191e980063379651890f2c0604c8af17a96d845c0b3d0162dab3858b6ace162dab38160203b0220f4ec0883d3b0220f4ec0883d3b0220f4ec0883d3b0220f4ec6f6b4241bd9b0146f5f9ec1bd577606f497631bce3c7c6f21ad11bc0a6506ed6d6c1ba7dc346e5d7421b804f8c6d515431b12c0186a99d6f1a05b6b065ef2ee192b194c63b899e18705674601a84f176002f85a2b7bc168adef05a2b7bc0756013808d48fb023523ec08d48fb023523ec08d48fb023523ec08d48fb1c1e5a9070757411c1bc5c4706624d1c16a4a8704b2871c0d5584701815c1bfbb9046fb9ece1bde8d886f259121ba1d5d46d927041afe67d46992cfa19dac8f066285a1194d23b0633d4eb18659e745efc00c16e9dc285ba770a16e9dc2824ae062023fcda808ff36a023fcda808ff36a023fcda808ff36a023fcda87194b3f1c645030718ba2b1c60dfe87178c4f1c5a9ce4715617e1c4eab40711410d1c38680870a44511c1593206fc99d81bb9b3ec6d6747e1ac76e7868f60e019ecd11466bf79019320e3c63216411821bac05d325ae174c96b85d325ae0b0101d809598910256624409598910256624409598910256624409598911cae187872b56661cac1f4c72a92551ca7d010729200a1c9fc61472657b61c905b0872118e51c75a67c718e5881c44a07c70422861bb71a146cb0ad51aa2405c694637c1a149b1c665b2c6192d15e06219de717b153945ec54e517b15394335a08902625a00098968002625a00098968002625a00098968002625a0073eb25c1cfa262473e45cb1cf773e873d4c251cf2248073b720e1ce7d4a4737dd3d1cd428e073182e31cb5364472693ac1c6b05dc70612da1b951f506c2cd161aba81ec69f63c619ffbf14665827718ef6b9860691e4181a479060691e40eac027409ef21a027bc86809ef21a027bc86809ef21a027bc86809ef21a1d4f4b0c753b0761d4ddda07531bc11d4a6480751e7911d43a4c874f8a761d36761474af9291d1e7528743ad221cf7c6ac7336e6c1c824eb4701e5b71b7dabe46cb3e5e1af006a469c8da81a08816865878c9188cbf1c6232fc7188cbf1c42060b102b594d00ad653402b594d00ad653402b594d00ad653402b594d076abefe1daa8a8476a73c11da895e0769b1801da445fc7682c9f1d9bb2ac7652bd11d8ae5d075f8c1c1d6f588c75706f11d37ab3473d059b1c826e286fe20cc1ba7d0c46dab77c1aed0dec6a0d62d19dcba70641e59a19079668641e59a125703100ba153102e854c40ba153102e854c40ba153102e854c40ba15311e0c86547830a641e0b9330782a3ba1e08fa24781afae1e03920477fc32c1df8b9c077bf0901de3d0147756d031dc5a528769c65c1d6bbfd0740e6d61c79b06070a3f7d1bec0b206db8ec71b0485e469779e81988c39866230e61988c39850b20d8030e80800c3a020030e80800c3a020030e80800c3a020030e808079de1461e773a3479db1581e75f66c79d27ac1e72a77079bf9381e6bdc107998f711e5e294c794c2811e4586b478e00e11e1fd84c77b59931d8f8c5c74168591cb4eef871dff091bfa2c206e41dba1ae9d8a46852d271a14b49c6852d27160203b00d3ed78034fb5e00d3ed78034fb5e00d3ed78034fb5e00d3ed781ee713487b9b5a31ee67d347b9783e1ee4c4e47b8c3551ee0b2807b7484d1ed831b87b4419f1ec6bfa87ae6d171eadc6847a70a591e72de78787e5ef1d95acc47513e961d0807847228de01c2082486de79011aa4bffc6a92fff1aa4bffc5f5e1000367ee480d9fb920367ee480d9fb920367ee480d9fb920367ee487d7c3c31f5edd307d7a6471f5e2e047d7536b1f5bd26c7d677de1f56c3447d4a0311f4c4c807d0baa91f3646f47cab1691f201a5c7c020621eb86dec78ba0bd1dddd088768376d1d230db072e561e1c12ba346cf658b1b3d962c6cf658b19ad044c0e7319b039cc66c0e7319b039cc66c0e7319b039cc66c0e7319b1fe4fe707f934fc1fe49a107f910851fe38f107f893f71fe09af47f77a0a1fda1ef07f527461fcc3b987f024bd1fb582847ead1771f91ea307d510d71ed6a36c7a17c401e48fe2c772cb8a1d6178f072eb6ab1be5b6a46f96da91be5b6a46e0a12707398cd80fe502a03f940a80fe502a03f940a80fe502a03f940a881c75f32071b43081c60d820713b6081c2bba206fa7d881b8ba5206bdf7881a22f42063b614817136e2051a824811c2dc203d3f3480a42721ff5ac487e12ff51f340d687bdc6a51e794a90783e5561d68f714724f4c31c93d30c724f4c31c93d30c2b594d1041c548c1071523041c548c1071523041c548c10715232111a330844619921115e3884449132110b9bc843fa73210ead5c843306e2109e73c841707120ff5b0c83d755420ebb85883899c320d291dc82a70cf2046f7987fd914b1fb952587cee0951ed1cd1c78acbb61d560ad075582b41d560ad075582b40e7319b012570310495c0c412570310495c0c412570310495c0c48726eda21c9a544872615b21c957d8872427a21c86ec8871dbfb21c5e5d4870e1e921c0157886eae1221b2767c86a3a1121a01f0c864f40521756de8848a35220d1dadc82565462017c5147eb83f71f07719878c93641e324d9078c93641e324d90483f807052ed9e814bb67a052ed9e814bb67a052ed9e814bb67a2297b9e88a5ea7a229791d08a5dbb2229737108a5b29e2296073c8a535942292f1408a40af3228bd2fc8a13ca2227bfee889cf1e0226a005889533eb221350e4870a79e218b5920843624720a3d3e47ff4d681f2811987ca04661f2811987ca046615aca68816b4df305ad37cc16b4df305ad37cc16b4df305ad37cc8dd49ed23751cfc8dd42f02374f1948dd327d237481e08dcfd8c23730f948dc6656236f6f788db01b92366983c8d7914b2356a3908d39cd5233ffab88c42c8c22bfffc48a4973722148cd886ab5e82104395c80bc555202f155480bc555202f15546525b3e05f5e10017d784005f5e10017d784005f5e10017d7840247152dc91c532c247141b491c4bd12471146491c396a247091d491bf98c246ed6e091b4e81246ab358919b764245f3aa09160ed92450f3c09117260242aa9888f67dc723bba3e88cfbe1622d5432088ba937215980d48566035215980d485660351ce633641a7daf1069f6bc41a7daf1069f6bc41a7daf1069f6bc496a141a25a84c5896a114c25a8389096a094a25a802f0969f1c025a74d8c9699f1d25a53ee8968d14f25a0502096696d525942c1096368702583842095aeb04252ded60943e68b24a8be0c910d56b239cb7688b1e4d822c793608b1e4d822c79360820be740d3ed78c1fca05507f281541fca05507f281541fca05527009ebc9c0270f270097d89c023f3270082a09c01ac1270042589bffc1826ff58789bf9a3a26fce9209beaccf26f648249bc3d2a26eb2fb89b889cd26cda9389a7cd882680e2ec98cb9b125d53acc94d9e4c24615528918554a24615528918554a241fc03c4f790d50883d3b4220f4ed0883d3b4220f4ed0883d3b4a319e4128c677c0a319d5c28c6711ca319a5d28c65b7ca3190ca28c612e8a316d1628c50ecca31006528c278d0a2fe55628bb53a4a2da03728aec860a279a62287d5ccca17c266282d42fc9f7535527529b8899f5de0267d778099f5de0267d778099f5de01a7daf1c2b594d10ad653442b594d10ad653442b594d12b0a6428ac298eb2b0a62b4ac298312b0a5d24ac2959b2b0a49b0ac28c862b0a034cac268ec2b08f80cac1fd972b0653b0ac0d6452affa2c4abe5bee2aedeb84ab5ce4e2ab8e604aa764d02a646648a7f38772927bdd4a49ef752927bdd4a49ef752927bdd484746b80d3ed78c34fb5e30d3ed78c34fb5e30d3ed78cb6ec2b22dbb0a9cb6ec2922dbb099cb6ec2102dbb0590b6ec00d2dbaf674b6eb8802dbabb10b6e9ac92db9cb80b6e34012db73dc4b6d2ebf2db02658b6a79542d9a81a4b5f0b9c2d6448a4b545d292d17327cb10839d2c420e74b10839d2c420e74b10839d27bc86a83b9aca00ee6b2803b9aca00ee6b2803b9aca0318aa124c62a844318aa0e8c62a827318aa000c62a7b3318a9c68c62a5e6318a8e00c629eb3318a5458c6281e031896dd0c621d783186f788c60f987317f3384c5d68703160675cc5220643135ad90c436ca130876a5cc21da97303c2728bebc2002faf0800b96fc9c1dcd65004f790d513de43544f790d513de4354d9fb921367ee47cd9fb91b367ee44cd9fb904367ee394d9fb8a8367ee0b0d9fb736367ed528d9fb16f367ea6f4d9f9a57367dee30d9f3df5367b9c70d9e15653672e81cd99ba88364f0454d91454d362c2ec4d77e4dc35df9370d6fd7b63497a32cd09dc30342770c0b2d05e017d784005f5e10017d784005f5e1003f940aa4fe502a83f940a98fe502a23f940a70fe5028e3f9409c8fe5023a3f94072cfe500ed3f93fcbcfe4fbb53f93d304fe4e6d93f932c20fe493663f909090fe3459e3f862244fde0e783f6e4ac0fd830283f2f458cfcbd1633f02b848f96c29d3d4ec124ee6b2803b9aca00bebc20027bc86a89ef21aa27bc86a93de43554f790d513de43544f790d493de43504f790d2d3de43414f790cb53de43054f790ad93de42174f7903653de3e5d4f78e5993de2f774f786e613ddf3dc4f76918d3dd05714f6f1e313d94bc44f652f113d45e184f5178613ca65124edc8d3938eca484d22ab0d2a05f2047868c00ee6b2803b9aca00ee6b28077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359401dcd650077359403b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00ee6b2803b9aca00

private def dIdx (p : ℕ) : ℕ := (0x207df7df79e79e79e79e79e79e79e75d75d71c6db6db69a6596596186186186185d75d75d75965965555555555144d34d34924924924514104104103cf3cf3cf38e38e34d30c30c2cb2cb2cb28a2492492492082081c71861861451041040c3082040000 >>> (6*p)) % 64

private def dPrim (i : ℕ) : ℕ := (0x167d53db6313d08f3c1a3093958ed35c402677fbbd600002bf2f5f313b1784cac2b5cf9532aa6cfa27dfc0f200000058971a1a5c1b26e726a401f6937c462b9c3460e00000000c8b33456e751e6dc181b3405d60e36c1f2dee0000000001d75e6cd57f93bb8f7cba04c033ccd527ce600000000000467c2cfc0981c1216b2c9043055a7138320000000000000af2fa8f8a2d02a93ae69c9f8987d5efe000000000000001bc0946e5bb173bc25c4b8131ab10260000000000000000493e3b3316f15babef8dc622959e6000000000000000000d2ad3fdadd5191c088c8b2b9c560000000000000000000289cc55e9fde5ff3c401ad3f92000000000000000000000839acd59846f644d034300ce00000000000000000000001cd849101d06e161897b65e000000000000000000000000680107702ef85b83bd3b2000000000000000000000000018d63744d1e73fe25366000000000000000000000000000683ba8ff3e8b8a015e00000000000000000000000000001c443f2f861d29c3a00000000000000000000000000000088886ffdb34469200000000000000000000000000000002e7ab3bddafc0e00000000000000000000000000000000114b6c8e15f2a00000000000000000000000000000000006bfc675e31a000000000000000000000000000000000002eb25636920000000000000000000000000000000000001819faf2e00000000000000000000000000000000000000d4c208600000000000000000000000000000000000000094016a00000000000000000000000000000000000000007ca2e00000000000000000000000000000000000000000754e0000000000000000000000000000000000000000009060000000000000000000000000000000000000000000d200000000000000000000000000000000000000000001e000000000000000000000000000000000000000000006000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001 >>> (180*i)) % (2^180)

private def dShift (i : ℕ) : ℕ := (0x87777777777777666666655555443321 >>> (4*i)) % 16

private def dRead (A i j : ℕ) : ℕ := (A >>> (30*(33*i+j))) % 1073741824

def ru (p j : ℕ) : ℕ := dRead dUp (dIdx (min p 132)) (min j 32)

end OMA.A342100

namespace OMA.A342100

private def dAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && dAll f n

private def dSmall (i : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n+1, x, c =>
    let y := x + 1
    let d := if Nat.gcd (dPrim i) y == 1 then c + 1 else c
    let j := Nat.log2 y
    decide (y * dRead dLow i j ≤ d * 1000000000) &&
      decide (d * 1000000000 ≤ y * dRead dUp i j) &&
      dSmall i n y d

private def dMono (i j : ℕ) : Bool :=
  decide (dRead dLow i j ≤ dRead dLow i (j+1)) &&
  decide (dRead dUp i (j+1) ≤ dRead dUp i j)

private def dLarge (p i k j : ℕ) : Bool :=
  let z := 2^j
  let a := j - dShift i
  decide (2^a * p ≤ z) &&
  decide (dRead dLow k j = 0 ∨ dRead dLow k j * p + dRead dUp i a ≤ dRead dLow i j * p) &&
  decide (dRead dUp i j * (p*z) ≤ dRead dUp k j * (p*z) + dRead dLow i a * (z-p))

private def dStep (p : ℕ) : Bool :=
  let i := dIdx p
  let k := dIdx (p+1)
  if p.Prime then
    (dPrim k == dPrim i * p) &&
    dAll (dMono k) 10 &&
    dAll (fun j => dLarge p i k (j+10)) 23 &&
    dSmall k 1023 0 0
  else i == k

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem dChecked :
    dAll (fun p => dStep (p + 2)) 130 = true := by decide +kernel

end OMA.A342100

namespace OMA.A342100

private def dCount (p x : ℕ) : ℕ := ((Finset.Icc 1 x).filter (Rough p)).card

private def dBounds (p i j x : ℕ) : Prop :=
  x * dRead dLow i j ≤ dCount p x * 1000000000 ∧
  dCount p x * 1000000000 ≤ x * dRead dUp i j

private def dExact (p : ℕ) : Prop :=
  ∀ x : ℕ, 1 ≤ x → (Rough p x ↔ (dPrim (dIdx p)).Coprime x)

private def dValid (p : ℕ) : Prop :=
  ∀ j ≤ 32, ∀ x : ℕ, 2^j ≤ x → dBounds p (dIdx p) j x

private theorem dAll_at {f : ℕ → Bool} {n : ℕ} (h : dAll f n = true)
    (j : ℕ) (hj : j < n) : f j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [dAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
    · exact h.1
    · exact ih h.2 hlt

private theorem dCheck_at (p : ℕ) (hp : 2 ≤ p) (hp' : p < 132) : dStep p = true := by
  have h := dAll_at dChecked (p-2) (by omega)
  rwa [Nat.sub_add_cancel hp] at h

private theorem dMono_at {i : ℕ} (hm : dAll (dMono i) 10 = true)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 10) :
    dRead dLow i a ≤ dRead dLow i b ∧ dRead dUp i b ≤ dRead dUp i a := by
  induction b,hab using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ b _ ih =>
    have h := dAll_at hm b (by omega)
    simp only [dMono,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hl,hu⟩ := ih (by omega)
    exact ⟨hl.trans h.1,h.2.trans hu⟩

private theorem dShrink {p i a b x : ℕ} (hm : dAll (dMono i) 10 = true)
    (hab : a ≤ b) (hb : b ≤ 10) (h : dBounds p i b x) : dBounds p i a x := by
  obtain ⟨hl,hu⟩ := dMono_at hm hab hb
  exact ⟨(Nat.mul_le_mul_left x hl).trans h.1,h.2.trans (Nat.mul_le_mul_left x hu)⟩

private theorem dCount_add {p : ℕ} (he : dExact p) (x : ℕ) :
    (if Nat.gcd (dPrim (dIdx p)) (x+1) == 1 then dCount p x + 1 else dCount p x) =
    dCount p (x+1) := by
  have hi : Finset.Icc 1 (x+1) = insert (x+1) (Finset.Icc 1 x) := by
    ext y
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hx : x+1 ∉ (Finset.Icc 1 x).filter (Rough p) := by simp
  have hc := he (x+1) (by omega)
  change Rough p (x+1) ↔ Nat.gcd (dPrim (dIdx p)) (x+1) = 1 at hc
  unfold dCount
  rw [hi, Finset.filter_insert]
  simp only [beq_iff_eq,← hc]
  split <;> simp [Finset.card_insert_of_notMem hx]

private theorem dSmall_at {p : ℕ} (he : dExact p) (n x : ℕ)
    (h : dSmall (dIdx p) n x (dCount p x) = true) :
    ∀ y : ℕ, x < y → y ≤ x+n → dBounds p (dIdx p) y.log2 y := by
  induction n generalizing x with
  | zero => intro y hy hy'; omega
  | succ n ih =>
    rw [dSmall] at h
    simp only [dCount_add he,Bool.and_eq_true,decide_eq_true_eq] at h
    intro y hy hy'
    rcases Nat.eq_or_lt_of_le (show x+1 ≤ y by omega) with rfl|hlt
    · exact h.1
    · exact ih (x+1) h.2 y hlt (by omega)

private theorem dFloor (x p z : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x) :
    x * (z-p) ≤ (x/p) * (p*z) := by
  have hy : x ≤ (x/p+1)*p :=
    Nat.le_of_lt ((Nat.div_lt_iff_lt_mul hp).mp (by omega))
  have h1 := Nat.mul_le_mul_right z hy
  have h2 := Nat.mul_le_mul_left p hz
  have h3 := congrArg (x * ·) (Nat.sub_add_cancel hpz)
  nlinarith only [h1,h2,h3]

private theorem dLower (x p L l u a b : ℕ) (hp : 0 < p)
    (h : l = 0 ∨ l * p + u ≤ L * p)
    (h₁ : x * L ≤ (a+b) * 1000000000) (h₂ : b * 1000000000 ≤ x / p * u) :
    x * l ≤ a * 1000000000 := by
  rcases h with rfl|h
  · simp
  apply Nat.le_of_mul_le_mul_right _ hp
  have ha := Nat.mul_le_mul_left x h
  have hb := Nat.mul_le_mul_right p h₁
  have hc := Nat.mul_le_mul_right p h₂
  have hd := Nat.mul_le_mul_right u (Nat.div_mul_le_self x p)
  nlinarith only [ha,hb,hc,hd]

private theorem dUpper (x p z U v w a b : ℕ) (hp : 0 < p) (hpz : p ≤ z) (hz : z ≤ x)
    (h : U * (p*z) ≤ v * (p*z) + w * (z-p))
    (h₁ : (a+b) * 1000000000 ≤ x * U) (h₂ : x/p * w ≤ b * 1000000000) :
    a * 1000000000 ≤ x * v := by
  have haux : x * U ≤ x * v + x/p * w := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hp (hp.trans_le hpz))
    have ha := Nat.mul_le_mul_left x h
    have hb := Nat.mul_le_mul_right w (dFloor x p z hp hpz hz)
    nlinarith only [ha,hb]
  linarith


private theorem dLarge_at (p : ℕ) (hp : p.Prime) (hv : dValid p)
    (hl : dAll (fun j => dLarge p (dIdx p) (dIdx (p+1)) (j+10)) 23 = true)
    (j : ℕ) (hj : 10 ≤ j) (hj' : j ≤ 32) (x : ℕ) (hx : 2^j ≤ x) :
    dBounds (p+1) (dIdx (p+1)) j x := by
  let a := j - dShift (dIdx p)
  have hc := dAll_at hl (j-10) (by omega)
  rw [Nat.sub_add_cancel hj] at hc
  simp only [dLarge, Bool.and_eq_true, decide_eq_true_eq] at hc
  have haz : 2^a * p ≤ 2^j := hc.1.1
  have hpz : p ≤ 2^j := (Nat.le_mul_of_pos_left p (show 0 < 2^a by positivity)).trans haz
  have hax : 2^a ≤ x/p := (Nat.le_div_iff_mul_le hp.pos).mpr (haz.trans hx)
  obtain ⟨hlx,hux⟩ := hv j hj' x hx
  obtain ⟨hla,hua⟩ := hv a ((Nat.sub_le _ _).trans hj') (x/p) hax
  have hs : dCount p x = dCount (p+1) x + dCount p (x/p) := roughsplit p x hp
  rw [hs] at hlx hux
  exact ⟨dLower _ _ _ _ _ _ _ hp.pos hc.1.2 hlx hua,
    dUpper _ _ _ _ _ _ _ _ hp.pos hpz hx hc.2 hux hla⟩

private theorem dPrime_step (p : ℕ) (hp : p.Prime) (h : dStep p = true)
    (he : dExact p) (hv : dValid p) : dExact (p+1) ∧ dValid (p+1) := by
  simp only [dStep,hp,if_true,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨hprim,hm⟩,hl⟩,hs⟩ := h
  have he' : dExact (p+1) := by
    intro x hx
    rw [hprim, Nat.coprime_mul_iff_left, hp.coprime_iff_not_dvd,
      rough_succ_iff hx hp,he x hx]
  refine ⟨he',?_⟩
  intro j hj x hx
  by_cases hj' : 10 ≤ j
  · exact dLarge_at p hp hv hl j hj' hj x hx
  by_cases hx' : 2^10 ≤ x
  · exact dShrink hm (by omega) le_rfl (dLarge_at p hp hv hl 10 le_rfl (by omega) x hx')
  · have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    have hjx := (Nat.le_log2 hx0.ne').mpr hx
    have hx10 : x.log2 ≤ 10 := ((Nat.log2_lt hx0.ne').mpr (lt_of_not_ge hx')).le
    have hh : dCount (p+1) 0 = 0 := by simp [dCount]
    have hs' : dSmall (dIdx (p+1)) 1023 0 (dCount (p+1) 0) = true := by
      rw [hh]
      exact hs
    exact dShrink hm hjx hx10 (dSmall_at he' 1023 0 hs' x hx0 (by omega))

private theorem dBase : dExact 2 ∧ dValid 2 := by
  constructor
  · intro x _
    have hi : dPrim (dIdx 2) = 1 := by decide
    rw [hi]
    exact iff_of_true (fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
      (Nat.coprime_one_left x)
  · have h : dAll (fun j => (dRead dLow (dIdx 2) j == 1000000000) &&
        (dRead dUp (dIdx 2) j == 1000000000)) 33 = true := by decide
    intro j hj x _
    have h' := dAll_at h j (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at h'
    have hc : (Finset.Icc 1 x).filter (Rough 2) = Finset.Icc 1 x :=
      Finset.filter_true_of_mem (fun _ _ q hq => (Nat.mem_primeFactors.mp hq).1.two_le)
    simp [dBounds,dCount,hc,Nat.card_Icc,h'.1,h'.2]

private theorem dValid_all (p : ℕ) (hp : 2 ≤ p) (hp' : p ≤ 132) :
    dExact p ∧ dValid p := by
  induction p,hp using Nat.le_induction with
  | base => exact dBase
  | succ p hp ih =>
    obtain ⟨he,hv⟩ := ih (by omega)
    have h := dCheck_at p hp (by omega)
    by_cases hpr : p.Prime
    · exact dPrime_step p hpr h he hv
    · simp only [dStep,hpr,if_false,beq_iff_eq] at h
      constructor
      · intro x hx
        rw [← h,rough_composite hpr]
        exact he x hx
      · intro j hj x hx
        have hc : dCount (p+1) x = dCount p x := by
          have hf : (Finset.Icc 1 x).filter (Rough (p+1)) =
              (Finset.Icc 1 x).filter (Rough p) := by
            ext m
            simp only [Finset.mem_filter,rough_composite hpr]
          exact congrArg Finset.card hf
        unfold dBounds
        rw [hc,← h]
        exact hv j hj x hx

theorem ru_spec (p j x : ℕ) (hx : 2^j ≤ x) :
    (((Finset.Icc 1 x).filter (Rough p)).card:ℚ) * 10^9 ≤ x * (ru p j:ℚ) := by
  have h : dCount p x * 1000000000 ≤ x * ru p j := by
    by_cases hp : p < 2
    · have hidx : dIdx (min p 132) = dIdx 2 := by
        have h : p = 0 ∨ p = 1 := by omega
        rcases h with rfl|rfl <;> decide
      have h₂ : dCount p x ≤ dCount 2 x := by
        apply Finset.card_le_card
        intro m hm
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1,
          fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le⟩
      unfold ru
      rw [hidx]
      exact (Nat.mul_le_mul_right _ h₂).trans
        (dBase.2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
    · have h₁ : dCount p x ≤ dCount (min p 132) x := by
        apply Finset.card_le_card
        intro m hm
        obtain ⟨hm,hr⟩ := Finset.mem_filter.mp hm
        exact Finset.mem_filter.mpr ⟨hm,fun q hq => (min_le_left p 132).trans (hr q hq)⟩
      exact (Nat.mul_le_mul_right _ h₁).trans
        ((dValid_all (min p 132) (by omega) (by omega)).2 (min j 32) (by omega) x
          ((Nat.pow_le_pow_right (by omega) (min_le_left j 32)).trans hx)).2
  norm_num
  exact_mod_cast h

end OMA.A342100

namespace OMA.A342100

def direct (p L d : ℕ) : ℕ :=
  ru p (Nat.log2 (L/d))*1000/d+1

def smallR (p L d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let v := smallR p L d n
    if n == 0 || p ≤ smallFac (n+1) then
      (v.1+1, max v.2 ((v.1+1)*1000000000000 / max L (d*(n+1)) + 1))
    else v

def falling (p a b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => falling p a b k * ((b-a)*p-b*k)

def momentB (p a b H d : ℕ) : ℕ :=
  let k := min 7 (((b-a)*p-1)/b)
  let m := p^(k+1)
  if H ≠ 0 ∧ H < d*m then 0 else
    min (direct p (d*m) d)
      (ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k /
      (1000000000000000^k * falling p a b k * d) + 1)

def leftCode (c : ℕ) : ℕ :=
  if c%8 = 4 then c >>> 6 else
  if c%8 = 5 then (c >>> 3) % 8 else
  if c%8 = 6 then c >>> (11+(c >>> 3)%256) else
  c >>> (23+(c >>> 3)%1048576)

def rightCode (c : ℕ) : ℕ :=
  if c%8 = 5 then c >>> 6 else
  if c%8 = 4 then (c >>> 3) % 8 else
  if c%8 = 6 then (c >>> 11) % (1 <<< ((c >>> 3)%256)) else
  (c >>> 23) % (1 <<< ((c >>> 3)%1048576))

def cost (L H : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,p,_,_,_,d,_ => direct p L d
  | n+1,p,a,b,i,d,c =>
    if c%8 = 0 then direct p L d else
    if c%8 = 1 ∧ H ≠ 0 ∧ H/d ≤ 128 then (smallR p L d (H/d)).2 else
    if c%8 = 2 ∧ i = 0 ∧ a < b then min (direct p L d) (momentB p a b H d) else
    if p < 997 then
       cost L H n (pn p) (a * geom p i) (b*p^i) 0 d (leftCode c) +
       cost L H n p a b (i+1) (d*p) (rightCode c)
    else direct p L d

end OMA.A342100

namespace OMA.A342100

private def roughN (p x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter (Rough p)).card

private theorem le_roughN (p a b i x : ℕ) : PowCount p a b i x ≤ roughN p x := by
  apply Finset.card_le_card
  intro m hm
  obtain ⟨hx,hp,-⟩ := Finset.mem_filter.mp hm
  exact Finset.mem_filter.mpr ⟨hx,hp⟩

private theorem round_up (u v : ℕ) (hv : 0 < v) : u ≤ (u / v + 1) * v := by
  have ht := Nat.div_add_mod u v
  have hl := Nat.mod_lt u hv
  rw [add_mul,one_mul,mul_comm (u / v)]
  omega

theorem direct_spec (p a b i L d x : ℕ) (_hp : p.Prime) (hd : 0 < d) :
    PowCount p a b i x * 1000000000000 ≤ direct p L d * max L (d*x) := by
  let y := max (L/d) x
  have hx : x ≤ y := le_max_right _ _
  have hx' : roughN p x ≤ roughN p y := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hm,hp⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl,hu.trans hx⟩,hp⟩
  have hy : d*y ≤ max L (d*x) := by
    unfold y
    rw [mul_max_of_nonneg _ _ (by omega : 0 ≤ d)]
    exact max_le_max (Nat.mul_div_le L d) le_rfl
  by_cases hy0 : y = 0
  · have hx0 : x = 0 := by omega
    simp [hx0,PowCount]
  have hlog : 2^(L/d).log2 ≤ y := by
    by_cases h : L/d = 0
    · rw [h,Nat.log2_zero,pow_zero]
      omega
    exact (Nat.log2_self_le h).trans (le_max_left _ _)
  let r := ru p (L/d).log2
  have hr : roughN p y * 1000000000 ≤ y * r := by
    have H := ru_spec p _ y hlog
    norm_num at H
    exact_mod_cast H
  calc
    _ ≤ roughN p y * 1000000000000 :=
      Nat.mul_le_mul_right _ ((le_roughN p a b i x).trans hx')
    _ = roughN p y * 1000000000 * 1000 := by rw [mul_assoc]; rfl
    _ ≤ y * r * 1000 := Nat.mul_le_mul_right _ hr
    _ = r * 1000 * y := by ac_rfl
    _ ≤ ((r * 1000 / d + 1) * d) * y :=
      Nat.mul_le_mul_right _ (round_up _ _ hd)
    _ = direct p L d * (d*y) := by rw [mul_assoc]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hy

private theorem small_test (p n : ℕ) (hn : n+1 ≤ 128) :
    (n == 0 || p ≤ smallFac (n+1)) = true ↔ Rough p (n+1) := by
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,
    smallFac_spec (n+1) (by omega) hn]
  constructor
  · rintro (rfl|ha) q hq
    · simp at hq
    obtain ⟨pq,hd,-⟩ := Nat.mem_primeFactors.mp hq
    exact ha.trans (Nat.minFac_le_of_dvd pq.two_le hd)
  · intro h
    by_cases hn0 : n = 0
    · exact Or.inl hn0
    exact Or.inr (h _ (Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩))

private theorem roughN_succ (p n : ℕ) :
    roughN p (n+1) = if Rough p (n+1) then roughN p n + 1 else roughN p n := by
  have h : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  have hn : n+1 ∉ (Finset.Icc 1 n).filter (Rough p) := by simp
  unfold roughN
  rw [h,Finset.filter_insert]
  by_cases hr : Rough p (n+1)
  · simp only [if_pos hr,Finset.card_insert_of_notMem hn]
  simp only [if_neg hr]

private theorem smallR_spec (p L d k : ℕ) (hL : 0 < L) (hk : k ≤ 128) :
    (smallR p L d k).1 = roughN p k ∧
    ∀ x ≤ k, roughN p x * 1000000000000 ≤ (smallR p L d k).2 * max L (d*x) := by
  induction k with
  | zero =>
    have he : roughN p 0 = 0 := by
      rw [roughN, Finset.Icc_eq_empty_of_lt (by decide : 0 < 1)]
      simp
    simp [smallR,he]
  | succ k ih =>
    obtain ⟨he,hb⟩ := ih (by omega)
    rw [smallR]
    rw [if_congr (small_test p k hk) rfl rfl,roughN_succ]
    by_cases hr : Rough p (k+1)
    · rw [if_pos hr,if_pos hr,he]
      refine ⟨rfl,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_pos hr]
        exact (round_up _ _ (lt_of_lt_of_le hL (le_max_left _ _))).trans
          (Nat.mul_le_mul_right _ (le_max_right _ _))
      exact (hb x (by omega)).trans (Nat.mul_le_mul_right _ (le_max_left _ _))
    · rw [if_neg hr,if_neg hr]
      refine ⟨he,?_⟩
      intro x hx
      rcases eq_or_lt_of_le hx with rfl|hl
      · rw [roughN_succ,if_neg hr]
        exact (hb k le_rfl).trans (Nat.mul_le_mul_left _
          (max_le_max le_rfl (Nat.mul_le_mul_left _ (Nat.le_succ k))))
      exact hb x (by omega)

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem scale_bound {c A B x d L : ℕ} (h : c*1000000000000*B ≤ A*x)
    (hB : 0 < B) (hd : 0 < d) :
    c*1000000000000 ≤ (A/(B*d)+1)*max L (d*x) := by
  apply le_of_mul_le_mul_right _ (Nat.mul_pos hB hd)
  calc
    c*1000000000000*(B*d) = c*1000000000000*B*d := by rw [mul_assoc (c*_)]
    _ ≤ A*x*d := Nat.mul_le_mul_right _ h
    _ = A*(d*x) := by ring
    _ ≤ (A/(B*d)+1)*(B*d)*max L (d*x) := by
      exact Nat.mul_le_mul (by rw [Nat.succ_mul]; exact (Nat.lt_div_mul_add (Nat.mul_pos hB hd)).le)
        (le_max_right _ _)
    _ = _ := by ring

private theorem weight_eligible {p a b m : ℕ} (ha : a < b) (hm : 1 ≤ m)
    (hr : Rough p m) (hw : b*m ≤ a*(σ 1 m)) : eligible p (1-(2*(a:ℚ)/b)/2) m := by
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  apply eligible_of_abundant p m _ hm hr (by positivity)
  have hc : (b:ℚ)*m ≤ a*(σ 1 m:ℕ) := by exact_mod_cast hw
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hb).mpr (by linarith)

private theorem delta_lt {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    ∀ j ≤ k, (j:ℚ)/p < 1-(2*(a:ℚ)/b)/2 := by
  intro j hj
  have hc : (b:ℚ)*j < (b-a:ℕ)*p := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_left b hj) hk
  rw [Nat.cast_sub ha.le] at hc
  have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
  field_simp
  linarith

private theorem falling_eq {p a b k : ℕ} (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    0 < falling p a b k ∧
    (falling p a b k:ℚ) = (∏ j ∈ Finset.range k, (1-(2*(a:ℚ)/b)/2 - (j:ℚ)/p)) *
      ((b:ℚ)*p)^k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    have h : b*k < (b-a)*p := lt_of_le_of_lt (Nat.mul_le_mul_left b (Nat.le_succ k)) hk
    obtain ⟨hl,he⟩ := ih h
    rw [falling]
    refine ⟨Nat.mul_pos hl (Nat.sub_pos_of_lt h), ?_⟩
    rw [Nat.cast_mul, he, Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha.le,
      Finset.prod_range_succ, pow_succ]
    have hb : (0:ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    have hp0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    have hu : ((b:ℚ)-a)*p - b*k = (1-2*(a:ℚ)/b/2-(k:ℚ)/p) * ((b:ℚ)*p) := by
      field_simp
    rw [hu]
    ring

private theorem moment_ratio (p a b k x : ℕ) (hp : p.Prime) (ha : a < b)
    (hk : b*k < (b-a)*p) :
    Count p a b x * 1000000000000 * (1000000000000000^k * falling p a b k) ≤
      ru p (Nat.log2 p) * 1000 * (b*p*mb p)^k * x := by
  let δ : ℚ := 1 - (2*(a:ℚ)/b)/2
  let R : ℚ := ru p (Nat.log2 p)
  let W := ∏ j ∈ Finset.range k, (δ - (j:ℚ)/p)
  have hc : Count p a b x ≤ ((Finset.Icc 1 x).filter (eligible p δ)).card := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,hr,hw⟩ := Finset.mem_filter.mp hm
    exact Finset.mem_filter.mpr ⟨hx,weight_eligible ha (Finset.mem_Icc.mp hx).1 hr hw⟩
  have hd := delta_lt hp ha hk
  have hw : 0 ≤ W := Finset.prod_nonneg (fun j hj =>
    (sub_pos.mpr (hd j (Finset.mem_range.mp hj).le)).le)
  have hr : ∀ y : ℕ, p ≤ y → (((Finset.Icc 1 y).filter (Rough p)).card:ℚ) ≤ y*(R/10^9) := by
    intro y hy
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (by norm_num)).mpr
      (ru_spec p (Nat.log2 p) y ((Nat.log2_self_le hp.ne_zero).trans hy))
  have hi := moment_rough p x k δ ((mb p:ℚ)/1000000000000000) (R/10^9) hp.two_le
    (mb_spec p x hp.two_le) hd (by unfold R; positivity) hr
  have hc' : (Count p a b x:ℚ) * W ≤
      (x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9) :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hw).trans hi
  have hf : (falling p a b k:ℚ) = W * ((b:ℚ)*p)^k := (falling_eq hp ha hk).2
  have hres : (Count p a b x:ℚ) * 1000000000000 * (1000000000000000^k * (falling p a b k:ℚ)) ≤
      R * 1000 * ((b:ℚ)*p*mb p)^k * x := by
    rw [hf]
    let Z : ℚ := 1000000000000 * (1000000000000000:ℚ)^k * ((b:ℚ)*p)^k
    calc
      _ = (Count p a b x:ℚ) * W * Z := by unfold Z; ring
      _ ≤ ((x:ℚ) * ((mb p:ℚ)/1000000000000000)^k * (R/10^9)) * Z :=
        mul_le_mul_of_nonneg_right hc' (by unfold Z; positivity)
      _ = _ := by
        unfold Z
        rw [div_pow, mul_pow ((b:ℚ)*p)]
        field_simp
        ring
  unfold R at hres
  exact_mod_cast hres

theorem momentB_spec (p a b L H d x : ℕ) (hp : p.Prime) (ha : a < b) (hd : 0 < d)
    (hx : H ≠ 0 → d*x ≤ H) :
    Count p a b x * 1000000000000 ≤ momentB p a b H d * max L (d*x) := by
  by_cases hc : Count p a b x = 0
  · rw [hc, zero_mul]
    exact Nat.zero_le _
  let k := min 7 (((b-a)*p-1)/b)
  have hk : b*k < (b-a)*p := by
    have hpos := Nat.mul_pos (Nat.sub_pos_of_lt ha) hp.pos
    calc
      _ ≤ b * (((b-a)*p-1)/b) := Nat.mul_le_mul_left b (min_le_right _ _)
      _ ≤ (b-a)*p-1 := Nat.mul_div_le _ _
      _ < _ := by omega
  have hm : p^(k+1) ≤ x := by
    obtain ⟨m,hm⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc)
    obtain ⟨hw,hr,hσ⟩ := Finset.mem_filter.mp hm
    obtain ⟨hm1,hmx⟩ := Finset.mem_Icc.mp hw
    exact (vanish p m (k+1) _ hp.two_le hm1 (weight_eligible ha hm1 hr hσ)
      (fun j hj => delta_lt hp ha hk j (Nat.le_of_lt_succ hj))).trans hmx
  have hm' := Nat.mul_le_mul_left d hm
  have hno : ¬ (H ≠ 0 ∧ H < d*p^(k+1)) :=
    fun h => (not_lt_of_ge (hm'.trans (hx h.1))) h.2
  unfold momentB
  dsimp only
  rw [if_neg hno, min_mul_of_nonneg _ _ (Nat.zero_le _)]
  apply le_min
  · have h := direct_spec p a b 0 (d*p^(k+1)) d x hp hd
    rw [max_eq_right hm', ← count_eq] at h
    exact h.trans (Nat.mul_le_mul_left _ (le_max_right _ _))
  · have hi := moment_ratio p a b k x hp ha hk
    exact scale_bound hi (Nat.mul_pos (by positivity) (falling_eq hp ha hk).1) hd

end OMA.A342100

namespace OMA.A342100

theorem cost_spec (n L H p a b i d x c : ℕ) (hp : p.Prime) (hd : 0 < d)
    (hL : 0 < L) (hx : H ≠ 0 → d*x ≤ H) :
    PowCount p a b i x * 1000000000000 ≤ cost L H n p a b i d c * max L (d*x) := by
  induction n generalizing p a b i d x c with
  | zero => exact direct_spec p a b i L d x hp hd
  | succ n ih =>
    rw [cost]
    split
    · exact direct_spec p a b i L d x hp hd
    split
    · rename_i h
      have hx' : x ≤ H/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hx h.2.1)
      exact (Nat.mul_le_mul_right _ (le_roughN p a b i x)).trans
        ((smallR_spec p L d _ hL h.2.2).2 x hx')
    split
    · rename_i h
      obtain ⟨_,rfl,ha⟩ := h
      rw [min_mul_of_nonneg _ _ (by omega : 0 ≤ max L (d*x))]
      refine le_min (direct_spec p a b 0 L d x hp hd) ?_
      rw [← count_eq]
      exact momentB_spec p a b L H d x hp ha hd hx
    split
    · rename_i hp'
      obtain ⟨hq,hlt,hgap⟩ := pn_spec p hp hp'
      have hs := count_rec p a b i x (pn p) hp hlt hgap
      rw [sigma_pow p i hp, count_eq] at hs
      have hR : d*p*(x/p) ≤ d*x := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
      refine (Nat.mul_le_mul_right _ hs).trans ?_
      rw [add_mul,add_mul]
      exact Nat.add_le_add (ih _ _ _ _ _ _ _ hq hd hx)
        ((ih p a b (i+1) (d*p) (x/p) _ hp (Nat.mul_pos hd hp.pos)
          (fun h => hR.trans (hx h))).trans (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))
    exact direct_spec p a b i L d x hp hd

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction OMA.S_oeis_a342100
open scoped ArithmeticFunction.sigma

/-- Independently checked subtrees are combined by the same prime split.
This lets the verifier reclaim the computation for each subtree separately. -/
private def Works (L H p a b i d r : ℕ) : Prop :=
  ∀ x, (H ≠ 0 → d*x ≤ H) → PowCount p a b i x * 1000000000000 ≤ r * max L (d*x)

private theorem checked {L H p a b i d r : ℕ} (n c : ℕ)
    (hp : p.Prime) (hd : 0 < d) (hL : 0 < L)
    (hc : cost L H n p a b i d c = r) : Works L H p a b i d r := by
  intro x hx
  rw [← hc]
  exact cost_spec n L H p a b i d x c hp hd hL hx

private theorem combine {L H p a b i d r : ℕ} (s t : ℕ)
    (hp : p.Prime) (hp' : p < 997)
    (hl : Works L H (pn p) (a * geom p i) (b*p^i) 0 d s)
    (hr : Works L H p a b (i+1) (d*p) t)
    (he : s + t = r) : Works L H p a b i d r := by
  intro x hx
  obtain ⟨_,hlt,hgap⟩ := pn_spec p hp hp'
  have hs := count_rec p a b i x (pn p) hp hlt hgap
  rw [sigma_pow p i hp, count_eq] at hs
  have hR : d*p*(x/p) ≤ d*x := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le x p)
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [← he,add_mul,add_mul]
  exact Nat.add_le_add (hl x hx)
    ((hr (x/p) (fun h => hR.trans (hx h))).trans
      (Nat.mul_le_mul_left _ (max_le_max le_rfl hR)))


/-- Keep the full precision of the upper bound at the root of the tree. -/
private theorem uniform_ratio (L r k : ℕ) (hL : 0 < L) (hl : L ≤ k)
    (hw : Works L 0 2 1 2 0 1 r) :
    rho k ≤ (r : ℚ) / 1000000000000 := by
  have count_le : ((Finset.Icc 1 k).filter IsAbundant).card ≤ Count 2 1 2 k := by
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hx,ha⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hx, fun q hq => (Nat.mem_primeFactors.mp hq).1.two_le, ?_⟩
    rw [one_mul, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold IsAbundant at ha
    omega
  have hs := hw k (by simp)
  rw [← count_eq, one_mul, max_eq_right hl] at hs
  have hh := (Nat.mul_le_mul_right 1000000000000 count_le).trans hs
  have hk : 0 < (k : ℚ) := by exact_mod_cast hL.trans_le hl
  unfold rho
  exact (div_le_div_iff₀ hk (by norm_num : (0 : ℚ) < 1000000000000)).mpr (by exact_mod_cast hh)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece77 : Works 1000000000000 0 5 1 2 0 1 2724382 :=
  checked 13 0x21155555555508aaaaaaaa1155555508aaaa8de47c845555555508aaaaaa8455555521c9b9ff00081f422aaaaaaa84555555422aaaa3791f21155555508aaaaa1155508aaa2b8d72de422aaaaaa115555422aa8ae3bc845555508aaa2b908aaaa8de61da7800597a1155555508aaaaaa84555546f23e422aaaaaa1155508aaa84543f17e422aaa1150fc5fa272115555422aaa1150fc5f908aaa8455515c6ba57000aaf422aaaaaa1155551bc845555508aaa84543f17e422aaaa84555422a1f8bf2aeb5c845555508aa1150fcaa115545727e422aaaaaa115555422aaa1150fc5f95740e00101e0043fc0105780310f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece78 : Works 1000000000000 0 5 4 6 0 3 534496971 :=
  checked 142 0x845555555508aaaaaa84555546f23e422aaaaaa115555422aa8ae3bc845555508aaa8455515c6b96f66e422aaaaaa115555422aa8ae3bc845555508aa10272a84543f21e422aaa1150fc845508a87e29cc7b5f2115555422aaa1150fc5f908aaa841154204e29c84543f31e422a8409caa115420820ae11081392721154208208378410442081f987211542081f908138f700098f422aaa11542081f90822102711e57c84550822102711e422a1f95f6ce002efe845555508aaa84543f17e422a8409caa11542081f908138f721155508a87e2fd57908aaa8455081388f2104550813908207e43c84115420820ae420822102714e69c8455542210270ee422a2088409c5f908aa102711ea5c0036bd08aaaaa1155508a87e2fc84555422a8409c47908aa1040fc22102721e422a8409c47aff21155508aa1040fc53908aaa2b9a7000c9f00481e011cfd08aaaaaa845555508aaa2b8ef2115555422aaa1150fc5f908aaa84543f17e8fc84555422a1f95422aaa1154204e23c845441108138bf21150fd2f908aaa841154204e29c845441044204e35c845441041041108207e4dc845508207e4204e3dc00253d0822aaa11542081f908138f72115545741e002a5e845555508aaa2b908aaa8455081388f21150fcbb908aa10272a841151108138bf211542081f84104110813957211542081f8a77be422aaa11542081f844204e43c845441044204e35c845441041041108207e4dc84544104104104104104110820820843a0f21045508208208213e4204e5bc003dfd08aaa844204e1dc845441108138bf21041044204e2fc845441041041044204e4dc84544104104104104420820ae65c841041041042dc8410410410410410410410410469c8410410410410410410410410410410410410410410410410410410410413cf21045508208208438410442081f9b7001cdf422aaa1045508207e2fc8455082082b908208208208219e4204e81c84550820820de42082082084f84104420820ae99c845508207e420822102714e420820ae42210270eea5c0045fc0268fa1155508aa1040fc8409c7b908aa1040fc8410415c84543f31e422a84103f2104105721041044204e2fc84543f21150fd6f908aa1040fc841041108138bf21041041108138d721150fc8410415c845444204e29c00223d08aa10410572104104108721150fc84543f21040fc84104106f210410410410433c84104104104104104112f2115420820ae104110813957000e1f422a84103f21041041bc8410410421c8409c8409c8409c84103f21041041087210410410410b721041041041041041044bc84104104104104104104104104104104104104127f210410410410410410410410410410410410410410410410410410410413b708841151041041041108207e59c0072fd08aa1041057210410410872102721027210272102721040fc84104104109f210410410410410e7210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410410410410410410412c7082082211542082083784104104104104110820820843a77001c9f422a84103f210272102721027210272102721027210272102721027210272102721040fc84104104109f210410410410410e721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410410475c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104104104104104edc208208208208208208208208845508207e10410410410410410410410410410410410410410410410410410410442082082082082082082082082082082090f80067f80370f422a8410415c84104106f210410410427c841041041042dc8410410410410439c8410410410410410ff0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800877d08aaa84543f21150fc84543f2115420820ae4204e43c8455082082b908208208213e1108139ef2115420820ae42082082084f908208208208219e1044204ebfc84550820820de42082082084f84104104104420820aeb1c84550820820de104104104104104104104110820820820820873b4f2104115420820837841041041041041041041041041041041044208208208208208208208208234e0013fe208845508207e420820837908a87e422a1f90820820de420820820820821ce4208208208208208208208208c7841108aa1041041bc8410410410410439c20822104104104420820ae47dbb80093f803b1f01eabe845555508aaa84543f21154204e23cbb908aaa845508207e29c845508207e422a1f90f4be422a8409caa1150fc84543f211542081f908208208213e4204e6fc84115420820ae42082082082082087f8442082088409c5faff210455082088409c53908208208213e422a84103f210271eec3c004dfd08aaa84543f21150fc8455082082b9082082b93f21154208208210e4208208208216e110813a37211542081f90820820de420820820820821ce4208208208208208208228e104420820ae0011be84550820820de42082082084f908208208208208738410410410410442082082082086780047fa11542081f9082088409c5390884103f11e420820820820821ce420820820820821ce4208aa1041057088409c9f8005b780293f422aaa1045508138a72115420820ae110813927211542081f90820820843841108139d72115420820ae4208208210e1041044204e87c8455082082b908208208438410410410411082082baaf2104550820820de104104104104104110820820843aa7211542081f90820820de1041041041041041041041041041041044208208208208208208208af8004d7a1151041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040018fe2082210455082082b90813908139081390813908207e4208208210e4208208208216e4208208208208208222e42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208267e1041041108aa1041041bc208208208208208841041041108208208213e59dab800ef7804f8f422aaaa84555422a1f8bf2115550822a8409c53908a87e63c84550813954208a882210271ae422a20820884103f20e422a84103f210271eefdc84555422a8409c47908a8822102717e422a84103f08208221040fcb790822a2082082082210410572fe4208208208208208208208208208df908aa1040fc8410410421c221150fceb80091fa1154204e420820ae42082088409c5f908a87e422a1f908207e42082082084f908208208208208739082082082082082082082082082082082091b841041108aa1040fc8410410421c208208208208208221041041041108208208208219e6bc0021bc00c57a1154204e5508aa1040fc8409c7b908aa1040fc8411081388f2be4208aa1041057210410410410410e721151041108138d75ce422a8410415c84104104109f210410410410410e708208208841041041041041041041108208208208219e95c002c7d08aaa845508207e4204e3dc84115420820ae11081393f21151041041041044208208208208679f72115550820820843908aa104104108721044204e23cd3ad7000fff00527e01927c07e6f825f5f (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece79 : Works 1000000000000 0 3 1 2 2 9 1769917354 :=
  checked 109 0x21155555508aaaaa1155508a87e2fc845555508aaa2b8ef4de422aaaa84555422a8409c47908a87e5dc845554208aa102714e422a844204e1dc6f908aaa8455081388f21150fcbbbcf21155508aaa2b908aaa8455081388f21150fcbb908aaa84543f17ed7c004c7d08aaaaa1155508a87e422a8409c4797721155508aa1040fc53908aa1040fc84543f21e97c84555422a1f908a87e422a84103f2104104108721041108138a744e422a8410415c8410410410410cf2104104104104104104104104104104120721041044204e2fc00267d088409caa1041108138a721041041108207e3bc8455081388f65e002fde84555422a1f908a87e422a84103f2104105724e422a84104106f210410410427c84104104104104104104104118f21041044204e2fc0021fd08aa1041041bc8410410410410cf210410410410410411170822104105777e4208aa1041041bc8410410410410cf21041041041041041041147082082082082210410410410b70009ef422a84103f21041108138a7210410410442081f9072104104104104420820ae53c8410410410410439c8455082082b844204e49c0033fc0171fa115555422aaa1150fc5f908aaa845441108138bf21150fcd3908aaa8455081388f21044204e23c845441041108138ef211510410410411082082b967210455082082b90813927000b7f42210272a845444204e29c845441041108138ef211510410410411082082b96721041041087210410410410410410410410463c84550820820de4208208208208678442081fa4f0011cf422aaa1150fc8455082082b9082082b93f2115420820ae4208208210e110820820843a372115422a1f908a888409c53908208221040fc6b908aa1040fc53b47000fef006b3e021c3d08aaaaa11554572115545721155508aa1040fc53908a87e63c845554208aa1040fc5f908aa1041057210410410427c8410410410410439c8409d73908aa10272102721108138772fe0017de84555422a84103f14e422a8410410421c8409c9f908aa1040fc8410415c84104104109f082210274de420822a841041041042dc8410410410410410ff0820820884104106f70e422a84103f210272102721041041bc845444204e29d57800bafa1155508a87e422a84103f14e422a84103f21041041bc8409cc7908aa1041041bc84104104109f210410410410410e7088409d8b908208aa10410410427c2082088409cf3908aa104105721041041087210410410410433c2082082082088410410421deb908aa1040fc8410415c84104106f210410410427c208208208208208208208208221041041041041041117000abf422a8410415c20820820820820820820820820820820820820820820884104104104104104104104104104104104124f000c0f422a84103f21041057210272102721040fc841041041042dc841041041041041041041045dc84104104104104104104104104104104104104104104104bdc845508207e10411081393f00126f0088fe84555420822a8409c5f908aa1040fc84104106f088409cd3908aa1040fc84104104109f082210273de422a84104106f210410410427c2082088409d27908aa1040fc84104106f210410410427c20820820820884104106f6be422a8410415c84104104109f0820820820820820884104104109f6ae4208208aa104104108708208208208208208208208208208208208841041041041041041041045dc0027fd0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800373c41108aa1040fc8409c8409c8409c8409c8410415c841041041042dc8410410410410410ff210410410410410410410410410410410410410410410412f7082088454410410410442082083797f0012ff00951e845508207e420820837908208208439082082082085b908208208208219e420820820820821ce4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e42081f9082082b908208208213e420820820820867908208208208208208225e4208208208208208208228e4208208208208208208208208234e4208208208208208208208208208208240e420820820820820820820820820820820820927908208208208208208208208208208208208208208255e4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820826ae420820820820820820820820820820820820820820820820820820820820820820820820008ef420820820820820820820820820820820820820820820820820820820820820820820820820820800277d082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000c7f420820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820800397c410410410410410410410410410410410410410400e39e84555422a84543f14e4208aa1041041bc84543f2ae422a84103f21041041bc84543f21027211542081f908138f762e4208aa104105721041041bc8409c84103f2104105721041041041041043fc841044204e29c0024fd0822a84104106f210272102721150fc8410410421c84104104109f210410410410410410410410463c221151041041108207e47c00343d08aa1040fc84104106f210272102721027210272102721041041bc8410410410410cf21041041041041041117210410410410410410410410463c84104104104104104104104104104104104104104104104104104104139f082082210454410410410410410442082082084fa27001b9f422a8409c8409c8409c8409c8409c8409c8409c8409c8410415c841041041042dc8410410410410439c84104104104104104112f210410410410410410410410411a721041041041041041041041041041047bc84104104104104104104104104104104104104104104104130f0820820820820822115104104104104104104104104104104104104110820820820820820820822be00107e00987c4422aaa1150fc84543f211542081f908138f721154208208210e4208208208216e110813a37211542081f90820820de420820820820821ce4208208208208208208978411082082b800457a115420820837908208208439082082082082087384104104104104420820820820867800467a115420820ae4208208210e1041041041041041041041041041041044208208208208208208208208208208208209278005f78884555422a22102714e42082088409c5f908a8820820822104105729e4208208208216e4208208208208208208208af84422a84103f210410410427c84104104104104104104115f08845508207e104110884103f11e69c0026fc00b3f80402f014f5e07593d08aaaaaa84555546f2115555422aaa1150fc5f908aaa2b9d72115555422aaa1150fc5f908aaa8455081388f21154208208379081392721150fd63908aaaaa1155508a87e2fcab8005c7a115555422aaa1150fc5f908aa10272a84115420820837844204e55c845508207e29d7b908aaa841154204e29c8455082082b8411081393f2115420820ae1041041108207e67c841151041041041044208208210e71c845508207e4208208210e422a1f9bf00105f422aaa1151108138a7211542081f8411081392721151041041044204e47c845441041041041041044208208210e7dc845508207e104104104104104104104110820820820820873b1f210410410410410410410410410410410410410410410410410410413872104115420820820820867908208208208208208208a3844208208221040fc7780040780226f422a8409caa1150fc84115420820ae35c8410455082082082085b90820820820820821fe42082088409c5fb5f211542081f9082082082085b908208208208208208208208208d384110820820820884104106f29e0013fe84555422a84103f210271ee420822102714e422a208208221041041bca7908aa104105721044204e23cbb80055f80214f00be3e845555508aaa8455081388f21150fcbb908aaa8455081388f21151041108138d721151041044204e3bc84543f71e422aaa1151108138a721041108138a721041041108138d721151041041041108207e53c84104104109f211542081f844204e43c00337d08aaa845444204e29c845441108138bf21151041044204e3bc8410410410411081391f2115104104104104104420820ae6bc8410410410410cf2104104104104104104104104104104120721045508208208438411081398700163f422a84104106f2104104108721150fc84543f21108207e23c8410415c84104104109f21041041041041041041147210410410410410410410410411a708208845508207e4208208210e104104104110820820dea5c0054fd08aa1041041bc84104104109f2102721027210272102721040fc84104106f210410410410433c8410410410410410410451c8410410410410410410410410411bf210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104ffc20820820884115420820ae10410410410410410410410442082082082082087fb7f0025df1108aaa845508207e29c841154208208210e4204e55c845508207e4208208379082082082085b84110813a9f2115420820837908208208208219e4208208208208208222e104104110820820de00107e8455082082b908208208213e420820820820867841041041041044208208208216e0010de845508207e4208208210e1041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208209c380081f88221155508a8822102717e422a2082210271ae422a20820820884103f26e420820884104104109f26e4208208208208208208208208208df9082082082082082082082082082082082082082082082082082082082082082080020bc4110822a8410410421c8410410410410439c20822104544104104420820820884104106f26e8bc0025bc0109780501f017b1e84555422aa8ae5508aaaaa1155508a87e2fc8455515ceb908aaaaa1155508a87e2fc84555422a8409c4790822102711e422a1fa2f21154204e5508a87e43c00273d08aaaaa11542088409c47908a87e57c8455081390822102711e42082082210271ae422a8409c47aff211542081f9082082b908a87e420820ae42082082084f908a8822102717eefc845508207e420820ae4208208210e422a1f9082082b908208208208219e4208208208208208208208af84422a84103f08208221040fcb78006efa1154204e5508aa1041041bc8409c93908aa1040fc8410410421c2088409ceb908aa1041041bc208208221041041bcf3908aa1041041bc845444204e29cd38007d78030ff422aaa1154204e23c845508207e4204e4204e51c8455082082b90813908139081390822102711e99c845508207e420820ae4204e4204e42081f90820820de42082082082082087f908a882088409c6b8004efa104550813908139081390813908208208439082082082085b908208208208208208208208208237e1108a8820820884103f23e0019be841154208208210e420820820820821ce420820820820820820897908208208208208208208208208208eb84104104422a20820820820820820884104104109f44e0020de845508207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7841041041041041041108208208208208208208208bb800a1f8884555422a2088409c5f908aa1040fc20822102727e422a2082082082210410572ce422a2082082082082082082210410410410b74ae422a84103f08208208208208208208208208221041041041041041044bdd79082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080035bc41108aa102721041057210410410410410e7210410410410410410410411770820884550820820de104104110820820820884104106f29eb1c0037bc0191f807b6f422aaaaaa1155508aa102711e42210272a479088409caa1150fc7bae721155508a87e422a84103f14e422a84104106f210410410410b721041108138a750e422a84104106f210410410410410e7210410410410410410410410411a7088410410411082082b91f000a2f422aaa1154204e23c845444204e29c845441041108207e41c841041041044208208210e59c84550820820de42088409c4798f000caf00417e84555422a1f908a87e422a84103f210271ee422a8410415c8410410421c2210273ae422a8410415c84104104109f210410410410410e708221040fd97908aa1040fc8410410421c8410410410410439c208208208208841041041042dc00203d08aa1041057082082082082082082082082082088410410410410410410410410411bf0008df1108aa10410572102721150fc8410415c841041041042dc8410410410410410445c208221154208208379082082082082082088b841041108a8820820820884104106f2fe00107e0046bc01a0fa115555422aaa1150fc5f908aaa8455081388f2115420820837844204e4fc84550820820de10411082082b99f211542082083790822a22102717e6fc00313d08aaa845508207e4204e3dc845441044204e35c8455082082b841041108207e61c845441041041041041044208208208216e89c84104104104104104112f088410455082082082085b908208208208208208225e1041108aa1040fc20820820884104106f39e00139e00693d08aaaaa1155508a87e2fc84555422a8409c47908a8822102717e422a2082088410415c8f908aa1041041bc8411081388f31e0013de84550822102711e42082088409c5f908208208221040fc83908208208213e42082082082082082089784420822a20820822104110820820de3bcff80076fa1155508aa102711e422a84103f21151108138a72ee422a84103f210410410427c84104104104104104112f0884104104110820820de4dc0021fd08aaa845508207e422a1f90f211542081f908208208213e104420820837a3721155508a888409c53908a88208221041041bc9b908aa1040fc845508207e42088409c4795f45e00137e00493c010c7803f1f00d4fe03227c0c3bf82b8bf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece80 : Works 1000000000000 0 3 1 2 1 3 2304414325 :=
  combine 534496971 1769917354 (by decide) (by decide) piece78 piece79 (by decide)

private theorem piece81 : Works 1000000000000 0 3 1 2 0 1 2307138707 :=
  combine 2724382 2304414325 (by decide) (by decide) piece77 piece80 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece82 : Works 1000000000000 0 7 3 4 0 2 340920215 :=
  checked 82 0x21155555508aaaaa1155551bc83908aaaaa1155508aaa2b8d72115555422aa8ae3bd43908aaaaa115555422aa8ae3bc845555508aa1044204e23c84543f2be422aaa1150fc5fadf2115555422aaa1150fc5f908aaa2b9d7000d1f422aaaaaa115422a1f95422aa8ae4fc84555422a8409c84543f1ee422a844204e1dc841041108138bf21154204e23d3f908aa10272a84543f21e00155e84555422a8409c47908aa1040fc8411081388f21150fce3908aa1040fc841044204e29c84543f2104105721041154204e2fda3908aa1040fc84104106f21150fc841041041108138ef21041041bc8410410410410439c845508207e1044204e49c002dbd08aaa84550820820de4204e49c845508207e1044204e49c845508207e29de380106fa115555422aa8ae422aaa1154204e23c84543f2ee422aaa11542082083790813927211542081f84110813927211542081f8a778e422aaa1150fc8455088409c3b8df211542210270ee422a1f94766e00277e0114fd08aaaaa1155508a87e2fc84555422a8409c47908aa1027210271be422aa8aea5c84555422a84103f21041057210272ee422a84103f210272102721150fcd7908aa104105721041041bc8409c8409c8410415c8411081388f65e422aaa1154204e23c8411081388f21150fd1780097fa1155508a87e422a84103f210271ee422a84103f2104105721041041bc8409d07908aa1040fc8410415c8409c8409c844204e1dd33908aa104105721027210272102721041041bc84104104109f21151044204e2fdfb908aa1040fc8410415c8409c8409c8409c84103f2104104108721041041041041043fc84104104104104104104115f08845441041041108207e4dc003abd08aaa8455081388f21045441108138d7211542081f8410410442081f98721045508207e2fc00253c01777a1155508aa1040fc8409c7b908aa1040fc8409c8409ca3908aa10272102721027210272fe422a84103f210272102721027210272104105721041108138a766e4208aa104105721027210272102721040fc84104106f210410410410410e721041044204e2fc0025fd08aa1041041bc84104104109f210410410410410e7210410410410410410411472104104104104104104104104104104104104104104104b7c221041041041108139070010df422a84103f21027210272102721027210272102721040fc8410410421c841041041042dc8410410410410410ff210410410410410410410410411a7210410410410410410410410410410410410410412972104104104104104104104104104104104104104104104104104135708208221041041041041041041108208208439f700206f422a84103f21041041bc8410410410410cf21041041041041043fc84104104104104104112f210410410410410410410410410411d7210410410410410410410410410410410487c2082082082082210410410410410e70015cf422aaa1154204e23c845508207e1044204e49c845441041108138ef211542081f84104104104420820ae73c84115104104104104104104104420820820820867a9f21041041041041043fc8410455082082082085b9082082082082082088b9082088409c53b5f0019cf00fb7e84555422a8409c47908aa1040fc8409c7b90822a8410415c8409c8409cbb908aa102711e422a84103f2104105724e422a8410415c84104104109f21041041bd0f90822a8410410421c8410410410410439c84104104104104104112f210410410410410410410410410411d721150fc002ebd08aa1040fc84104106f210410410410433c84104104104104104112f210410410410410410410410411a7210410410410410410410410410410410410412670884103f0010df422a84103f21041041bc8410410421c8410410410410cf2104104104104104104114721041041041041041041041177210410410410410410410410410410410410493c20820820884104104109f00138f422a8410410421c841041041042dc8410410410410439c8410410410410410445c84104104104104104104115f210410410410410410410410411a7082082082082082082082082210410410410410410410457c0053fd08aa1040fc8410415c84104106f210410410410b7210410410410410e721041041041041041044bc841041041041041041041045dc2082082082082082082082082082082082082082082082210410410410410410410410410410410410410410412c70018ff1108aaa845444204e29c841044204e29c845441041044204e41c845441041041041108207e59c841041041041041044208208379af210410410410410e7210410410410410410410410410410410412372104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001bfe2210455082082b90820820820820821fe104110820820822104105723ee3c00a93c04e7fa115555422aa8ae422aaa1154204e23c84543f2ee422a8409caa1045444204e2fc845508207e420820837841044204e75c845508207e29c0022fd08aaa845508207e11081390f2115420820ae1044204e4fc84550820820de1041041108207e6dc8455082082b84104104104104110820820843a5f21045508208208439082082b98700121f422aaa1045508138a7211542081f844204e43c841151041108138ef21045441041041108139372115420820ae104104104104420820ae7fc845441041041041041041041041108208208208219eadc84544104104104104104104104104104104104104104104104104136f2104104104104104104104104104104104104104104104104104104104e7c841154208208210e4208208208208208222e1044208208221040fc77b8f0029ef422aaa1154204e23c841151108138bf21151041044204e3bc8454410410411081391f21151041041041044204e53c84115104104104104104420820ae71c841041044208208208216e59c845441041041041041041041041041041048dc84104104104104104104104104104104104104127f082088455082082b90820820de4208208208216e420820820820820820820822ee104104110820820820820822104104108735e00189e00a8fd08aaa8455081388f211542081f908138f7211542081f90813908139088409c3b9e721154204e4204e42081f9082082084390822102711eabc8455082082b9081390813908139082082b908208208208219e4208208208208208208208208208208208246e1108a882082088410415c9b8006ffa1154204e4204e4204e4204e42081f90820820de420820820820867908208208208208208225e10410442082082082082088410410421cd7800707a1155508aa102711e4208a888409c5f908aa1041057082088410415cc3908aa1040fc2082082082210410410873fe4208aa1041041bc841151108138bf3ae001f3e00efbc059c7821bdf (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece83 : Works 1000000000000 0 5 3 4 1 10 7256804166 :=
  checked 119 0x2115555422aaa1150fc5f908aaa841154204e29c84543f31e422a8409caa1150fc84543f21150fcef908aaa841154204e29c84543f21150fc845508207e4204e3dc8455082082b9081390f00089f422aaa1150fc84543f211542081f8a72115420820ae420820ae4fc84115420820837908208208213e42082082082082087f90813b2f211542081f9082082b90813908139c700114f422aaa1045508138a721150fc84543f21045508207e2fc841154208208210e4204e55c84550820820de4208208208208679082082082082082088b90813b5f210455082082b9082082082085b9082082082082082088b908208208208208208208208208d384110813800547a1045508208208439082082082085b90820820820820821fe4208208208208208208208208234e10410442081f8005a7a115420820ae42082083790813908a87e420820ae422a22102714ed7c00b87d08aaa8455081388f21150fc84543f21150fc84543f211542081f90820820de4204e63c84115420820ae4208208208216e4208208208208208222e4204ed1c84550820820de4208208210e420820820820821ce420820820820820820820822ee11081380049fa11542081f90820820de4208208208216e420820820820867908208208208208208208208bb841044204e00153e8455082082b908208208213e42082082082082087f9082082082082082088b90820820820820820820822be1041041041108208208438006cfa1045508208208213e4208208208208679082082082082082088b908208208208208208208208231e1041041041041044208208208216e001b7e84550820820de4208208210e4208208208208679082082082082082088b841041041041041041041041041041041041041108208208208208208208208208208eb80082fa115420820ae420820837908139081390813908208208439082082082085b908208208208208208208208208208208243e4208a882088409c778007378061df422aaa1154204e23c84543f21150fc84543f21150fc845508207e29c84550820820de42082082084f908139ef211542081f90820820de4208208208216e420820820820821ce420820820820820820820822ee4204e00147e8455082082b90820820843908208208213e42082082082082082089790820820820820820820822be1044204e00165e845508207e420820837908208208213e42082082082082087f90820820820820820820822be10410442081f80057fa104550820820843908208208208219e42082082082082087f908208208208208208208a3841041041044208208378005d7a1041154208208210e4208208208216e4208208208208679082082082082082088b908208208208208208208a3841041041041041041044208208208208678007d7a11542081f90820820de42082082084f908208208208208208208a384104104104104104104104104104420820820820820820897800697a115420820ae42082083784104104104104104104104104104104104104104104104104104104104104104104104104104104104104104420820820820820820820820820820820820820820820820820820820820820820820820008ef002ebe2211542081f90820820de4204e4204e4204e420820ae4208208210e4208208208208208222e420820820820820820820822ee104422a8410415c208208221040fccf8008378081af422aaa1150fc84543f21150fc84543f21150fc84543f21045508138a7211542081f908208208439082082082085b90813a872115420820ae4208208210e42082082084f84110813ab7211542081f9082082b90820820de42082082084f908208208208219e104110813800417a11542081f9082082b908208208213e4208208208216e104104110813b9721041154208208210e4208208208216e420820820820867841041041044204efbc84550820820de4208208208208678410410410410410442081fb3f211542081f9082082b908208208213e104104104104104104110820820deefc84550820820de4208208210e1041041041041041041041041044208208208216e00105e8455082082b90820820de42082082084f9082082082085b841041041041041041041041041041041041044208208208208208208228e001b1e845508207e42082083790820820843841041041041041041041041041041041041041041041041041044208208208208208208208208208df80071fa104550820820de4208208210e1041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208249e00207e84115420820ae104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100077f88208208845508207e420820ae4208208379082082084390813908139081390813908207e420820837908208208213e42082082082082087f908208208208208208208a3908208208208208208208208208208eb90820820820820820820820820820820820820820820820820993841041041041108aa104105721041041bc2082082082082082082210410410410b76de0046de0294fd08aaa84543f211542081f908138f721045441108138d721045441044204e3bc8454410410411081391f211542081f841041041044204e67c8411510410410410411081397f211510410410410410411081399721045441041041041041041041044204e83c84115104104104104104104104104110813a3f21041041041041041041041041041108207e8fc8455082082b84104104104104104104104104104104420820837b4f21151041041041041041041041041041041041044208208210ecbc84115420820ae10410410410410410410410410410410410410442082082084f80040fa1151041041041041041041041041041041041041041041041041041387211542081f841041041041041041041041041041041041041041041041041041041041040011fe8454410410410410410410410410410410410410410410410410410410410410410410410400129e845508207e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400191e84544104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100069fa11510410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400207e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100099f882082082082082088455082082b908208208213e42082082082086790820820820820821fe420820820820820820897908208208208208208208208231e420820820820820820820820820823ae420820820820820820820820820820820820824ce4208208208208208208208208208208208208208208258e42082082082082082082082082082082082082082082082082099f841041041041041041041041041041041041041108aa104105708208208208208208208208208208208208208208208208208208208221041041041041041041041041041041207000cff006b9e036fbc4422aaa115420820ae422a1f927211542081f90822102711e42082082210271ae422a1fac7211542081f9082088409c53908a87e422a1f908a87eabc84115420820ae42082082210271ae422a1f908a87e42081f908a888409c53bdf211542081f9082082b90820822102717e422a1f908a87e422a1f9082082b908208208439082082082082087390822a2082210271de001a7e845508207e420820ae4208208210e42082082088409c77908a87e422a1f90884103f11e4208208210e4208208208216e420820820820820820897908208208208208208208208208208208208249e422a20820822102720e002c1e845508207e4208208210e4208208208216e4204e4204e4204e422a1f90820820de4208208210e420820820820867908208208208208208208208bb908208208208208208208208208208209039082082082082082082082082082082082082082094b9082082082082082082082082082082082082082082082082082082082082082082082082082080026bc41108aa1041057082082082082088410415d0b8013ffa11542081f9082082b90820820843908139081390813908139081390813908207e42082082084f908208208208208739082082082082082088b90820820820820820820822be4208208208208208208208208208df90820820820820820820820820820820820820820820963908208208208208208208208208208208208208208208208261e42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8f1041041041108aa1041057082082082082082082082082082210410410410410e76fe006cfe8455082082b9082082084390813908139081390813908139081390813908139081390813908207e4208208208216e420820820820821ce4208208208208208222e4208208208208208208208af908208208208208208208208231e4208208208208208208208208208208f7908208208208208208208208208208208208208208255e4208208208208208208208208208208208208208208208208208208208276e42082082082082082082082082082082082082082082082082082082082082082082082082080025fc41041041041041041041108aa1041057082082082082082082082082082082082082082082088410410410410410410410410469c002a3c0203f8820884555422a8409c47908a87e422a1f908aa1040fc53908aa1040fc8410415c9390822a8410410421c84104104109f2102743e422a8410415c841041041042dc8410410410410410ff2104104104104104104114721041041041041041041041041041047bc8409c0034fd08aa1040fc84104104109f21041041041041043fc841041041041041041041045dc8410410410410410410410410411bf08221040fc0035bd08aa104105721041041087210410410410433c84104104104104104112f210410410410410410410410463c8410410410410410410410410411bf0820820820884104104109f00119f4208aa1041041bc8410410410410439c84104104104104104112f210410410410410410410457c20820820820820820820820820822104104104104104104104117700108f422a8410410421c8410410410410439c20820820820820820820820820820820820820820820820820820820884104104104104104104104104104104104104104104104104133f0011ef1041108aaa8455081388f2115420820ae4204e43c845508207e1044204e49c845508207e10410411081396f210454410410410442081f9672115420820ae10410410410410410411082082082085bad7210410410410410410410410410410410410410412972104104104104104104104104104104104104126708208845508207e420820ae4204e4204e42081f908208208213e4208208208208208208208af90820820820820820820820820820820820820824fe1041108aa1040fc84104104109f082082088454410410410442082083797f71e002c9e00d6bc04adf8173af (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece84 : Works 1000000000000 0 5 3 4 0 2 7597724381 :=
  combine 340920215 7256804166 (by decide) (by decide) piece82 piece83 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece85 : Works 1000000000000 0 3 3 4 1 6 83333333501 :=
  checked 1 0x0 (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece86 : Works 1000000000000 0 3 3 4 0 2 90931057882 :=
  combine 7597724381 83333333501 (by decide) (by decide) piece84 piece85 (by decide)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece87 : Works 1000000000000 0 3 7 8 0 4 69392804288 :=
  checked 159 0x845555508aaa845508a87e29c8455515cd3908aaa845508a87e29c8455542210270ee420822102714e422a1fa2f21155508a87e2fc00233d08aaa845508a87e29c845508207e42088409c47908a87e71c8411542088409c479082088409c53908a87e422a1faaf211542210270ee420822102714e42082082210271ae42082082088409c77908207e42210270ee00133e84555422a22102714e422a1f98f00199f422aaa1045508a87e2fc845508207e42088409c47908a87e71c845508207e42082088409c5f9082082088409c6b908a87ebdc8455082082b90820822102717e422a1f908a87e42081f908a888409c53baf211542081f90820820de422a1f908a87e422a1f9082082b9082082082085b908aa1040fc2088409c93800527a11542081f90820820de42082082084f90813908a87e42081f90820820de42082082084f90820820820820821fe4208208208208208208208208208208f79082082082082082082082082082082082082082082082097b908aa1041057082082088409cc3800c97a1155508aa1041041bc8409c93908aa1040fc2088409c93908aa1041041bc20820822102733e422a84103f14e00163e0113fd08aaa8455081388f2115420820837908a87e4fc841154208208379082082088409c6b908a87e95c845508207e420820ae42082088409c5f908a87e422a1f908aa102711ee5c8455082082b90820820de42082082084f908a87e4204e420820ae4208208210e4208a882210271ae00141e8455082082b90820820de4208208210e422a1f908a87e42081f90820820de4208208208216e4208208208208208208208af908a882082210271de001d5e845508207e420820ae4208208210e4204e4204e4204e422a1f9082082b9082082082085b9082082082082082088b908208208208208208208208bb9082082082082082082082082082082082091b841108aa1040fc20820820822104105739e002fde845508207e4208208379082082084390813908139081390813908139082082b908208208439082082082085b908208208208208208208a390820820820820820820822be42082082082082082082082082082082090f908208208208208208208208208208208208208208208208208208208209db841041041108aa1040fc208208208208208208208841041041042dd6b80123fa1155508aa1040fc8409c7b908aa104105721041041bc22102737e4208a8820822102720e4208aa1041041087082082082088410415d17908aa1041041bc2082082082082082082088410410410410cf63e420822a841041041042dc8411081388f40e00317e020b3d08aaa845508207e4204e3dc845508207e4208208379081398f211542081f9082082b908208208439081390813a77211542081f90820820de4208208210e4204e4204e4204e42210270eedfc845508207e420820ae4208208210e4204e4204e4204e4204e420820837908a888409c5380047fa11542081f90820820de4208208210e4204e4204e4204e42081f90820820843908208208208208739082088409c538005d7a115420820ae42082083790813908139081390813908207e4208208210e420820820820821ce4208208208208208208228e4208208208208208208208208208df908a882082088409c83800947a11542081f9082082b908208208439081390813908139081390813908207e420820ae42082082084f908208208208219e4208208208208208208208af908208208208208208208208208208208243e42082082082082082082082082082082082082082082082082099f9082082082082082082082082082082082082082082082082082082082082082082082080023bc4422a208208208208221040fcbf8013d7a11542081f9082082b9082082084390813908139081390813908139082082b90820820de42082082084f9082082082082082088b90820820820820820820822be420820820820820820820820820823ae42082082082082082082082082082082082082082082082082099f841041108aa1040fc208208208208208221041041bd23801047a115420820ae4208208379082082084390813908139081390813908139081390813908139082082b90820820843908208208208219e420820820820821ce420820820820820820897908208208208208208208208208d3908208208208208208208208208208208208249e42082082082082082082082082082082082082082082096f9082082082082082082082082082082082082082082082082082082082082082080020bd08208208208208208208208208208208208208208208208208208208208208208208208208200097f104104104104104422a2082082082082082082082082082082088410410410410410445dc7801e97a11542081f9082082b908208208439082082082085b908208208208219e4208208208208208222e4208208208208208208208208c790820820820820820820820820820820903908208208208208208208208208208208243e420820820820820820820820820820820820824ce42082082082082082082082082082082082082093f908208208208208208208208208208208208208208208208208267e1041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208209ab801a57a11542081f90820820de4208208210e4208208208216e42082082082086790820820820820821fe10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400483e84555422a84103f21041041bc8409cc790822a84104106f082210272de422a84104106f0820822102730e422a84103f21041041bc2082082088409d0f908aa1041057082082082082082088410410421d3b90822a208208208208208208208841041041042dd43908a88208208208208208208208208208208208208208208209939082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082080032bc4422a8409c8409c8409c8409c84104106f210410410427c84104104104104104104104118f082211510410411082082b937000c4f00761e0566bd08aaa845508207e4204e3dc845508207e4208208379081398f2115420820ae4204e4204e4204e6bc8411542082083790813908139081390813a2f21154208208379081390813908139081390813908207eb3c8455082082b90813908139081390813908139081390820820de420820aeedc845508139082082b90820820de4204e4204e4204e4204e4204e4204e420820ae42082082084f908208208208219e4204e00185e845508207e420820ae4204e4204e4204e4204e4204e4204e420820ae420820837908208208213e42082082082082082089790820820820820820820822be420820820820820820820820820823ae422a1f800a2fa115420820ae4204e4204e4204e4204e4204e4204e4204e420820ae42082082084f908208208208219e420820820820820820897908208208208208208208208231e420820820820820820820820820823ae420820820820820820820820820820820820820820820825ee1108a87e00377e8455082082b90813908139081390813908139081390813908207e4208208210e42082082082082087f9082082082082082088b90820820820820820820822be4208208208208208208208208208208f7908208208208208208208208208208208208249e420820820820820820820820820820820820820820820820820820820820827ce1044221040fc4780117fa11542081f90820820de4204e4204e4204e4204e4204e4204e4204e4204e420820ae4208208208216e420820820820821ce420820820820820820897908208208208208208208208208d390820820820820820820820820820823de42082082082082082082082082082082082082082095790820820820820820820820820820820820820820820820820820820820820827fe104104110820820de004dfe845508207e420820ae420820837908139081390813908139081390813908139081390813908139082082b90820820de42082082082082087f908208208208208208225e420820820820820820820822ee4208208208208208208208208208df908208208208208208208208208208209039082082082082082082082082082082082091b90820820820820820820820820820820820820820820820820820826de1041041041041041044208208208208208222e005a1e845508207e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e4204e420820ae4208208210e420820820820821ce42082082082082087f908208208208208208208208bb908208208208208208208208231e4208208208208208208208208208208208208208252e4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820826ae104104104104104104104104110820820820820820820822be0061de8455082082b90820820de4208208208216e4208208208208679082082082082082088b908208208208208208225e4208208208208208208208af908208208208208208208208231e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208003dfc0186f882088455081395422a22102714e422a84103f0822102724e422a84103f082082210272ae422a8410415c20820822102730e422a2082082082088409ca790822a8410415c20820820820820820884103f4be42082082082082082082082088410410421d1f90822a208208208208208208208208208841041041042dd73908a88208208208208208208208208208208208208255e422a2082082082082082082082082082082082082082082082082082082082082082082082080025fd0820820820820820820820820820820820820820820820820820826de104104422a84103f21041041087210410410410b721041041041041041044bc84104104104104104104104104104104104104127f08208208845508207e104104104104110820820843a2f00120f0092de06073c4104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece88 : Works 1000000000000 0 3 15 16 0 8 39789932073 :=
  checked 140 0x845555508aaa84543f17e422aa8ae422aa8ae422aa8ae422aaa1150fc5f908aaa8455081388f21154208208379081392721150fd63908aaa845508207e4208208379081398f2115420820ae4208208210e1108139d7211542082083790820820843841044204e87c84543f000d7f422aaa1154204e23c845508207e4204e3dc8455082082b90820820de1108139bf21154208208379082082084384110813a072104550820820de1041041108139b721154208208210e1041041041044204e7fc845508207e29c0058fd08aaa8455081388f2115420820ae420820837908139a7211542081f90820820de1044204e6fc8455082082b90820820843841044204e81c84550820820de1041041044204e6dc845508207e4208208210e1041041041041108207ea5c845508207e420820ae4208208210e104104104104104104420820837b8f2104550820820de4204e4fc0085bd08aaa84543f211542081f908138f7211542081f90820820843908139a7210455082082b8411081395721154208208210e1041044204e67c8410454410410411081394f2115420820ae4208208210e1041041041044204e9fc8455082082b9082082084384104104104104104110820820dec9c84115420820837841041041041041041041041108208208213ecdc84104550820820de104104104104104104104104104110820820820820873bdf21154208208379082082082085b9082082082082087390813b1700321f422aaa1154208208379081392721151044204e2fc8455082082b8410411081396f2115420820ae420820837841041044204e87c84115420820ae420820837841041041044204e99c8411542082083784104104104104110813a2f210410411510410410410410410442081fa27211542081f841041041041041041041041108208208213ebbc84115420820ae10410410410410410410410410410410442082082082082087f80040fa115420820ae420820837841041041041041041041041041041041041041041041000427a115420820ae10410410410410410410410410410410410410410410410410410400107e8411510410410410410410410410410410410410410410410410410410410410410410410410410410410400159e8455082082b908208208213e42082082082082087f908208208208208208208208208d3908208208208208208208208208208eb844204e001b9e0158fd08aaa845508207e11081390f2115420820ae1041108139572115420820ae42082083784104110813a072115420820ae42082083784104104110813a372104550820820de1041041041044204e7fc845441041041041041044204e65c845508207e420820ae10410410410410410411082082badf2104550820820de104104104104104104104110820820843b07211542081f84104104104104104104104104104104420820820820867b97210455082082b8410410410410410410410410410410410410410410413a721045441041041041041041041041041041041041041041041041041041041041040010be8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa11510410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400207e22115420820837908208208213e420820820820821ce4208208208208208208208208c7841041108207e0014be01883d08aaa84543f211542081f908138f7211542081f844204e43c845508207e1041044204e55c841151041041044204e4dc8454410410410411081394f21151041041041041044204e5fc845441041041041041044204e65c841151041041041041041041108139df2115104104104104104104104104110813a27211542081f84104104104104104104104104104104420820837b3721151041041041041041041041041041041041041297211510410410410410410410410410410410410410410410413272115104104104104104104104104104104104104104104104104104dbc8411510410410410410410410410410410410410410410410410410410410410400105e845508207e104104104104104104104104104104104104104104104104104104104104104104104104104100056fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040016be841041041041041041041041041041041041041041041041041041041041041041041040011de2082082088411542082082084f908208208208219e4208208208208208222e4208208208208208208208208c7908208208208208208208208208237e1041041041041044208208208216e00231e01d7bd08aa104105721041041087210410410411081390721041041041044204e47c841041041041044204e4dc8410410410410411081394f210410410410410410411081399721041041041041041041044204e6bc841041041041041041041041108139df21150fc84543f21150fc84543f21108207e23c8410410421c841041041042dc8410410410410439c84104104104104104112f210410410410410410410410410411d72104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410410413272104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041000417a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000687a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002bbe208208208208208208208841045508208208439082082082085b9082082082082087390820820820820821fe420820820820820820820822ee1041041041041041041041041041041041041041044208208208208208208208208234e00291e021c3d0822a8410415c84104106f210410410427c8410410410410cf210410410410410e721041041041041043fc8410410410410410410451c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041bc841041041042dc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c8410410410410410410410410410410481c8410410410410410410410410410410410410410412af21041041041041041041041041041041041041041041041041041041387210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041040010be84104104104104104104104104104104104104104104104104104104104104104104104100048fa1041041041041041041041041041041041041041041041041041041041041041041041041041041041041040015fe8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400171e84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001c5e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400219e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400261e208208208208208208208208208208208208208208208841045508208208213e420820820820867841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041108208208208208208208208208208208208208208208208208208208208208208208208200091f003b1e0323bc4104104 (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
private theorem piece89 : Works 1000000000000 0 2 1 2 4 16 46777767753 :=
  checked 163 0x84555422a84103f210271ee422a84103f210272102728e422a8410415c8410410421c8409c8409d07908aa104105721041041bc8409c8409c8409c8409d4b908aa104105721041041bc8409c8409c8409c8409c8409d73908aa1040fc8410415c84104106f21027210272102721027210272102773e4208aa1041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c84103f00086f422a84103f21041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c8410415c841041041042dc84104106f000c2f422a84103f2104105721027210272102721027210272102721027210272104105721041041087210410410410b721041041041041041044bc84104104109f000faf4208aa104105721041041087210272102721027210272102721027210272104105721041041bc8410410421c841041041042dc8410410410410410445c841041041041041041041045dc8410410410410410410410410410411ef2102700174f422a84103f21041041bc8409c8409c8409c8409c8409c8409c8409c84103f2104105721041041bc8410410421c8410410410410cf2104104104104104104114721041041041041041041041041046fc841041041041041041041041041041041048dc84104104104104104104104104104104104104104104104104c9c84543f00200f4208aa1041041bc8410410421c8409c8409c8409c8409c8409c8409c8409c8409c8410415c8410410421c841041041042dc8410410410410439c8410410410410410445c8410410410410410410410410469c84104104104104104104104104104104104124f210410410410410410410410410410410410410410412c72104104104104104104104104104104104104104104104104104104104104104ffc8410410410410410410410410410410410410410410410410410410410410410410410410400129e84543f00328f422a84103f210410410872102721027210272102721027210272102721027210272102721040fc84104104109f210410410410410e721041041041041043fc8410410410410410410451c841041041041041041041045dc8410410410410410410410410410475c84104104104104104104104104104104104104104a5c84104104104104104104104104104104104104104104104104104104104edc841041041041041041041041041041041041041041041041041041041041041041041040011de208221150fc00c87d08aa1040fc8410415c84104106f210272102721027210272102721027210272102721027210272102721041041bc8410410410410439c8410410410410410445c8410410410410410410451c84104104104104104104104118f210410410410410410410410410411d72104104104104104104104104104104104123721041041041041041041041041041041041041041041041041327210410410410410410410410410410410410410410410410410410410410410410410400117e20820822104105700313f422a84103f21041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8410415c84104104109f210410410410433c8410410410410410445c8410410410410410410451c84104104104104104104104104104104121f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104104104136f210410410410410410410410410410410410410410410410410410410413b721041041041041041041041041041041041041041041041041041041041041041041041000477882082082082210410410410b7003f6f422a8410415c84104106f2102721027210272102721027210272102721027210272102721027210272102721027210272104105721041041bc841041041042dc8410410410410439c8410410410410410ff210410410410410410410457c8410410410410410410410410411bf210410410410410410410410410411d72104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104b1c84104104104104104104104104104104104104104104104104104d5c8410410410410410410410410410410410410410410410410410410410413cf082082082082082082082088410410410410410445c00fc7d08aa1041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041bc841041041042dc8410410410410410445c84104104104104104104115f210410410410410410410410463c8410410410410410410410410410475c84104104104104104104104104104104121f210410410410410410410410410410410410412672104104104104104104104104104104104104104104abc84104104104104104104104104104104104104104104104104133f2104104104104104104104104104104104104104104104104104104138721041041041041041041041041041041041041041041041041041041041041041040010be2082082082082082082082082082082088410410410410410410410410469c012dbd08aa104105721041041bc8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041087210410410410410e721041041041041043fc84104104104104104112f210410410410410410411472104104104104104104104117721041041041041041041041041046fc84104104104104104104104104104104121f2104104104104104104104104104104104104104104104b7c84104104104104104104104104104104104104104104104130f2104104104104104104104104104104104104104104104104104104dbc84104104104104104104104104104104104104104104104104104104139f0820820820820820820820820820820820820820820884104104104104104104104104104104121f004b9f422a8409c8409c84103f21041041bc84104104109f210410410410b721041041041041043fc8410410410410410410451c84104104104104104104104118f21041041041041041041041041046fc8410410410410410410410410410475c84104104104104104104104104104104104124f21041041041041041041041041041041041041049fc84104104104104104104104104104104104104104104104130f210410410410410410410410410410410410410410410410410413572104104104104104104104104104104104104104104104104104104dbc2082082082082082082082082082082082082082082082082082082082082082082082082082210410410410410410410410410410410410410410410410410410410413b70047af104104104104104422aaa1154204e4204e37c84543f21150fc84543f21150fc84543f21150fc84543f21150fc84543f21150fc841154208208379081393f2115420820ae420820837908208208213e4204e9bc845508207e420820ae4208208379082082082085b844204ec1c8455082082b90820820de4208208210e104110813a9f210455082082b908208208439082082082085b84104110813b172115420820837908208208213e42082082082086784104104110813b7721045508208208208219e104104104104110813a7721041045508208208208219e1041041041041044204eafc845508207e420820837908208208213e104104104104104104110813b8f211542082083790820820843908208208213e1041041041041041041044204efbc8455082082b908208208439082082082085b908208208208219e1041041041041041041041044204e00145e84550820820de4208208210e420820820820867841041041041041041041041041044204e00125e84115420820ae420820837908208208213e4208208208216e1041041041041041041041041041041041041044208208210e0018de841045508208208213e4208208208216e1041041041041041041041041041041041041041041044208208208208678005dfa115420820ae4208208210e42082082082086784104104104104104104104104104104104104104104104110820820820820821fe001a3e84104550820820de42082082084f841041041041041041041041041041041041041041041041041041108208208208208208208a380069fa115420820ae4208208208216e104104104104104104104104104104104104104104104104104104104110820820820820820820822be001b3e84115420820837908208208213e1041041041041041041041041041041041041041041041041041041041041041044208208208208208208208208208df8007bfa104550820820de42082082084f9082082082085b84104104104104104104104104104104104104104104104104104104104104104104104104104104104104001fbe845508207e4208208210e10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410400211e84550820820de4208208210e1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000a0fa1045441041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040034be84104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104100084f88208208208208208208208208221154204e42081f9082082b90820820843908208208213e42082082082086790820820820820821fe4208208208208208222e4208208208208208208228e4208208208208208208208af908208208208208208208208208d3908208208208208208208208208237e4208208208208208208208208208208f79082082082082082082082082082082088409d2b9082082082082082082082082082082082082088409d5b908a87e422a1f908a87e422a1f908a87e422a1f908a87e42081f908208208439082082082085b90820820820820821fe420820820820820820897908208208208208208208a3908208208208208208208208bb90820820820820820820820820820823de42082082082082082082082082082082082082093f908208208208208208208208208208208208208208255e420820820820820820820820820820820820820820820825ee4208208208208208208208208208208208208208208208208264e420820820820820820820820820820820820820820820820820820820820827ce4208208208208208208208208208208208208208208208208208208208208208208200088f42082082082082082082082082082082082082082082082082082082082082082082082082082082000a0f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000b8f42082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082082000d0f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208200100f4208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208208004e7d0820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820015df104104104104104104104104104104104104104104104104110822a8410415c8410410421c84104104109f210410410410b7210410410410433c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c8409c84103f21041041087210410410427c841041041042dc8410410410410410ff2104104104104104104114721041041041041041041041177210410410410410410410410411a7210410410410410410410410410411d7210410410410410410410410410410412072104104104104104104104104104104104104126721041041041041041041041041041041041041041297210410410410410410410410410410410410410410410412f72104104104104104104104104104104104104104104104104c3c84104104104104104104104104104104104104104104104104104104e1c84104104104104104104104104104104104104104104104104104104104edc84104104104104104104104104104104104104104104104104104104104104104100042fa10410410410410410410410410410410410410410410410410410410410410410410410400123e8410410410410410410410410410410410410410410410410410410410410410410410410410004bfa10410410410410410410410410410410410410410410410410410410410410410410410410410410410400153e8410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005afa10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410005f7a1041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041000657a10410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410410006e7a104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104001efe841041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041041040020de20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820822104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104104002ebe04023c0e97782e9cf (by decide) (by decide) (by decide) (by decide +kernel)

private theorem piece90 : Works 1000000000000 0 2 1 2 3 8 86567699826 :=
  combine 39789932073 46777767753 (by decide) (by decide) piece88 piece89 (by decide)

private theorem piece91 : Works 1000000000000 0 2 1 2 2 4 155960504114 :=
  combine 69392804288 86567699826 (by decide) (by decide) piece87 piece90 (by decide)

private theorem piece92 : Works 1000000000000 0 2 1 2 1 2 246891561996 :=
  combine 90931057882 155960504114 (by decide) (by decide) piece86 piece91 (by decide)

private theorem piece93 : Works 1000000000000 0 2 1 2 0 1 249198700703 :=
  combine 2307138707 246891561996 (by decide) (by decide) piece81 piece92 (by decide)

/-- A bound for every cutoff, with no upper endpoint. -/
theorem trillion_bound (n : ℕ) (hn : 1000000000000 ≤ n) :
    rho n ≤ 249198700703 / 1000000000000 := by
  exact uniform_ratio 1000000000000 249198700703 n (by decide) hn piece93

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pickSmall (n : ℕ) :=
  if n % 2 = 0 then 2 else if n % 3 = 0 then 3
  else if Nat.gcd n (Nat.factorial 1024) = 1 then n else Nat.minFac n

private theorem pickSmall_spec (n : ℕ) (hn : 1 < n) (hu : n < 2^20) :
    (pickSmall n).Prime ∧ pickSmall n ∣ n := by
  unfold pickSmall
  split_ifs with h2 h3 h
  · exact ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero h2⟩
  · exact ⟨Nat.prime_three, Nat.dvd_of_mod_eq_zero h3⟩
  · refine ⟨?_, dvd_refl _⟩
    by_contra hp
    have hg := (Nat.coprime_factorial_iff hn.ne').mp h
    have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hp
    have hb := Nat.pow_le_pow_left (by omega : 1024 ≤ n.minFac) 2
    omega
  · exact ⟨Nat.minFac_prime hn.ne', Nat.minFac_dvd n⟩

private def quickSigma : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t+1, n =>
    if n = 1 then 1 else
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    ((p*v-1)/(p-1)) * quickSigma t (n/v)

private theorem fast_primepart {n p : ℕ} (hn : 0 < n) (hu : n < 2^20)
    (hp : p.Prime) (hd : p ∣ n) :
    let v := Nat.gcd n (p^20)
    2 ≤ v ∧ v.Coprime (n/v) ∧ (p*v-1)/(p-1) = sigma 1 v := by
  let v := Nat.gcd n (p^20)
  have dvd : v ∣ n := Nat.gcd_dvd_left _ _
  have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
  have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
  have hl : 2 ≤ v := hp.two_le.trans (Nat.le_of_dvd hv hpv)
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right n (p^20))
  change v = p^k at he
  refine ⟨hl, ?_, ?_⟩
  · have hc : p.Coprime (n/v) := by
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      have hk' : k < 20 := by
        have h1 : p^k < 2^20 := he ▸ (Nat.le_of_dvd hn dvd).trans_lt hu
        have h2 := Nat.pow_le_pow_left hp.two_le k
        by_contra! h3
        exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h3).trans h2)) h1
      have h1 : v*p ∣ n := by
        have hh := mul_dvd_mul_left v h
        rwa [Nat.mul_div_cancel' dvd] at hh
      have h2 : v*p ∣ p^20 := by
        rw [he, ← pow_succ]
        exact pow_dvd_pow _ hk'
      have h3 := Nat.le_of_dvd hv (Nat.dvd_gcd h1 h2)
      exact (Nat.not_lt_of_ge h3) (by nlinarith [hp.two_le])
    change v.Coprime (n/v)
    rw [he] at hc ⊢
    exact hc.pow_left k
  · change (p*v-1)/(p-1) = sigma 1 v
    rw [he, sigma_one_apply_prime_pow hp, ← pow_succ', ← geom_sum_mul_of_one_le hp.one_le]
    exact Nat.mul_div_cancel _ (by have := hp.two_le; omega : 0 < p-1)

private theorem quickSigma_spec (t n : ℕ) (hn : 0 < n) (hu : n < 2^20)
    (ht : n < 2^t) : quickSigma t n = sigma 1 n := by
  induction t generalizing n with
  | zero => simp at ht; omega
  | succ t ih =>
    rw [quickSigma]
    split_ifs with he
    · simp [he]
    have hp := pickSmall_spec n (by omega) hu
    let p := pickSmall n
    let v := Nat.gcd n (p^20)
    have dvd : v ∣ n := Nat.gcd_dvd_left _ _
    have hv : 0 < v := Nat.pos_of_dvd_of_pos dvd hn
    obtain ⟨hl, hc, hr⟩ := fast_primepart hn hu hp.1 hp.2
    change 2 ≤ v at hl
    have hpos : 0 < n/v := Nat.div_pos (Nat.le_of_dvd hn dvd) hv
    have hlt : n/v < 2^t := by
      apply (Nat.div_lt_iff_lt_mul hv).mpr
      rw [pow_succ] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hl)
    have hrec := ih (n/v) hpos ((Nat.div_le_self n v).trans_lt hu) hlt
    change (p*v-1)/(p-1) * quickSigma t (n/v) = sigma 1 n
    rw [hrec, hr, ← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' dvd]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset OMA.S_oeis_a342100
open scoped Classical

private structure PCState where
  cnt : ℕ
  best : ℕ
  idx : ℕ
  recs : ℕ
  deriving DecidableEq

private def pcUpdate (s : PCState) (n : ℕ) : PCState :=
  let c := s.cnt + (if 2*n < quickSigma 20 n then 1 else 0)
  if s.best*n < c*s.idx then ⟨c,c,n,s.recs+1⟩ else ⟨c,s.best,s.idx,s.recs⟩

private def pcScan : ℕ → ℕ → PCState → PCState
  | 0, k, s => pcUpdate s (k+1)
  | t+1, k, s => pcScan t (k + 2^t) (pcScan t k s)

private def pcCount (k : ℕ) := ((Icc 1 k).filter IsAbundant).card

private noncomputable def pcRecords (k : ℕ) := (Icc 1 k).filter (· ∈ records)

private theorem pc_count_succ (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((Icc 1 (k+1)).filter P).card = ((Icc 1 k).filter P).card + if P (k+1) then 1 else 0 := by
  have he : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
    ext x
    simp only [mem_insert, mem_Icc]
    omega
  rw [he, filter_insert]
  split <;> simp

private theorem pc_count_succ_fast (k : ℕ) (hu : k+1 < 2^20) :
    pcCount (k+1) = pcCount k + if 2*(k+1) < quickSigma 20 (k+1) then 1 else 0 := by
  rw [quickSigma_spec 20 _ (by omega) hu hu, sigma_one_apply,
    Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have h : (2*(k+1) < (∑ i ∈ (k+1).properDivisors, i) + (k+1)) ↔ IsAbundant (k+1) := by
    unfold IsAbundant
    omega
  simp only [pcCount, h, pc_count_succ]

private theorem pc_rho_lt (i n : ℕ) (hi : 1 ≤ i) (hn : 1 ≤ n) :
    rho i < rho n ↔ pcCount i * n < pcCount n * i := by
  have hi' : (0:ℚ) < i := by exact_mod_cast (show 0 < i by omega)
  have hn' : (0:ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold rho pcCount
  rw [div_lt_div_iff₀ hi' hn']
  norm_cast

private theorem pc_rise {k : ℕ} (hk : 1 ≤ k) (h : rho k < rho (k+1)) : IsAbundant (k+1) := by
  have hm := (pc_rho_lt k (k+1) hk (by omega)).mp h
  by_contra hn
  have he : pcCount (k+1) = pcCount k := by
    unfold pcCount
    rw [pc_count_succ, if_neg hn, add_zero]
  rw [he, Nat.mul_succ] at hm
  omega

private structure PCGood (k : ℕ) (s : PCState) : Prop where
  count : s.cnt = pcCount k
  value : s.best = pcCount s.idx
  lower : 1 ≤ s.idx
  upper : s.idx ≤ k
  witness : s.idx = 1 ∨ s.idx ∈ records
  maximum : ∀ j, 1 ≤ j → j ≤ k → rho j ≤ rho s.idx
  total : s.recs = (pcRecords k).card

private theorem pc_initial : PCGood 1 ⟨0,0,1,0⟩ := by
  have h : ¬IsAbundant 1 := by simp [IsAbundant]
  have hr : 1 ∉ records := fun he => h he.1
  have hcount : pcCount 1 = 0 := by simp [pcCount, h]
  refine ⟨hcount.symm, hcount.symm, le_rfl, le_rfl, Or.inl rfl, ?_, ?_⟩
  · intro j h1 h2
    exact le_of_eq (congrArg rho (le_antisymm h2 h1))
  · have he : pcRecords 1 = ∅ := by
      unfold pcRecords
      apply filter_eq_empty_iff.mpr
      intro x hx
      have ex : x = 1 := by simpa using hx
      exact ex.symm ▸ hr
    rw [he]
    rfl

private theorem pc_next {s : PCState} {k : ℕ} (hs : PCGood k s) (hu : k+1 < 2^20) :
    PCGood (k+1) (pcUpdate s (k+1)) := by
  have hk := hs.lower.trans hs.upper
  have hn : 1 ≤ k+1 := by omega
  have hrec : (pcRecords (k+1)).card =
      (pcRecords k).card + if k+1 ∈ records then 1 else 0 :=
    pc_count_succ _ _
  have hmax := hs.maximum
  unfold pcUpdate
  rw [hs.count, ← pc_count_succ_fast k hu]
  dsimp only
  rw [hs.value]
  split_ifs with hcomp
  · have hc := (pc_rho_lt _ _ hs.lower hn).mpr hcomp
    have hm : ∀ j, 1 ≤ j → j < k+1 → rho j < rho (k+1) :=
      fun j hj hj' => (hmax j hj (by omega)).trans_lt hc
    have hr : k+1 ∈ records := ⟨pc_rise hk (hm k hk (by omega)), hm⟩
    refine ⟨rfl, rfl, hn, le_rfl, Or.inr hr, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_rfl
      · exact (hm j hj hj'').le
    · rw [hrec, if_pos hr, ← hs.total]
  · have hc : ¬rho s.idx < rho (k+1) := fun h => hcomp ((pc_rho_lt _ _ hs.lower hn).mp h)
    have hr : k+1 ∉ records :=
      fun h => hc (h.2 s.idx hs.lower (Nat.lt_succ_of_le hs.upper))
    refine ⟨rfl, rfl, hs.lower, hs.upper.trans (Nat.le_succ k), hs.witness, ?_, ?_⟩
    · intro j hj hj'
      rcases eq_or_lt_of_le hj' with rfl | hj''
      · exact le_of_not_gt hc
      · exact hmax j hj (by omega)
    · rw [hrec, if_neg hr, add_zero, ← hs.total]

private theorem pc_valid (t k : ℕ) (s : PCState) (hs : PCGood k s) (hu : k+2^t < 2^20) :
    PCGood (k+2^t) (pcScan t k s) := by
  induction t generalizing k s with
  | zero =>
    rw [pow_zero] at hu ⊢
    exact pc_next hs hu
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    rw [pcScan]
    exact ih _ _ (ih _ _ hs ((Nat.le_add_right _ _).trans_lt hu)) hu

end OMA.A342100

namespace OMA.A342100

private def pcMod : ℕ := 0x3b29322c40feb06aca0706e58094a93e7b2a6c8094f15bb949f4435a0478234e25ab947a600a2bc29b3a0b99933991065bbce35fa15f856707507e84a6927b85c56b0f851c4f1d2dcbae861591cff41610e251007167a3a4bf5835411ef6184319085cc02533cd1ee2a59200754b00d69204e0ea1c6d4d75be6c40944ecf409984cfb44fcc9f4de3d80ba5ff9d7df8f618a3f7f8fe7c560dee29438b5ee95dd4c5e098cfa07bbf43488489692834389bb38ce57fcf0e5ec3d0cb1340b31ae620828b45900debf6ee2e0fe6bc3ea8c176278cccbbefde4bd204a238d8eafd889d1c3a207f429682bc5e2e91785afcf97691d88c529948aa8bb77901bff362f08601c933ae100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def pcMask (u : ℕ) : ℕ :=
  if 4095 < u then 0 else
  (0x69a99aa9aa9899a899a9aa99a9a99aa99898a9a898a9a999a9a89aa9a999a9a99aa9a89989a999a9aa98a9a998a98a99a9a899a9a299a9a99aa9a998a9999aa9a998a9a099a9aa99a9a998a9aa99a9a99899aa99a9a99aa9a998a9a899a9aa9999a899a9a898a9a99a29a998a9a89889aa99a9a89aa9a998a98998a9a898a9a999a9a898a9a999a98a9889a99aa9aa99a9a89aa9a999a9a898a9a899a9a49989aa98a9a99aa99a98a9a99a99a899a9a999a9a99829a89aa9aa9889a999a9a999a9a99aa9aa99a9a89a99aa99a9a898a9a99929999aa9aa9899a999a9a898a9a998a99a98a9a898a9a999a9a89aa9a999a9a998a9a898a9a099a98a98a9a99aa9a898a9a89989a299a9a89aa9a999a9999aa9a99999a899a9aa99a9a99aa98899a9a89aa98099a9a99aa9a998a98899a9aa9899a899a9a898a9a99a69a998a9a998a9a299a9a898a9a998a9a89aa9a89999a999a9aa99a9a999a9aa99a9a89aa9a899a9a898a9a998a9889aa9aa99a9a19989aa98a9a998a99a99a9a99aa9a299a9a999a9a998a9989aa9a898a9a899a9a998a9a99a299a99a9a89a99a899a9a99aa9a99829a99aa9aa99a9a899a9aa9989a998a98a98a9a898a9a999a9a89aa9a99929a99aa9aa98a9a899a9aa98a9a998a9aa98a9a89999a499a9a89aa9a999a9989aa9a99889a099a9a899a9a99aa9a898a9a89a99aa9929a998a9a998a98899a9aa9899a199a9aa98a9999a29a999a9a998a9aa99a9a99aa9a999a9a898a9aa98a9a999a9a899a9a999a99a98a9a99a89aa99a9a89aa9a998a9a898a9aa99a9a099a9aa99a9a99a299898a9a99aa9aa99a9a899a9a99989889aa9aa99a98999a9a998a9a99aa9a899a9a89899aa99a9a89aa9a99869a998a9aa9889a899a9aa98a9a99aa9a899a9a99aa9a199a9a99aa9a999a98898a9aa9899a899a9aa99a9a99aa9aa98a9a999a9a099a9a99aa9a998a9989aa9a999a9a899a9a899a9a99889aa98a9a89a89aa99a9a99aa9a999a98899a9a89899a999a9aa98a9a998298999a9a89aa9aa99a9a89aa9a998a9a99aa98a98a9a999a9aa98a9a999a9aa98a9a898a9aa99a9a998a9a998a9a99aa9aa9989a499a9aa99a9a99aa99a98a9a99aa9a899a9a899a9a998a9889aa9a999a9a899a9a998a9a99aa9aa99a9a89a99aa99a9a899a9a99929a99aa9aa98a9a999a9aa98a9a998a9aa98a9a89a99a999a9a89aa9a999a9a99aa9aa98a9a099a9a998a9a99aa99a99a9a899a9a299a9a89aa9a999299898a9a998a9a999a9aa99a9a99aa9aa98a9a99a89aa99a9a99aa9a998a98999a9aa9999a899a9aa98a9a99a298999a9a89a89aa99a9a99aa9a998a9889aa9aa9889a999a9aa99a9a999a98a9889a99a89aa99a9889aa9a998a9889aa9aa9989a999a9aa99a9a99aa99898a9a99889a899a9a899a9a998a9a89aa8 >>> (2*u)) % 4

private def pcFlag (n : ℕ) : ℕ :=
  if n ≤ 4095 then if 2*n < quickSigma 20 n then 1 else 0 else
  let i := pcMask (Nat.gcd n pcMod)
  if i = 0 then if 2*n < quickSigma 20 n then 1 else 0
  else if i = 1 then 1 else 0

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private theorem pc_rough_quotient {n : ℕ} (hn : 0 < n) (hu : n < 2^20) :
    let a := Nat.gcd n pcMod
    a.Coprime (n/a) ∧ (∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p) := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hm : pcMod = (Nat.factorial 36)^20 := by decide +kernel
  have hrough : ∀ p : ℕ, p.Prime → p ∣ n/a → 37 ≤ p := by
    intro p hp hpr
    by_contra! hsmall
    have hg : p^20 ∣ pcMod := by
      rw [hm]
      exact pow_dvd_pow_of_dvd (hp.dvd_factorial.mpr (by omega)) _
    have hd := hpr.trans (Nat.div_dvd_of_dvd ha)
    let v := Nat.gcd n (p^20)
    have hv : v ∣ a := Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hg)
    have hdv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hc : v.Coprime (n/v) := (fast_primepart hn hu hp hd).2.1
    exact (Nat.not_coprime_of_dvd_of_dvd hp.one_lt hdv
      (hpr.trans (Nat.div_dvd_div_left ha hv))) hc
  refine ⟨Nat.coprime_of_dvd (fun p hp hpa hpr => ?_), hrough⟩
  have hd : p ∣ pcMod := hpa.trans (Nat.gcd_dvd_right _ _)
  rw [hm] at hd
  exact (not_lt_of_ge (hrough p hp hpr)) (Nat.lt_succ_of_le
    (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow hd)))

private theorem pc_rough_sigma (j r : ℕ) (hr : 0 < r) (hu : r < 2^20)
    (ht : r < 37^(j+1)) (h : ∀ p : ℕ, p.Prime → p ∣ r → 37 ≤ p) :
    sigma 1 r * 36^j ≤ r * 37^j := by
  induction j generalizing r with
  | zero =>
    have he : r = 1 := by
      by_contra hn
      have hp := h _ (Nat.minFac_prime hn) (Nat.minFac_dvd r)
      exact (not_lt_of_ge (hp.trans (Nat.minFac_le hr))) (by simpa using ht)
    simp [he]
  | succ j ih =>
    by_cases h1 : r = 1
    · simp [h1, Nat.pow_le_pow_left (by decide : 36 ≤ 37) (j+1)]
    let p := r.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hd : p ∣ r := Nat.minFac_dvd r
    have h37 := h p hp hd
    let v := Nat.gcd r (p^20)
    have hv : v ∣ r := Nat.gcd_dvd_left _ _
    have hvp : 0 < v := Nat.pos_of_dvd_of_pos hv hr
    have hpv : p ∣ v := Nat.dvd_gcd hd (dvd_pow_self _ (by decide : 20 ≠ 0))
    have hv37 := h37.trans (Nat.le_of_dvd hvp hpv)
    have hs : sigma 1 v * 36 ≤ v*37 := by
      have he : (p*v-1)/(p-1) = sigma 1 v := (fast_primepart hr hu hp hd).2.2
      rw [← he]
      apply le_of_mul_le_mul_right _ (show 0 < p-1 by omega)
      have hd' := Nat.div_mul_le_self (p*v-1) (p-1)
      rw [mul_right_comm _ 36]
      refine (Nat.mul_le_mul_right _ hd').trans ?_
      rw [Nat.mul_sub, mul_one]
      have hle := Nat.mul_le_mul_left v h37
      apply Nat.le_sub_of_add_le
      nlinarith only [hle, Nat.sub_le (p*v) 1]
    have hpos : 0 < r/v := Nat.div_pos (Nat.le_of_dvd hr hv) hvp
    have hlt : r/v < 37^(j+1) := by
      apply (Nat.div_lt_iff_lt_mul hvp).mpr
      rw [pow_succ 37 (j+1)] at ht
      exact ht.trans_le (Nat.mul_le_mul_left _ hv37)
    have hrq := ih (r/v) hpos ((Nat.div_le_self r v).trans_lt hu) hlt
      (fun q hq hqr => h q hq (hqr.trans (Nat.div_dvd_of_dvd hv)))
    have hc : v.Coprime (r/v) := (fast_primepart hr hu hp hd).2.1
    have he : sigma 1 r = sigma 1 v * sigma 1 (r/v) := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime hc, Nat.mul_div_cancel' hv]
    rw [he]
    calc
      _ = (sigma 1 v * 36) * (sigma 1 (r/v)*36^j) := by ring
      _ ≤ (v*37)*((r/v)*37^j) := Nat.mul_le_mul hs hrq
      _ = (v*(r/v)) * 37^(j+1) := by ring
      _ = _ := by rw [Nat.mul_div_cancel' hv]

end OMA.A342100

namespace OMA.A342100

open ArithmeticFunction Finset

private def pcCheck (a : ℕ) : Bool :=
  if pcMask a = 0 then true else
  if pcMask a = 1 then decide (2*a ≤ quickSigma 20 a)
  else decide (quickSigma 20 a * 37^3 ≤ 2*a*36^3)

private def pcTree : ℕ → ℕ → Bool
  | 0, k => pcCheck k
  | t+1, k => pcTree t k && pcTree t (k + 2^t)

set_option maxHeartbeats 6000000 in
private theorem pcTable : pcTree 12 0 = true := by decide +kernel

private theorem pcTree_valid (t k a : ℕ) (ht : pcTree t k = true) (h1 : k ≤ a)
    (h2 : a < k+2^t) : pcCheck a = true := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at h2
    have := show k = a by omega
    subst k
    exact ht
  | succ t ih =>
    rw [pcTree, Bool.and_eq_true] at ht
    rw [pow_succ, mul_two, ← add_assoc] at h2
    rcases lt_or_ge a (k+2^t) with h | h
    · exact ih k ht.1 h1 h
    · exact ih _ ht.2 h h2

private theorem pc_flag_spec {n : ℕ} (hn : 4095 < n) (hu : n < 2^20) :
    pcFlag n = if 2*n < quickSigma 20 n then 1 else 0 := by
  let a := Nat.gcd n pcMod
  have ha : a ∣ n := Nat.gcd_dvd_left _ _
  have hp : 0 < a := Nat.pos_of_dvd_of_pos ha (by omega)
  have he : a*(n/a) = n := Nat.mul_div_cancel' ha
  have hpos : 0 < n/a := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) ha) hp
  obtain ⟨hc, hr⟩ := pc_rough_quotient (by omega : 0 < n) hu
  have hs : quickSigma 20 n = sigma 1 a * sigma 1 (n/a) := by
    rw [quickSigma_spec _ _ (by omega) hu hu, ← isMultiplicative_sigma.map_mul_of_coprime hc,
      Nat.mul_div_cancel' ha]
  unfold pcFlag
  rw [if_neg (not_le_of_gt hn)]
  dsimp only
  by_cases hz : pcMask a = 0
  · rw [if_pos hz]
  rw [if_neg hz]
  have hmin : a ≤ 4095 := by
    by_contra! h
    exact hz (by simp only [pcMask, if_pos h])
  have ht := pcTree_valid 12 0 a pcTable (by omega) (by omega)
  rw [pcCheck, if_neg hz, quickSigma_spec 20 a hp (by omega) (by omega)] at ht
  rw [hs]
  by_cases h : pcMask a = 1
  · rw [if_pos h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hgt : 1 < n/a := by
      by_contra! h1
      have hh := Nat.mul_le_mul_left a h1
      rw [he, mul_one] at hh
      omega
    have hlarge : n/a < sigma 1 (n/a) := by
      rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      have hsum : 0 < ∑ d ∈ (n/a).properDivisors, d := by
        exact Finset.sum_pos (fun _ hd => Nat.pos_of_mem_properDivisors hd)
          ⟨1, Nat.one_mem_properDivisors_iff_one_lt.mpr hgt⟩
      omega
    have hB : 2*n < sigma 1 a * sigma 1 (n/a) := by
      calc
        _ = 2*a*(n/a) := by rw [mul_assoc, he]
        _ < 2*a*sigma 1 (n/a) := Nat.mul_lt_mul_of_pos_left hlarge (by omega)
        _ ≤ _ := Nat.mul_le_mul_right _ ht'
    rw [if_pos hB]
  · rw [if_neg h] at ht ⊢
    have ht' := of_decide_eq_true ht
    have hrough := pc_rough_sigma 3 (n/a) hpos ((Nat.div_le_self n a).trans_lt hu)
      (by have := Nat.div_le_self n a; omega) hr
    have hB : sigma 1 a * sigma 1 (n/a) ≤ 2*n := by
      apply le_of_mul_le_mul_right _ (by decide : 0 < (36:ℕ)^3)
      calc
        _ = sigma 1 a * (sigma 1 (n/a)*36^3) := by rw [mul_assoc]
        _ ≤ sigma 1 a * ((n/a)*37^3) := Nat.mul_le_mul_left _ hrough
        _ = (sigma 1 a * 37^3)*(n/a) := by ring
        _ ≤ 2*a*36^3*(n/a) := Nat.mul_le_mul_right _ ht'
        _ = 2*(a*(n/a))*36^3 := by ring
        _ = _ := by rw [he]
    rw [if_neg (not_lt.mpr hB)]

end OMA.A342100

namespace OMA.A342100

open OMA.S_oeis_a342100

/-- Count and greatest excess over all initial subintervals including the empty one. -/
private def pcBlock : ℕ → ℕ → ℕ × ℕ
  | 0, k =>
    let c := pcFlag (k+1)
    (c, 7254*c - 1810)
  | t+1, k =>
    let l := pcBlock t k
    let r := pcBlock t (k + 2^t)
    (l.1 + r.1, max l.2 (7254*l.1 + r.2 - 1810*2^t))

private theorem pc_block_valid (t k : ℕ) (hk : 4095 ≤ k) (hu : k+2^t < 2^20) :
    pcCount (k+2^t) = pcCount k + (pcBlock t k).1 ∧
    ∀ j, k ≤ j → j ≤ k+2^t →
      7254*pcCount j + 1810*k ≤ 7254*pcCount k + 1810*j + (pcBlock t k).2 := by
  induction t generalizing k with
  | zero =>
    rw [pow_zero] at hu ⊢
    rw [pcBlock, pc_flag_spec (by omega : 4095 < k+1) hu]
    dsimp only
    rw [pc_count_succ_fast k hu]
    refine ⟨rfl, ?_⟩
    intro j h1 h2
    have hj : j = k ∨ j = k+1 := by omega
    rcases hj with rfl | rfl
    · omega
    · rw [pc_count_succ_fast k hu]
      omega
  | succ t ih =>
    rw [pow_succ, mul_two, ← add_assoc] at hu ⊢
    obtain ⟨hl, sl⟩ := ih k hk ((Nat.le_add_right _ _).trans_lt hu)
    obtain ⟨hr, sr⟩ := ih (k+2^t) (hk.trans (Nat.le_add_right _ _)) hu
    rw [pcBlock]
    dsimp only
    refine ⟨by rw [hr, hl, add_assoc], ?_⟩
    intro j h1 h2
    let c := pcBlock t k
    let d := pcBlock t (k+2^t)
    have hL : c.2 ≤ max c.2 (7254*c.1+d.2-1810*2^t) := le_max_left _ _
    have hR : 7254*c.1+d.2-1810*2^t ≤ max c.2 (7254*c.1+d.2-1810*2^t) := le_max_right _ _
    rcases le_total j (k+2^t) with hj | hj
    · exact (sl j h1 hj).trans (Nat.add_le_add_left hL _)
    · have h := sr j hj h2
      rw [hl] at h
      omega

private def PCPrefix (k c : ℕ) : Prop :=
  pcCount k = c ∧ ∀ j, 1 ≤ j → j ≤ k → 7254 * pcCount j ≤ 1810 * j

private theorem pc_attach {k c b e : ℕ} (he : pcBlock 12 k = (b,e))
    (h : PCPrefix k c) (hk : 4095 ≤ k) (hu : k+4096 < 2^20)
    (hs : 7254*c+e ≤ 1810*k) : PCPrefix (k+4096) (c+b) := by
  have H := pc_block_valid 12 k hk hu
  rw [he] at H
  change pcCount (k+4096) = pcCount k + b ∧
    ∀ j, k ≤ j → j ≤ k+4096 →
      7254*pcCount j + 1810*k ≤ 7254*pcCount k + 1810*j + e at H
  rw [h.1] at H
  refine ⟨H.1, ?_⟩
  intro j hj hj'
  rcases le_total j k with h1 | h1
  · exact h.2 j hj h1
  · have := H.2 j h1 hj'
    omega

end OMA.A342100

namespace OMA.A342100

open Finset OMA.S_oeis_a342100
open scoped Classical

private theorem pc_commit {k : ℕ} {s u : PCState} (he : pcScan 12 k s = u)
    (hs : PCGood k s) (hu : k+4096 < 2^20) : PCGood (k+4096) u := by
  rw [← he]
  exact pc_valid 12 _ _ hs hu

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_0 :
    pcScan 12 1 ⟨0,0,1,0⟩ = ⟨1015,862,3474,67⟩ := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem pc_chunk_1 :
    pcScan 12 4097 ⟨1015,862,3474,67⟩ = ⟨2040,1810,7254,115⟩ := by decide +kernel


private theorem pc_final : PCGood 8193 ⟨2040,1810,7254,115⟩ := by
  have h := pc_commit pc_chunk_0 pc_initial (by decide)
  exact pc_commit pc_chunk_1 h (by decide)

private theorem pc_ratio : rho 7254 = 1810/7254 := by
  have h : 1810 = pcCount 7254 := pc_final.value
  change (pcCount 7254 : ℚ) / ((7254:ℕ):ℚ) = _
  rw [← h]
  norm_num

/-- The strict gap also holds at the endpoint 10^12. -/
theorem trillion_margin (n : ℕ) (hn : 1000000000000 ≤ n) :
    rho n + 3188 / 10000000 < rho 7254 := by
  rw [pc_ratio]
  calc
    _ ≤ 249198700703 / 1000000000000 + (3188 : ℚ) / 10000000 :=
      add_le_add (trillion_bound n hn) le_rfl
    _ < 1810 / 7254 := by norm_num

end OMA.A342100

open OMA.S_oeis_a342100 in
theorem OMA.solution : OMA.R_oeis_a342100_R2.H4 := by
  intro n hn
  have h := OMA.A342100.trillion_margin n hn.le
  exact le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℚ) ≤ 3188 / 10000000)) h.le
