import OMAReductions.R_OeisA197630_conjecture_R2
import Mathlib

-- Credit: @kumagi
/-!
# A reflected identity for Lerch quotients

For q = p+h prime above the input prime p, the whole divisibility
condition can be expressed in terms of h alone. Reflect the missing
tail of the power sum, apply Wilson to the complementary factorial,
and clear the harmonic denominators. This gives a positive integer
sequence indexed by offsets and an obstruction for every fixed offset.

The initial small-prime results are from @para1lel in the first sibling
reduction, including the Lerch identity credited there. We retain only
the initial lemmas needed here. The interval estimates and the
reflection argument below them are new to this reduction.
-/

namespace OMA.R_OeisA197630_conjecture_R2_H3_R2

open OeisA197630

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA197630.conjecture.R2.H3.R1.lean#L45-L187 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem fermat_dvd (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hk : k < p) :
    (p : ℤ) ∣ (k : ℤ) ^ (p - 1) - 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have hk0 : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [ZMod.pow_card_sub_one_eq_one hk0, sub_self]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem wilson_dvd (p : ℕ) [Fact p.Prime] : (p : ℤ) ∣ ((p - 1).factorial : ℤ) + 1 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.wilsons_lemma]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem prod_one_add (p : ℤ) (s : Finset ℕ) (a : ℕ → ℤ) :
    ∃ B, ∏ i ∈ s, (1 + p * a i) = 1 + p * ∑ i ∈ s, a i + p ^ 2 * B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + a i * ∑ j ∈ s, a j + p * a i * B, ?_⟩
    rw [Finset.prod_insert hi, Finset.sum_insert hi, hB]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem pow_one_add (p a b : ℤ) (m : ℕ) :
    ∃ C, (1 + p * a + p ^ 2 * b) ^ m = 1 + m * p * a + p ^ 2 * C := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨b + m * a ^ 2 + m * p * a * b + C + p * C * a + p ^ 2 * C * b, ?_⟩
    rw [pow_succ, hC]
    push_cast
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
private theorem sum_lower (p : ℕ) (h7 : 7 ≤ p) :
    (p : ℤ) + ((p - 1).factorial : ℤ) ≤ ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) := by
  have hsub : ({2, p - 1} : Finset ℕ) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    omega
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => by positivity : ∀ k ∈ Finset.range p, k ∉ ({2, p - 1} : Finset ℕ) →
      (0 : ℤ) ≤ (k : ℤ) ^ (p - 1))
  rw [Finset.sum_pair (by omega)] at h1
  have h2 : (p - 1).factorial ≤ (p - 1) ^ (p - 1) := Nat.factorial_le_pow _
  have h3 : p - 1 < 2 ^ (p - 1) := Nat.lt_two_pow_self
  have h2' : ((p - 1).factorial : ℤ) ≤ ((p - 1 : ℕ) : ℤ) ^ (p - 1) := by exact_mod_cast h2
  have h3' : (p : ℤ) ≤ (2 : ℤ) ^ (p - 1) := by
    have : p ≤ 2 ^ (p - 1) := by omega
    exact_mod_cast this
  push_cast at h1
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA197630.conjecture.R2.H1.lean (via LTS Wiki)
theorem lerch_formula (p : ℕ) (hp : p.Prime) (h7 : 7 ≤ p) :
    (lerchQuotient p : ℤ) * p ^ 2 =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
  have := Fact.mk hp
  have hF : ∀ k ∈ Finset.Ico 1 p, (p : ℤ) * fermatQuotient k p = (k : ℤ) ^ (p - 1) - 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    unfold fermatQuotient
    exact Int.mul_ediv_cancel' (fermat_dvd p k hk.1 hk.2)
  have hW : (p : ℤ) * wilsonQuotient p = ((p - 1).factorial : ℤ) + 1 := by
    unfold wilsonQuotient
    exact Int.mul_ediv_cancel' (wilson_dvd p)
  have hS : ∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1) =
      ∑ k ∈ Finset.Ico 1 p, (k : ℤ) ^ (p - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
  have hsum : (p : ℤ) * (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - (p - 1 : ℤ) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_sub_distrib, hS]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    ring
  have hprod : ∏ k ∈ Finset.Ico 1 p, (1 + (p : ℤ) * fermatQuotient k p) =
      (((p - 1).factorial : ℕ) : ℤ) ^ (p - 1) := by
    rw [Finset.prod_congr rfl (fun k hk => (by rw [hF k hk]; ring :
      (1 + (p : ℤ) * fermatQuotient k p) = (k : ℤ) ^ (p - 1))), Finset.prod_pow]
    congr 1
    have e : p = (p - 1) + 1 := by omega
    conv_rhs => rw [← Finset.prod_Ico_id_eq_factorial]
    rw [← e]
    push_cast
    rfl
  obtain ⟨B, hB⟩ := prod_one_add (p : ℤ) (Finset.Ico 1 p) (fun k => fermatQuotient k p)
  obtain ⟨m, hm⟩ : ∃ m, p - 1 = 2 * m := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  obtain ⟨C, hC⟩ := pow_one_add (p : ℤ) (-2 * wilsonQuotient p) (wilsonQuotient p ^ 2) m
  have e2 : (((p - 1).factorial : ℕ) : ℤ) = p * wilsonQuotient p - 1 := by linarith
  have e3 : ((p : ℤ) * wilsonQuotient p - 1) ^ (p - 1) =
      (1 + (p : ℤ) * (-2 * wilsonQuotient p) + (p : ℤ) ^ 2 * wilsonQuotient p ^ 2) ^ m := by
    rw [hm, pow_mul]
    ring
  have hm' : (m : ℤ) * 2 = p - 1 := by
    have : m * 2 = p - 1 := by omega
    have h' : ((m * 2 : ℕ) : ℤ) = ((p - 1 : ℕ) : ℤ) := by rw [this]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h'
    linarith
  have key : (p : ℤ) * ((∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p) =
      (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by
    have h := hB
    rw [hprod, e2, e3, hC] at h
    have : (m : ℤ) * p * (-2 * wilsonQuotient p) = -((m : ℤ) * 2) * p * wilsonQuotient p := by ring
    rw [this, hm'] at h
    linear_combination -h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hX : (∑ k ∈ Finset.Ico 1 p, fermatQuotient k p) - wilsonQuotient p =
      (p : ℤ) * (C - B - wilsonQuotient p) := by
    apply mul_left_cancel₀ hp0
    rw [key]
    ring
  have hD : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) =
      (∑ k ∈ Finset.range p, (k : ℤ) ^ (p - 1)) - p - (p - 1).factorial := by
    rw [← key, mul_sub, hsum, hW]
    ring
  have hpos : 0 ≤ C - B - wilsonQuotient p := by
    have h1 := sum_lower p h7
    have h2 : 0 ≤ (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) := by rw [hD]; linarith
    by_contra hneg
    push Not at hneg
    have h3 : (p : ℤ) ^ 2 * (C - B - wilsonQuotient p) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hneg
    linarith
  unfold lerchQuotient
  simp only []
  rw [hX, Int.mul_ediv_cancel_left _ hp0, Int.natAbs_of_nonneg hpos, ← hD]
  ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA197630.conjecture.R2.H3.R1.lean#L253-L553 (via LTS Wiki)
/-- Exact modular divisibility criterion for any prime `q ≠ p`. -/
theorem lerch_dvd_iff_zmod {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hne : q ≠ p) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range p, (k : ZMod q) ^ (p - 1)) - (p : ZMod q) -
        ((p - 1).factorial : ZMod q) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have hcast := congrArg (fun z : ℤ => (z : ZMod q)) (lerch_formula p hp h7)
  push_cast at hcast
  have hp_ne : (p : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdiv
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)
  have hp2_ne : (p : ZMod q) ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  rw [← ZMod.natCast_eq_zero_iff, ← hcast, mul_eq_zero, or_iff_left hp2_ne]

/-- For `q < p`, the factorial term vanishes modulo `q`. -/
theorem lerch_dvd_iff_zmod_of_lt {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range p, (k : ZMod q) ^ (p - 1)) = (p : ZMod q) := by
  rw [lerch_dvd_iff_zmod hp h7 hq (by omega)]
  have hfac : ((p - 1).factorial : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial hq.pos (by omega))
  rw [hfac, sub_zero, sub_eq_zero]

private lemma sum_range_mul_zmod (q m e : ℕ) :
    ∑ k ∈ Finset.range (q * m), (k : ZMod q) ^ e =
      (m : ZMod q) * ∑ k ∈ Finset.range q, (k : ZMod q) ^ e := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hshift : ∑ x ∈ Finset.range q, ((q * m + x : ℕ) : ZMod q) ^ e =
        ∑ x ∈ Finset.range q, (x : ZMod q) ^ e := by
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      simp
    rw [hshift]
    push_cast
    ring

private lemma sum_range_split_zmod (p q e : ℕ) :
    ∑ k ∈ Finset.range p, (k : ZMod q) ^ e =
      ((p / q : ℕ) : ZMod q) * (∑ k ∈ Finset.range q, (k : ZMod q) ^ e) +
      ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ e := by
  have hp : q * (p / q) + p % q = p := Nat.div_add_mod p q
  conv_lhs => rw [← hp]
  rw [Finset.sum_range_add, sum_range_mul_zmod]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  push_cast
  simp

private lemma sum_range_zmod_eq_univ (q e : ℕ) [NeZero q] :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = ∑ x : ZMod q, x ^ e := by
  refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    rw [ZMod.natCast_eq_natCast_iff'] at hab
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
  · intro x _
    exact ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

private lemma full_block_fermat {q e : ℕ} (hq : q.Prime) (he : 0 < e) (hdvd : (q - 1) ∣ e) :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨t, rfl⟩ := hdvd
  have hsplit : ∑ k ∈ Finset.range q, (k : ZMod q) ^ ((q - 1) * t) =
      ∑ k ∈ Finset.Ico 1 q, (k : ZMod q) ^ ((q - 1) * t) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq.pos]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
  rw [hsplit]
  have h1 : ∀ k ∈ Finset.Ico 1 q, (k : ZMod q) ^ ((q - 1) * t) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk0 : (k : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h
      exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
    rw [pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow]
  rw [Finset.sum_congr rfl h1]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  have hq1 : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
    have : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
    exact_mod_cast (by rw [this, ZMod.natCast_self] : (((q - 1) + 1 : ℕ) : ZMod q) = 0)
  linear_combination hq1

private lemma full_block_non_fermat {q e : ℕ} (hq : q.Prime) (hndvd : ¬ (q - 1) ∣ e) :
    ∑ k ∈ Finset.range q, (k : ZMod q) ^ e = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  rw [sum_range_zmod_eq_univ]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod q)ˣ)
  have hord : orderOf g = q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units_eq_totient, Nat.totient_prime hq]
  have hge_ne : (g : ZMod q) ^ e ≠ 1 := by
    intro h1
    have hu : g ^ e = 1 := by
      apply Units.ext
      simpa using h1
    have hd := orderOf_dvd_iff_pow_eq_one.mpr hu
    rw [hord] at hd
    exact hndvd hd
  have hperm : ∑ x : ZMod q, ((g : ZMod q) * x) ^ e = ∑ x : ZMod q, x ^ e :=
    Equiv.sum_comp (Equiv.mulLeft₀ (g : ZMod q) g.ne_zero) (fun x : ZMod q => x ^ e)
  have hmul : ((g : ZMod q) ^ e - 1) * ∑ x : ZMod q, x ^ e = 0 := by
    have hfactor : (g : ZMod q) ^ e * ∑ x : ZMod q, x ^ e = ∑ x : ZMod q, x ^ e := by
      rw [Finset.mul_sum]
      calc ∑ x : ZMod q, (g : ZMod q) ^ e * x ^ e
          = ∑ x : ZMod q, ((g : ZMod q) * x) ^ e := by
              apply Finset.sum_congr rfl; intro x _; rw [mul_pow]
        _ = ∑ x : ZMod q, x ^ e := hperm
    linear_combination hfactor
  rcases mul_eq_zero.mp hmul with h0 | hsum
  · exact absurd (sub_eq_zero.mp h0) hge_ne
  · exact hsum

/-- Fermat regime (`(q - 1) ∣ (p - 1)`): `q ∣ lerchQuotient p` iff `q ∣ (p / q + 1)`. -/
theorem lerch_dvd_fermat {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hdvd : (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p ↔ q ∣ (p / q + 1) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_fermat hq (by omega) hdvd]
  have hnd : ¬ q ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h; omega
  have hr_pos : 0 < p % q := Nat.pos_of_ne_zero (fun h => hnd (Nat.dvd_of_mod_eq_zero h))
  have hr_lt : p % q < q := Nat.mod_lt p hq.pos
  obtain ⟨t, ht⟩ := hdvd
  have htail : ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ (p - 1) = ((p % q - 1 : ℕ) : ZMod q) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hr_pos]
    simp only [Nat.cast_zero, zero_add]
    rw [zero_pow (by omega), zero_add]
    have h1 : ∀ k ∈ Finset.Ico 1 (p % q), (k : ZMod q) ^ (p - 1) = 1 := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      have hk0 : (k : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
      rw [ht, pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow]
    rw [Finset.sum_congr rfl h1]
    simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [htail, ← ZMod.natCast_mod p q]
  have hcast_r : ((p % q : ℕ) : ZMod q) = ((p % q - 1 : ℕ) : ZMod q) + 1 := by
    have : p % q = (p % q - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; rfl
  rw [hcast_r, ← ZMod.natCast_eq_zero_iff]
  constructor
  · intro heq
    have h0 : -((p / q : ℕ) : ZMod q) - 1 = 0 := by linear_combination heq
    push_cast
    linear_combination -h0
  · intro h0
    push_cast at h0
    linear_combination -h0

/-- Non-Fermat regime (`¬ (q - 1) ∣ (p - 1)`): full blocks vanish, leaving only `k < p % q` with
reduced exponent `(p - 1) % (q - 1)`. -/
theorem lerch_dvd_non_fermat {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hndvd : ¬ (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p ↔
      (∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ ((p - 1) % (q - 1))) = ((p % q : ℕ) : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_non_fermat hq hndvd, mul_zero, zero_add, ← ZMod.natCast_mod p q]
  have he_pos : 0 < (p - 1) % (q - 1) :=
    Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hcongr : ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ (p - 1) =
      ∑ k ∈ Finset.range (p % q), (k : ZMod q) ^ ((p - 1) % (q - 1)) := by
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk0 : (k : ZMod q) = 0
    · rw [hk0, zero_pow (by omega), zero_pow (by omega)]
    · have hdiv : (q - 1) * ((p - 1) / (q - 1)) + (p - 1) % (q - 1) = p - 1 :=
        Nat.div_add_mod (p - 1) (q - 1)
      conv_lhs => rw [← hdiv]
      rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hk0, one_pow, one_mul]
  rw [hcongr]

/- ## Section 3: Shifted-Korselt and squarefreeness obstruction on `(p + 1) / 2` -/

/-- If a prime `q < p` divides `p + 1` and `(q - 1) ∤ (p - 1)`, then `q ∣ lerchQuotient p`. -/
theorem dvd_lerch_of_dvd_succ_of_not_pred_dvd {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (hlt : q < p) (hdvd_succ : q ∣ p + 1) (hndvd : ¬ (q - 1) ∣ (p - 1)) :
    q ∣ lerchQuotient p := by
  rw [lerch_dvd_iff_zmod_of_lt hp h7 hq hlt, sum_range_split_zmod,
      full_block_non_fermat hq hndvd, mul_zero, zero_add]
  have hmod : p % q = q - 1 := by
    obtain ⟨k, hk⟩ := hdvd_succ
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hq_pos : 0 < q := hq.pos
    have hp_eq : p = q * (k - 1) + (q - 1) := by
      have hqk : q * (k - 1) + q = q * k := by
        calc q * (k - 1) + q = q * ((k - 1) + 1) := by ring
          _ = q * k := by rw [Nat.sub_add_cancel hk_pos]
      omega
    rw [hp_eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have hfull : ∑ k ∈ Finset.range q, (k : ZMod q) ^ (p - 1) = 0 :=
    full_block_non_fermat hq hndvd
  have hsplit : ∑ k ∈ Finset.range (q - 1), (k : ZMod q) ^ (p - 1) +
      ((q - 1 : ℕ) : ZMod q) ^ (p - 1) = 0 := by
    rw [← Finset.sum_range_succ, Nat.sub_add_cancel hq.pos]
    exact hfull
  have hneg1 : ((q - 1 : ℕ) : ZMod q) = -1 := by
    have hq1 : ((q - 1 : ℕ) : ZMod q) + 1 = 0 := by
      have : (q - 1) + 1 = q := Nat.sub_add_cancel hq.pos
      exact_mod_cast (by rw [this, ZMod.natCast_self] : (((q - 1) + 1 : ℕ) : ZMod q) = 0)
    linear_combination hq1
  have heven : Even (p - 1) := by
    rcases hp.eq_two_or_odd' with h | ⟨t, ht⟩
    · omega
    · exact ⟨t, by omega⟩
  have hpow1 : ((-1 : ZMod q)) ^ (p - 1) = 1 := Even.neg_one_pow heven
  rw [hmod, ← ZMod.natCast_mod p q, hmod, hneg1]
  rw [hneg1, hpow1] at hsplit
  linear_combination hsplit

/-- If `q ^ 2 ∣ p + 1` for a prime `q` and `p % 4 = 1`, then `q ∣ lerchQuotient p`. -/
theorem dvd_lerch_of_sq_dvd_succ {p q : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hq : q.Prime) (hsq : q ^ 2 ∣ p + 1) : q ∣ lerchQuotient p := by
  have hq_ne2 : q ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hsq
    omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le; omega
  have hlt : q < p := by
    have hle : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (by omega) hsq
    nlinarith
  by_cases hpred : (q - 1) ∣ (p - 1)
  · rw [lerch_dvd_fermat hp h7 hq hlt hpred]
    obtain ⟨k, hk⟩ := hsq
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have : k = 0 := by omega
      subst this; omega
    have hdiv : p / q = q * k - 1 := by
      have hp_eq : p = (q - 1) + q * (q * k - 1) := by
        have hqk : q * (q * k - 1) + q = q * (q * k) := by
          calc q * (q * k - 1) + q = q * ((q * k - 1) + 1) := by ring
            _ = q * (q * k) := by rw [Nat.sub_add_cancel (by nlinarith : 1 ≤ q * k)]
        have : q ^ 2 * k = q * (q * k) := by ring
        omega
      rw [hp_eq, Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt (by omega : q - 1 < q), zero_add]
    rw [hdiv, Nat.sub_add_cancel (by nlinarith : 1 ≤ q * k)]
    exact dvd_mul_right q k
  · exact dvd_lerch_of_dvd_succ_of_not_pred_dvd hp h7 hq hlt
      (dvd_trans (dvd_pow_self q (by decide : 2 ≠ 0)) hsq) hpred

/-- Every prime `p ≥ 7` (`p % 4 = 1`) whose Lerch quotient has no prime factor `q < p`
forces `(p + 1) / 2` to be squarefree and satisfy the shifted-Korselt condition
`(q - 1) ∣ (p - 1)` for all prime `q ∣ (p + 1) / 2`. -/
theorem shifted_korselt_and_squarefree {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hnosmall : ∀ q : ℕ, q.Prime → q < p → ¬ q ∣ lerchQuotient p) :
    Squarefree ((p + 1) / 2) ∧
      ∀ q : ℕ, q.Prime → q ∣ (p + 1) / 2 → (q - 1) ∣ (p - 1) := by
  have heven : 2 ∣ p + 1 := ⟨(p + 1) / 2, by omega⟩
  constructor
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hq2
    have hsq_p1 : q ^ 2 ∣ p + 1 := by
      obtain ⟨t, ht⟩ := hq2
      refine ⟨2 * t, ?_⟩
      have : p + 1 = 2 * ((p + 1) / 2) := by omega
      rw [this, ht]; ring
    have hlt : q < p := by
      have hq_ne2 : q ≠ 2 := by
        intro h2; subst h2; obtain ⟨k, hk⟩ := hsq_p1; omega
      have hq3 : 3 ≤ q := by have := hq.two_le; omega
      have hle : q ^ 2 ≤ p + 1 := Nat.le_of_dvd (by omega) hsq_p1
      nlinarith
    exact hnosmall q hq hlt (dvd_lerch_of_sq_dvd_succ hp h7 h4 hq hsq_p1)
  · intro q hq hqm
    have hqp1 : q ∣ p + 1 := dvd_trans hqm ⟨2, by omega⟩
    have hlt : q < p := by
      have hle : q ≤ (p + 1) / 2 := Nat.le_of_dvd (by omega) hqm
      omega
    by_contra hndvd
    exact hnosmall q hq hlt (dvd_lerch_of_dvd_succ_of_not_pred_dvd hp h7 hq hlt hqp1 hndvd)

/-- Whenever `(p + 1) / 2` is prime (for prime `p ≥ 7`, `p % 4 = 1`), necessarily `p % 12 = 1`. -/
theorem mod12_eq_one_of_half_succ_prime {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (h4 : p % 4 = 1)
    (hm : ((p + 1) / 2).Prime) : p % 12 = 1 := by
  have hnd3 : ¬ 3 ∣ p := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp h; omega
  have hp3 : p % 3 ≠ 2 := by
    intro h2
    have h3m : 3 ∣ (p + 1) / 2 := ⟨(p + 1) / 6, by omega⟩
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hm).mp h3m
    omega
  omega


open Finset

/-- The complementary factorial has an exceptionally simple sign at
even offsets. The version with the sign written out works for all h. -/
private theorem complementary {q : ℕ} (hq : q.Prime) (h : ℕ) (lt : h < q) :
    ((q-1-h).factorial : ZMod q) * (h.factorial : ZMod q) * (-1)^h = -1 := by
  have : Fact q.Prime := ⟨hq⟩
  induction h with
  | zero => simp [ZMod.wilsons_lemma]
  | succ h ih =>
    specialize ih (by omega)
    have eq : ((q-1-h : ℕ) : ZMod q) = -((h:ZMod q)+1) := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
      simp
      ring
    have step : ((q-1-h).factorial : ZMod q) =
        -((h:ZMod q)+1) * ((q-1-(h+1)).factorial : ZMod q) := by
      conv_lhs => rw [show q-1-h = q-1-(h+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
      rw [show q-1-(h+1)+1 = q-1-h by omega,eq]
    rw [step] at ih
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
    linear_combination ih

private theorem reflected_sum {p q h : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (lt : p < q) (eq : p+h=q) :
    (∑ i ∈ range p, (i : ZMod q)^(p-1)) +
    (∑ i ∈ range h, ((i : ZMod q)+1)^(p-1)) = 0 := by
  have nz : ¬ q-1 ∣ p-1 := fun d => by
    have := Nat.le_of_dvd (by omega) d
    omega
  have full := full_block_non_fermat hq nz
  have sp := sum_range_add (fun i => (i : ZMod q)^(p-1)) p h
  rw [eq,full] at sp
  rw [← sum_range_reflect (fun i => ((p+i : ℕ) : ZMod q)^(p-1))] at sp
  rw [sp]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have e : ((p+(h-1-i) : ℕ) : ZMod q) = -((i:ZMod q)+1) := by
    rw [show p+(h-1-i) = q-(i+1) by omega,Nat.cast_sub (by omega)]
    simp
  rw [e,(hp.even_sub_one (by omega)).neg_pow]

/-- Clear the reflected denominators term by term. -/
private theorem clear_term {p q h j : ℕ} (hq : q.Prime) (eq : p+h=q)
    (hp : 1 < p) (hj : j < h) :
    (h.factorial : ZMod q)^h * ((j:ZMod q)+1)^(p-1) =
      ((h.factorial / (j+1) : ℕ) : ZMod q)^h := by
  have : Fact q.Prime := ⟨hq⟩
  have nz : (j:ZMod q)+1 ≠ 0 := by
    rw [← Nat.cast_add_one,Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have factor : (h.factorial : ZMod q) =
      ((h.factorial / (j+1) : ℕ) : ZMod q) * ((j : ZMod q)+1) := by
    rw [← Nat.cast_add_one,← Nat.cast_mul,Nat.div_mul_cancel (Nat.dvd_factorial (by omega) hj)]
  conv_lhs => rw [factor,mul_pow,mul_assoc,← pow_add,show h+(p-1) = q-1 by omega,
    ZMod.pow_card_sub_one_eq_one nz,mul_one]

/-- An integer depending only on the gap, giving exactly the residue
test above p. The sign of the factorial term is positive because h is even. -/
theorem gap_identity {p q h : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (lt : p < q) (eq : p+h=q) :
    q ∣ lerchQuotient p ↔ (q : ℤ) ∣
      (h : ℤ) * (h.factorial : ℤ)^h + (h.factorial : ℤ)^(h-1) -
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h := by
  have : Fact q.Prime := ⟨hq⟩
  have hpos : 1 ≤ h := by omega
  have he : Even h := by
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨j-i,by omega⟩
  have comp := complementary hq h (by omega)
  rw [show q-1-h = p-1 by omega,he.neg_pow,one_pow,mul_one] at comp
  have nz : (h.factorial : ZMod q) ≠ 0 := by
    intro e
    rw [e,mul_zero] at comp
    exact neg_ne_zero.mpr one_ne_zero comp.symm
  have fac : (h.factorial : ZMod q)^h * ((p-1).factorial : ZMod q) =
      -(h.factorial : ZMod q)^(h-1) := by
    calc
      _ = (h.factorial : ZMod q)^(h-1) *
          (((p-1).factorial : ZMod q) * (h.factorial : ZMod q)) := by
        rw [mul_comm ((p-1).factorial : ZMod q),← mul_assoc,
          ← pow_succ, Nat.sub_add_cancel hpos]
      _ = _ := by rw [comp]; ring
  have ph : (p : ZMod q) = -(h : ZMod q) := by
    rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,eq,ZMod.natCast_self]
  have ss := eq_neg_of_add_eq_zero_left (reflected_sum hp h7 hq lt eq)
  have tail : (h.factorial : ZMod q)^h * (∑ j ∈ range h, ((j:ZMod q)+1)^(p-1)) =
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ZMod q)^h := by
    rw [mul_sum]
    exact sum_congr rfl fun j hj => clear_term hq eq (by omega) (mem_range.mp hj)
  rw [lerch_dvd_iff_zmod hp h7 hq lt.ne',← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum]
  rw [← mul_right_inj' (pow_ne_zero h nz),mul_zero,mul_sub,mul_sub,fac,ss,
    mul_neg,tail,ph]
  apply Iff.of_eq
  apply congrArg (fun z : ZMod q => z = 0)
  ring

/-- In particular a fixed gap can only occur below an explicit cutoff. -/
theorem gap_bounds (h : ℕ) :
    let D := (h : ℤ) * (h.factorial : ℤ)^h + (h.factorial : ℤ)^(h-1) -
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h
    0 < D ∧ D ≤ ((h:ℤ)+1) * (h.factorial : ℤ)^h := by
  have fw := Nat.factorial_pos h
  have low : 0 ≤ ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h :=
    sum_nonneg fun _ _ => by positivity
  have up : (∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h) ≤
      (h : ℤ) * (h.factorial : ℤ)^h := by
    have e := sum_le_card_nsmul (range h)
      (fun j => ((h.factorial / (j+1) : ℕ) : ℤ)^h) ((h.factorial : ℤ)^h)
      (fun j _ => by exact_mod_cast Nat.pow_le_pow_left (Nat.div_le_self h.factorial (j+1)) h)
    simpa only [card_range,nsmul_eq_mul] using e
  have f1 : (1:ℤ) ≤ h.factorial := by exact_mod_cast fw
  have ff : (h.factorial : ℤ)^(h-1) ≤ (h.factorial : ℤ)^h :=
    pow_le_pow_right₀ f1 (Nat.sub_le _ _)
  have fp : 0 < (h.factorial : ℤ)^(h-1) := by positivity
  dsimp only
  constructor <;> linarith

theorem gap_cutoff {p q h : ℕ} (hp : p.Prime) (h7 : 7 ≤ p)
    (hq : q.Prime) (lt : p < q) (eq : p+h=q)
    (dvd : q ∣ lerchQuotient p) :
    4 ≤ h ∧ q ≤ (h+1) * h.factorial^h := by
  have d := (gap_identity hp h7 hq lt eq).mp dvd
  have b := gap_bounds h
  have le := (Int.le_of_dvd b.1 d).trans b.2
  constructor
  · obtain ⟨i,hi⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hq.odd_of_ne_two (by omega)
    by_contra! small
    have eh : h = 2 := by omega
    subst h
    have l := Int.le_of_dvd (gap_bounds 2).1 d
    norm_num [sum_range_succ,Nat.factorial] at l
    omega
  · exact_mod_cast le

/-- A two-sided window: the lower endpoint exceeds the square root
of the quotient but is strictly below the quotient. -/
theorem lerch_window {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p) :
    (p-2)^(p-4) < lerchQuotient p ∧
    lerchQuotient p ≤ ((p-2)^(p-4))^2 := by
  have form := lerch_formula p hp (by omega)
  have hp2 : 0 < (p:ℤ)^2 := by positivity
  have hpos : 1 < p-2 := by omega
  constructor
  · have sub : ({p-2,p-1} : Finset ℕ) ⊆ range p := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rw [mem_range]
      omega
    have sum := sum_le_sum_of_subset_of_nonneg sub
      (fun i _ _ => by positivity : ∀ i ∈ range p, i ∉ ({p-2,p-1} : Finset ℕ) →
        (0 : ℤ) ≤ (i : ℤ)^(p-1))
    rw [sum_pair (by omega)] at sum
    have fac : ((p-1).factorial : ℤ) ≤ ((p-1 : ℕ) : ℤ)^(p-1) := by
      exact_mod_cast Nat.factorial_le_pow (p-1)
    have lower : (p-2)^(p-4) * p^2 + p < (p-2)^(p-1) := by
      let x := p-2
      have px : p = x+2 := by unfold x; omega
      have big : 11 ≤ x := by omega
      have ax : p^2+p < x^3 := by
        rw [px]
        nlinarith [mul_le_mul_of_nonneg_right big (sq_nonneg x)]
      have ux : 1 ≤ x^(p-4) := Nat.one_le_pow _ _ (by omega)
      calc
        _ ≤ x^(p-4)*(p^2+p) := by
          rw [mul_add]
          exact Nat.add_le_add_left (le_mul_of_one_le_left' ux) _
        _ < x^(p-4)*x^3 := Nat.mul_lt_mul_of_pos_left ax ux
        _ = _ := by rw [← pow_add,show p-4+3=p-1 by omega]
    have lz : ((p-2 : ℕ) : ℤ)^(p-4) * (p:ℤ)^2 + p < ((p-2:ℕ):ℤ)^(p-1) := by
      exact_mod_cast lower
    have goal : ((p-2:ℕ):ℤ)^(p-4) < (lerchQuotient p : ℤ) := by
      apply lt_of_mul_lt_mul_right _ hp2.le
      linarith
    exact_mod_cast goal
  · have s : (∑ i ∈ range p, (i:ℤ)^(p-1)) ≤ (p:ℤ)^p := by
      have u := sum_le_card_nsmul (range p) (fun i => (i:ℤ)^(p-1)) ((p:ℤ)^(p-1))
        (fun i hi => by exact_mod_cast Nat.pow_le_pow_left (mem_range.mp hi).le (p-1))
      rw [card_range,nsmul_eq_mul,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ p)] at u
      exact u
    have le : (lerchQuotient p : ℤ) ≤ (p:ℤ)^(p-2) := by
      apply le_of_mul_le_mul_right _ hp2
      rw [form,← pow_add,Nat.sub_add_cancel (by omega : 2 ≤ p)]
      linarith [Nat.cast_nonneg (α := ℤ) (p-1).factorial]
    have ax : p^2 ≤ (p-2)^3 := by
      set x := p-2
      have e : p=x+2 := by omega
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_right (show 11 ≤ x by omega) (sq_nonneg x)]
    have le' : lerchQuotient p ≤ p^(p-2) := by exact_mod_cast le
    refine le'.trans ?_
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [← pow_mul, mul_comm (p-2) 2,pow_mul]
    refine (Nat.pow_le_pow_left ax _).trans ?_
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

/-- Every fixed-width interval just above p is eventually excluded,
uniformly in all the prime offsets in the interval. -/
theorem no_nearby {p q H : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hq : q.Prime)
    (cut : (H+1)*H.factorial^H ≤ p) (lo : p < q) (hi : q ≤ p+H) :
    ¬ q ∣ lerchQuotient p := by
  intro hd
  have e := (gap_cutoff hp h7 hq lo (show p+(q-p)=q by omega) hd).2
  have le : q-p ≤ H := by omega
  exact lo.not_ge (e.trans ((Nat.mul_le_mul (Nat.succ_le_succ le)
    ((Nat.pow_le_pow_left (Nat.factorial_le le) _).trans
      (Nat.pow_le_pow_right (Nat.factorial_pos H) le))).trans cut))

/-- Above the small-prime range the pure offset condition is exact:
every composite quotient there gives a witness in the stated window. -/
theorem coverage_iff {p : ℕ} (hp : p.Prime) (h13 : 13 ≤ p)
    (sieve : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p) :
    (¬ (lerchQuotient p).Prime) ↔
    ∃ h : ℕ, Even h ∧ 4 ≤ h ∧ (p+h).Prime ∧
      p+h ≤ (h+1)*h.factorial^h ∧ p+h ≤ (p-2)^(p-4) ∧
      ((p+h : ℕ) : ℤ) ∣ (h : ℤ) * (h.factorial : ℤ)^h + (h.factorial : ℤ)^(h-1) -
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h := by
  obtain ⟨lo,hi⟩ := lerch_window hp h13
  have one : 1 ≤ (p-2)^(p-4) := Nat.one_le_pow _ _ (by omega)
  constructor
  · intro hn
    let q := (lerchQuotient p).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have dv : q ∣ lerchQuotient p := Nat.minFac_dvd _
    have big : p < q := lt_of_not_ge fun h => sieve q hq h dv
    have ub : q ≤ (p-2)^(p-4) :=
      (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
        ((Nat.minFac_sq_le_self (by omega) hn).trans hi)
    let h := q-p
    have eq : p+h=q := by omega
    obtain ⟨h4,cap⟩ := gap_cutoff hp (by omega) hq big eq dv
    have ev : Even h := by
      obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
      exact ⟨b-a,by omega⟩
    refine ⟨h,ev,h4,?_⟩
    rw [eq]
    exact ⟨hq,cap,ub,(gap_identity hp (by omega) hq big eq).mp dv⟩
  · rintro ⟨h,_,h4,hq,_,ub,d⟩ prime
    have dv := (gap_identity hp (by omega) hq (by omega) rfl).mpr d
    exact (ub.trans_lt lo).ne ((prime.eq_one_or_self_of_dvd _ dv).resolve_left hq.ne_one)

/-- If the half-successor is prime, cover the remaining inputs by
translates of the offset sequence. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 12 = 1 → ((p+1)/2).Prime →
    (∀ q : ℕ, q.Prime → q < p →
      (∑ j ∈ range p, (j : ZMod q)^(p-1)) ≠ (p : ZMod q)) →
    (¬ (p : ℤ)^3 ∣ (∑ j ∈ range p, (j : ℤ)^(p-1)) - p - (p-1).factorial) →
    ∃ h : ℕ, Even h ∧ 4 ≤ h ∧ (p+h).Prime ∧
      p+h ≤ (h+1)*h.factorial^h ∧ p+h ≤ (p-2)^(p-4) ∧
      ((p+h : ℕ) : ℤ) ∣ (h : ℤ) * (h.factorial : ℤ)^h + (h.factorial : ℤ)^(h-1) -
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h

/-- The composite half-successors are restricted by the squarefree
shifted Korselt criterion before the same covering question arises. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 13 ≤ p → p % 4 = 1 → ¬ ((p+1)/2).Prime →
    Squarefree ((p+1)/2) →
    (∀ q : ℕ, q.Prime → q ∣ (p+1)/2 → q-1 ∣ p-1) →
    (∀ q : ℕ, q.Prime → q < p →
      (∑ j ∈ range p, (j : ZMod q)^(p-1)) ≠ (p : ZMod q)) →
    (¬ (p : ℤ)^3 ∣ (∑ j ∈ range p, (j : ℤ)^(p-1)) - p - (p-1).factorial) →
    ∃ h : ℕ, Even h ∧ 4 ≤ h ∧ (p+h).Prime ∧
      p+h ≤ (h+1)*h.factorial^h ∧ p+h ≤ (p-2)^(p-4) ∧
      ((p+h : ℕ) : ℤ) ∣ (h : ℤ) * (h.factorial : ℤ)^h + (h.factorial : ℤ)^(h-1) -
      ∑ j ∈ range h, ((h.factorial / (j+1) : ℕ) : ℤ)^h

theorem main : H1 → H2 → OMA.R_OeisA197630_conjecture_R2.H3 := by
  intro first second p hp h7 h4 prime
  have h13 : 13 ≤ p := by
    by_contra! low
    have : p = 9 := by omega
    subst p
    exact (by decide : ¬ Nat.Prime 9) hp
  have big : p < lerchQuotient p := by
    have mid : p ≤ (p-2)^2 := by
      have h : p = (p-2)+2 := by omega
      nlinarith [show 11 ≤ p-2 by omega]
    exact mid.trans_lt ((Nat.pow_le_pow_right (by omega : 0 < p-2)
      (by omega : 2 ≤ p-4)).trans_lt (lerch_window hp h13).1)
  have sieve : ∀ q : ℕ, q.Prime → q ≤ p → ¬ q ∣ lerchQuotient p := by
    intro q hq le dv
    exact (le.trans_lt big).ne ((prime.eq_one_or_self_of_dvd q dv).resolve_left hq.ne_one)
  have small (q : ℕ) (hq : q.Prime) (lt : q < p) :
      (∑ j ∈ range p, (j : ZMod q)^(p-1)) ≠ (p : ZMod q) :=
    fun e => sieve q hq lt.le ((lerch_dvd_iff_zmod_of_lt hp h7 hq lt).mpr e)
  have diag : ¬ (p : ℤ)^3 ∣ (∑ j ∈ range p, (j : ℤ)^(p-1)) - p - (p-1).factorial := by
    rw [← lerch_formula p hp h7]
    rintro ⟨k,hk⟩
    have eq : (lerchQuotient p : ℤ) = (p : ℤ) * k := by
      apply mul_right_cancel₀ (show (p:ℤ)^2 ≠ 0 by positivity)
      rw [hk]
      ring
    have d : (p : ℤ) ∣ (lerchQuotient p : ℤ) := ⟨k,eq⟩
    exact sieve p hp le_rfl (by exact_mod_cast d)
  apply (coverage_iff hp h13 sieve).mpr _ prime
  by_cases half : ((p+1)/2).Prime
  · exact first p hp h13 (mod12_eq_one_of_half_succ_prime hp h7 h4 half) half small diag
  · obtain ⟨sf,kor⟩ := shifted_korselt_and_squarefree hp h7 h4 (fun q hq lt => sieve q hq lt.le)
    exact second p hp h13 h4 half sf kor small diag

end OMA.R_OeisA197630_conjecture_R2_H3_R2
